package alang

import (
	"bufio"
	"container/list"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"time"
)

const (
	// DefaultZ3Rlimit is the deterministic SMT solver step limit (replacing wall-clock timeouts sensitive to CPU jitter).
	DefaultZ3Rlimit = 500000
	// DefaultZ3CacheMaxEntries caps the Z3 proof LRU cache to prevent unbounded memory growth in long-lived processes (Daemon / MCP / LSP).
	DefaultZ3CacheMaxEntries = 4096
	z3Sentinel               = "__ALANG_OMEGA_DONE__"
)

var (
	ErrZ3Unavailable = errors.New("z3 executable not found in PATH")
	errZ3Timeout     = errors.New("z3 worker query timeout")
)

type z3Worker struct {
	cmd       *exec.Cmd
	stdin     io.WriteCloser
	reader    *bufio.Reader
	alive     bool
	closeOnce sync.Once
}

func spawnZ3Worker(z3Path string) (*z3Worker, error) {
	cmd := exec.Command(z3Path, "-in", "-smt2")
	cmd.Stderr = io.Discard
	stdin, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		_ = stdin.Close()
		return nil, err
	}
	if err := cmd.Start(); err != nil {
		_ = stdin.Close()
		return nil, err
	}
	return &z3Worker{
		cmd:    cmd,
		stdin:  stdin,
		reader: bufio.NewReaderSize(stdout, 64*1024),
		alive:  true,
	}, nil
}

func (w *z3Worker) close() {
	w.closeOnce.Do(func() {
		w.alive = false
		// Never write (exit) to a potentially full stdin pipe here, or it will deadlock on Windows 4KB pipe buffers
		_ = w.stdin.Close()
		if w.cmd != nil && w.cmd.Process != nil {
			_ = w.cmd.Process.Kill()
			_, _ = w.cmd.Process.Wait()
		}
	})
}

func (w *z3Worker) query(script string, timeout time.Duration) (string, error) {
	full := "(reset)\n" + fmt.Sprintf("(set-option :rlimit %d)\n", DefaultZ3Rlimit) + script + "\n(echo \"" + z3Sentinel + "\")\n"
	type readRes struct {
		out string
		err error
	}
	writeErrCh := make(chan error, 1)
	readCh := make(chan readRes, 1)

	// Dedicated writer goroutine running concurrently with the stdout reader to prevent Windows 4KB bidirectional pipe buffer deadlocks
	go func() {
		_, err := io.WriteString(w.stdin, full)
		writeErrCh <- err
	}()

	go func() {
		var sb strings.Builder
		for {
			line, err := w.reader.ReadString('\n')
			if err != nil {
				readCh <- readRes{sb.String(), err}
				return
			}
			trimmed := strings.TrimSpace(line)
			if trimmed == z3Sentinel || trimmed == `"`+z3Sentinel+`"` {
				readCh <- readRes{sb.String(), nil}
				return
			}
			sb.WriteString(line)
		}
	}()

	timer := time.NewTimer(timeout)
	defer timer.Stop()

	var writeDone bool
	for {
		select {
		case wErr := <-writeErrCh:
			writeDone = true
			if wErr != nil {
				w.close()
				return "", wErr
			}
		case res := <-readCh:
			if res.err != nil {
				w.close()
				return res.out, res.err
			}
			if !writeDone {
				if wErr := <-writeErrCh; wErr != nil {
					w.close()
					return "", wErr
				}
			}
			return res.out, nil
		case <-timer.C:
			w.close()
			return "", errZ3Timeout
		}
	}
}

type z3CacheEntry struct {
	key string
	val string
}

// Z3SolverPool manages a pool of persistent interactive Z3 processes and a SHA-256 content-addressed bounded LRU proof cache.
type Z3SolverPool struct {
	once       sync.Once
	z3Path     string
	available  bool
	workers    chan *z3Worker
	cacheMu    sync.Mutex
	cacheMap   map[string]*list.Element
	cacheOrder *list.List
	cacheMax   int
	cacheHits  int64
	mu         sync.Mutex
}

var defaultZ3Pool = &Z3SolverPool{}

func (p *Z3SolverPool) cacheLimit() int {
	if p.cacheMax > 0 {
		return p.cacheMax
	}
	return DefaultZ3CacheMaxEntries
}

func (p *Z3SolverPool) cacheGet(key string) (string, bool) {
	p.cacheMu.Lock()
	defer p.cacheMu.Unlock()
	if p.cacheMap == nil {
		return "", false
	}
	el, ok := p.cacheMap[key]
	if !ok {
		return "", false
	}
	p.cacheOrder.MoveToFront(el)
	p.cacheHits++
	return el.Value.(*z3CacheEntry).val, true
}

func (p *Z3SolverPool) cachePut(key, val string) {
	p.cacheMu.Lock()
	defer p.cacheMu.Unlock()
	if p.cacheMap == nil {
		p.cacheMap = make(map[string]*list.Element)
		p.cacheOrder = list.New()
	}
	if el, ok := p.cacheMap[key]; ok {
		el.Value.(*z3CacheEntry).val = val
		p.cacheOrder.MoveToFront(el)
		return
	}
	limit := p.cacheLimit()
	el := p.cacheOrder.PushFront(&z3CacheEntry{key: key, val: val})
	p.cacheMap[key] = el
	for p.cacheOrder.Len() > limit {
		oldest := p.cacheOrder.Back()
		if oldest == nil {
			break
		}
		p.cacheOrder.Remove(oldest)
		delete(p.cacheMap, oldest.Value.(*z3CacheEntry).key)
	}
}

func (p *Z3SolverPool) cacheLen() int {
	p.cacheMu.Lock()
	defer p.cacheMu.Unlock()
	return len(p.cacheMap)
}

// ResolveZ3Executable searches for the Z3 binary in order: ALANG_Z3_PATH (must be an absolute local path), PATH, the executable's directory, and ~/.local/bin,
// ensuring GUI/IDE-launched MCP servers can reliably locate z3 even under a minimal PATH while preventing relative-path hijacking.
func ResolveZ3Executable() (string, error) {
	if envPath := strings.TrimSpace(os.Getenv("ALANG_Z3_PATH")); envPath != "" {
		if !filepath.IsAbs(envPath) || (runtime.GOOS == "windows" && (strings.HasPrefix(envPath, `\\`) || strings.HasPrefix(envPath, `//`))) {
			return "", fmt.Errorf("%w: ALANG_Z3_PATH must be a local absolute path (got %q)", ErrZ3Unavailable, envPath)
		}
		cleanPath := filepath.Clean(envPath)
		if info, err := os.Stat(cleanPath); err == nil && !info.IsDir() {
			return cleanPath, nil
		}
		return "", fmt.Errorf("%w: ALANG_Z3_PATH does not point to an executable file (%q)", ErrZ3Unavailable, cleanPath)
	}
	if p, err := exec.LookPath("z3"); err == nil {
		return p, nil
	}
	z3Names := []string{"z3"}
	if runtime.GOOS == "windows" {
		z3Names = []string{"z3.exe", "z3"}
	}
	if exePath, err := os.Executable(); err == nil {
		exeDir := filepath.Dir(exePath)
		for _, name := range z3Names {
			cand := filepath.Join(exeDir, name)
			if info, err := os.Stat(cand); err == nil && !info.IsDir() {
				return cand, nil
			}
		}
	}
	if homeDir, err := os.UserHomeDir(); err == nil && homeDir != "" {
		localBin := filepath.Join(homeDir, ".local", "bin")
		for _, name := range z3Names {
			cand := filepath.Join(localBin, name)
			if info, err := os.Stat(cand); err == nil && !info.IsDir() {
				return cand, nil
			}
		}
	}
	return "", ErrZ3Unavailable
}

func (p *Z3SolverPool) init() {
	p.once.Do(func() {
		path, err := ResolveZ3Executable()
		if err != nil {
			p.available = false
			return
		}
		p.z3Path = path
		p.available = true
		n := runtime.GOMAXPROCS(0)
		if n > 4 {
			n = 4
		}
		if n < 1 {
			n = 1
		}
		p.workers = make(chan *z3Worker, n)
		for range n {
			// Lazy initialization: start with nil slots and spawn processes on demand so cold startup has zero overhead without --z3
			p.workers <- nil
		}
	})
}

func (p *Z3SolverPool) Available() bool {
	p.init()
	return p.available
}

// Query executes an SMT-LIB2 script through the persistent Z3 solver pool with automatic SHA-256 bounded LRU proof caching.
func (p *Z3SolverPool) Query(script string) (string, bool, error) {
	return p.query(script, true)
}

// When retryTimeout is false, query returns errZ3Timeout immediately on timeout so the caller can split the query into smaller pieces.
func (p *Z3SolverPool) query(script string, retryTimeout bool) (string, bool, error) {
	if strings.IndexByte(script, 0x1a) >= 0 {
		return "", false, errors.New("z3 script contains forbidden Ctrl-Z (0x1a) control byte")
	}
	p.init()
	if !p.available {
		return "", false, ErrZ3Unavailable
	}
	sum := sha256.Sum256([]byte(script))
	key := hex.EncodeToString(sum[:])
	if cached, ok := p.cacheGet(key); ok {
		return cached, true, nil
	}

	w := <-p.workers
	var err error
	if w == nil || !w.alive {
		w, err = spawnZ3Worker(p.z3Path)
		if err != nil {
			p.workers <- nil
			return "", false, err
		}
	}

	out, qErr := w.query(script, 12*time.Second)
	if qErr != nil {
		w.close()
		if !retryTimeout && errors.Is(qErr, errZ3Timeout) {
			p.workers <- nil
			return "", false, qErr
		}
		// Attempt one clean restart and retry
		w2, sErr := spawnZ3Worker(p.z3Path)
		if sErr != nil {
			p.workers <- nil
			return "", false, qErr
		}
		out, qErr = w2.query(script, 12*time.Second)
		if qErr != nil {
			w2.close()
			p.workers <- nil
			return "", false, qErr
		}
		w = w2
	}
	p.workers <- w
	p.cachePut(key, out)
	return out, false, nil
}

// ResetCache clears the in-memory proof cache in a thread-safe manner (for tests or benchmarks).
func (p *Z3SolverPool) ResetCache() {
	p.cacheMu.Lock()
	defer p.cacheMu.Unlock()
	p.cacheMap = nil
	p.cacheOrder = nil
	p.cacheHits = 0
}

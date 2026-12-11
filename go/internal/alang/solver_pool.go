package alang

import (
	"bufio"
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
	// DefaultZ3Rlimit 為確定性 SMT 求解步數上限（取代易受 CPU 抖動影響的 wall-clock timeout）。
	DefaultZ3Rlimit = 500000
	z3Sentinel      = "__ALANG_OMEGA_DONE__"
)

var (
	ErrZ3Unavailable = errors.New("z3 executable not found in PATH")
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
		// 嚴禁在此對可能已滿載的 stdin 管線寫入 (exit)，否則在 Windows 4KB 緩衝區下會永久死鎖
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

	// 獨立 writer goroutine：與 stdout reader 並行，徹底避免 Windows 4KB 雙向匿名管線緩衝區死鎖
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
			return "", errors.New("z3 worker query timeout")
		}
	}
}

// Z3SolverPool 管理常駐記憶體內互動 Z3 進程池與 SHA-256 內容定址證明快取。
type Z3SolverPool struct {
	once      sync.Once
	z3Path    string
	available bool
	workers   chan *z3Worker
	cache     sync.Map // sha256(script) -> string stdout
	cacheHits int64
	mu        sync.Mutex
}

var defaultZ3Pool = &Z3SolverPool{}

// ResolveZ3Executable 依照環境變數 ALANG_Z3_PATH、PATH、執行檔同目錄與 ~/.local/bin 順序尋找 Z3 執行檔，
// 確保由 GUI / IDE 啟動的 MCP Server 即使在精簡 PATH 下也能穩定找到 z3。
func ResolveZ3Executable() (string, error) {
	if envPath := strings.TrimSpace(os.Getenv("ALANG_Z3_PATH")); envPath != "" {
		if info, err := os.Stat(envPath); err == nil && !info.IsDir() {
			return envPath, nil
		}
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
			// 惰性建立：先放 nil 槽位，實際查詢時才啟動進程，確保無 --z3 時冷啟動零開銷
			p.workers <- nil
		}
	})
}

func (p *Z3SolverPool) Available() bool {
	p.init()
	return p.available
}

// Query 透過常駐 Z3 求解池執行 SMT-LIB2 腳本，並自動套用 SHA-256 證明快取。
func (p *Z3SolverPool) Query(script string) (string, bool, error) {
	p.init()
	if !p.available {
		return "", false, ErrZ3Unavailable
	}
	sum := sha256.Sum256([]byte(script))
	key := hex.EncodeToString(sum[:])
	if cached, ok := p.cache.Load(key); ok {
		return cached.(string), true, nil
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
		// 嘗試一次乾淨重啟重跑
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
	p.cache.Store(key, out)
	return out, false, nil
}

// ResetCache 清空記憶體證明快取（供測試或基準壓測使用）。
func (p *Z3SolverPool) ResetCache() {
	p.cache = sync.Map{}
}

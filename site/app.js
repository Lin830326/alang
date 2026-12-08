(() => {
  const root = document.documentElement;

  // 1. Theme (light / dark)
  const storedTheme = localStorage.getItem('alang-theme');
  const prefersDark = window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches;
  const initialTheme = storedTheme === 'light' || storedTheme === 'dark' ? storedTheme : (prefersDark ? 'dark' : 'light');

  function applyTheme(theme) {
    root.setAttribute('data-theme', theme);
    localStorage.setItem('alang-theme', theme);
    const btn = document.getElementById('theme-toggle');
    if (btn) {
      const label = btn.querySelector('.theme-label');
      const lang = root.getAttribute('lang') === 'en' ? 'en' : 'zh';
      if (label) {
        if (lang === 'en') {
          label.textContent = theme === 'dark' ? 'Light' : 'Dark';
        } else {
          label.textContent = theme === 'dark' ? '淺色' : '深色';
        }
      }
      btn.setAttribute('aria-label', theme === 'dark' ? 'Switch to light theme' : 'Switch to dark theme');
    }
  }

  // 2. Bilingual (zh-Hant / en)
  const storedLang = localStorage.getItem('alang-lang');
  const initialLang = storedLang === 'en' ? 'en' : 'zh';

  function applyLang(lang) {
    root.setAttribute('lang', lang === 'en' ? 'en' : 'zh-Hant');
    localStorage.setItem('alang-lang', lang);

    document.querySelectorAll('[data-en]').forEach((el) => {
      if (!el.hasAttribute('data-zh')) {
        el.setAttribute('data-zh', el.textContent);
      }
      el.textContent = lang === 'en' ? el.getAttribute('data-en') : el.getAttribute('data-zh');
    });

    document.querySelectorAll('[data-placeholder-en]').forEach((el) => {
      if (!el.hasAttribute('data-placeholder-zh')) {
        el.setAttribute('data-placeholder-zh', el.getAttribute('placeholder') || '');
      }
      el.setAttribute(
        'placeholder',
        lang === 'en' ? el.getAttribute('data-placeholder-en') : el.getAttribute('data-placeholder-zh')
      );
    });

    const langBtn = document.getElementById('lang-toggle');
    if (langBtn) {
      const span = langBtn.querySelector('.lang-label');
      if (span) span.textContent = lang === 'en' ? '繁中' : 'EN';
    }

    const currentTheme = root.getAttribute('data-theme') || initialTheme;
    applyTheme(currentTheme);
  }

  // 3. Tabs (OS install tabs & Interactive Inspector tabs)
  function initTabs() {
    document.querySelectorAll('[data-tabs]').forEach((container) => {
      const buttons = Array.from(container.querySelectorAll('[role="tab"]'));
      const panels = Array.from(container.querySelectorAll('[role="tabpanel"]'));

      buttons.forEach((btn) => {
        btn.addEventListener('click', () => {
          const targetId = btn.getAttribute('aria-controls');
          buttons.forEach((b) => b.setAttribute('aria-selected', String(b === btn)));
          panels.forEach((p) => {
            p.hidden = p.id !== targetId;
          });
        });
      });
    });
  }

  // 4. Copy code buttons
  function initCopyButtons() {
    document.querySelectorAll('.copy-btn').forEach((btn) => {
      btn.addEventListener('click', async () => {
        const block = btn.closest('.code-block');
        const codeEl = block ? block.querySelector('pre code') : null;
        if (!codeEl) return;
        const text = codeEl.textContent || '';
        try {
          await navigator.clipboard.writeText(text);
        } catch {
          const ta = document.createElement('textarea');
          ta.value = text;
          ta.style.position = 'fixed';
          ta.style.opacity = '0';
          document.body.appendChild(ta);
          ta.select();
          document.execCommand('copy');
          document.body.removeChild(ta);
        }
        const orig = btn.textContent;
        const lang = root.getAttribute('lang') === 'en' ? 'en' : 'zh';
        btn.textContent = lang === 'en' ? 'Copied' : '已複製';
        setTimeout(() => {
          btn.textContent = orig;
        }, 1600);
      });
    });
  }

  // 5. Sidebar mobile drawer & filter
  function initSidebar() {
    const sidebar = document.getElementById('doc-sidebar');
    const backdrop = document.getElementById('sidebar-backdrop');
    const openBtn = document.getElementById('menu-toggle');
    const closeBtn = document.getElementById('sidebar-close');
    const filterInput = document.getElementById('sidebar-filter-input');

    function setOpen(open) {
      if (!sidebar || !backdrop) return;
      sidebar.classList.toggle('is-open', open);
      backdrop.classList.toggle('is-open', open);
      if (openBtn) openBtn.setAttribute('aria-expanded', String(open));
    }

    if (openBtn) openBtn.addEventListener('click', () => setOpen(true));
    if (closeBtn) closeBtn.addEventListener('click', () => setOpen(false));
    if (backdrop) backdrop.addEventListener('click', () => setOpen(false));

    document.addEventListener('keydown', (e) => {
      if (e.key === 'Escape') {
        setOpen(false);
      }
      if (
        e.key === '/' &&
        filterInput &&
        document.activeElement !== filterInput &&
        !/INPUT|TEXTAREA/.test(document.activeElement?.tagName || '')
      ) {
        e.preventDefault();
        filterInput.focus();
      }
    });

    if (sidebar) {
      sidebar.querySelectorAll('a.sidebar-link').forEach((link) => {
        link.addEventListener('click', () => setOpen(false));
      });
    }

    if (filterInput && sidebar) {
      filterInput.addEventListener('input', () => {
        const q = filterInput.value.trim().toLowerCase();
        sidebar.querySelectorAll('.sidebar-link').forEach((link) => {
          const text = (link.textContent || '').toLowerCase();
          const en = (link.getAttribute('data-en') || '').toLowerCase();
          const zh = (link.getAttribute('data-zh') || '').toLowerCase();
          const match = !q || text.includes(q) || en.includes(q) || zh.includes(q);
          link.style.display = match ? '' : 'none';
        });
      });
    }
  }

  // 6. Right TOC scroll spy
  function initScrollSpy() {
    const tocLinks = Array.from(document.querySelectorAll('.toc-list a[href^="#"]'));
    if (!tocLinks.length || !('IntersectionObserver' in window)) return;

    const map = new Map();
    tocLinks.forEach((a) => {
      const id = a.getAttribute('href').slice(1);
      const sec = document.getElementById(id);
      if (sec) map.set(sec, a);
    });

    const observer = new IntersectionObserver(
      (entries) => {
        entries.forEach((entry) => {
          if (entry.isIntersecting) {
            tocLinks.forEach((a) => a.classList.remove('is-active'));
            const active = map.get(entry.target);
            if (active) active.classList.add('is-active');
          }
        });
      },
      { rootMargin: '-72px 0px -70% 0px', threshold: 0 }
    );

    map.forEach((_, sec) => observer.observe(sec));
  }

  document.addEventListener('DOMContentLoaded', () => {
    applyTheme(initialTheme);
    applyLang(initialLang);

    const themeBtn = document.getElementById('theme-toggle');
    if (themeBtn) {
      themeBtn.addEventListener('click', () => {
        const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
        applyTheme(next);
      });
    }

    const langBtn = document.getElementById('lang-toggle');
    if (langBtn) {
      langBtn.addEventListener('click', () => {
        const next = root.getAttribute('lang') === 'en' ? 'zh' : 'en';
        applyLang(next);
      });
    }

    initTabs();
    initCopyButtons();
    initSidebar();
    initScrollSpy();
  });
})();

// A single popup per page. The link itself still navigates in one click.
(() => {
  "use strict";
  const source = document.getElementById("lemma-previews");
  if (!source) return;
  const entries = JSON.parse(source.textContent);
  const selector = "a[data-lemma],details:not([open])>summary[data-lemma]";
  const popup = document.createElement("div");
  popup.id = "lemma-preview";
  popup.className = "lemma-preview";
  popup.setAttribute("role", "tooltip");
  popup.hidden = true;
  document.body.append(popup);
  let active = null, prior = null, hovering = null, opening, closing, frame;
  let usingPointer = false;

  function hide() {
    clearTimeout(opening);
    clearTimeout(closing);
    if (active) {
      if (prior === null) active.removeAttribute("aria-describedby");
      else active.setAttribute("aria-describedby", prior);
    }
    active = null;
    popup.hidden = true;
  }

  function place() {
    if (!active) return;
    const box = active.getBoundingClientRect();
    const vw = document.documentElement.clientWidth;
    const vh = document.documentElement.clientHeight;
    const margin = 10, gap = 7;
    const toolbar = document.querySelector(".reader-toolbar");
    const chapter = document.getElementById("chapter-navigation");
    let top = Math.max(margin, (toolbar?.getBoundingClientRect().bottom || 0) + gap);
    if (chapter && !chapter.contains(active) && getComputedStyle(chapter).position === "sticky")
      top = Math.max(top, chapter.getBoundingClientRect().bottom + gap);
    const list = active.closest("#chapter-lemma-matches");
    if (list) {
      const clip = list.getBoundingClientRect();
      if (box.bottom <= clip.top || box.top >= clip.bottom) return hide();
    }
    if (!box.width || box.top >= vh || box.bottom < top - gap || box.left >= vw || box.right < 0)
      return hide();
    const below = vh - margin - box.bottom - gap;
    const above = box.top - gap - top;
    const available = Math.max(below, above);
    if (available < 56) return hide();
    popup.style.maxHeight = Math.min(available, vh * .52, 400) + "px";
    const {width, height} = popup.getBoundingClientRect();
    const y = below >= height || below >= above ? box.bottom + gap : box.top - gap - height;
    popup.style.left = Math.max(margin, Math.min(box.left, vw - margin - width)) + "px";
    popup.style.top = Math.max(top, Math.min(y, vh - margin - height)) + "px";
  }

  function reposition() {
    if (!active || frame) return;
    frame = requestAnimationFrame(() => { frame = null; place(); });
  }

  function show(link) {
    if (!link || !link.matches(selector) || !Object.hasOwn(entries, link.dataset.lemma)) return;
    clearTimeout(closing);
    if (active === link) return;
    hide();
    active = link;
    const item = entries[link.dataset.lemma];
    const heading = document.createElement("div");
    heading.className = "preview-heading";
    const kind = document.createElement("span");
    kind.textContent = item.kind || "Lean";
    const title = document.createElement("code");
    title.textContent = item.title || link.dataset.lemma;
    heading.append(kind, title);
    popup.replaceChildren(heading);
    if (item.statementHtml || item.statement) {
      const english = document.createElement("div");
      english.className = "preview-description";
      if (item.statementHtml) english.innerHTML = item.statementHtml;
      else english.textContent = item.statement;
      for (const el of english.querySelectorAll("[id]")) el.removeAttribute("id");
      for (const a of english.querySelectorAll("a")) a.removeAttribute("href");
      for (const el of english.querySelectorAll("[data-tex]")) {
        if (typeof katex !== "undefined") katex.render(el.dataset.tex, el, {
          displayMode:el.classList.contains("math-display"), throwOnError:false, strict:"ignore", trust:false
        });
      }
      popup.append(english);
    }
    const lean = document.createElement("pre");
    lean.textContent = item.lean;
    popup.append(lean);
    prior = link.getAttribute("aria-describedby");
    link.setAttribute("aria-describedby", [prior, popup.id].filter(Boolean).join(" "));
    popup.hidden = false;
    popup.scrollTop = 0;
    place();
  }

  function scheduleHide() {
    clearTimeout(opening);
    clearTimeout(closing);
    closing = setTimeout(() => {
      if (active && !active.matches(":hover, :focus") && !popup.matches(":hover")) hide();
    }, 175);
  }

  document.addEventListener("pointerover", event => {
    if (event.pointerType === "touch") return;
    if (popup.contains(event.target)) { clearTimeout(closing); return; }
    const link = event.target.closest(selector);
    if (!link || link === hovering) return;
    hovering = link;
    clearTimeout(opening);
    opening = setTimeout(() => { if (hovering === link) show(link); }, 220);
  });
  document.addEventListener("pointerout", event => {
    if (event.pointerType === "touch") return;
    const next = event.relatedTarget;
    if (hovering && !hovering.contains(next)) {
      hovering = null;
      clearTimeout(opening);
    }
    if (active && !active.contains(next) && !popup.contains(next)) scheduleHide();
  });
  document.addEventListener("pointerdown", event => {
    usingPointer = true;
    if (!popup.contains(event.target)) hide();
  });
  document.addEventListener("click", event => {
    if (!popup.contains(event.target)) hide();
  });
  document.addEventListener("keydown", event => {
    usingPointer = false;
    if (event.key === "Escape" && active) { event.preventDefault(); hide(); }
  });
  document.addEventListener("focusin", event => {
    const link = event.target.closest(selector);
    if (!usingPointer && link) show(link);
    else if (!popup.contains(event.target)) hide();
  });
  document.addEventListener("focusout", event => {
    if (event.target === active) scheduleHide();
  });
  window.addEventListener("scroll", reposition, {passive:true, capture:true});
  window.addEventListener("resize", reposition);
  window.addEventListener("blur", hide);
  window.addEventListener("hashchange", hide);
})();

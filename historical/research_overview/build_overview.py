"""Build the one-page overview and its Markdown counterpart from shared text.

Run from any directory with: python3 research_overview/build_overview.py
Requires reportlab. The mathematical sources remain the frozen cycle reports.
"""
from pathlib import Path
from html import escape
import re

from reportlab.lib import colors
from reportlab.lib.enums import TA_LEFT
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, KeepTogether

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://github.com/vkuncak/collatz/blob/d9f483f41a328feb99dc73b351410ef6ab70a26a/"
TITLE = "Collatz and ordinals"
SUBTITLE = "One-page research overview | Cycles 1-12 | 6 December 2026"

INTRO = (
    "We have a sound framework for producing finite first-descent certificates, "
    "with larger infinite families it can recognize. Universal Collatz coverage "
    "and a new numerical counterexample bound have not been established. "
    '"New coverage" means new relative to our previous selectors; literature novelty is unestablished.'
)

SECTIONS = [
    ("What is proved",
     [
      "**Exact guarded descent.** For the shortcut map C(n) = n/2 for even n and "
      "(3n+1)/2 for odd n, certificates prove C^k(n) < n for finite k > 0. "
      "They retain the original target, parity residues, cutoffs, and maximal-run endpoint bits. [1]",
      "**Independent termination of proof search.** Each fixed hierarchy tier returns a certificate "
      "or an explicit gap without assuming Collatz. Every fixed tier is incomplete; explicit "
      "infinite families have arbitrarily high exact minimum tiers. [1]",
      "**Ordinal calibration and formal clipping.** The arbitrary-reset call abstraction has exact "
      "height ω². Restricting setup to y ≤ n² gives exact natural ranks and height ω. Lean now proves "
      "that actual maximal phases and their retained-target clipped endpoints satisfy this bound. "
      "These are dependency ranks, not a universally decreasing Collatz rank. [1,2]",
      "**Broader infinite families.** The latest parser permits an even connector and a direct "
      "alternating tail, preserves earlier successes, and has a proved K < 39B bound, with "
      "B = bitlength(n) and connector length b ≤ B. Named classes have exact frozen tiers. "
      "A newly accepted subset has natural density approximately 9.27940813569 × 10^-8. "
      "This measures first-descent acceptance; it is not a convergence-density theorem. [3]",
     ]),
    ("A concrete whole-class theorem",
     [
      "Every positive n ≡ 7,571,451 (mod 2^24) satisfies",
      "C^24(n) = (3^15 n + 40,690,711) / 2^24 < n.",
      "The least member reaches 6,475,573. The whole class has exact frozen tier four and is "
      "outside the preceding public selector. This is an infinite first-descent theorem; "
      "it does not alone prove convergence of every class member. [3]",
     ]),
    ("Counterexamples: what the results imply",
     [
      "A least nonterminating or divergent start cannot have first descent: any smaller value "
      "reached would be a smaller counterexample. Our classes therefore exclude candidates for "
      "that least start. They do not yet cover a larger contiguous interval. The recorded "
      "exhaustive audit remains 2 ≤ n ≤ 100,000; strong induction gives convergence through "
      "100,000. For comparison, Barina's published 2025 computation covers n < 2^71 "
      "(about 2.36 × 10^21), already far beyond our local audit. [4,5]",
     ]),
    ("Verification and the remaining work",
     [
      "**Evidence:** 246 recorded Python test groups; 464 audited Lean declarations "
      "(378 theorems, 86 definitions). Lean works under the stated SetTheory V and upstream "
      "bootstrap assumptions. The new family/density proofs are not all kernel checked. [1-3]",
      "**Open:** universal coverage; executable-to-Lean refinement; and residual inputs needing "
      "further connectors. A reviewed finite bound for a supplied number of tails, with bounded "
      "connectors, is ready for the next parser. A numerical-bound advance would require a complete interval "
      "coverage certificate with every gap resolved. [1,3]",
     ]),
]

SOURCES = [
    ("1", "Consolidated report", BASE + "Collatz_Ordinal_Research_Report.md"),
    ("2", "Formal phases and clipping", BASE + "collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md"),
    ("3", "Cycle-12 checkpoint", BASE + "CHECKPOINT_CYCLE12.md"),
    ("4", "Exhaustive audit", BASE + "collatz_ordinal/arithmetic/experiment_results.json"),
    ("5", "Barina (2025), DOI: 10.1007/s11227-025-07337-0",
     "https://doi.org/10.1007/s11227-025-07337-0"),
]


def html(text):
    value = escape(text)
    value = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", value)
    value = re.sub(r"\^(-?\d+)", r"<super>\1</super>", value)
    value = value.replace("C^k", "C<super>k</super>")
    return value


def build():
    font_root = Path("/usr/share/fonts/truetype/dejavu")
    for label, filename in (
        ("Overview", "DejaVuSans.ttf"),
        ("Overview-Bold", "DejaVuSans-Bold.ttf"),
    ):
        pdfmetrics.registerFont(TTFont(label, str(font_root / filename)))
    pdfmetrics.registerFontFamily("Overview", normal="Overview", bold="Overview-Bold")
    navy, teal, grey = colors.HexColor("#162F42"), colors.HexColor("#146B73"), colors.HexColor("#53616D")
    body = ParagraphStyle("body", fontName="Overview", fontSize=10.2, leading=13.1,
                          textColor=navy, spaceAfter=5, alignment=TA_LEFT)
    heading = ParagraphStyle("heading", parent=body, fontName="Overview-Bold",
                             fontSize=10.7, leading=13.6, textColor=teal,
                             spaceBefore=6, spaceAfter=4)
    title = ParagraphStyle("title", parent=body, fontName="Overview-Bold",
                           fontSize=22, leading=26, spaceAfter=4)
    subtitle = ParagraphStyle("subtitle", parent=body, fontSize=8.5, leading=11,
                              textColor=grey, spaceAfter=10)
    intro = ParagraphStyle("intro", parent=body, fontSize=10.3, leading=13.3,
                           spaceAfter=7)
    equation = ParagraphStyle("equation", parent=body, fontName="Overview-Bold",
                              fontSize=11, leading=15, leftIndent=10, spaceAfter=6)
    foot = ParagraphStyle("references", parent=body, fontSize=7.3, leading=9.5,
                           textColor=grey, spaceAfter=2)
    destination = ROOT / "output/pdf/Collatz_One_Page_Overview.pdf"
    destination.parent.mkdir(parents=True, exist_ok=True)
    doc = SimpleDocTemplate(str(destination), pagesize=A4,
                            rightMargin=40, leftMargin=40, topMargin=31, bottomMargin=31,
                            title="Collatz and ordinals: one-page research overview",
                            author="Collatz ordinal research project")
    story = [Paragraph(TITLE, title), Paragraph(SUBTITLE, subtitle),
             Paragraph(html(INTRO), intro)]
    for label, paragraphs in SECTIONS:
        story.append(Paragraph(label, heading))
        for text in paragraphs:
            style = equation if text.startswith("C^24(n)") else body
            story.append(Paragraph(html(text), style))
    story.append(Spacer(1, 5))
    refs = []
    for number, label, url in SOURCES:
        refs.append(f'[{number}] <link href="{url}" color="#146B73">{escape(label)}</link>')
    story.append(Paragraph("Sources: " + " · ".join(refs), foot))
    story.append(Paragraph("Results checkpoint: d9f483f · Repository: vkuncak/collatz · "
                           "Published comparison is a benchmark, not a claim of the latest record.", foot))

    def footer(canvas, document):
        canvas.setStrokeColor(colors.HexColor("#B7CCD0"))
        canvas.line(40, 24, A4[0] - 40, 24)
        canvas.setFont("Overview", 7)
        canvas.setFillColor(grey)
        canvas.drawString(40, 13, "Original target · exact guards · controlled resets · independent termination")
        canvas.drawRightString(A4[0] - 40, 13, str(document.page))

    doc.build(story, onFirstPage=footer, onLaterPages=footer)
    parts = [f"# {TITLE}", "", f"*{SUBTITLE}*", "", INTRO, ""]
    for label, paragraphs in SECTIONS:
        parts += [f"## {label}", ""]
        for text in paragraphs:
            parts += [text, ""]
    parts += ["## Sources", ""]
    parts += [f"- [{number}] [{label}]({url})" for number, label, url in SOURCES]
    parts += ["", "The published comparison is a benchmark, not a claim of the latest record.",
              "See [COUNTEREXAMPLE_BOUNDS.md](COUNTEREXAMPLE_BOUNDS.md) for the precise logical "
              "distinction and dated external-status notes.", ""]
    (ROOT / "ONE_PAGE_OVERVIEW.md").write_text("\n".join(parts))
    print(destination)
    print("Overview body words:", len(re.findall(r"\S+", INTRO + " " + " ".join(
        text for _, paragraphs in SECTIONS for text in paragraphs))))


if __name__ == "__main__":
    build()

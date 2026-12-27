#!/usr/bin/env python3
"""Build Edition v53.45 Results overview and 23 standalone result subpages.

Reads the canonical snapshot verification/our_results_source.html (preserving
100% of every mathematical formula, MathML tag, proof reference, ledger ID,
caveat, and exact result text) and writes:
  - docs/results/result-<N>-<slug>.html  (23 standalone subpages)
  - docs/our-results.html                (crisp visual overview page)

Standard library only. Safe to re-run at any time.
"""

from __future__ import annotations

import collections
import html
import json
import pathlib
import re
from typing import Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCE_HTML = ROOT / "verification" / "our_results_source.html"
OUT_OVERVIEW = ROOT / "docs" / "our-results.html"
OUT_DIR = ROOT / "docs" / "results"
EDITION = "v53.45"
EDITION_DATE = "26 December 2026"

# Optional chapter_links.json for solved-problem counts per chapter.
# Falls back gracefully if absent (e.g., on a clean clone without wave213-v42).
CHAPTER_LINKS_CANDIDATES = [
    pathlib.Path.home() / "Tutkimus" / "Julkaisut" / "fama" / "wave213-v42" / "chapter_links" / "chapter_links.json",
    ROOT / "verification" / "chapter_links.json",
]

# Theme grouping: every result 1..23 appears in exactly one theme.
THEMES: List[Tuple[str, str, List[int]]] = [
    (
        "hidden-errors",
        "Hidden errors and the cost of correction",
        [1, 2, 9, 11, 12],
    ),
    (
        "correction-fails",
        "When correction fails or jumps",
        [3, 6, 8, 14, 21],
    ),
    (
        "visible-persistence",
        "Visible errors, bubbles and persistence",
        [4, 7, 13, 15, 16, 17, 20],
    ),
    (
        "limits-and-markets",
        "Limits of testing, payoffs and markets",
        [5, 10, 18, 19, 22, 23],
    ),
]

# Concise one-sentence takeaways derived directly from each result's own text.
TAKEAWAYS: Dict[int, str] = {
    1: "When capacity is hired in advance for good, mean-square error settles at twice its cost (V = 2k) whenever 2k is below the uncorrected error.",
    2: "With scattered private knowledge, each trader is ahead of the price by only 2k in mean square, yet the combined error can stay much larger.",
    3: "If those who lose to correctors quit below the loss of a right price, cheaper capacity makes the error fall smoothly and then jump up to the worst value.",
    4: "With a shared mistake and bounded correctors, what sets the gap is the net money behind the mistake, not the number of investors.",
    5: "For any record length and error size, a sufficiently slow fading rate keeps every test on one asset's returns near its false-alarm rate.",
    6: "When a corrector pays a running bill before seeing a gap, a gap can fade too slowly to pay regardless of how large it is.",
    7: "With free entry of risk-averse correctors settled at final value, cost and risk (not mistake size) pin down the remaining error.",
    8: "Under a simplified equation, more money against a fading visible mistake can lower the gap everywhere while lengthening the time it takes to halve.",
    9: "Not only how much correctors pay, but when they commit to pay, determines how wrong a hidden-error price stays.",
    10: "For a binary contract, there is a ceiling on what all informed traders combined can earn, regardless of their strategies.",
    11: "When news jumps and one trader alone knows it, nearly free trading does not force the price to be right.",
    12: "With one secret and linear trading rules, more frequent trading can leave the price less accurate.",
    13: "In a deterministic visible-error model, a single condition tells whether believers can sustain a wrong price without drawing ever more correction.",
    14: "Because correctors live on wrong prices and can break a belief path, more correction can keep alive a mistake that would otherwise end on its own.",
    15: "For a large enough mistake with fixed units, how long correctors stay (not how eager believers are) sets the average error.",
    16: "A visible wrong price can end solely because market participants expect its end.",
    17: "If a few believers hold out longer than what the high price built up, the same mistake can return with no new cause.",
    18: "While an error grows fast enough, no short sale held against it pays, even for a trader who knows the true value.",
    19: "For lasting assets, refuting an absurd price from payouts alone has a minimum wait, and some wrong prices can never be refuted.",
    20: "Two causes that are each too weak to keep a price wrong on their own can sustain swings together.",
    21: "When a mistake's end chance rises fast enough with its size, reducing its size can make it last longer and add up to more over time.",
    22: "For hidden errors with normal news, scaling every gain and loss of correctors by the same share achieves any accuracy at the lowest possible cost to others.",
    23: "When everyone assumes someone knows, random orders move the price anyway, and prices and total orders alone need not reveal it.",
}

# Short readable slugs for standalone subpages under docs/results/.
SLUGS: Dict[int, str] = {
    1: "error-settles-at-twice-cost",
    2: "hard-to-beat-still-wrong",
    3: "better-correction-worst-price",
    4: "shared-mistake-crowd-size",
    5: "returns-alone-cannot-certify",
    6: "gap-too-slow-to-correct",
    7: "cost-and-risk-set-error",
    8: "more-money-slower-halving",
    9: "when-correctors-pay",
    10: "ceiling-on-knowledge-earnings",
    11: "nearly-free-trading-jumps",
    12: "more-frequent-trading-less-right",
    13: "condition-wrong-price-stands-still",
    14: "more-correction-keeps-price-wrong",
    15: "correctors-live-on-wrong-prices",
    16: "error-ends-when-expected",
    17: "mistake-returns-no-new-cause",
    18: "no-bet-pays-growing-error",
    19: "proof-has-least-wait",
    20: "two-causes-harmless-apart",
    21: "smaller-mistake-lasts-longer",
    22: "no-cheaper-way-to-pay-correctors",
    23: "orders-move-price-nobody-knows",
}

# Ledger IDs documented in the canonical source's "Words and letters" paragraph
# (for results 13-23 where IDs are summarized there rather than inline).
WORDS_LEDGER_IDS: Dict[int, List[str]] = {
    13: ["z:thm:cond", "z:thm:amount"],
    14: ["z:thm:keep", "z:thm:boom"],
    15: ["w:thm:mean", "w:thm:both"],
    19: ["lw:thm:wait"],
    23: ["wn:thm:same_law", "wn:thm:cap"],
}

NAV_ITEMS = [
    ("index.html", "Overview"),
    ("our-results.html", "Results"),
    ("solved-problems.html", "Open problems solved"),
    ("disagreements.html", "Disagreements"),
    ("chapters/index.html", "The monograph"),
    ("checked.html", "How it is checked"),
    ("about.html", "About"),
]

CHAPTER_TITLES: Dict[int, str] = {
    3: "Seeing a wrong price",
    4: "What keeps prices right",
    6: "Why correction fails",
    7: "The size of the error",
    8: "How long errors last",
    9: "Fast moves without news",
    10: "Winners and losers",
    12: "Remedies",
}


def load_solved_counts_by_chapter() -> Dict[int, int]:
    for cand in CHAPTER_LINKS_CANDIDATES:
        if cand.exists():
            data = json.loads(cand.read_text(encoding="utf-8"))
            counts: Dict[int, int] = collections.Counter()
            for row in data:
                ch = row.get("chapter")
                if isinstance(ch, int):
                    counts[ch] += 1
            return dict(counts)
    return {}


def render_nav(prefix: str = "") -> str:
    lines = []
    for href, label in NAV_ITEMS:
        cls = ' class="active"' if href == "our-results.html" else ""
        lines.append(f'        <a{cls} href="{prefix}{href}">{label}</a>')
    return "\n".join(lines)


def classify_result(num: int, table_status: str, proof_html: str) -> Tuple[str, List[Tuple[str, str]]]:
    """Derive primary summary bucket and display badges strictly from source text.

    Primary buckets (mutually exclusive, sum to 23):
      - "lean"    : Full theorem checked in Lean
      - "ledger"  : Verified/read in the public ledger (no refutation)
      - "refuted" : Empirical prediction refuted on data
      - "paper"   : Proof in paper prose (no ledger record yet in source text)
    """
    proof_plain = re.sub(r"<[^>]+>", "", proof_html)
    status_low = table_status.lower()
    proof_low = proof_plain.lower()

    is_refuted = "refuted" in status_low
    is_lean_full = "also checked in lean" in status_low or "checked in lean" in proof_low
    is_lean_step = (not is_lean_full) and ("lean has checked" in proof_low)
    has_inline_ledger = (
        "verified in the ledger" in proof_low
        or "ledger has it as verified" in proof_low
        or "ledger, record" in proof_low
    )
    in_words_ledger = num in WORDS_LEDGER_IDS
    is_ledger = has_inline_ledger or in_words_ledger

    if is_refuted:
        primary = "refuted"
    elif is_lean_full:
        primary = "lean"
    elif is_ledger:
        primary = "ledger"
    else:
        primary = "paper"

    badges: List[Tuple[str, str]] = []
    if is_refuted:
        badges.append(("Refuted on data", "rbadge-refuted"))
    if is_lean_full:
        badges.append(("Lean checked", "rbadge-lean"))
    if is_ledger:
        if num == 19:
            badges.append(("Ledger verified (1st half)", "rbadge-ledger"))
        else:
            badges.append(("Ledger verified", "rbadge-ledger"))
    if is_lean_step:
        badges.append(("Lean step", "rbadge-lean-step"))
    if not is_lean_full and not is_ledger and not is_refuted:
        badges.append(("Paper proof", "rbadge-paper"))

    return primary, badges


def parse_source() -> Tuple[Dict[int, dict], str, str, str, str]:
    text = SOURCE_HTML.read_text(encoding="utf-8")

    # Parse table rows: anchor -> (short_title, ch_num, ch_href, status_text)
    table_meta: Dict[int, Tuple[str, str, int, str, str]] = {}
    row_pat = re.compile(
        r'<tr><td><a href="#([^"]+)">(\d+)\.\s*([^<]+)</a></td>'
        r'<td>.*?href="([^"]+)">(\d+)</a></td>'
        r'<td>.*?Status:\s*</span>([^<]+)</td></tr>'
    )
    for m in row_pat.finditer(text):
        anchor, num_s, short_title, ch_href, ch_num_s, status_txt = m.groups()
        table_meta[int(num_s)] = (
            anchor,
            html.unescape(short_title.strip()),
            int(ch_num_s),
            ch_href,
            html.unescape(status_txt.strip()),
        )

    words_m = re.search(
        r'(<h2 id="words-and-letters">.*?)(?=<h2 id="the-results">)',
        text,
        re.S,
    )
    results_m = re.search(
        r'<h2 id="the-results">(.*?)(?=<h2 id="what-they-say-together">)',
        text,
        re.S,
    )
    together_m = re.search(
        r'(<h2 id="what-they-say-together">.*?)(?=<h2 id="what-failed">)',
        text,
        re.S,
    )
    failed_m = re.search(
        r'(<h2 id="what-failed">.*?)(?=<h2 id="what-is-not-known">)',
        text,
        re.S,
    )
    unknown_m = re.search(
        r'(<h2 id="what-is-not-known">.*?)(?=<h2 id="where-to-go-on">)',
        text,
        re.S,
    )

    assert words_m and results_m and together_m and failed_m and unknown_m, "Missing expected section in source HTML"

    results_html = results_m.group(1)
    chunks = [c.strip() for c in re.split(r'(?=<h3 id=")', results_html) if c.strip().startswith("<h3")]
    assert len(chunks) == 23, f"Expected 23 results, found {len(chunks)}"

    results: Dict[int, dict] = {}
    for chunk in chunks:
        hm = re.match(r'<h3 id="([^"]+)">(\d+)\.\s*(.*?)</h3>\s*(.*)', chunk, re.S)
        assert hm, f"Could not parse h3 chunk: {chunk[:120]}"
        anchor, num_s, full_title_html, body_html = hm.groups()
        num = int(num_s)
        t_anchor, short_title, ch_num, ch_href, status_txt = table_meta[num]
        assert anchor == t_anchor, f"Anchor mismatch for result {num}: {anchor} vs {t_anchor}"

        proof_m = re.search(r"<p><em>Proof\.</em>(.*?)</p>", body_html, re.S)
        proof_html = proof_m.group(1) if proof_m else ""
        primary, badges = classify_result(num, status_txt, proof_html)

        results[num] = {
            "num": num,
            "anchor": anchor,
            "slug": SLUGS[num],
            "filename": f"result-{num}-{SLUGS[num]}.html",
            "short_title": short_title,
            "full_title_html": full_title_html.strip(),
            "full_title_plain": html.unescape(re.sub(r"<[^>]+>", "", full_title_html).strip()),
            "body_html": body_html.strip(),
            "chapter": ch_num,
            "chapter_href": ch_href,
            "status_text": status_txt,
            "primary_bucket": primary,
            "badges": badges,
            "ledger_ids_extra": WORDS_LEDGER_IDS.get(num, []),
        }

    return results, words_m.group(1).strip(), together_m.group(1).strip(), failed_m.group(1).strip(), unknown_m.group(1).strip()


def svg_diagram_result_1() -> str:
    """Inline SVG for Result 1: V = 2k vs correction cost k."""
    return """<svg class="result-svg" viewBox="0 0 560 300" role="img" aria-labelledby="svg-r1-title svg-r1-desc" xmlns="http://www.w3.org/2000/svg">
  <title id="svg-r1-title">Result 1: Mean-square error V equals twice the correction cost k</title>
  <desc id="svg-r1-desc">Plot of mean-square error V (in units of V0) versus correction cost k (in units of V0). From k=0 to k=V0/2 the error rises linearly along V=2k. Above k=V0/2 nobody hires capacity and V stays flat at V0.</desc>
  <!-- Background grid -->
  <line x1="78" y1="54" x2="516" y2="54" stroke="var(--border)" stroke-width="1" stroke-dasharray="4 4"/>
  <line x1="78" y1="146" x2="516" y2="146" stroke="var(--border)" stroke-width="1" stroke-dasharray="4 4"/>
  <line x1="382" y1="54" x2="382" y2="238" stroke="var(--border)" stroke-width="1" stroke-dasharray="4 4"/>
  <!-- Shaded equilibrium region -->
  <polygon points="78,238 382,54 382,238" fill="var(--accent-soft)" opacity="0.7"/>
  <!-- Axes -->
  <line x1="78" y1="238" x2="522" y2="238" stroke="var(--ink)" stroke-width="1.6"/>
  <line x1="78" y1="238" x2="78" y2="28" stroke="var(--ink)" stroke-width="1.6"/>
  <!-- Axis arrowheads -->
  <polygon points="526,238 518,234 518,242" fill="var(--ink)"/>
  <polygon points="78,24 74,32 82,32" fill="var(--ink)"/>
  <!-- Main curve: V = 2k from (0,0) to (V0/2, V0) -->
  <line x1="78" y1="238" x2="382" y2="54" stroke="var(--accent)" stroke-width="3" stroke-linecap="round"/>
  <!-- Flat cap: V = V0 for k >= V0/2 -->
  <line x1="382" y1="54" x2="516" y2="54" stroke="var(--muted)" stroke-width="2.6" stroke-dasharray="7 5" stroke-linecap="round"/>
  <!-- Threshold point -->
  <circle cx="382" cy="54" r="5" fill="var(--accent)" stroke="var(--surface)" stroke-width="2"/>
  <!-- Tick marks -->
  <line x1="73" y1="54" x2="78" y2="54" stroke="var(--ink)" stroke-width="1.4"/>
  <line x1="73" y1="146" x2="78" y2="146" stroke="var(--ink)" stroke-width="1.4"/>
  <line x1="230" y1="238" x2="230" y2="243" stroke="var(--ink)" stroke-width="1.4"/>
  <line x1="382" y1="238" x2="382" y2="243" stroke="var(--ink)" stroke-width="1.4"/>
  <!-- Y-axis labels -->
  <text x="66" y="58" text-anchor="end" font-size="13" fill="var(--ink)" font-family="Georgia, serif" font-style="italic">V&#x2080;</text>
  <text x="66" y="150" text-anchor="end" font-size="12" fill="var(--muted)" font-family="system-ui, sans-serif">V&#x2080;/2</text>
  <text x="66" y="242" text-anchor="end" font-size="12" fill="var(--muted)" font-family="system-ui, sans-serif">0</text>
  <text x="22" y="138" text-anchor="middle" font-size="12.5" font-weight="600" fill="var(--ink)" font-family="system-ui, sans-serif" transform="rotate(-90 22 138)">Mean-square error V</text>
  <!-- X-axis labels -->
  <text x="78" y="259" text-anchor="middle" font-size="12" fill="var(--muted)" font-family="system-ui, sans-serif">0</text>
  <text x="230" y="259" text-anchor="middle" font-size="12" fill="var(--muted)" font-family="system-ui, sans-serif">V&#x2080;/4</text>
  <text x="382" y="259" text-anchor="middle" font-size="13" fill="var(--ink)" font-family="Georgia, serif" font-style="italic">V&#x2080;/2</text>
  <text x="300" y="284" text-anchor="middle" font-size="12.5" font-weight="600" fill="var(--ink)" font-family="system-ui, sans-serif">Cost of capacity per unit time, k</text>
  <!-- Direct curve annotations -->
  <text x="210" y="132" text-anchor="end" font-size="15" font-weight="700" fill="var(--accent)" font-family="Georgia, serif">V = 2k</text>
  <text x="210" y="149" text-anchor="end" font-size="11.5" fill="var(--muted)" font-family="system-ui, sans-serif">slope = 2</text>
  <text x="449" y="42" text-anchor="middle" font-size="12" font-weight="600" fill="var(--muted)" font-family="system-ui, sans-serif">No trade (V = V&#x2080;)</text>
</svg>"""


def svg_diagram_result_3() -> str:
    """Inline SVG for Result 3: Abrupt breakdown jump from V_L to V_0 at k = V_L/2."""
    # Scale: x in [78, 516] maps k/V0 in [0, 0.60] -> scale = 730 px per unit.
    # y in [238, 54] maps V/V0 in [0, 1.0] -> scale = 184 px per unit.
    # Example from Result 3: L = 0.8 sqrt(Sigma) => V_L/V_0 = 0.36, k* = V_L/2 = 0.18 V_0.
    # Coordinates:
    #   x(0.00) = 78
    #   x(0.18) = 78 + 0.18 * 730 = 209.4
    #   x(0.50) = 78 + 0.50 * 730 = 443.0
    #   x(0.60) = 516.0
    #   y(1.00) = 54.0
    #   y(0.36) = 238 - 0.36 * 184 = 171.8
    return """<svg class="result-svg" viewBox="0 0 560 300" role="img" aria-labelledby="svg-r3-title svg-r3-desc" xmlns="http://www.w3.org/2000/svg">
  <title id="svg-r3-title">Result 3: Abrupt breakdown jump from VL to V0 as correction cost drops through VL/2</title>
  <desc id="svg-r3-desc">Plot of mean-square error V against correction cost k. As k decreases toward VL/2, error falls along V=2k down to VL. At k=VL/2 the market breaks down and error jumps abruptly up to V0.</desc>
  <!-- Breakdown zone shading -->
  <rect x="78" y="54" width="131.4" height="184" fill="var(--bad-bg)" opacity="0.55"/>
  <!-- Reference grid lines -->
  <line x1="78" y1="54" x2="516" y2="54" stroke="var(--border)" stroke-width="1" stroke-dasharray="4 4"/>
  <line x1="78" y1="171.8" x2="209.4" y2="171.8" stroke="var(--border)" stroke-width="1" stroke-dasharray="4 4"/>
  <line x1="209.4" y1="54" x2="209.4" y2="238" stroke="var(--bad-ink)" stroke-width="1.2" stroke-dasharray="4 4" opacity="0.7"/>
  <!-- Axes -->
  <line x1="78" y1="238" x2="522" y2="238" stroke="var(--ink)" stroke-width="1.6"/>
  <line x1="78" y1="238" x2="78" y2="28" stroke="var(--ink)" stroke-width="1.6"/>
  <polygon points="526,238 518,234 518,242" fill="var(--ink)"/>
  <polygon points="78,24 74,32 82,32" fill="var(--ink)"/>
  <!-- Breakdown branch: V = V0 for k <= VL/2 -->
  <line x1="78" y1="54" x2="209.4" y2="54" stroke="var(--bad-ink)" stroke-width="3" stroke-linecap="round"/>
  <!-- Active branch: V = 2k for VL/2 < k < V0/2 -->
  <line x1="209.4" y1="171.8" x2="443" y2="54" stroke="var(--accent)" stroke-width="3" stroke-linecap="round"/>
  <!-- High cost cap: no trade for k >= V0/2 -->
  <line x1="443" y1="54" x2="516" y2="54" stroke="var(--muted)" stroke-width="2.4" stroke-dasharray="6 5" stroke-linecap="round"/>
  <!-- Vertical jump arrow at k = VL/2 -->
  <line x1="209.4" y1="162" x2="209.4" y2="66" stroke="var(--bad-ink)" stroke-width="2.2" stroke-dasharray="5 3"/>
  <polygon points="209.4,61 204.4,71 214.4,71" fill="var(--bad-ink)"/>
  <!-- Endpoints at discontinuity -->
  <circle cx="209.4" cy="171.8" r="5" fill="var(--surface)" stroke="var(--accent)" stroke-width="2.4"/>
  <circle cx="209.4" cy="54" r="5" fill="var(--bad-ink)" stroke="var(--surface)" stroke-width="1.8"/>
  <circle cx="443" cy="54" r="4" fill="var(--muted)"/>
  <!-- Direction hint -->
  <text x="340" y="218" text-anchor="middle" font-size="11.5" fill="var(--muted)" font-family="system-ui, sans-serif">&#x2190; cheaper correction (lower k)</text>
  <!-- Tick marks -->
  <line x1="73" y1="54" x2="78" y2="54" stroke="var(--ink)" stroke-width="1.4"/>
  <line x1="73" y1="171.8" x2="78" y2="171.8" stroke="var(--ink)" stroke-width="1.4"/>
  <line x1="209.4" y1="238" x2="209.4" y2="243" stroke="var(--ink)" stroke-width="1.4"/>
  <line x1="443" y1="238" x2="443" y2="243" stroke="var(--ink)" stroke-width="1.4"/>
  <!-- Y-axis labels -->
  <text x="66" y="58" text-anchor="end" font-size="13" fill="var(--ink)" font-family="Georgia, serif" font-style="italic">V&#x2080;</text>
  <text x="66" y="176" text-anchor="end" font-size="13" fill="var(--accent)" font-family="Georgia, serif" font-style="italic">V&#x2097;</text>
  <text x="66" y="242" text-anchor="end" font-size="12" fill="var(--muted)" font-family="system-ui, sans-serif">0</text>
  <text x="22" y="138" text-anchor="middle" font-size="12.5" font-weight="600" fill="var(--ink)" font-family="system-ui, sans-serif" transform="rotate(-90 22 138)">Mean-square error V</text>
  <!-- X-axis labels -->
  <text x="78" y="259" text-anchor="middle" font-size="12" fill="var(--muted)" font-family="system-ui, sans-serif">0</text>
  <text x="209.4" y="259" text-anchor="middle" font-size="13" font-weight="600" fill="var(--bad-ink)" font-family="Georgia, serif" font-style="italic">V&#x2097;/2</text>
  <text x="443" y="259" text-anchor="middle" font-size="13" fill="var(--muted)" font-family="Georgia, serif" font-style="italic">V&#x2080;/2</text>
  <text x="300" y="284" text-anchor="middle" font-size="12.5" font-weight="600" fill="var(--ink)" font-family="system-ui, sans-serif">Cost of capacity per unit time, k</text>
  <!-- Direct annotations -->
  <text x="143" y="42" text-anchor="middle" font-size="11.5" font-weight="700" fill="var(--bad-ink)" font-family="system-ui, sans-serif">No trade (V = V&#x2080;)</text>
  <text x="220" y="114" text-anchor="start" font-size="12" font-weight="700" fill="var(--bad-ink)" font-family="system-ui, sans-serif">Jump to V&#x2080;</text>
  <text x="348" y="128" text-anchor="start" font-size="14" font-weight="700" fill="var(--accent)" font-family="Georgia, serif">V = 2k</text>
  <text x="480" y="42" text-anchor="middle" font-size="11.5" fill="var(--muted)" font-family="system-ui, sans-serif">No trade</text>
</svg>"""


def render_badges(badges: List[Tuple[str, str]]) -> str:
    return " ".join(
        f'<span class="rbadge {cls}">{html.escape(label)}</span>'
        for label, cls in badges
    )


def build_subpage(res: dict, prev_res: dict | None, next_res: dict | None, solved_counts: Dict[int, int]) -> str:
    num = res["num"]
    ch = res["chapter"]
    ch_title = CHAPTER_TITLES.get(ch, f"Chapter {ch}")
    ch_link = f'../{res["chapter_href"]}'
    solved_n = solved_counts.get(ch, 0)
    solved_note = ""
    if solved_n > 0:
        word = "problem" if solved_n == 1 else "problems"
        solved_note = (
            f' &middot; <a href="../solved-problems.html">'
            f"{solved_n} solved open {word} in Chapter {ch}</a>"
        )

    ledger_extra = ""
    if res["ledger_ids_extra"]:
        codes = ", ".join(f"<code>{cid}</code>" for cid in res["ledger_ids_extra"])
        ledger_extra = (
            f'<p class="small-note">Ledger record(s) listed in <em>Words and letters</em>: {codes} '
            f'(<a href="https://github.com/sebthedoc/the-price-of-being-right/blob/main/verification/ledger/README.md">public ledger</a>).</p>'
        )

    diagram_block = ""
    if num == 1:
        diagram_block = (
            '<figure class="result-figure">'
            f"{svg_diagram_result_1()}"
            "<figcaption>Mean-square error <em>V</em> = 2<em>k</em> rises linearly with correction cost <em>k</em> until it meets the uncorrected error <em>V</em><sub>0</sub> at <em>k</em> = <em>V</em><sub>0</sub>/2.</figcaption>"
            "</figure>"
        )
    elif num == 3:
        diagram_block = (
            '<figure class="result-figure">'
            f"{svg_diagram_result_3()}"
            "<figcaption>Illustrative example (<em>L</em> = 0.8&radic;&Sigma;, so <em>V</em><sub>L</sub> = 0.36<em>V</em><sub>0</sub>). As <em>k</em> drops through <em>V</em><sub>L</sub>/2, losing traders quit and the equilibrium error jumps from <em>V</em><sub>L</sub> up to <em>V</em><sub>0</sub>.</figcaption>"
            "</figure>"
        )

    prev_html = (
        f'<a href="{prev_res["filename"]}"><span>Previous</span>Result {prev_res["num"]}: {html.escape(prev_res["short_title"])}</a>'
        if prev_res
        else '<a href="../our-results.html"><span>Index</span>Back to all 23 results</a>'
    )
    next_html = (
        f'<a class="on" href="{next_res["filename"]}"><span>Next</span>Result {next_res["num"]}: {html.escape(next_res["short_title"])}</a>'
        if next_res
        else '<a class="on" href="../our-results.html"><span>Index</span>Back to all 23 results</a>'
    )

    desc = html.escape(TAKEAWAYS[num], quote=True)
    title_plain = html.escape(res["full_title_plain"])

    body_for_subpage = re.sub(
        r'href="(?!https?://|mailto:|#|/|\.\./)([^"]+)"',
        r'href="../\1"',
        res["body_html"],
    )

    return f"""<!DOCTYPE html>
<html lang="en">
<!-- Generated by verification/build_result_subpages.py from verification/our_results_source.html. Do not edit by hand. -->
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Result {num}: {html.escape(res["short_title"])} | The Price of Being Right</title>
  <meta name="description" content="{desc}">
  <link rel="stylesheet" href="../style.css">
</head>
<body>
  <header class="site-header">
    <div class="header-inner">
      <a class="brand" href="../index.html">The Price of Being Right</a>
      <a class="repo" href="https://github.com/sebthedoc/the-price-of-being-right">View on GitHub</a>
      <nav class="nav" aria-label="Main navigation">
{render_nav("../")}
      </nav>
    </div>
  </header>

  <main>
    <nav class="breadcrumb" aria-label="Breadcrumb">
      <a href="../index.html">Overview</a> &rsaquo; <a href="../our-results.html">Results</a> &rsaquo; Result {num}
    </nav>

    <h1>{num}. {res["full_title_html"]}</h1>
    <div class="result-meta">
      {render_badges(res["badges"])}
      <span class="result-status-text">{html.escape(res["status_text"])}</span>
    </div>

    <div class="chapter-box">
      <strong>Related to <a href="{ch_link}">Chapter {ch}: {html.escape(ch_title)}</a></strong>{solved_note}
    </div>

    {diagram_block}

    <article class="result-body">
{body_for_subpage}
{ledger_extra}
    </article>

    <p class="small-note">See also <a href="../our-results.html#words-and-letters">Words and letters</a> for notation, <a href="../solved-problems.html">Open problems solved</a>, and <a href="../disagreements.html">Disagreements with published statements</a>.</p>

    <nav class="turn" aria-label="Result navigation">
      {prev_html}
      {next_html}
    </nav>
    <p class="small-note" style="margin-top:0.85rem;"><a href="../our-results.html">&larr; Back to all 23 results</a></p>
  </main>

  <footer class="site-footer">
    <div class="footer-inner">
      <span>Sebastian Sonntag, Tampere University. Edition {EDITION}, {EDITION_DATE}. Text CC BY 4.0; code Apache 2.0.</span>
      <span>No independent human referee has examined the results.</span>
    </div>
  </footer>
</body>
</html>
"""


def build_overview(
    results: Dict[int, dict],
    words_html: str,
    together_html: str,
    failed_html: str,
    unknown_html: str,
) -> str:
    counts = collections.Counter(r["primary_bucket"] for r in results.values())
    n_lean = counts["lean"]
    n_ledger = counts["ledger"]
    n_paper = counts["paper"]
    n_refuted = counts["refuted"]
    total = len(results)
    assert n_lean + n_ledger + n_paper + n_refuted == total == 23

    # Exact percentage widths for CSS horizontal bar
    def pct(n: int) -> str:
        return f"{100.0 * n / total:.2f}%"

    # Check every result 1..23 appears in exactly one theme
    seen = [n for _, _, nums in THEMES for n in nums]
    assert sorted(seen) == list(range(1, 24)), f"Theme partition error: {seen}"

    theme_sections = []
    for theme_id, theme_title, nums in THEMES:
        cards = []
        for n in nums:
            r = results[n]
            href = f'results/{r["filename"]}'
            ch_link = r["chapter_href"]
            ch_num = r["chapter"]
            card_fig = ""
            if n == 1:
                card_fig = f"""
        <figure class="result-figure card-figure">
          {svg_diagram_result_1()}
          <figcaption><em>V</em> = 2<em>k</em> rises linearly with correction cost <em>k</em> (slope 2) until it hits the uncorrected error <em>V</em><sub>0</sub> at <em>k</em> = <em>V</em><sub>0</sub>/2.</figcaption>
        </figure>"""
            elif n == 3:
                card_fig = f"""
        <figure class="result-figure card-figure">
          {svg_diagram_result_3()}
          <figcaption>As cost <em>k</em> drops through <em>V</em><sub>L</sub>/2, losing traders quit and error jumps from <em>V</em><sub>L</sub> to <em>V</em><sub>0</sub> (example: <em>V</em><sub>L</sub> = 0.36<em>V</em><sub>0</sub>).</figcaption>
        </figure>"""
            cards.append(
                f"""      <article class="result-card" id="card-{n}">
        <div class="result-card-top">
          <span class="result-num">Result {n}</span>
          <span class="result-badges">{render_badges(r["badges"])}</span>
        </div>
        <h3><a href="{href}">{html.escape(r["short_title"])}</a></h3>
        <p class="result-takeaway">{html.escape(TAKEAWAYS[n])}</p>{card_fig}
        <div class="result-card-foot">
          <a href="{ch_link}">Chapter {ch_num}</a>
          <a class="result-read-link" href="{href}">Read theorem &amp; proof &rarr;</a>
        </div>
      </article>"""
            )
        theme_sections.append(
            f"""    <section class="theme-section" id="theme-{theme_id}">
      <h2>{html.escape(theme_title)}</h2>
      <div class="result-grid">
{chr(10).join(cards)}
      </div>
    </section>"""
        )

    # Legacy anchor redirect map (old #N-... anchors -> results/result-N-slug.html)
    anchor_map = {r["anchor"]: f'results/{r["filename"]}' for r in results.values()}
    anchor_map_json = json.dumps(anchor_map, indent=2)

    return f"""<!DOCTYPE html>
<html lang="en">
<!-- Generated by verification/build_result_subpages.py from verification/our_results_source.html. Do not edit by hand. -->
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Results | The Price of Being Right</title>
  <meta name="description" content="All 23 main theorems of The Price of Being Right, each on its own page with full formulas, conditions, proof references, and verification status.">
  <link rel="stylesheet" href="style.css">
</head>
<body>
  <header class="site-header">
    <div class="header-inner">
      <a class="brand" href="index.html">The Price of Being Right</a>
      <a class="repo" href="https://github.com/sebthedoc/the-price-of-being-right">View on GitHub</a>
      <nav class="nav" aria-label="Main navigation">
{render_nav("")}
      </nav>
    </div>
  </header>

  <main>
    <h1>Results</h1>
    <p class="lead">This page collects the 23 main results proved in this project so far, on how wrong a market price can stay, why correction can fail, and what can or cannot be detected from prices alone. Each result has its own page with the exact statement, full MathML formulas, proof references, ledger records, and limitations. No result on this page has passed a test on market data, and one empirical prediction (Result 8) was tested and refuted.</p>

    <section class="status-summary" aria-label="Verification status summary">
      <div class="status-summary-head">
        <strong>Verification status across 23 results</strong>
        <span class="small-note">Primary bucket per result (1 + 15 + 6 + 1 = 23)</span>
      </div>
      <div class="status-bar" role="img" aria-label="{n_lean} Lean checked in full, {n_ledger} ledger verified, {n_paper} paper proof, {n_refuted} refuted on data">
        <span class="sb-seg sb-lean" style="width:{pct(n_lean)}" title="Lean checked in full: {n_lean}"></span>
        <span class="sb-seg sb-ledger" style="width:{pct(n_ledger)}" title="Ledger verified: {n_ledger}"></span>
        <span class="sb-seg sb-paper" style="width:{pct(n_paper)}" title="Paper proof: {n_paper}"></span>
        <span class="sb-seg sb-refuted" style="width:{pct(n_refuted)}" title="Refuted on data: {n_refuted}"></span>
      </div>
      <ul class="status-legend">
        <li><span class="legend-dot sb-lean"></span><strong>{n_lean}</strong> Lean checked in full (Result 4; Result 5 also has one arithmetic step in Lean)</li>
        <li><span class="legend-dot sb-ledger"></span><strong>{n_ledger}</strong> Ledger verified (Results 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 19 first half, 23)</li>
        <li><span class="legend-dot sb-paper"></span><strong>{n_paper}</strong> Paper proof, no ledger record yet (Results 16, 17, 18, 20, 21, 22)</li>
        <li><span class="legend-dot sb-refuted"></span><strong>{n_refuted}</strong> Prediction refuted on data (Result 8; theorem proof also in ledger, V-03239)</li>
      </ul>
    </section>

{chr(10).join(theme_sections)}

    <section id="words-and-letters">
      <h2>Words and letters</h2>
      <div style="padding-top:0.65rem;">
{words_html.replace('<h2 id="words-and-letters">Words and letters</h2>', '').strip()}
      </div>
    </section>

    <section>
      <h2>What they say together</h2>
      <div style="padding-top:0.65rem;">
{together_html.replace('<h2 id="what-they-say-together">What they say together</h2>', '').strip()}
      </div>
    </section>

    <section>
      <h2>What failed</h2>
      <div style="padding-top:0.65rem;">
{failed_html.replace('<h2 id="what-failed">What failed</h2>', '').strip()}
      </div>
    </section>

    <section>
      <h2>What is not known</h2>
      <div style="padding-top:0.65rem;">
{unknown_html.replace('<h2 id="what-is-not-known">What is not known</h2>', '').strip()}
      </div>
    </section>

    <section class="results-links">
      <h2>Open problems solved</h2>
      <p>We have solved 182 published open problems in this field (144 in full and 38 in part), with Lean-checked proofs. <a href="solved-problems.html">Browse the full list, including the original statements, theorems, and Lean files.</a></p>
      <p>See also <a href="disagreements.html">Disagreements with published statements</a> for cases where a result here contradicts a published theorem or stated claim.</p>
    </section>
  </main>

  <footer class="site-footer">
    <div class="footer-inner">
      <span>Sebastian Sonntag, Tampere University. Edition {EDITION}, {EDITION_DATE}. Text CC BY 4.0; code Apache 2.0.</span>
      <span>No independent human referee has examined the results.</span>
    </div>
  </footer>

  <script>
  (function () {{
    var legacy = {anchor_map_json};
    function redirectIfLegacy() {{
      var h = window.location.hash ? window.location.hash.slice(1) : "";
      if (legacy[h]) {{
        window.location.replace(legacy[h]);
      }}
    }}
    redirectIfLegacy();
    window.addEventListener("hashchange", redirectIfLegacy);
  }})();
  </script>
</body>
</html>
"""


def main() -> None:
    assert SOURCE_HTML.exists(), f"Missing canonical source: {SOURCE_HTML}"
    results, words_html, together_html, failed_html, unknown_html = parse_source()
    solved_counts = load_solved_counts_by_chapter()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    # Clean any stale generated result-*.html files
    for old in OUT_DIR.glob("result-*.html"):
        old.unlink()

    ordered = [results[n] for n in range(1, 24)]
    for i, res in enumerate(ordered):
        prev_r = ordered[i - 1] if i > 0 else None
        next_r = ordered[i + 1] if i < len(ordered) - 1 else None
        out_path = OUT_DIR / res["filename"]
        out_path.write_text(build_subpage(res, prev_r, next_r, solved_counts), encoding="utf-8")

    OUT_OVERVIEW.write_text(
        build_overview(results, words_html, together_html, failed_html, unknown_html),
        encoding="utf-8",
    )

    counts = collections.Counter(r["primary_bucket"] for r in results.values())
    print(f"Generated {len(ordered)} subpages under {OUT_DIR}")
    print(f"Generated overview: {OUT_OVERVIEW}")
    print(f"Primary bucket counts: {dict(counts)}")
    print(f"Solved counts mapped for {len(solved_counts)} chapters")


if __name__ == "__main__":
    # The result pages and docs/our-results.html have been edited by hand since this program last wrote them; a run would
    # undo those edits. It writes only when asked to.
    import sys
    if '--overwrite-hand-edits' not in sys.argv:
        sys.exit('Nothing written: the pages this program makes are now edited by hand. To overwrite them: --overwrite-hand-edits')
    main()

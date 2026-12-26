# Edition v53.52: Full-proof result pages, in-card diagrams, and focused Swarm Figure 2

Published 26 December 2026, 13:53:27 UTC (building on Edition v53.51, commit `76891f0`).

## What changed

- **23 full-proof standalone result pages (`docs/results/*.html`):** Replaced all 23 standalone theorem subpages across all four themes (Theme 1: Results 1, 2, 9, 11, 12; Theme 2: Results 3, 6, 8, 14, 21; Theme 3: Results 4, 7, 13, 15, 16, 17, 20; Theme 4: Results 5, 10, 18, 19, 22, 23) with their upgraded full-proof versions containing 839 inline MathML formulas and 25 inline SVG diagrams in total. Updated all 23 footer strings to `Edition v53.52` and confirmed the 14-link top navigation bar matches v53.51 verbatim with `Results` active.
- **In-card diagrams on Results overview (`docs/our-results.html`, `docs/style.css`, `verification/build_result_subpages.py`):** Removed the standalone two-figure row above *Hidden errors and the cost of correction* and placed the Result 1 and Result 3 inline SVG diagrams directly inside the Result 1 and Result 3 cards above each card's footer link. Added `.result-figure.card-figure` styling and `align-items: start` on `.result-grid` so cards remain compact and balanced without awkward empty gaps on desktop or mobile, and mirrored this layout change in `verification/build_result_subpages.py`.
- **Refocused Figure 2 on Swarm page (`docs/swarm.html`):** Removed the duplicated upper control-plane boxes and arrows (Owner, Top Lead, Heartbeat) from Figure 2 and cropped its `viewBox` to `0 0 820 232` so it shows only the specialized teams layer with clean spacing, unique IDs, and a caption pointing readers to Figure 1 for the upper control plane. Figures 1, 3, and 4 were left untouched.
- **Release metadata:** Updated `docs/history.html`, `docs/index.html`, `README.md`, and added these release notes with exact UTC timestamp.

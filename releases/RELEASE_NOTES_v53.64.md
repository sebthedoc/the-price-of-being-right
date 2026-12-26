# Release Notes: Edition v53.64

**Date:** 26 December 2026, 14:50:08 UTC
**Previous edition:** v53.63 (`eb02921`)

## Summary

Edition v53.64 rewrites `docs/history.html` into a readable, scientific research changelog so visitors can immediately see what was proved in Lean, which published claims were challenged, which open problems were solved, and what empirical tests found in each edition.

## What changed

- **Top summary box:** Added a scannable overview of where the project stands right now: 23/23 main results with Lean-checked math (1 in full, 21 core, 1 core-checked but refuted on data), 182 published open problems solved plus 2 answered earlier by others, 8 published disagreements with Lean-checked counterexamples, and 2 waves of pre-registered public-data empirical tests.
- **Category tags:** Added subtle, theme-aware pill tags (`Lean proofs`, `Disagreement found`, `Empirical test`, `Open problems`, `Site & docs`) using existing `docs/style.css` tokens for both light and dark modes.
- **Plain-English edition summaries (`v53.43` through `v53.64`):** Rewrote each recent edition into 1 to 3 concise sentences explaining the scientific milestone and why it matters, moving raw file counts, line counts, and SHA-256 digests out of the main text and linking cleanly to the matching `releases/RELEASE_NOTES_v53.XX.md` files on GitHub and the relevant site pages.
- **Preserved history and timestamps:** Kept every edition from `v53.42` back through `v41.0` (plus the earlier v40.1 sections) intact with exact UTC timestamps.
- **Publisher guidance:** Added a short HTML comment above the release list instructing future release publishers to write plain-English reader summaries focused on scientific changes and link technical details to `RELEASE_NOTES_*.md`.
- **Site metadata:** Updated the `<title>` and `<meta name="description">` of `docs/history.html`, unified its footer with `funding.html`, and updated edition references in `README.md` and `docs/index.html` to `v53.64`.

No theorems, Lean proofs, disagreements, or empirical test results changed in this edition.

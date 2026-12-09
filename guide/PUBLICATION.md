# Guide checkpoint publication

Date: **9 December 2026**.

- Pull request: [#46 — Add comprehensive Collatz research guide and continuation handbook](https://github.com/vkuncak/collatz/pull/46).
- Active branch: research/guide-2026-12-09.
- Target: main.
- Exact main base: 59b2ffe9185bb72d2fff44e9c85cc4d72f9f7ee2.
- Initial published guide head: dd257e4d5dd4358f08e81f5c0bb9f9d5a3914ef3.
- The remote branch head was verified to equal that initial commit before the PR was opened.
- The base contains merged PR 45 and its complete assessment head c38ffb1d8e4f9e50948881e68ef15661d2ea9ff5.

The following publication-record commit was metadata on that branch. PR #46 was subsequently merged into `main`.
No historical branch reference or published commit was rewritten by the original checkpoint.

## Post-merge editorial revision package

This guide-only archive was revised on **9 December 2026** after PR #46 was merged. The revision is editorial and not a new mathematical checkpoint. It tightens notation and variable binding throughout the guide, adds Pandoc explicitly to the build prerequisites, moves narrative commit provenance to Pandoc footnotes where appropriate, and removes unnecessary uses of the flagged adverb. Technically meaningful uses of the adjective “actual” are retained when they distinguish genuine orbit data from formal candidates.

Because this package contains only the `guide/` subtree, the full-repository baseline/catalogue validator was not rerun here. After copying this directory into the repository, run `python guide/build.py` and `python guide/validate.py` from the repository root to regenerate and verify the full baseline-dependent catalogues.

## Bound reading artifacts

- Revised complete Markdown SHA-256: `032abdafda9b35a78f353fd413debff7975bd42a25d1b0cba0136558c883d3c4`.
- Revised 140-page PDF SHA-256: `ee21f5ca294bcf3318d3272806bb33df80d1a88c5447287f031cb528fd57f6d3`.
- Original PR #46 Markdown/PDF hashes remain available in Git history.
- Scope: the new guide and complete catalogues, plus five active navigation updates.
- Verification: [VERIFICATION.md](VERIFICATION.md), [guide_validation.json](guide_validation.json), [build_summary.json](build_summary.json), and [visual_review.json](visual_review.json).

All inherited mathematical sources, historical receipts and the 484-page report PDF retain their bytes. The guide's universal coverage premises remain open.

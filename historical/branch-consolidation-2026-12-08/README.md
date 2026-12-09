# Branch consolidation evidence

Audit date: **8 December 2026**. The active instructions are at the
[repository root](../../AGENTS.md), with the current
[continuation](../../CONTINUATION.md) and
[branch map](../../research_directions/BRANCHES.md).

## Result

Fetched main `48d96a493c08018ba1cd3fdc7e0f92150a0c2901` already contains
the exact published heads of PRs #42 and #43. The only substantive
pending continuation was `5ae2173839d11f38928b01261a225ab634b884cd`.
Integration merge `0c3ee04fe796841eb12fa1d7d6a7627ba2095079` brings it
onto the main-based branch `integration/consolidated-research-2026-12-08`.
No history was rewritten and no remote branch was deleted.

The six other live branches have no missing content: two are ancestors
of main, two have equivalent patches with 21 identical files, and two
contain four planning notes already archived exactly. The inventory
uses live remote heads; obsolete local tracking refs are not treated as
live work branches.

## Evidence and historical snapshots

- [Manifest](MANIFEST.json): exact main/imported/merge commits, the eight
  live remote heads at the audit, PR status, and archive hashes.
- [Older branch audit](OLDER_BRANCH_AUDIT.md): six branch dispositions,
  patch IDs, matching main commits and the 21 preserved paths.
- [Source-preservation audit](SOURCE_PRESERVATION_AUDIT.md) and
  [source receipt](source_audit.json): comparison of the published
  snapshots, 1,107 frozen sources and the report edition.
- [Instructions before consolidation](AGENTS-before-consolidation.md),
  [reading guide](README-before-consolidation.md),
  [continuation](CONTINUATION-before-consolidation.md) and
  [branch registry](BRANCHES-before-consolidation.md): byte-for-byte
  copies from the imported annulus head. Their relative links and
  superseded workflow statements retain their original historical form.
- [Current preservation check](validation.json): reproducible comparison
  of the integration working tree with the pinned source snapshots.

The two audit notes and source receipt were copied unchanged from the
read-only audit workspace. Statements about their original scratch
locations or then-stale root instructions describe that earlier audit
stage; they do not describe the updated root guides.

## Verification scope

Run `python tools/check_consolidation.py` from the repository root.
This checks ancestry, equivalent patches, exact historical imports,
source preservation, archived guidance hashes and current guide links.
Its receipt describes an integrity check, not a mathematical proof.

The original 150-file relocation ledger and four-note import manifest
are unchanged. The four annulus calibration files are preserved exactly.
The compiled PDF, LaTeX sources, source manifest and build receipt remain
the 484-page #42 edition. Only the report reading guide changes to point
to the later components. No new report build, page review or Lean replay
is claimed by consolidation.

The user's subsequent request for a broader sequence-existence
literature search is recorded separately in
[the research supplement](../../research_directions/sequence-existence-literature-2026-12-08/README.md)
on the same integration branch. New research is additive and does not
change the pinned consolidation evidence.

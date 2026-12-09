# Read-only source and ancestry audit for consolidation

Audit date: 8 December 2026. No Git, shared guidance, frozen research,
or report files were changed. The only written files are in this
ignored audit directory. This audit concerns the specified fetched
main and three published heads, not an inventory of every remote tip.

## 1. Main already contains both published PR checkpoints

| Reference | Exact commit | Relationship to fetched main |
|---|---|---|
| Fetched main | `48d96a493c08018ba1cd3fdc7e0f92150a0c2901` | Audit baseline |
| Published #42 | `77fb8e8bf4b5afd451cbbc730577e7c3199c565e` | Exact ancestor of main |
| Published #43 | `36ef13203352be50d39c719149737ad2f9b93442` | Exact ancestor of main |
| Published annulus continuation | `5ae2173839d11f38928b01261a225ab634b884cd` | Exactly one commit remains outside main |

The #43 merge commit is `07060530e907ce1f2ffe45002b96109dee317fb8`,
with the published #42 and #43 heads as its two parents. Fetched main
then merges that result through #42. Thus #43 reached main through
its former parent branch; it does not need to be imported again.

The **entire file tree of main is identical to the published #43 file
tree**. There are eight merge-history commits on main's side of the
comparison with the annulus continuation, but they introduce no file
content beyond #43. The merge base of main and the annulus continuation
is exactly the published #43 head.

## 2. Exact preservation checks

The audit compares Git blob IDs and file modes, then independently
checks SHA-256 hashes of the manifest's committed source blobs.

| Material | Files | Result |
|---|---:|---|
| Frozen residual component | 28 | Identical to its frozen `5cca3fd8...` snapshot at #42, #43, main and annulus |
| Recursive component | 20 | Identical at #43, main and annulus; absent from published #42 as expected |
| Full tracked report tree | 210 | Identical at #42, #43, main and annulus |
| Report manifest sources | 1,107 | Every SHA-256 matches its committed snapshot and every compared head; working files also match |
| Annulus calibration component | 4 | Present only in the annulus continuation among these heads |

Five old logical source names resolve through the manifest's documented
relocation ledger into `historical/`. The ledger's SHA-256 was verified,
its blob is unchanged at all compared heads, and the five resolved
source hashes match. They are preserved aliases, not missing files.

The current report remains the **484-page #42 edition**, pinned to
research snapshot `5cca3fd8ec9ff6c33f8fc05e6f0092652e52c146`.
Its PDF SHA-256 is
`c9904417850ffd57f333c122b1daa0be096f9ddde833e92b034b2af52c46c0ec`.
The manifest contains 1,107 source hashes. The completed recursive
component is already in main but has not been integrated into this PDF;
the annulus work likewise has no report integration yet. The report
README and manifest consistently describe their own older edition.
This audit is not a new build, mathematical-suite replay or visual review.

## 3. What uniquely remains outside main

There is exactly one such commit among the specified heads:

`5ae2173839d11f38928b01261a225ab634b884cd`
— “Start exact-annulus forward search with six guarded return calibrations”.

It adds these four files:

- `research_directions/annulus-forward-mergers-2026-12-08/README.md`
- `research_directions/annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md`
- `research_directions/annulus-forward-mergers-2026-12-08/calibrate_annulus.py`
- `research_directions/annulus-forward-mergers-2026-12-08/calibration.json`

It also updates three active guidance files: `README.md`,
`CONTINUATION.md` and `research_directions/BRANCHES.md`. No other
file differs between that continuation and main. The scientific content
is six finite forward-return calibrations and their exact guarded
progression extensions, with the unresolved complementary classes
explicit. No new mathematics is needed to consolidate this commit.

## 4. Minimal single-integration workflow

Use fetched main as the canonical baseline and keep **one active
integration branch**. Merge the exact annulus continuation into that
branch once, preserving its published commit identity. Because main's
tree equals #43 and the continuation has only one subsequent commit,
this needs no research conflict resolution or reconstruction. A normal
merge preserves both the main merge history and the published annulus
commit; neither rebasing nor force-pushing is necessary.

Then reconcile the active guidance in one clear update:

1. Replace the current automatic stacked-branch policy in `AGENTS.md`
   with the user's latest single-integration instruction. Parallel
   directions should work in owned directories on that same branch.
2. Update `CONTINUATION.md` and the branch registry to main
   `48d96a4...`, mark #42 and #43 as included in main, and identify only
   the one integration branch as active. The old claims that #42 is
   open or #43 still targets its open branch are stale.
3. Keep the exact annulus work and its numerical scope in the current
   research summary. Preserve historical branch names and frozen
   component provenance as historical records; they need not be
   rewritten to match the new working branch.
4. Keep the report status explicit: the 484-page PDF is the preceding
   #42 report; the recursive and annulus material await a deliberate
   later report integration. Do not merely repin the manifest or imply
   that the current PDF contains them.

One integration PR targeting main can then carry the remaining commit
and the workflow update. Future checkpoint commits should stay on the
same active branch while that PR is open, rather than spawning another
stack. After it is merged, verify main ancestry and advance the sole
integration branch from main before further work. Historical remote
tips can remain as references without remaining active workstreams.
Deleting branches is not necessary for content consolidation.

The source-preservation receipt is `source_audit.json`, and the
reproducible read-only comparison is `audit_sources.py`. No frozen
proof or verification receipt needs modification for this workflow.

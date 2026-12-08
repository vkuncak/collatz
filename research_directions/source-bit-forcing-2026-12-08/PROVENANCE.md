# Provenance and fixed inputs

Date: 8 December 2026.

The branch starts at merged main
`64cfc1f84133411262219cd64539f2e278fc51a1`, after PR #35.
The parent mathematical component is frozen at
`ce24e17e00c842717728ec060a246727d5655d84`; the preceding report integration
is `6dd2c79f97bd6cc985b8e41a6120b04640120529`, with 900 frozen source files.
These three commits have different roles and are not interchangeable.

The aggregate checks the current bytes of all 900 prior sources against
the report manifest, checks the 24-file bounded-entry component and
25-file changing-slack component against their frozen commits, and runs
only the newly written controls. The 188 previously recorded formal-artifact
hashes and 464 recorded public declarations are preserved, with no new Lean
replay. Earlier lost unpublished work or receipts are not reused.

## Inputs and new contributions

| Frozen input | Role in this checkpoint |
|---|---|
| Original-scale renewal budget and terminal-depth weights | Exact initial-visit cancellation, original six weights, truncated final block, and retained coefficients. |
| Bounded-entry deep carry price | The existing per-block rate `rho_D`; the new argument removes first-block expenditure before applying that rate. |
| Source isometry and complete-word cylinders | The exact inverse dictionary. The new finite binomial calculation adds optimal affine precision and a common slope. |
| Marked formal family | Its unchanged common initial ramp and exponential family; the new argument excludes actual realization of every member. |
| Late-repetition theorem, parity-gap arithmetic RESULTS Section 2 | The inherited actual-source bound, applied at clock 52 to parity word `100`. |

The last input ultimately uses Kunrui Yu, *Linear forms in p-adic logarithms
III*, Compositio Mathematica 91 (1994), 241–276, introductory printed pages
241–242. Its rational-base specialization and exact constants are preserved
in [the inherited theorem](../../collatz_ordinal/parity_gap/arithmetic/RESULTS.md)
and [source audit](../../collatz_ordinal/parity_gap/arithmetic/SOURCES.md).
This checkpoint proves a new application; it does not claim a new external
logarithmic-form theorem or a new audit of the original PDF.

The source remains `r=4+2^54 j`, `L=2*3^r+1`,
`z=(3^(L+2)+13)/128`; the original target is `N=2^L-1`.
The shortcut clock starts at `2z`, with odd checkpoint `y_i` at `1+S_i`.
The fixed prefix, p=16, S_p=51, horizon and strict-loss endpoint contract
are retained. No statement about a guard through q silently includes a
guard at q+1, a future critical total, or the central endpoint.

Parallel authors own separate directories; each proof receives an internal
reader other than its author. The lead reviews the mathematical synthesis
and owns shared files and Git. These are internal checks, not external peer
review. Current root instructions implement the user's latest stacked-PR
request and supersede older frozen branch-policy notes.

# Primary-source audit of the sufficient-set theorem

Audit date: 8 December 2026. This is an internal source check, not
external peer review and not a claim to have inspected the whole paper.

## Exact source and inspected pages

Keenan Monks, Kenneth G. Monks, Kenneth M. Monks and Maria Monks,
*Strongly sufficient sets and the distribution of arithmetic sequences
in the 3x+1 graph*, arXiv:1204.3904v2.

* Versioned PDF: <https://arxiv.org/pdf/1204.3904v2>.
* Version metadata: <https://arxiv.org/abs/1204.3904>, revision 2 dated
  20 April 2012.
* Downloaded PDF: 35 pages, 507378 bytes.
* PDF SHA-256:
  `84f8274c630c73d0886b5352dfcd261a6f9d027a9d474ab0e422234e17a78d8a`.
* Directly viewed actual local render images: printed pages **16, 22,
  23**, each 1400 pixels high. The image hashes are in
  `primary_source_audit.json`.

The PDF's compilation metadata is dated 27 November 2024. The audit
does not treat that compilation date as a new arXiv revision. Earlier
web screenshot responses contained textual image placeholders; those
responses are not counted as visual inspection. The three actual
local images were subsequently opened and inspected individually.

## Findings and exact scope

Page 16 separates forward sufficiency, cycle sufficiency, and backward
sufficiency. The first two concern divergent forward orbits and
nontrivial cycles; the paper's term “strongly sufficient” requires all
three properties. The accompanying remark excludes the trivial
cycle from the relevant hitting requirement.

Page 22 states Theorem 6.4 for the residue class 20 modulo 27 and
asserts forward and cycle sufficiency. Page 23 completes the proof.
The theorem does not assert backward sufficiency for this class or
that every positive forward orbit meets it. Those extra conclusions
are not used in `SUFFICIENT_SET_GLOBAL_BRIDGE.md`.

The proof removes the selected residue from the graph modulo 27 and
controls the odd-edge proportion on an eventual residual path. The
paper's parenthetical list of consecutive pairs of odd edges names
two paths. Direct reconstruction of the residual graph gives four:
`1->2->17`, `7->11->17`, `19->2->17`, and `25->11->17`. All four
have the asserted two forced even edges `17->22->11` afterward, so
the abbreviated list does not invalidate the conclusion. The
companion 12-vertex, 19-edge potential checks every retained colored
edge and avoids reliance on the shortened list.

The independent finite reconstruction is recorded as a verification
of this known sufficient-set result. The new global induction still
requires actual smaller-source mergers inside the same residue class;
the source theorem supplies no size ordering for those mergers.

The inspected formulas, theorem statement, proof continuation and
page boundaries are legible. No mathematical scope change is hidden
by clipping in the three inspected images. No assertion is made about
uninspected pages or the final project report.

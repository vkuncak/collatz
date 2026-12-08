# Interior carry cells and the remaining exact source condition

This branch follows `research/approximation-height-diagnostics` at commit
`8070cca`. That predecessor supplies the shared benchmark and the separate
approximation result. This branch adds the interior-block result, finite
source-precision certificates, and their combined report integration.
Merge the approximation branch first, then this branch.

## Results

[INTERIOR_BLOCKS.md](INTERIOR_BLOCKS.md) proves an obstruction for a
precisely specified relaxation. For every endpoint in the declared central
band, a family of formal words lies in its own half-unit carry cell,
retains the actual prefix cylinder and candidate suffix, and covers every
residue modulo an auxiliary integer coprime to six within an explicit
budget. The budget permits a modulus growing linearly with the remaining
length. A certified infinite residual progression satisfies the hypotheses.
The conclusion does not impose the full source bits or exact equality
with the integer endpoint. It is not an actual surviving-word theorem.

The finite controls independently reconstruct the six predeclared cells
from the shared benchmark. They check 33 cell/modulus families and 99
saved sample words, including boundary moduli 29 and 109. Every sample
fails the complete source condition.

[cell_precision_receipt.json](cell_precision_receipt.json) asks a separate
question about those same cells: at which complete actual odd-prefix cut
does the existing sharp interval or its feasibility guards first exclude
the endpoint? The first tested cut is 16. No claim is made about the first
exclusion by every method or the least precision of a censored binary
cylinder.

| r | J | No fixed suffix: cut / bits | Selected depth-nine suffix: cut / bits |
| --- | ---: | ---: | ---: |
| 4 | 19 | 216 / 436 | 216 / 436 |
| 4 | 26 | 216 / 436 | 207 / 416 |
| 4 | 35 | 191 / 382 | 162 / 332 |
| 5 | 70 | 661 / 1331 | 661 / 1331 |
| 5 | 103 | 571 / 1164 | 546 / 1113 |
| 5 | 137 | 419 / 850 | 390 / 782 |

The r4 cut 216 and r5 cut 661 fail the coefficient barrier when the
actual trajectory first descends below the original target. All other
displayed exclusions come from the sharp upper interval falling below
the same fixed endpoint. The preceding intervals still retain it; the
nested formal classes establish firstness for this specified test.

## Reproduction

From the repository root:

```sh
python3 research_directions/interior-block-phase-defects/check_interior_blocks.py
python3 research_directions/interior-block-phase-defects/verify_cell_precision.py --repo .
python3 research_directions/interior-block-phase-defects/compare_shared_benchmark.py --benchmark research_directions/approximation-benchmark/benchmark_records.json
python3 research_directions/interior-block-phase-defects/check_block_receipt.py
python3 research_directions/interior-block-phase-defects/review_cell_precision.py --certificates research_directions/interior-block-phase-defects/cell_precision_receipt.json --benchmark research_directions/approximation-benchmark/benchmark_records.json --driver research_directions/interior-block-phase-defects/verify_cell_precision.py
```

All decision arithmetic is exact. The production construction has 94,662
overlapping assertions; the source-precision certificates have 34,401.
Independent implementations supply 92,535 block-witness checks, 40,327
certificate checks, and 402 common-record/source-precision comparisons.
The recorded mathematical reviews distinguish these finite checks from
the general proofs and state the exact versions inspected.

## Consequence for the next proof step

The modular witnesses now occupy the prescribed cell. Adding a small
coprime modulus to real closeness does not solve the middle-source
selection problem within the proved budget. The finite certificates show
that more actual source bits do distinguish the same candidates, at
substantial costs in these examples.

The report therefore ends with two connected targets: specialize the
intrinsic cofactor account to the residual source and analyze the earliest
unverified source bit in the block construction. An added relation must
exclude a stated growing family with all original guards, or explicitly
refute a proposed lemma. Another coordinate identity or another small
modulus is not counted as a new carry exclusion.

No uniform source-precision cost, uniform residual descent, nonterminating
integer orbit, or universal Collatz coverage is established by this branch.

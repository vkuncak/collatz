# Independent review of the coordinate-path completion and shared witness

**Status: passed. No correction requested.**

Reviewed files, read only:

- `/workspace/scratch/bfca78c554f6/collatz-residual-parameter-cylinders/research_directions/residual-parameter-cylinders/PARAMETER_CYLINDERS_AND_CARRY_PRECISION.md`, especially Sections 4–5;
- the accompanying `receipt.json`, especially `r4_J71_depth9_cross_branch`;
- this branch's original `r4_J71_bridge_witness.json` as the independent bridge input.

## Proof check

The coordinatewise minimum and maximum are feasible under the stated fixed
prefix, fixed suffix, total, and barrier hypotheses. In the prescribed path,
coordinates are decreased in increasing index order. The preceding coordinate
is already at its minimum, so the incoming valuation stays positive; the
following valuation increases. All upper barriers remain valid. This proves
that the path stays in the feasible composition set.

Changing the old cumulative sum `S_i` to `S_i-1` changes the final offset by
exactly `3^(n-1-i) 2^(S_i-1-s)`. The old barrier bounds this strictly by
`Gamma_n/6`. Selecting the final path value before crossing a target inside
the extremal interval therefore gives `0<=F-target<Gamma_n/6`. The weak
inequality on the left is necessary: the theorem permits exact equality.
The proof does not imply exact source membership.

Keeping the actual prefix fixes its full source cylinder through `t+1`
bits, including the terminal oddness bit. Keeping the suffix fixes its
ternary residue, but the actual suffix lifted from the chosen odd endpoint
can have a different initial state from the formal middle. The note preserves
this distinction. Formal barriers imply the formal original-target height
guards because the original coefficient is greater than one and offsets
are nonnegative; they do not imply integer orbits.

## Independent check of the shared witness

I reconstructed the complete 346-part word from the stored run-length
encoding, without using the sibling verification functions. Exact integer
arithmetic checked its total 639, all formal original-target guards, all
original coefficient barriers, the actual 16-step prefix, and every positive
odd backward state in the nine-step suffix. The reconstructed terminal gap
equals the stored numerator over `2^639`, satisfies

`0.027321 <= X-Y < 0.027322`,

and is strictly positive. Its dyadic valuation gives exactly 52 normalized
source bits and 53 parameter bits; the complete source filter fails. I also
independently evaluated the nested powers at the stored 641-bit inverse
parameter class and recovered the required checkpoint residue. The maximum
to witness coordinate decrease total is 134, and the stopping coordinate
is `S_19=120` as stated.

The exact receipt is `parameter_path_cross_review_receipt.json`. It records
the reviewed input receipt SHA256
`9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d`.

The independent reconstruction is retained as
`verify_parameter_path_review.py`. Its default input is the sibling
parameter-cylinder receipt in an integrated tree; `--receipt PATH` supplies
an explicit input in an isolated worktree. It imports no sibling module and
regenerates this review's receipt. It also verifies the stopping coordinate
against the next path decrement.

## Scope

The shared witness is a formal false positive for the relaxed bridge tests.
It is not an actual residual survivor, and it does not contradict the known
finite descent. Together with the bounded-suffix bulk theorem, it shows
why short reverse decoding plus a narrow real tolerance does not close the
missing-middle source match. This review checks the path proof and shared
witness; it is not a separate comprehensive review of every parameter-map
claim in the sibling note. No sibling or production file was edited.

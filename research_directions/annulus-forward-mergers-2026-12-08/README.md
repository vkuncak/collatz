# Initial forward-return work on the remaining exact annulus

Date: 8 December 2026. Active branch:
`research/annulus-forward-mergers-2026-12-08`.
Exact base: `36ef13203352be50d39c719149737ad2f9b93442`, the verified
published head of [PR #43](https://github.com/vkuncak/collatz/pull/43).
This is initial work for the next checkpoint, after #43 in merge order.
No PR for this working continuation is claimed here.

## What was done

The [calibration note](TWO_ARM_ANNULUS_CALIBRATION.md) and
[exact receipt](calibration.json) record six least positive CRT sources
with `v_3(x−20)=17` and parity prefix `(111100)^h0000011`, for
`h=15,16,53` and both ternary unit classes. The actual forward search
is capped at 5,000 steps per source.

All six first events are smaller-S forward returns, at clocks
120, 128, 117, 123, 397 and 460. No earlier meeting with the known
orbit of 20 occurs. The 4,096 primary checks cover 1,345 actual
shortcut steps and six exact progression extensions. A contracting
recorded word gives the uniform certificate

\[
X=x_0+3^{18}2^t v,\qquad
Y=y_0+3^{18+o}v,\qquad T^t(X)=Y\in S,\quad0<Y<X
\]

for all nonnegative integer v. The note proves the complete guards
and base/step inequalities. Each rule fixes an additional 23, 31,
14, 20, 72 or 135 binary digits beyond the original stress prefix.
It is therefore one explicit refinement, with its complementary
input classes still unresolved.

The lead independently reconstructed all six least CRT inputs,
their first returns and odd counts, checked that no earlier orbit-20
meeting occurred, and verified every whole-progression parity guard
and endpoint coefficient. The independent values agree with the
canonical receipt. This check is not added to the primary assertion
count or presented as external peer review.

## What remains

The six examples and six infinite progressions do not give a rule
uniform in h or cover either whole ternary unit class. The target
arm is empty in all six certificates; no new genuine two-arm family
has been found. First-return minimality is verified only for the six
least samples. Every lift has a return by its recorded clock, with
an earlier return allowed.

The next mathematical task is an actual source rule on the remaining
classes for unbounded h, with every residue obligation accounted for.
Forward returns and genuine two-arm mergers are both allowed. A
chosen extra parity word alone selects different inputs and cannot
force a given input's future. No larger fixed-depth success percentage
would establish the required uniform implication.

The next report edition should also integrate the completed recursive
proofs and exact coverage analysis from #43. The current 484-page PDF
is the verified #42 edition and is unchanged by this initial work.

## Reproduce

From the repository root:

```sh
python research_directions/annulus-forward-mergers-2026-12-08/calibrate_annulus.py
```

The JSON binds the note, checker and inherited finite-prefix proof.
Every large integer is stored exactly as a decimal string. No historical
research-suite or Lean replay, complete trajectory to one, h-uniform
coverage or Collatz proof is claimed.

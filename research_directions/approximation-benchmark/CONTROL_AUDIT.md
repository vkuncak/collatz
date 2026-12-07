# Independent common-benchmark controls

**Status: PASS — finite exact audit, 7 December 2026.** The independent
`check_controls.py` completed **11,490 assertions**. It reads three pinned
JSON witnesses and imports no repository verifier. All decisions use integers
and reduced rational numbers. No historical large suite was rerun.

## Reproduction and scope

```sh
python check_controls.py --repo /workspace/scratch/bfca78c554f6/collatz-approximation-round
```

The output is `control_receipt.json`. The driver hash recorded there is
`3d668ff5fcae10009647ef3e8de972ddde27117ec58b7f5e25d0a4d41c32e000`.
The finite samples are the r=4 cuts 16,18,19,31,32; the r=5 prefix through
checkpoint 661; shadow parameters 1,2,4,8; reset parameters 0,1,2,4,8;
12 visits around the positive cycle; and the source-three path.

The complete source condition for an odd word of length n and total S is

\[
3^n z+B_n\equiv2^S\pmod{2^{S+1}}.
\]

The final bit is part of every actual-word control. The original descent
target is N, while z is the normalized source; these are recorded separately.
The canonical shortcut trajectory from N to z was also replayed exactly.

## Frozen inputs and independent constructions

| Input under `research_directions/` | SHA-256 |
| --- | --- |
| `residual-parameter-cylinders/receipt.json` | `9e7696fa37c729b185529f0add11af4f4a41a685a2122cd6a23f9904220fb22d` |
| `separated-block-arithmetic/r4_j71_short_certificates.json` | `dd98b460e9c3947c73d007faa654a429ff43eb391a15e24125fedd41d7908376` |
| `residual-carry-lifting/beatty_carry_pruning_receipt.json` | `ef3186aca6bc0879521e867c1b859f2786954918369cd8413d5a88422b4fd821` |

The verifier constructs offsets by the weighted sum, compares them with the
affine recurrence, and constructs maximum middle cumulatives backwards from
their terminal total. It checks the three-block composition identity and
all real/barrier guards. The actual candidate suffix is replayed from its
own exact source. This does not claim that the relaxed middle joins it.

The original drivers useful for locating definitions are
`separated-block-arithmetic/verify_separated_blocks.py`,
`trajectory-bridges/verify_cross_coordinate.py`,
`trajectory-bridges/verify_comparative_trace.py`,
`phase-dictionary-units/verify_reset_budget.py`, and
`residual-carry-lifting/verify_beatty_carry_pruning.py`. They are not imported
or executed by this audit.

## Exact r=4 calibration

Here L=163, A=165, b=1, T0=170, n=346 and s=639. The candidate is J=71.
Its suffix is `(2,2,4,1,1,2,3,2,2)`, of length nine and total 19.
The first sixteen actual valuations are
`(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1)`.

| Cut p | Complete source bits | Fixed-suffix upper margin Xmax−Y | Endpoint-only upper margin Xmax−Y |
| --- | ---: | --- | --- |
| 16 | 52 | (1.294510621378, 1.294510621379) | (7.095403644988, 7.095403644989) |
| 18 | 55 | (0.230072076974, 0.230072076975) | (6.030965100584, 6.030965100585) |
| 19 | 56 | (−0.175428320894, −0.175428320893) | (5.625464702716, 5.625464702717) |
| 31 | 81 | exact value saved; already excluded | (0.252857020050, 0.252857020051) |
| 32 | 83 | exact value saved; already excluded | (−0.280532995894, −0.280532995893) |

These decimal intervals are exact rational enclosures, not floating-point
decisions. All ten exact margins agree with the frozen certificates. The
preceding cut still contains the candidate for the first fixed-suffix
exclusion at p=19 and the first endpoint-only exclusion at p=32. Weighted
prefix losses and comparison-center changes give the same discrepancy.

## Formal nearword negative control

The saved 346-symbol nearword first fails the odd checkpoint requirement
at checkpoint **17**. The proposed valuation there is 1, while the actual
valuation is 2. The formal checkpoint is an **even integer** at total 52.
It passes endpoint integrality modulo 2^52 but fails the required oddness
condition modulo 2^53. The first fractional odd checkpoint is 18.

In shortcut time the first wrong branch is input time 52 and the first
fractional output is time 53. The nearword matches exactly 52 source bits;
the full total 639 requires 640. Its endpoint denominator is 2^587. Its
real endpoint remains above N and has X−Y in (0.027321,0.027322), so real
survival and formal barriers do not establish actualness.

## Genuine r=5 survivor

At odd checkpoint 660 the actual total is 1327, the full source precision
is 1328 bits, and the carry is **J=0**. All original-target shortcut guards
hold. The endpoint satisfies

\[
N\le x_{660}<z,\qquad x_{660}/N\in
(1.088177066348,1.088177066349).
\]

Thus comparison with z would incorrectly call this an original-target
descent. The next odd checkpoint is 661 with total 1330. The first actual
shortcut descent is residual time 1329, or time 1823 from the original N.
This is a finite survivor control at 660, not survival to the objective
checkpoint 1034 or an infinite trajectory.

## Shadow, reset, cycle and source-three controls

For z=2^(3k+1)−5, the sampled actual prefix `(1,2)^k` is followed by
valuation 3. Alternating centers 5 and 7 give the same chronological
completion R=5 at every checkpoint. There is one distinct approximant.

For z=(2^(6k+5)−11)/3, the sampled word starts with valuation 1 and then
`(1,2)^(2k+1)`, followed by valuation 3. Incoming precision v2(z+1)=3 is
fixed, while v2(x1+5)=6k+4. The reset gain is 6k+2. Centers 1 then 5,7,…
give R=1 followed by R=11/3: two distinct completions. These are finite
checks of the established formulas, not a fixed-prime-support assertion.

The positive cycle has one distinct integer state. Completing at positive
anchor 1 (chronological center −1) yields one exact source completion;
positive-center hypotheses do not apply to that center. The shared
benchmark separately uses center +1: its 16 visits have 17 distinct
chronological completions but still one labelled state edge. Both controls
are useful, and their completion conventions must be kept separate.

For source 3 the shortcut path is 3,5,8,4,2,1; its least tree indices are
1,1,7,7,7,23. The corresponding completions are 1,1,11/9,11/9,11/9,3.
At the five-step prefix the zero-tail value is −5/9, whereas completion
at the cycle anchor is 3.

No uniform exclusion, global height bound, infinite rational address, or
Collatz termination theorem is inferred from this receipt.

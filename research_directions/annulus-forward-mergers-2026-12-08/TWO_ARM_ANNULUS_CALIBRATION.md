# Six-source calibration on the exact seventeenth ternary annulus

Date: 8 December 2026. Initial next-task calibration, separate from the
frozen recursive component and current report.

## Inputs and stopping rule

Use the shortcut map `T(x)=x/2` at even inputs and `(3x+1)/2` at
odd inputs, and `S={x>0:x=20 mod27}`. For each
`h in {15,16,53}` and `u in {1,2}`, choose the **least positive**
source satisfying

\[
x\equiv20+u3^{17}\pmod{3^{18}},\qquad
\text{initial parity word }W_h=(111100)^h0000011.
\]

The ternary condition is the exact annulus `v_3(x-20)=17`, including
its two unit classes. Parity coding supplies one residue modulo
`2^(6h+7)`; CRT gives one source class modulo
`3^18 2^(6h+7)` for each input. No random sampling is used.

For each source the driver follows at most 5,000 actual shortcut
steps, stopping at the first positive time that either:

1. reaches a smaller member of `S`; or
2. meets the orbit of 20, if that occurs earlier.

For the latter test, the first-occurrence target orbit is
`20,10,5,8,4,2,1`; it then enters the `1,2` cycle. A meeting would
record both actual arms and their clocks. No other smaller-source
orbits are searched in this calibration.

## Observations on these six least inputs

All six first events are **smaller-S forward returns**. None has an
earlier meeting with the orbit of 20. Therefore the target arm is the
empty word, with clock zero and meeting point equal to the returned
member of `S`. These are one-arm certificates within the proposed
merger search, not newly found genuine two-arm rules.

| `h` | unit `u` | source bits | target bits | first sample clock `t` | odd inputs `o` | extra binary resolution `t-(6h+7)` |
|---:|---:|---:|---:|---:|---:|---:|
| 15 | 1 | 126 | 125 | 120 | 75 | 23 |
| 15 | 2 | 125 | 124 | 128 | 80 | 31 |
| 16 | 1 | 132 | 129 | 117 | 72 | 14 |
| 16 | 2 | 131 | 127 | 123 | 75 | 20 |
| 53 | 1 | 354 | 352 | 397 | 249 | 72 |
| 53 | 2 | 353 | 353 | 460 | 290 | 135 |

The complete exact decimal sources, targets and meeting points,
both actual words, both clocks, affine constants, trajectory hashes
and all progression coefficients are in `calibration.json`. Large
integers are decimal strings to avoid loss of precision in JSON
readers. The driver reconstructs every value with integer arithmetic.

The term **first** in the table concerns the six least sample inputs.
For every earlier time, the driver checks both stopping predicates
against that sample's actual trajectory. No first-return assertion
is made for every lift of an extended progression.

## Six proved progression extensions

For a recorded source word `P`, let its length be `t`, odd count `o`
and exact affine expression be

\[
T_P(X)=\frac{3^oX+C_P}{2^t}.
\]

The constant is obtained from `C=0`: an odd bit at zero-based position
`i` replaces `C` by `3C+2^i`, and an even bit leaves it unchanged.
Every recorded case has the exact integer comparison `3^o<2^t`.

Let `(x_0,y_0)` be the corresponding recorded source and return.
For every integer `v>=0`, the same complete actual word gives

\[
\boxed{
X=x_0+3^{18}2^t v,\qquad
Y=y_0+3^{18+o}v,\qquad T^t(X)=Y\in S,\quad0<Y<X.
}
\]

**Proof.** The source increment is divisible by the full binary
parity modulus. Under the specified word its intermediate increments
remain even before each division, so each recorded parity holds for
the whole progression. Its endpoint increment is exactly
`3^(18+o)`. The source increment is also divisible by `3^18`,
retaining the exact source annulus and unit. The target increment
is divisible by 27, retaining membership in `S`. The checked base
inequality is `0<y_0<x_0`; the slope inequality is
`0<3^(18+o)<3^18 2^t`. They imply the displayed strict size for
every nonnegative `v`. These are coefficientwise proofs for the six
specific infinite progressions, not extrapolations from sample values.

Each progression is the full CRT class for that recorded word and
the retained ternary unit class. Because the sample is already the
least positive source for the shorter word `W_h`, and the recorded
word extends it, it is also the least positive source in this finer
class. The added binary requirement selects one of
`2^(t-(6h+7))` refinements of its original input class.

On these extended progressions there is a certified smaller-S return
**by** the displayed clock. An earlier smaller-S return may occur on
another lift. The driver does not claim otherwise.

## Scope and reproduction

Run `python3 calibrate_annulus.py` in this directory. It reconstructs
the six least CRT inputs, performs the bounded actual searches,
checks first-event minimality for the samples, then verifies every
parity and endpoint identity coefficientwise for the six extensions.
It binds this note, its own source and the inherited repeated-exit
proof in the output JSON.

This is six finite calibrations plus six proved infinite-progression
extensions. It is not a cover of either original annulus unit class,
a cover of the full binary exit class, an h-uniform construction,
or an arbitrary two-arm search. No later trajectory after the first
event was needed or inspected. A smaller-S return supplies the
requested reduction certificate; convergence of its smaller target
to one has not been established by this calibration.

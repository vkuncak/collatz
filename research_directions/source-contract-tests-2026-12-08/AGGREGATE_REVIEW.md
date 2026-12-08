# Independent internal review of the aggregate-loss calibration

Date: 8 December 2026.

## Reviewed outcome and scope

I reviewed `AGGREGATE_LOSS_CALIBRATION.md` and `verify_rotation.py`
independently of their author, with particular attention to the normalization,
strict inequalities, and the transfer to actual visits in `[N,17N)`.
The uniform conditional statements are supported by the written proofs.
No correction to their mathematical claims was needed.

This is ordinary assistant mathematical review. It is not external peer
review, a Lean verification, or evidence that the prescribed sources satisfy
the missing occupation bound. The reviewed conclusion is a necessary
occupation condition for an actual central-band survivor, together with a
sufficient aggregate-loss condition. It does not prove the nonexistence of
such a survivor.

## 1. The normalization and the no-suffix class

At the critical total `s=U_n`, the barriers have increments one or two.
Consequently, a strictly increasing actual prefix that satisfies all its
barriers can be completed formally by using `S_i=U_i` thereafter. The
remaining positive-part constraints follow automatically. The note correctly
distinguishes this formal completion from actualness for the full source.

Using `A=Lambda/3+Gamma*H_(m-1)/3`, `c=62*Gamma/3`, and
`a=1+Lambda`, I independently simplified the requested threshold to

\[
\frac3\Gamma\left(c+\frac{2(A-c-a)}3\right)
=\frac23H_{m-1}+\frac{62}3-\frac2\Gamma
 -\frac4{3\Gamma_p}.
\]

The identity uses `Lambda/Gamma=1/Gamma_p`. The bounds
`1<Gamma<2` and `Gamma_p>24` then give the strict constant interval
`335/18` to `59/3`, with the correct signs. The initial prefix coefficient
and the unchanged depth-nine parameter both remain present.

The endpoint transfer is valid: if an actual full endpoint lies in the
declared central band, it is bounded above by the refined formal maximum.
Its exposed loss cannot exceed the original headroom and therefore cannot
satisfy the strict exclusion inequality. No suffix is fixed or omitted
from that assertion.

## 2. The rotation argument is uniform for a stated reason

For each fixed length, the phase sum decreases between its distinct
breakpoints. At a breakpoint exactly one summand jumps upward by `1/2`.
Thus the supremum is the largest breakpoint value, while the infimum is
the smallest breakpoint value minus `1/2`.

The verifier calculates the breakpoint values using integer powers and
exact rational arithmetic. Its negative-exponent formula is correct. I
independently recomputed the phase extrema for every length from zero
through 53 using the alternative relation

\[
f(-e\kappa)=\frac1{2f(e\kappa)}\qquad(e>0).
\]

Every recomputed infimum and supremum agrees with `rotation_receipt.json`.
The block argument then extends the checked length-53 bounds and all
remainder bounds to every phase and every length. This is a finite
verification of specified premises of a uniform proof, rather than an
inference from a phase sample.

## 3. Occupation constants and strictness

Let `E` count the cut positions with `delta_i<=3`. On the other positions,
`1-2^(-delta_i)>=15/16`. The weighted mass of the shallow positions is at
most `E`, so

\[
H_d-R_d\ge\frac{15}{16}(H_d-E).
\]

Together with `d=floor(3m/4)>=3m/4-3/4`, the phase bounds yield exactly

\[
(H_d-R_d)-T>
\frac{180677}{9600000}m
-\frac{66073559}{3200000}-\frac{15}{16}E.
\]

Multiplication by `16/15` gives the published occupation slope
`180677/9000000` and subtracted constant `66073559/3000000`.
The right side with `E=0` is negative at `m=1097` and positive at
`m=1098`. The claimed sufficient threshold is therefore correct.

The note uses a strict sufficient hypothesis and a weak necessary
conclusion. This is safe: its strict intermediate estimate can in some
boundary cases support a slightly stronger necessary condition, but no
stronger conclusion is claimed. Taking the nonnegative ceiling of the
published necessary bound is valid because `E` is an integer.

The complementary three-bit calculation also has the stated sign:
`delta_i<=3` everywhere implies loss at most `7H_d/8`, and the lower
threshold exceeds that value by a positive linear expression. This is a
calibration conditional on a slack profile, not a statement that the
actual residual sources have such a profile.

## 4. Transfer to the original-target interval

The exact actual checkpoint formula is

\[
y_i=\Gamma_i\left(2^L+
\frac{13\,2^L}{3^{L+2}}\right)+F_i.
\]

Each offset summand equals `Gamma_i/(3*Gamma_h)` for an earlier
checkpoint `h`. Every retained barrier, including `Gamma_0>1`, therefore
gives `0<F_i<Gamma_i*i/3`.

For a shallow coordinate, `Gamma_i=2^(delta_i+theta_i)<16`. In the
unchanged range `i<=3L-2`, this implies

\[
y_i<16\cdot2^L+16L+\frac{112}{9}<17(2^L-1).
\]

The final comparison reduces to `2^L>16L+265/9`; the note's stronger
bound `2^L>16L+30` and its elementary induction are valid. The original
target guards provide the lower bound `y_i>=N`.

Only an implication from shallow slack to a visit in `[N,17N)` is used.
The note does not assert its converse. Consequently the number of such
visits is at least `E`, which suffices for the stated occupation transfer.
Repeated visits are counted with their times; distinctness and a no-return
property are neither assumed nor proved.

## 5. Checks actually performed

An independent exact-arithmetic check performed the following 198 assertions:

- 108 infimum/supremum comparisons for lengths zero through 53, using
  the reciprocal formula above for negative phases.
- 81 checks of positive band width, exact normalized threshold, and strict
  threshold bounds over 27 declared rational parameter combinations.
- Five checks of the two linear constants, their occupation rescaling,
  and the sign change between `m=1097` and `m=1098`.
- Three checks of the constants and base inequality in the `[N,17N)`
  transfer.
- One check that the twelve-term extrema do not give both positive
  calibration margins needed by this argument.

Separately, `verify_contract.py` was rerun after strengthening its base-case
guard check to require `Gamma_p>24` and `Lambda<1/12` explicitly. All
10,139 exact controls passed. Its `r=4` example uses the infeasibility
alternative at odd index 216; it does not furnish a positive example of
the four-bit sufficient condition.

The missing source-dependent occupation upper bound remains the next
mathematical obligation. Neither these finite checks nor the uniform
conditional calculation establish that bound, handle the other carries
or deficient totals, or prove a crossing on an unbounded residual family.

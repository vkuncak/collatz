# Independent mathematical review of approximation changes

**Disposition: FINAL PASS for the determinant, reduction, intrinsic
source-cost, and two-parameter reset results.** The requested terminology
clarifications in the long note's ternary-transport paragraph have been
made by the author and independently reread. No correction remains open.

Reviewed files and hashes:

| File | SHA-256 at review |
| --- | --- |
| `algebra/APPROXIMATION_CHANGES.md` | `37102eaefed4bb4fce068acb9783f2e2abbbdb1eb65a37c7ca8a401783089155` |
| `algebra/verify_approximation_changes.py` | `46e7bd081cf9b2ba1945e055c694c2dd29eab9aa6ae8875c4721b6996421d5c2` |
| `algebra/approximation_changes_receipt.json` | `3738dce4f6efee686e924466a22c1954f935d95bbaad74dd3fcfb5f7c2d35528` |
| `root/approximation_height_round.tex` | `e6c2958b07fcbd5d57c5cb74569d4a186c34028075e168bbffc7199345f62eb6` |

The review is read-only. No producer code, note, report section, or receipt
was changed by this reviewer. The checks below are independent algebraic
derivations, not another execution of the producer's exhaustive controls.

## 1. Full reduction and the intrinsic cofactor

For `A_i=d_i B_i+u_i 2^(S_i)`, coprimality of the reduced odd center gives
`gcd(A_i,d_i)=1`. The identity

\[
A_i+d_i3^iz=2^{S_i}(d_i y_i+u_i)
\]

implies `min(v3(A_i),i)=min(v3(Z_i),i)`. If three divides `d_i`, both
`A_i` and `Z_i` are ternary units, so the same formula remains valid.
Thus cancellation is exactly `3^(tau_i)`, and

\[
P_i=A_i/3^{\tau_i},\qquad D_i=d_i3^{i-\tau_i}
\]

holds without an unstated restriction on `d_i`. In particular, center
`5/3` has denominator `3^(i+1)` throughout. The note and checker retain
this factor correctly.

Clearing the source error and removing its full power of two gives

\[
E_i=S_i+v_2(Z_i),\qquad
2^{E_i}C_i=P_i+zD_i,\qquad
C_i=3^{v_i-\tau_i}h_i.
\]

All terms have the stated sign, `C_i` is positive odd, and
`gcd(C_i,D_i)=1` follows from reducedness and the oddness of `D_i`.
The statement is valid also at `i=0`. These quantities are intrinsic
to the same rational completion and source, so they remain fixed on a
zero-defect plateau. No real approximation error is silently introduced.

## 2. Primitive determinant, cancellation, and cofactor gcd

Subtracting the two adjacent affine completions gives

\[
R_{i+1}-R_i=
\frac{2^{S_i}\Delta_i}{3^{i+1}d_i d_{i+1}}.
\]

Multiplication by their reduced denominators yields exactly

\[
J_i=P_{i+1}D_i-P_iD_{i+1}
 =2^{S_i}3^{i-\tau_i-\tau_{i+1}}\Delta_i.
\]

This also checks the sign convention. A negative displayed exponent
of three is harmless: the right side is a rational product equal to
the integer determinant, as the note explicitly explains.

For nonzero defect, the stated two-adic valuation and nonnegative
three-adic valuation follow immediately. The TeX inequality

\[
2^{S_i+v_2(\Delta_i)}\le2H(R_i)H(R_{i+1})
\]

is a valid consequence of the nonzero integer determinant and its
height bound. It is not claimed as a best-approximation statement.

The shifted-state identity

\[
2^a d_iZ_{i+1}-3d_{i+1}Z_i=\Delta_i
\]

proves the common-cofactor divisibility. Removing powers of two and
three is accounted for correctly. The intrinsic source-centered
determinant also proves the gcd statement for `C_i,C_(i+1)` and the
minimum-precision rule when consecutive precisions differ. When the
precisions agree, the two odd cleared terms force additional binary
cancellation on a nonzero difference.

These are constraints on a proposed transition. Once the endpoints
and labels already come from that actual transition, the identities
are automatic; the note correctly refrains from counting them as an
independent carry exclusion.

## 3. Two-parameter reset and every shortcut guard

Let `E=6k+5` and positive `h=1 mod18`. Then

\[
z=(2^Eh-11)/3\ge7,
\quad h_0=(2^{E-3}h-1)/3,
\quad z+1=8h_0.
\]

The congruences give an odd integer `z`, and `h_0` is odd and prime
to three. In detail, `2^(6k+2)=4 mod9` and `h=1 mod9`, so the
numerator of `h_0` is `3 mod9`. This verifies the exact incoming
precision three and cofactor, rather than just a lower precision bound.

The first actual valuation is one, with endpoint `2^(E-1)h-5`.
At the start of a following pair, write the state as

\[
y=2^F3^{2j}h-5,\qquad F=E-1-3j\ge4.
\]

Then `3y+1` has valuation exactly one. Its next odd state is
`2^(F-1)3^(2j+1)h-7`, whose next numerator has valuation exactly
two. This proves every valuation in `(1)(1,2)^(2k+1)` and the stated
length `4k+3`, total `6k+4`, and final odd endpoint
`2*3^(4k+2)h-5`.

The first step increases the original source. Every complete pair
maps its input to `(9y+5)/8>y`; the intermediate odd state also
increases, and the intermediate even shortcut state is twice the
pair's final endpoint. Thus **every shortcut state**, including those
inside the valuation-two steps, is at least the original `z`. The
argument never resets the target to a later checkpoint.

Center `1` initially gives `R_0=1`. The first center-5 completion is
`11/3`, the initial cleared defect and primitive determinant are both
eight, and the later center transitions `5 -> 7` at valuation one
and `7 -> 5` at valuation two have zero defects. The displayed shifted
states have exact ternary valuation `i-1`, hence `tau_i=i-1`,
reduced denominator three, common precision `E`, and cofactor `h`.
All approximation claims in the theorem follow.

The relation `2^(E-3)h-3h_0=1` proves `gcd(h_0,h)=1`, and
`3z+11=2^Eh` is the exact source-size account. Varying `k` with
`h=1` defeats a source-independent precision bound; varying `h=19^j`
with fixed `k` defeats a cofactor bound from the fixed completion
heights. For `j>=1`, the incoming cofactor is greater than one and
coprime to `6*19`, so the fixed-prime smoothness assertion correctly
applies only after the reset.

## 4. Resolved ternary wording clarification

The note's transport equation and its implementation are correct:
with `A=1+v3(d_(i+1))+v_i` and `B=v3(Delta_i)`, the valuation on
the left is **`v3(d_i)+v_(i+1)`**. In the resonant case `A=B`, the
final note now states explicitly

\[
v_3(d_i)+v_{i+1}\ge A,
\]

This replaces the original phrase “the outgoing valuation,” which could
have been misread as `v_(i+1)>=A` when three divides `d_i`.

For example, the actual transition from source `1` to `1` with
valuation two and centers `11/9 -> 1` has `A=B=1` but
`v_(i+1)=0`; the correct sum is `2`. This example does not challenge
the displayed identity or the checker, which uses the sum correctly.

Likewise, the final wording now states that gain beyond `min(A,B)`
requires resonance, instead of making an unrestricted statement about
an unbounded reset. Equal
ternary valuations permit a non-strict inequality; they do not force
the strict gain that equal binary valuations force. Both changes were
verified in the final note with the hash recorded above; the checker
and receipt were unchanged. The integrated TeX does not include this
paragraph.

## 5. Proof versus finite validation

The general reduction/determinant/cofactor claims and the reset family
for all `k>=0`, `h=1 mod18` are supported by the written proofs above.
Their truth is not inferred from finite sampling.

The inspected producer receipt records **340,660 assertions**, with
the driver hash matching the inspected checker. Its finite scope is:

- all positive odd sources below 128, through sixteen actual odd
  transitions, with all sixteen ordered pairs from centers
  `{1,5,7,5/3}`;
- ninety explicitly listed reset parameter pairs, with direct checks
  of every shortcut target guard;
- seventy-five actual shared-benchmark records; four formal records
  are explicitly excluded from actual-orbit tests.

I inspected the checker and receipt but did not rerun this exhaustive
suite, since no additional unresolved risk required it. The independent
review consists of the algebraic and guard derivations above, including
the denominator-three and ternary-resonance edge cases.

The scope qualifications are correct: these are finite actual prefixes,
not asserted counterexamples to eventual termination, and their source
shape is not the prescribed residual family. They supply no infinite-orbit
real limit, algebraicity premise, actual real-error estimate, fixed-prime
hypothesis across the incoming edge, or new residual carry exclusion.

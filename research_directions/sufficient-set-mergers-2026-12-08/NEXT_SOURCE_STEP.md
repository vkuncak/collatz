# Next source step: cover the common remaining sufficient-set classes

Date: 8 December 2026. This supersedes further generic optimization
of the endpoint lattice as the main research priority.

## Global target

For every x=27k+20 with k>=1, produce an actual finite merger with
y=27ell+20, 0<=ell<k, or prove termination directly. The base x=20
is known. The [global proof](global/SUFFICIENT_SET_GLOBAL_BRIDGE.md)
shows exactly why this would settle all positive integers.

An accepted certificate retains chronological parity guards,
integrality, positivity, membership in S and strict source size.
For affine data y=(Ax+B)/D, D>0, use the single membership guard

\[
 Ax+B\equiv20D\pmod{27D},\qquad 0<Ax+B<Dx,
\]

in addition to actualness of the words. A common checkpoint may be
larger than both sources. Do not constrain the search to equal path
lengths or a literal smaller forward return.

## First focused family

Let F(x)=(81x+65)/64 and consider, for every h>=1,

\[
 R_h=\{x>0:x\equiv20\pmod{531441},\quad
              17x+65\equiv0\pmod{64^h}\}.
\]

Every R_h is a nonempty arithmetic progression. Its members have h
actual expanding first returns to S, and they avoid all the explicit
families in this checkpoint. The complete cylinder description and
the 63 exit classes plus one continuing class are in the
[expanding proof](expanding/EXPANDING_RETURN_CYLINDERS.md).

Seek an inverse-word construction valid for an unbounded parameter
family, retaining the extra ternary digit conditions on x. A useful
milestone is a rule uniform in h on a complete specified R_h subclass,
with every leftover subclass explicitly recorded. A stronger milestone
is a well-founded reduction that handles all its exit classes and
the continuing class. Neither has been proved here.

The repeated endpoint satisfies

\[
 17F^h(x)+65=(81/64)^h(17x+65).
\]

Its first 4h+3 ternary digits agree with the rational fixed point
-65/17. Undoing the repeated return itself merely recovers x. A
successful smaller-S word must use additional information while
satisfying the strict size test. The bounded fixed-point and inverse
searches are diagnostic, not universal obstructions.

The one-run reduction does cover one sixth of the *initial* members
of every fixed repeated cylinder. However every actual F endpoint
whose input lies in S
has v_3(4F(x)+1)=5 and unit 1 modulo nine, so it fails that one-run
test. Reapplying the same test blindly at successive F endpoints
cannot supply the missing coverage.

## Secondary analytic target

For h=floor(b/3), prove relative descent below the original n by time
2b for almost all n in [2^b,2^(b+1)) with n=-1 modulo 2^h.
The exact after-ascent progression is 3^h a-1, with
2^(b-h)+1<=a<=2^(b+1-h).

The [ascent proof](ascent/LONG_ASCENT_TRANSFER.md) identifies why
one direct ambient-count transfer of a uniform growth approximation
cannot close this: the required exceptional exponent exceeds the
maximum allowed by other initial odd runs. Investigate a relative
estimate on this progression, a deadline-specific upper bound, or
an argument exploiting its prescribed ascent. Preserve every
exponent and the own-start comparison. The three finite sample
counts alone do not establish a limit.

## Paused and preserved work

The [endpoint component](../endpoint-height-selection-2026-12-08/README.md)
provides conditional full-exposure charge criteria and exact height
limitations. Reopen that route only with a mechanism connecting
excessive charge on the prescribed actual orbit to a sufficiently
small odd pair, or another actual-source upper bound. More generic
rows at the same eligible position and precision do not supply that
implication.

Continue pointwise Mersenne work when it proves descent below its
original input or a smaller-source merger on an explicit unbounded
parameter set. The inherited first-crossing theorem uses
2^133 K^143 <= (3N)^10 and an actual crossing with at most K odd
steps. For the original N=2^L-1, its conservative budget is
K_safe(L)=2^floor((10L-133)/143), L>=14; within that budget the
crossing gives actual descent below this same N. See
[the report's safe-budget derivation](../../research_report/sections/critical_reassessment.tex),
labels `reassess:safe-budget` and `reassess:crossing`.
Any fixed polynomial bound in L for the actual crossing time would
fit eventually, with the finitely many excluded indices still to be
settled. The former endpoint deadline is not a requirement for all
future arguments.

Publish coherent stacked PR checkpoints and continue from their
verified heads. Main remains the canonical home of merged work.
Do not merge or force-push without the corresponding authorization.

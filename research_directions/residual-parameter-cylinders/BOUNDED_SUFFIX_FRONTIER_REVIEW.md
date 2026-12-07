# Independent review of the bounded-suffix frontier theorem

Date: 2026-12-07. Reviewer: carry_precision.

**Result: PASS. No mathematical correction requested.**

Read-only inputs:

- collatz-residual-prefix-suffix/research_directions/residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md
- Its verify_prefix_suffix.py, existing receipt, and the complete
  r4_J73_rejection_certificate.json

The independent finite replay is recorded in frontier_review_receipt.json.
No sibling files or parameter-branch witness files were changed.

## Exact bridge and reverse recursion

The identity \(D=2^uZ-3^mx\), with odd positive \(Z\), is the full
source condition when \(D=B_m\). The extra oddness bit is present.
The empty-middle condition \(u=0,Z=x\) and the one-step numerator
\(B_1=1\) are correct.

The lower numerator \(3^m-2^m\) and upper coordinate profile
\(\min(\bar U_i,u-m+i)\) are attained under the stated total and
barrier constraints. The fast upper formula correctly keeps the
initial coordinate zero even if \(\bar U_0>0\).

For the reverse step \(D=3D'+2^w\), the two child extrema give exactly
the two scalar inequalities in (5). The other limits on \(w\) express
positive last valuation and the previous barrier. The ternary
congruence fixes precisely the stated parity of \(w\).
The upper function \(G(w)\) is strictly increasing because its
extremal part is nondecreasing and \(2^w\) is strictly increasing.
Thus the binary-search interval contains every and only child passing
the interval and integrality tests.

The complete recursion is exact; the depth-limited recursion is correctly
labelled a relaxation. In the driver, the depth cutoff occurs after the
interval and remaining-endpoint modulo-three tests, but before expanding
the next last-sum interval. This matches the frontier theorem's claim.
Resource exhaustion remains unresolved.

The forward decoder is also correct. The tail numerator after the first
valuation is odd, so \(v_2(D-3^{m-1})\) forces the first valuation.
Specializing the source identity shows that this is the actual valuation
of \(3x+1\) while it is below the unused total. If it is at least that
total, two or more positive remaining parts cannot fit. This proves the
stated replay equivalence without creating a new exclusion theorem.

## Bounded inverse construction

The six-entry modulo-nine table has been independently checked. Each
chosen \(a\in\{2,3,4,5\}\) makes

\[
 Z=(2^aY-1)/3
\]

a positive odd integer not divisible by three. Since \(a\ge2\),
\(Z\ge Y\) for positive \(Y\), with strict inequality when \(Y>1\).
Consequently all reconstructed suffix states retain the original
height guard.

For a reverse prefix of length \(j\), its total satisfies
\(2j\le v_j\le5j\). The barrier increment bound
\(U_n-U_{n-j}\le2j\) then gives every original suffix barrier.
No ordinary-height or parity condition is lost during this construction.

## Remaining total and upper-cap loss

With \(m\ge7k+1\), the comparison \(3^7>2^{11}\), together with
monotonicity of \(\lfloor m\kappa\rfloor-m\), gives

\[
 u-m\ge4k.
\]

This is sufficient for \(u-v\ge m-k\), even when the constructed suffix
uses its maximum total \(5k\).

For every \(1\le i\le m-7k\), the same comparison gives

\[
 \bar U_m-\bar U_i-(m-i)\ge4k\ge v-k.
\]

Hence the maximum middle profile agrees with the unrestricted barrier
profile through that index. The initial coordinate is unchanged.
Only the \(7k-1\) indices \(m-7k+1,\ldots,m-1\) can lose offset mass.
Each original contribution is strictly less than \(\Gamma_n/3\);
the strict inequality is justified by the nonzero fractional part of
the relevant positive integer multiple of \(\log_2 3\).
The claimed strict upper-cap loss is therefore correct.

The suffix offset is below one, and the remaining minimum contributes
less than \(\Lambda\). This proves the strict lower cap
\(A_{\min}^{\rm suffix}<1+\Lambda\).

## Why every ancestor passes the stated relaxation

The required offset lies strictly inside the fixed-suffix interval
under the theorem's inequalities. Its backward source is an odd
integer, so every required middle numerator is integral.
Every bounded inverse state is nonzero modulo three.

A full fixed-suffix formal class is contained in the class obtained
by fixing any shorter terminal portion. Thus its interval hull is
contained in every ancestor's interval hull. Alternatively the same
lower and upper bounds apply to each shorter reverse prefix, since
the original margin is stronger than the required shorter-depth
margin. The total and barrier inequalities also persist. Therefore
the constructed branch passes the exact recursion's test at each
visited node and the depth-\(k\) frontier test.

This argument does not assert discrete attainability of the final
middle numerator, and the note does not make that assertion.

## Endpoint count and asymptotic scope

The lower discarded band is half-open and has width
\(1+2^{m-u}\le1+2^{-4k}<2\); it contains at most one odd endpoint.
The upper discarded band is half-open and has width
\(\Gamma_n(7k-1)/3\); it contains at most
\(\lceil\Gamma_n(7k-1)/6\rceil\) odd endpoints.
Adding these bounds is valid even when the bands overlap or the
interior bulk is empty.

At \(s=U_n\), \(1<\Gamma_n<2\). The unrestricted maximum grows
at least linearly in \(m\), while the lost band is \(O(k)\).
When \(m\) is proportional to \(L\) and \(k=O(\log L)\), the
bulk contains order \(L\) odd integers not divisible by three.
The conclusion is correctly restricted to this bounded suffix
interval/residue relaxation, not every use of exact source arithmetic.

## Independent finite checks

A separate exact-integer calculation, using the direct summation
formula for each upper bound rather than the sibling's fast formula,
verified all nine nodes of the \(r=4,J=73\) rejection certificate.
It enumerated every possible last sum at each branch and checked
that every child is present; all four leaves reject for the stated
reasons. This certifies a genuine exclusion beyond the initial
interval and terminal modulo-three tests.

The same independent calculation constructed the bounded inverse
suffix for all 37 \(r=4,p=16,k=9\) endpoints in the theorem's explicit
bulk. Every step passed the total, exact middle extrema, parity,
ternary and original-target guards. The strict upper-loss and lower
interval margins were checked by rational arithmetic. The receipt
records 1,841 checks.

The retained \(J=71\) bridge is complementary: the parameter branch's
separate exact receipt supplies a guarded formal word within
\((0.027321,0.027322)\) of that endpoint, with the correct actual
prefix and actual local suffix, but a failed full source filter.
The two controls clearly distinguish an exhausted exclusion tree
from a retained interval frontier.

## Reconciliation

The symbolic frontier theorem is a substantive limitation of the
bounded-depth continuation. Combined with the parameter branch's
small-step interpolation, it shows that its surviving interior
endpoints even have guarded formal completions within \(1/3\) at
the last noncrossing total. This still allows equality in a
hypothetical actual case; no universal nonintegrality is asserted.
The remaining issue is exact discrete middle-numerator membership,
not interval sharpness or an omitted source bit in the definitions.

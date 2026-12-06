# Exact certificate work compresses the ordinal measure

These are mathematical proofs with executable checks, not Lean theorems.
They strengthen the cycle-1 integration without asserting universal coverage.

## 1. Exact stepwise work potential

For positive n define c(n)=1 when n is even and c(n)=bit_length(n) when n
is odd. Let S(n,r) be the sum of these costs over at most r shortcut steps,
stopping early at 1. This is independently total: its loop is bounded by r.
It need not reach 1 or descend within the bound.

The exact administrative potential A from cycle 1 satisfies:

* an administrative rewrite changes A by -1 and preserves the integer;
* a dynamic rewrite at n>1 changes A by c(n)-1 and performs one shortcut step.

In a certificate state (a,r,w,certificate), put

    W(a,r,w) = A(w) + S(decode(w),r).

Every actual rewrite before block renewal decreases W by exactly one.
For an administrative step this is immediate. For a dynamic step, use
S(n,r)=c(n)+S(C(n),r-1) and the change c(n)-1 in A. At early arrival at 1,
A=0 and the stopped suffix cost is zero, even if r remains positive.

W includes the administrative work needed to normalize the endpoint. If a
certificate renewal happens before that normalization, residual work is
carried into the new block; W is an exact unit-decrease potential for
rewrites, not automatically the number of rewrites before that renewal.

## 2. A bound below omega squared

For arbitrary valid certificate annotations, use

    Psi(a,r,w)=omega*a+W(a,r,w) < omega^2.

Within a block W decreases by one. At renewal the old certificate proves
the new anchor m<a, and any finite new W is absorbed by the decrease in
the coefficient of omega. This improves the earlier omega^3 upper bound.
No necessity or minimality claim for omega^2 is made.

## 3. Natural-number ranking for a fixed total partial selector

Let sigma be a fixed deterministic selector, independently proved total,
returning either a checked certificate covering a>1 or None. None denotes
a coverage gap. Require the machine to use sigma(a) at every entry.

For an admitted a let k(a) be the length of sigma(a) and define

    B(a)=S(a,k(a));

put B(a)=0 if sigma(a)=None. This is total independently of Collatz.
At renewal the word is unchanged and the old remaining budget is zero.
Consequently the administrative potential cancels exactly:

    W_new-W_old=S(m,k(m))=B(m).

No bound on administrative work at entry is needed for this argument.

Set

    F(a)=sum_{2<=m<a} (B(m)+1),
    N(a,r,w)=F(a)+W(a,r,w).

F is a finite sum of total computations. It may be expensive, but does not
require universal certificate success or any unbounded orbit search.
Within a block N decreases by exactly one. At a renewal to m<a,

    F(a)-F(m) >= B(m)+1 > W_new-W_old,

so N_new<N_old. Thus this annotated partial machine has an
independently total natural-valued ranking.

The fixed-selector hypothesis is essential to this construction: B(m)
measures the particular certificate selected at m. It does not assert a
uniform bound over arbitrary alternative annotations. The mathematical
ranker assumes a function, not a changing or nondeterministic callback.

## 4. Consequence for the revised large-ordinal plan

Increasing the ordinal range of the existing certificate machine cannot
provide its missing coverage. Its finite budget is explicit enough to
flatten the ranking to naturals for every fixed total partial selector.
The executable machine still stops at uncovered inputs. For the cycle-1
selector, examples remain 7, 27, and the endpoint 91 reached from 95.
The cycle-2 selector now handles 7 and 27; it still exposes a gap at 31
and at the endpoint 91 reached from 95. These statuses are checked under
both leftmost and rightmost rewrite schedules, with fallback search disabled.

This does not prove that every possible ordinal approach is eliminable,
or that Collatz has a low proof-theoretic ordinal. The theorem is specific
to independently bounded certificates with strictly decreasing natural
anchors. Future ordinal work must address coverage or justify progress
through unresolved obligations. Re-ranking the existing bounded work alone
does not establish either missing assertion.

## Reproduction

    python3 -m unittest collatz_ordinal.integration_cycle2.test_compressed -v
    python3 -m collatz_ordinal.integration_cycle2.experiments

Tests compare costs with an independent rewrite schedule, check two
schedules on mixed representations, validate early stopping with unused
certificate suffixes, distinguish gaps from success, and reject selectors
that supply incorrect or mismatched annotations. The experiment file stores
full rank traces for the old and extended selectors and for two schedules
on selected mixed representations. A reported coverage gap is a limitation
of the selector, not a nonterminating Collatz orbit.

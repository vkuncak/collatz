# Independent arithmetic and integration review

6 December 2026. Reviewed the sibling arithmetic `RESULTS.md`,
`certificates.py`, `run_experiments.py`, and `test_certificates.py`, together
with the proposed ordinal checkpoint construction. This is a mathematical
and source-code review, not proof-assistant verification.

## Arithmetic findings

No mathematical soundness defect was found in the following claims or their
implementation:

1. The two-lift parity recursion gives a unique residue and correct affine
   constants. Its temporary zero representative does not extend the stated
   positive input carrier.
2. The checker recomputes every dependent field, checks a normalized residue,
   validates the true least representative above the declared lower bound,
   and applies both slope contraction and strict endpoint tests. The
   individual-input completeness construction chooses a large enough dyadic
   modulus to make the supplied input the least eligible representative.
3. For the unbounded family, the proof that `q_h<=h` is valid for every
   `h>=2`. The inverse residue is odd, so the original integer has exactly
   `h` low-order one bits. The trajectory formula, `q_h` even steps, and
   strict endpoint inequality follow without a termination assumption.
4. The family cylinders are disjoint because they have different values of
   `v2(n+1)`. Their infinite union has a natural density: the omitted terms
   after index `H` lie in one cylinder of density `2^(-H-1)`. The displayed
   error bound is a tail bound on the **exact rational partial sum**; the
   arithmetic author was asked to distinguish this from decimal rounding.
5. The boundary lemma correctly uses divisibility by `2^q` together with
   `E>-2^q` to infer `E>=0`. It preserves the possible equality/cycle case
   rather than silently excluding it.
6. The finite prefix-cover algorithm retains the best threshold among all
   contracting prefixes. Choosing the minimum threshold is sufficient since
   every retained prefix remains compatible with each dyadic child. Closed
   cylinders can be pruned; the count `2^depth - unresolved` correctly
   accounts for all their full-depth descendants. The procedure does not
   discard an earlier usable prefix merely because a later iterate expands.

## Ordinal integration review

Take an accepted certificate for an anchor `n>1` with `k` arithmetic steps.
Maintain a canonical word `w`, a remaining count `r`, and the invariant

`decode(w)=C^(k-r)(n)`.

Use the ordinal

`Phi(n,r,w)=omega^2*n+omega*r+A(w) < omega^3`.

Each administrative rule preserves the decoded integer and reduces `A` by
one. Each dynamic rule preserves the invariant, decreases `r` by one, and
can change `A` by only a finite amount. At `r=0`, certificate soundness gives
`decode(w)<n`, unless the computation has already stopped at 1. Renewing to
a checked certificate for this lower endpoint strictly reduces the leading
coefficient, regardless of the new finite step count or administrative
rank. All these decreases are valid ordinal comparisons.

For a nonterminal canonical state with `r>0`, a dynamic step is reachable
in finitely many rewrites: administrative-only behavior strictly decreases
`A`, and its normal form is a nonempty binary word with a trailing dynamic
redex. No fairness assumption is needed to rule out infinite purely
administrative delay.

The construction therefore has an independently defined ordinal measure
and a finite-progress proof **within every supplied certificate block**.
Its unresolved global clause is the availability of the next certificate
at every positive endpoint above 1. A total known-family selector may
legitimately return no certificate; the resulting state must be reported
as a coverage gap, not as Collatz termination or divergence. If a universal
selector is proposed, its totality must be proved independently, or the
statement must visibly retain universal certificate coverage as a hypothesis.

## Reciprocal review corrections

The arithmetic reviewer found two wording ambiguities in the rewrite report,
which were corrected. A trailing `tR` is guaranteed when the odd rule fires,
not for every mixed word decoding to an odd integer. The full rewrite cost
identity applies to maximal derivations ending at a normal form; arbitrary
finite prefixes naturally have shorter lengths.

## Final implementation review of the checkpoint machine

The actual `integration/checkpoint.py` and `test_checkpoint.py` were reviewed
after implementation, together with `ordinals/polynomial.py`. No semantic
invariant defect or coverage loophole was found:

- `validate` checks acceptance, the anchor's declared lower bound, dyadic
  membership, remaining-count bounds, and the exact affine prefix evaluated
  at the **original anchor**. Completed blocks must decode below that anchor.
- `advance` accepts only a real rewrite of the current word, blocks all steps
  at value 1, and blocks dynamic steps when the remaining budget is zero.
  Every successor is revalidated, and its exact Cantor-polynomial rank is
  compared against the predecessor.
- `renew` requires a completed block and a strictly lower decoded endpoint;
  the new certificate is checked afresh for that endpoint, including its
  lower bound and class membership.
- `run` distinguishes `reached_one`, `coverage_gap`, and `event_limit`.
  No missing certificate or exhausted experiment budget is reported as
  termination at 1. Leftmost/rightmost scheduling changes no arithmetic
  invariant.
- Low-degree-first coefficients are compared in the correct order, using
  the highest nonzero exponent first. Leading anchor coefficients remain
  positive on active states.

A targeted endpoint check used the accepted certificate with depth 3,
residue 2, and parity word `010`. The input 2 reaches 1 after one step,
while two certificate steps remain. The executable correctly returns
`reached_one`, and a direct `advance` on that terminal state raises
`ValueError("1 is terminal")`. Thus unrestricted affine identities do not
cause the executor to continue through the cycle at 1.

As with any callback-based executor, totality of an arbitrary injected
selector is an explicit prerequisite for algorithmic progress. The supplied
known-family selector and bounded witness-search selector are independently
total. Universal *success* of either selector is not assumed.

# Independent review of the finite-center theorem

**PASS.** This is an adversarial ordinary proof review of
`center_defect_transport/FINITE_CENTER_ESCAPE.md`, not a formal
verification or an independent proof of the external unit theorem.

I independently checked the following steps.

1. Substitution in the three-term equation with centers u/d and u'/d'
   gives the stated right side d'(3u-d). It is positive and nonzero
   under c>=1, and all coefficients are nonzero.
2. The first two pair subsums cannot vanish by sign and positivity of
   the actual endpoint. The remaining pair subsum vanishes exactly
   when 2^a c'=3c-1. There is no omitted degeneracy.
3. The variable triple lies in U_S x <2> x U_S, of rank 2|S|+1.
   Denominator primes of the centers stay in fixed coefficients. They
   need not be added to S. For a fixed ordered center pair, the triple
   recovers the labeled transition uniquely.
4. I opened the primary ESS paper at
   https://arxiv.org/pdf/math/0409604 and checked Theorem 1.1, page808:
   its bound is exp((6n)^(3n)(r+1)). Dimension3 and rank2|S|+1 give
   exactly exp(18^9(2|S|+2)). The theorem counts nondegenerate
   solutions; the draft retains that hypothesis correctly.
5. Odd dyadic centers force a unique zero-defect outgoing edge. Along
   such an actual edge, e'=e-a, where both precisions are at least1.
   Therefore zero-run total valuation is at most e-1. Positive integer
   states cannot equal the negative anchors, so zero shifted states do
   not invalidate this countdown.
6. Distinct starting states are used exactly where needed to turn the
   finite set of nonzero smooth transitions into a bound on visits.
   Repeated traversal of a positive cycle is not falsely excluded.
7. The finite source-height recurrence is valid: Z_c(y_i)<=U(y_i+1)
   and y_i+1<=(3/2)^i(y_0+1). A zero run beginning at i has at most
   e_i-1 edges, and a following nonzero edge puts the next run start at
   most 2i+H_int, or kappa*i+H with real H. Iteration gives both
   displayed path-length bounds, including their final +1 term.
8. An uncovered state meets at most two edges, so q<=E+2v is valid.
   Solving the real budget yields the displayed logarithmic lower
   bound. No density conclusion follows, and none is claimed.
9. The residual corollary correctly uses an ineffective largest
   exceptional starting value M(C,S), distinct from the effective
   bound on the number of exceptional transitions. Actual survival
   keeps every state above N. The bound on z uses b>=0 only, and the
   slopes log_2(3)<17/8 give the stated eventual contradiction to an
   entirely covered surviving prefix.

The two main quantifier risks are handled explicitly: the dictionary
and prime set are fixed, and the conclusion does not establish that an
arbitrary residual survivor has such a covered representation. Long
actual periodic shadows remain compatible with the source-height
bound. The formal J71 near-word fails actualness before these theorems
can be applied.

No mathematical correction is requested. The source-height bound is
loose but valid; improving its enormous constant is not necessary for
the stated qualitative and conditional conclusions.

Reviewed note SHA-256: `f3ff8286cc8632915d7fdfea165936cd8554ae3e8106e1abb205a845b9deca99`.

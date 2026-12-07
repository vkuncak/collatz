# Root review of the reconciled residual work

This is an ordinary proof and code review of the new source components,
supplemented by exact finite controls. It is not an external peer review,
a formal proof-assistant certificate, or a replay of historical research.

## Mathematical interfaces checked

- The original residual source and target are retained. The useful budget
  remains `n<=3L-2`; the previously proved first-crossing threshold is what
  makes the coefficient barriers equivalent to actual survival in this
  budget. Formal barrier words are always distinguished from actual words.
- The normalized parameter inverse uses two logarithms on their correct
  dyadic domains. The six extra input bits are consumed in the two inverse
  exponentiations. Normalization consumes `b` parameter bits; no new
  precision is created. The first failed bit identity is valid because the
  representative equation has the full terminal oddness bit.
- The formal interpolation path decreases coordinates from left to right,
  preserving positive adjacent valuations and all fixed ends. Its step
  bound is strict because each relevant power of three lies strictly
  between powers of two. The exact witnesses are not actual survivors.
- The source-cylinder extrema include the censoring feasibility condition
  `h<=U_(p+1)`, as well as the total constraint. Both profiles are attained
  formally. The thirteen-step width theorem uses a proved lower rotation
  sum. The fourteen-step censored corollary uses a feasible formal subclass;
  it does not claim a further actual checkpoint.
- The bridge recurrence retains the fixed initial position zero. The
  monotone branch cutoff comes from both child extrema, while the parity of
  its last sum gives the exact modulo-three integrality condition. Exhausting
  a search is distinct from reaching a depth or resource cutoff.
- The bounded inverse rule modulo nine preserves oddness, positivity, and
  nondivisibility by three. Valuations between two and five preserve the
  original barriers backwards. The exact comparison `3^7>2^11` supplies
  room for the remaining middle and confines the maximum-offset loss to
  the final `7k-1` summands. The resulting bulk theorem is scoped to the
  bounded-depth extremal relaxation.
- The forward decoder is the ordinary valuation evolution of the known
  source until the division budget is exhausted. Completeness is not
  presented as a faster or uniform solution of the original problem.
- The slack identity and strip bounds retain strict rounding weights.
  Binary clipping preserves feasibility but not the source congruence.
  The finite sparse-slack proof uses bounded multiplier heights in the
  rational approximation and the terminal oddness bit. Its eventual cycle
  contradiction starts at the cycle minimum, not an arbitrary cycle state.
- The spike family explicitly requires enough room after the visible
  prefix for the fixed suffix. Its de Bruijn comparison recovers slack
  factors jointly from mechanical factors and valuation factors. Its
  fixed-modulus saturation only concerns the stated formal additive
  congruences; neither exact endpoint phase nor full realization is inferred.

## Corrections made during review

The sparse-slack proof was clarified to use the minimum of the alleged
cycle. The formal spike construction was given an explicit remaining-length
condition. The uniform two-defect cap was compared with information already
present in an observed prefix. The actual terminal modulo-three rejection
was separated from the genuine additional bridge exclusions. The original
parameter isometry was identified as existing background, not relabelled
as a new theorem.

Independent sibling reviews of the extrema, parameter controls, and bridge
frontier are retained with their source components. The accompanying
machine-readable review records the exact files and validation scope.

## Residual limitation

The combined results do not rule out every actual deficient middle word.
They establish exact necessary conditions, a small additional uniform
restriction, concrete finite exclusions, and several scoped limitations of
relaxed tests. The selected continuation still needs a source-specific
arithmetic separation inside the ordered middle-offset set.

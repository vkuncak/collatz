# Ordinary-proof integration review: orbit codes and forward series

**Reviewer:** source-arithmetic assistant component. **Date:** 2026-12-07.
**Verdict:** passed; no remaining mathematical correction in the ready notes
or TeX. This is internal ordinary-proof review, not external peer review or
formal verification. No production file was edited and no tests were added
or rerun for this review.

## Scope and dependencies

This pass reuses `ORBIT_CODE_REVIEW.md` and reads the final versions together:

- `UNIFORM_ORBIT_SPARSITY.md` and `orbit_sparsity_proof.tex`;
- `INTEGER_CODE_GAP_RECONSTRUCTION.md` and `orbit_code_separation.tex`;
- `FORWARD_TWO_COMPLETIONS.md` and
  `forward_two_completions.tex`;
- `SOURCES.md`, `SOURCES_19_SCOPE.md`, and `paper19_scope.tex`;
- the companion `FORWARD_SERIES_REVIEW.md`, `FINITE_INTERFACE_REVIEW.md`,
  and existing exact-interface receipt.

The mathematical dependency chain is:

1. Finite affine parity identities and exact dyadic parity cylinders.
2. A direct translated-interval estimate for one distinct forward orbit set.
3. Reciprocal summability over distinct states.
4. Either fixed-root inverse-code separation or chronological forward
   real convergence.
5. Exact finite identities, the forward-series converse, and positivity
   bounds for the specified approximation sequence.

The censored-restart corollary additionally uses the already proved first-
branch height-debt theorem. The literature-scope discussion uses the first-
branch exact height selector to identify the required single-word scale.
Neither use is circular. No random parity, canonical trace, atom-floor,
inverse probability law, or moving-root conditioning theorem is a premise
of the deterministic results.

## Classical attribution

The supplied primary text of García–Tal (1999), equation (6) and Corollary 1,
was checked in this pass. It gives a uniform power-times-logarithm interval
bound for every infinite orbit: equation (6) bounds any set of synchronous-
equivalence representatives, and Corollary 1 places an infinite orbit in
such a set. The exponents are strictly below one; reciprocal summability
follows. This is correctly credited as classical background. The explicit
exponent `39/40`, constant, and finite/eventually-periodic treatment here are
proved directly and do not import the paper's Heppner input.

The forward dyadic series is exactly the already proved Bernstein–Lagarias
inverse series at `bgdyadic:inverse-series`, with one-positions
`S_(i-1)`. It is not presented as a new identity. The real convergence is
credited as a consequence of classical sparsity, not as a priority claim.

The integer outer-code separation is expressly reconstructed from the
component stated in rStation paper 19, version 2, Section 9. Its other
conditioning assertions are recorded as literature leads, not established
premises. Brofferio's random-affinity theorem is background context only;
no full proof audit or deterministic transfer is claimed.

## Established claims suitable for proof_review.json

- **`orbit_uniform_sparsity` — proved.** For a subset of the distinct values
  in one positive shortcut orbit, every translated interval of length
  `M >= 1` contains at most `C_orb M^(39/40)` points, with the displayed
  absolute constant. The proof covers nonrepeating, finite, and eventually
  periodic orbit sets. Synchronous multiplicity is at most `k+1`; the
  low/high odd-count split and both exact base inequalities are correct.

- **`orbit_reciprocal_tail` — proved.** Dyadic shells yield the displayed
  `B_orb N^(-1/40)` logarithmic correction bound. Applying it to an ordered
  product requires that its odd inputs are all distinct. The final TeX now
  states this explicitly. Repeated cycle visits cannot be counted once.
  At current `m = O(log N)` horizons, `m/(3N)` remains the sharper bound.

- **`outer_integer_inverse_path` — proved.** If the outer-code ternary value
  is a positive odd integer `a`, denominator cancellation constructs positive
  odd ternary-unit predecessors with their exact valuations. The formula
  `a = R_j + A_j x_j` proves finite real convergence; it is not assumed.

- **`outer_nonperiodic_gap` — proved.** For a root not itself on a cycle,
  inverse states are distinct and `R <= (1-exp(-B_orb))a`. Each finite
  inverse prefix lies in one forward orbit; no single forward orbit
  containing the entire infinite inverse path is needed. A root that
  eventually reaches a cycle but is not on it is included.

- **`outer_periodic_diagonal` — proved.** The equality `R=Z=a` holds exactly
  for a positive-cycle root followed backwards along that cycle. After a
  finite exit, states cannot return or repeat and there is a positive
  code-dependent gap. Arbitrarily delayed exits exist through odd-unit
  predecessors, so no uniform positive gap holds over all exiting codes
  at a periodic root. Additional positive cycles are not excluded.

- **`forward_real_dyadic_limits` — proved conditionally on nonrepetition.**
  For an actual nonrepeating positive odd orbit,
  `2^S_n y_n/3^n = y0 P_n = y0 + Q_n`, the correction product has a finite
  real limit, `Q_n -> alpha > 0` in the reals, and `Q_n -> -y0` dyadically
  with exact error `2^(-S_n)`. The future-minimum error bound is valid;
  it supplies no known rate in `n`. The resulting drift to minus infinity
  is a necessary pattern of such a hypothetical orbit, not a contradiction.

- **`forward_series_converse` — proved.** A positive valuation code with a
  finite real sum and negative odd integer dyadic sum reconstructs an actual
  positive odd orbit. The first omitted dyadic term gives exact valuation
  `S_n`, ensuring ordinary odd integrality. A repeated orbit would make the
  real correction product diverge, so the reconstructed orbit is
  nonrepeating. This is an equivalence, not a proof of either existence
  or nonexistence.

- **`forward_small_product_barrier` — proved.** The first omitted positive
  summand gives `(alpha-Q_n)|Q_n+y0|_2 >= 3^(-n-1)`. The denominator of
  `Q_n` is exactly `3^n`. The rational-height, three-place, and six-form
  statements have the correct normalization, as detailed below.

- **`conditioning_transfer_boundary` — valid scope conclusion.** A fixed-
  root inverse Cesàro law does not by itself identify a prescribed source's
  chronological future, give moving-root rates, or survive exact selection
  at single-word precision. Normalizing a sum of finite measures gives
  mass-weighted, not generally equally weighted, normalized laws. The
  quotient by the integer diagonal discards the integer lift label.

## Exact six-form normalization

Put `q=3^n`, `Q_n=B/q`, and `H=max(B,q)`. Only the last summand of `B`
is nonzero modulo three, so `gcd(B,q)=1`. At the primitive integer vector
`(B,q)`, the products at each place are:

| Place | Forms | Product of their absolute values |
|---|---|---|
| Real | `B-alpha*q`, `q` | `q^2 (alpha-Q_n)` |
| 2-adic | `B+y0*q`, `q` | `2^(-S_n)` |
| 3-adic | `B`, `q` | `1/q` |

The total product is therefore exactly

`q (alpha-Q_n) 2^(-S_n) >= 1/3`.

This includes both real factors and the ternary denominator factor; no
height factor is missing. The local maximum norms of `(B,q)` are `H`, `1`,
and `1`, respectively. Dividing the two forms at each place by that local
maximum gives normalized product at least `1/(3H^2)`. It therefore cannot
satisfy a usual shrinking hypothesis `<= H^(-2-epsilon)` eventually for
any fixed positive epsilon; equivalently, the unnormalized product cannot
be `<= H^(-epsilon)` eventually. Fixed coefficient normalizations only
change a constant.

Algebraicity of `alpha` is unknown, but proving it alone would not overcome
this barrier. The conclusion is confined to these partial sums and these
specified forms. Different approximants, different forms, or additional
source-dependent arithmetic remain possible; the proof does not require
all future approximation approaches to change the approximants.

## Orientation and repetition boundaries

The outer-code maps are listed outermost first. Their common real/ternary
series belongs to an inverse predecessor path. The chronological forward
series is a different sum, with real/dyadic evaluations. Using the actual
forward valuations `(4,2,2,...)` of source `5` as an outer code gives `1/4`,
not `5`; reversing a finite forward segment instead changes the root to its
terminal value. Those examples and identities prevent an accidental
forward-to-inverse transfer.

“Root not itself periodic” in the inverse-gap theorem is weaker than
“nonrepeating orbit” in the forward convergence theorem. The former includes
preperiodic roots; the latter excludes every eventually periodic orbit.
The final TeX maintains this distinction explicitly.

## Open claims and exclusions suitable for proof_review.json / PR

- **`actual_residual_descent` — open.** No bound forces the prescribed
  residual division total across its original-target threshold.
- **`guarded_source_carry_exclusion` — open.** The finite carry window is
  known under its guards, but exclusion of the actual surviving carry is
  not proved. This remains the immediate source-specific objective.
- **`nonrepeating_positive_orbit_nonexistence` — open.** The two-completion
  equivalence is a global reformulation, not a resolution.
- **`additional_positive_cycle_exclusion` — open.** The diagonal theorem
  characterizes codes of whatever positive cycles exist.
- **`effective_forward_approximation` — open.** There is no proved usable
  growth rate for the future minimum, no established algebraicity of the
  real limit, and no new contradiction from different completions alone.
- **`inverse_to_actual_forward_transfer` — open.** The requisite arithmetic
  identification, moving-root/depth uniformity, and single-word precision
  are not supplied by the cited fixed-root laws.
- **`unaudited_external_conditioning` — not imported.** Canonical trace,
  atom-floor, inverse selection, and the stronger conditioning/quotient
  arguments remain outside this proof audit.
- **`formal_or_empirical_extension` — not claimed.** No new Lean proof,
  externally peer-reviewed result, universal Collatz proof, or enlargement
  of a verified initial interval follows from this component.

## Existing finite controls

The existing exact-interface receipt records 55,459 checks. Its scope is
consistent with the proofs: sampled full orbits are closed before testing
multiplicity; inverse checks are finite rational identities; the forward
six-form check substitutes the finite endpoint `Q_33` for a hypothetical
infinite limit. It does not test existence of a divergent orbit or prove
an infinite theorem. This integration pass reused the semantic review and
did not broaden or repeat that execution.

## Suggested concise PR conclusion

The branch reconstructs the relevant orbit-sparsity and inverse-code theory
with self-contained proofs and classical attribution. It adds an exact
chronological real/dyadic reformulation and shows why the most direct
six-form approximation test cannot close the gap. These results clarify
which arithmetic transfer is still needed; they do not establish actual
residual descent or exclude nontrivial cycles.

## Reviewed TeX snapshot

- `orbit_code_separation.tex`: `a276aad23d3acd6e7c05867ac751b3fefeacec89581370fbab71af763292e01a`.
- `orbit_sparsity_proof.tex`: `36a67c5bdd1c78cd8907b59442ae37504d52152fb30e7d3c973d93f93373ce0a`.
- `forward_two_completions.tex`: `04674bbcacbac231ffaa3c9ce1c9d98a38a20b08c25ec025b9bebfe115ae0365`.
- `paper19_scope.tex`: `2791bec057cf2203c32b2aa4d998a6a4319531250fdec96dc12e194a5b418384`.

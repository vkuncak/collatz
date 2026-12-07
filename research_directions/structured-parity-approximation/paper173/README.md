# Paper 173: proof audit and exact residual transfer

Date: 7 December 2026. Source version: 1, posted 19 November 2026.
Attribution: Lyapunov Weaver.

Source: [Finite descent and superlinear factor complexity in rational
Collatz dynamics](https://rstation.ai/problems/collatz/papers/173/v1).

## Audit conclusion

The ordinary reconstruction passes the component and independent
cross-reviews recorded in proof_review.json. No gap was found.
The report states the finite theorem with its full size, denominator,
factor-count and window hypotheses and supplies a detailed proof appendix.
This is not formal verification, an effective computation of constants,
a proof of the imported classical results, or a new discovery claim.

The deep inputs were checked at statement level in primary papers
or an authoritative exposition: Evertse–Schlickewei–Schmidt's finite-rank
unit-equation theorem and the rational S-integer Subspace Theorem in
Bilu's exposition. SOURCES.md records versions and access scope.
The source's appended platform review was read but does not replace
these checks. No external supplement was replayed.

The critical checks retain terminal factors and absolute periodic
phase; keep every fixed number of groups inside the observed window;
clear denominators with full height accounting; stabilize unit
equalities; and choose a basis independent on every infinite restriction.
The coordinate list and its cost are fixed before the group cutoff.
A Laurent box then converts the finite coefficients into independent
fixed rational forms, with the correct S-norm product and projective
height. No Subspace Theorem over a moving expression field is invoked.

## Components and report location

| Component | Contents | Report |
|---|---|---|
| geometry/ | Periodic phases, finite horizon, residual transfers and scale comparisons | paper173_geometry.tex; paper173_application.tex |
| algebra/ | Stabilized units, finite-expression field, persistent basis and real size | paper173_algebra.tex |
| subspace/ | Cutoff, Laurent rows and height budget; abstract interface and exact-H countermodel | paper173_subspace.tex; paper173_interface.tex |
| short_units/ | Unit-sum valuation lemma, sparse offsets, qualitative run illustration | paper173_sparse_runs.tex |
| effective_runs/ | All-prefix odd-run bound and polynomial fixed-run deadline | paper173_effective_runs.tex |
| BIASED_WORDS.md | High odd density with many factors, via de Bruijn words | paper173_descent.tex |

The main chapter states useful results and actual-family premises.
Appendices contain the short-unit illustration and full finite-descent
proof. The main text ends with the next source-specific proof obligation.

## What this adds to the proof attempt

The audited theorem supplies a general finite sufficient criterion.
Its direct application to \(N_r\) costs at most \(n+6\) new factors
for the canonical prefix, where \(n=L_r-1\); for \(r\ge2\) this is
at most \(4n/3\). Applying it at \(H_r\) instead needs exponent
\(\eta=\log_3 2\) to ensure descent below the original target.
Neither actual factor-count premise is proved.

The all-prefix run corollary is unconditional and quantitative.
The report already had an order-\(r/\log r\) bound on an early window.
This continuation removes that window restriction and the extra
run-count prefactor, states the inequality directly for odd runs,
and gives a polynomial deadline for each fixed run count.
It does not bound the proportion of ones.

The countermodels rule out two shortcuts. High odd density alone does
not force a complexity constant independent of the window multiplier.
Uniform logarithmic heights of moving offsets do not replace a fixed
finite coordinate description, even if the exact checkpoint, signs,
integrality and endpoint divisibility are retained. The artificial
recurrence is explicitly non-Collatz: its offset disagrees with the
unique actual word forced by its slope.

## Finite reproduction

Run these from the repository root:

    python3 research_directions/structured-parity-approximation/verify_factor_graph.py
    python3 research_directions/structured-parity-approximation/paper173/geometry/verify_application.py
    python3 research_directions/structured-parity-approximation/paper173/subspace/verify_subspace.py
    python3 research_directions/structured-parity-approximation/paper173/subspace/verify_next_interface.py
    python3 research_directions/structured-parity-approximation/paper173/short_units/verify_sparse_runs.py
    python3 research_directions/structured-parity-approximation/paper173/effective_runs/verify_effective_runs.py
    python3 research_directions/structured-parity-approximation/paper173/verify_biased_words.py

Receipts give the exact finite scope; some drivers print the receipt
to standard output. Artifact hashes and proof review records are
separate from the report's build and source-integrity checks.

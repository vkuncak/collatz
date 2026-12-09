# Sequence existence: generalized certificates and literature review

Date: **8 December 2026**. Prepared in response to the request to generalize
the current techniques and search for relevant ways of checking whether the
required sequences exist. This supplement lives on the single consolidated
integration branch; see the [branch map](../BRANCHES.md).

**Recommendation:** combine exact two-arm merger arithmetic with complete
residue-class covers, and investigate regular languages of ancestors to
remove the artificial bound on even inverse steps. Use graph potentials or
mixed-base termination certificates to address recurring unresolved states.
The research has not supplied a uniform cover of the remaining annulus.

## What this checkpoint actually adds

- A **complete fixed-word-pair compiler**, with an ordinary proof. Given two
  words U,V, it returns exactly all positive `(x,y)` in S satisfying
  `y<x` and `T_U(x)=T_V(y)`, as an arithmetic progression restricted to an
  interval or ray, or proves that this fixed pair has no solution.
- A **source-preserving coordinate system** for repeated expanding blocks,
  specialized to the existing `(111100)^h0000011` stress class. It exposes
  an exact ternary depth at the exit and finite periodicity of the residue
  guards, while retaining the unbounded ordinary size comparison.
- Three independently researched literature assessments, identifying the
  exact hypotheses, existing repository overlap, and limitations of each
  proposed transfer. These are internal research reviews, not external
  peer review or a reproduction of every paper's proof.
- Exact finite validation, including reconstruction of all six frozen
  calibration certificates with identical bases and steps. No new
  fixed-depth success percentage or universal Collatz result is claimed.

Read [GENERALIZED_CERTIFICATES.md](GENERALIZED_CERTIFICATES.md) for the
statements and proofs, [sequence_certificates.py](sequence_certificates.py)
for the implementation, and [validation.json](validation.json) for its
finite checking scope.

## 1. The existence distinction that governs the search

Every finite parity word occupies one residue class modulo a power of two.
Consequently it has infinitely many positive representatives in either exact
annulus class `x=20+u*3^17 mod3^18`, u=1,2. In particular, after any fixed
stress prefix, **every finite continuation remains possible for some source**.
This follows from parity coding and CRT; it does not say that a fixed source
can choose its future.

Compatible infinite words select 2-adic points. They need not select ordinary
positive integers. For example,

\[
(111100)^h\text{ is actual at }x
\quad\Longleftrightarrow\quad 2^{6h}\mid17x+65.
\]

Each finite h has positive sources, but one positive x cannot satisfy this
for every h. The limiting repeated word belongs to the rational 2-adic point
`-65/17`. Allowing an exit from the word changes the question again.

This is why counting feasible finite paths, finding a cycle in a modular
graph, or taking a compactness limit cannot alone decide the required
positive-integer coverage. The relevant classical source is
[Bernstein–Lagarias, §1](https://websites.umich.edu/lagarias/doc/bernstein.pdf).
See [the parity assessment](PARITY_AND_SYMBOLIC_METHODS.md) for the exact
integer-realization condition and the graph/complexity boundaries.

## 2. Literature results with a concrete role

| Technique and primary source | What it can establish | Application and remaining premise |
|---|---|---|
| **Regular ancestor languages:** Stérin, *Binary expression of ancestors in the Collatz graph*, [arXiv v4](https://arxiv.org/abs/1907.00775v4), Theorem 1 and §4. | An effective regular expression for ancestors of a fixed integer with exactly k odd steps and arbitrarily many even steps. | Intersect with `y=20 mod27` and `0<y<x`. This gives a complete fixed-input, fixed-odd-budget existence test. Unbounded k and varying exit targets still need a theorem. |
| **Complete prefix-code certificates:** Applegate–Lagarias, *Lower bounds for the total stopping time of 3x+1 iterates*, [paper](https://arxiv.org/pdf/math/0103054), Definitions 3.1–3.3, Theorem 3.1, §4. | Finite exhaustive ternary codes carrying checked inverse-path certificates for their ones-ratio conclusions. | Adapt the organization so our leaves carry exact smaller-S mergers, and every failed class remains open. Their published conclusion does not itself supply these leaves. |
| **Residue-graph and cycle-weight tests:** Monks et al., [paper](https://arxiv.org/pdf/1204.3904), Theorem 6.4 and Proposition 6.5. | S={20 mod27} meets every divergent positive orbit and nontrivial positive cycle; strict cycle-weight tests give other sufficient sets. | Apply sound residual graphs only after preserving actual-integer constraints. The raw graph can contain spurious periodic paths; its cycles are not positive-orbit witnesses. |
| **Mixed-base rewriting and ranking:** Yolcu–Aaronson–Heule, [full v3](https://arxiv.org/pdf/2105.14697), Theorems 2.15, 3.17 and §4. | An exact termination reformulation and machine-found proofs for weakenings; checkable matrix/arctic certificates. | Rank a complete guarded merger resolver that preserves the original source. A rank for one block does not handle switching or resetting. |
| **Dyadic graphs and symbolic complexity:** Laarhoven–de Weger, [paper](https://arxiv.org/pdf/1209.3495), Theorems 2.1, 3.1; Dubickas, [paper](https://doi.org/10.1017/S0017089508004655), Theorem 5. | Dyadic residue graphs are de Bruijn graphs; divergent integer parity words have quantitative complexity restrictions. | Graph bookkeeping is exact, but source height is still missing. The current prefix does not force a low-complexity infinite tail. |
| **Inverse counts and relative density:** Krasikov–Lagarias, [paper](https://arxiv.org/pdf/math/0205002), Theorems 2.2, 6.1; Inselmann, [Lemma 2.13](https://arxiv.org/html/2402.03276v3#S2); Tao, [v7 main theorem](https://arxiv.org/html/1909.03562v7). | Strong predecessor-count bounds and almost-all descent/transfer results under quantitative hypotheses. | A moving target, a smaller-S witness, and a sparse prescribed sample require source-dependent or relative estimates. Ambient density alone leaves the required exceptions possible. |

The principal additional lead beyond the current report bibliography is
Stérin's explicit ancestor-language construction, which develops earlier
Shallit–Wilson regularity. Several other references were already known to
this repository. The useful change is their proposed role in a complete
certificate search, not their rediscovery.

Cycle bounds from linear forms in logarithms and the existing rational-tail
complexity work remain available for their stated domains. Cycle closure is
a premise of a cycle calculation; it cannot be imposed on a divergent path.
Sturmian criteria also need a genuine infinite-tail hypothesis. Our stress
prefix already contains all four binary factors of length two and therefore
is not itself a Sturmian word.

The search checked foundational primary sources and relevant newer indexed
work. It does not establish that all literature has been exhausted. Recent
unreviewed claims were not adopted as proof dependencies. The individual
assessments record version and access limitations.

## 3. A general compiler instead of one chosen progression

For fixed words U,V, write

\[
T_U(x)=\frac{Ax+B}{D},\qquad T_V(y)=\frac{Cy+E}{F},
\]

with odd A,C and dyadic D,F. The actual parity guards and membership in S
first give `x=a+27D i`, `y=b+27F j`, with nonnegative integers i,j.
Then the merger equation is a single linear Diophantine equation:

\[
27DF(Ai-Cj)=D(Cb+E)-F(Aa+B).
\]

Solving it and imposing positivity and strict size produces **all** solutions
for those words. Extra source congruences are exact intersections with this
progression. This supports finite unions, complements, and coverage checking
for a bounded word library without silently discarding inconvenient sources.

It recovers the peer calibration
`x=236+243v`, `y=209+216v`, with target word 101. It also reconstructs all
six prior forward progression extensions after imposing their annulus units.
This is a usable generalization of the certificate machinery. The unbounded
choice of words is still the central research obligation.

## 4. What the repeated-block coordinates expose

Set `q=(17x+65)/64^h`. On the exact annulus, q=81r with `3` not dividing r.
The original source and the endpoint after the exit are exactly

\[
x=\frac{81\cdot64^h r-65}{17},\qquad
z_h=T^{6h+7}(x)=\frac{3^{4h+6}r+2135}{2176}.
\]

Thus

\[
v_3(2176z_h-2135)=4h+6.
\]

The compatible residue classes of r depend periodically on h, with period
`8*3^12=4,251,528`. The size terms `64^h` and `81^h` are not periodic.
This supplies a compact arithmetic description for the next search while
making its remaining real-size obligation explicit.

There is also an unavoidable search-budget condition. If a candidate y<x
joins the orbit at `T^sigma(z_h)` using k odd steps on its own arm, then

\[
2^\sigma(3/2)^k>\frac{3^{4h+2}}{2^{6h+7}}.
\]

The [inverse-method assessment](INVERSE_AND_SUFFICIENT_SETS.md) proves this
from `T_1(n)+1=(3/2)(n+1)` and the even-step bound. Consequently an
ancestor-language test with both fixed k and bounded sigma cannot cover
unbounded h, even if it allows arbitrarily many even inverse steps. The
budget condition is a necessary filter, not a sufficient merger criterion.

## 5. Next checkpoint and acceptance criteria

1. **Fixed-source language test.** At an actual exit z_h and later actual
   descendants, intersect the fixed-odd-budget ancestor language with
   `y in S` and `y<x`. Retain the original x and export an actual word
   witness, or an exact empty-language result for that budget.
2. **Whole-class lifting.** Compile the successful word pair using the new
   arithmetic, intersect it with all retained guards, and record the exact
   source family and its complement. The six existing cases are regression
   controls, not a cover.
3. **Complete residue organization.** Split open classes exhaustively as in
   a complete prefix code. Use the normalized h,r state and exact exit depth
   to look for reusable transitions. A numerical density total is not a
   substitute for resolving every branch.
4. **Uniformity test.** Seek a finite induction or well-founded ranking
   certificate that handles the growing odd/forward budgets. All source
   parameters, both ternary units and every newly exposed residue alternative
   must be covered. If a proposed rule fails, retain its explicit failed class.

These steps give a precise proof target and a way to falsify inadequate
proposals. They do not yet prove the existence of the required certificate
for every source, and do not establish the Collatz conjecture.

## Files and validation

| File | Purpose |
|---|---|
| [GENERALIZED_CERTIFICATES.md](GENERALIZED_CERTIFICATES.md) | Complete algebraic statements and ordinary proofs. |
| [sequence_certificates.py](sequence_certificates.py) | Exact fixed-pair compiler and normalized source coordinates. |
| [validate.py](validate.py), [validation.json](validation.json) | Finite step-oracle cross-checks and exact inherited-calibration reconstruction. |
| [INVERSE_AND_SUFFICIENT_SETS.md](INVERSE_AND_SUFFICIENT_SETS.md) | Monks, ancestor languages, graph criteria, and necessary budgets. |
| [PARITY_AND_SYMBOLIC_METHODS.md](PARITY_AND_SYMBOLIC_METHODS.md) | Finite versus infinite existence, de Bruijn graphs, and complexity hypotheses. |
| [DRIFT_AND_CERTIFICATE_METHODS.md](DRIFT_AND_CERTIFICATE_METHODS.md) | Complete covers, exact two-arm leaves, and termination criteria. |
| [REVIEW.md](REVIEW.md) | Internal review, corrections, reproducible scope, and preservation limits. |

Run from the repository root:

```sh
python research_directions/sequence-existence-literature-2026-12-08/validate.py
```

The checks cover every parity word through length 7 on its complete residue
cycle, all 961 word pairs through length 4 against an independent small-source
step oracle, a finite-interval control, 306 general repeated-block instances,
48 normalized stress sources, guard-period controls and the six inherited
calibrations. The ordinary proofs establish the uniform algebraic statements;
finite checks test their implementation and examples. The full ancestor
regular-expression engine and a complete residual ranking are not implemented
in this checkpoint.

This is an additive research supplement. The compiled 484-page #42 PDF and
its pinned sources are unchanged. The report reading guide links this note;
incorporation of these results, #43's proofs, and the annulus calibration into
a new compiled edition remains a separate task.

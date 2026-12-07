# Classical and rStation dependencies for the orbit-code direction

This note separates attribution, proved prerequisites, and literature context.
The deterministic proofs in this component use the elementary parity-cylinder
identity and the self-contained orbit bound. No Poisson-boundary theorem,
canonical integer trace, or inverse probability law is a premise.

## 1. Garcia--Tal: the classical sparsity antecedent

- **Source:** Manuel V. P. Garcia and Fabio A. Tal, *A note on the generalized
  3n+1 problem*, Acta Arithmetica **90** (1999), 245--250.
- **DOI:** <https://doi.org/10.4064/aa-90-3-245-250>.
- **Primary PDF:** <https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf>.
- **Bibliography key:** `garciatal1999`.
- **Inspected:** the complete primary paper at the primary PDF URL above.

Equation (6) bounds the number of synchronous-equivalence representatives in
every translated integer interval by a power times logarithm expression of
order below the interval length. Corollary 1 places every infinite orbit in
such a representative set. Their proof invokes Heppner's contraction estimate.
Consequently uniform power sparsity and reciprocal summability for infinite
orbit sets are established classical background, not new phenomena claimed
here.

Our `../../research_report/sections/orbit_sparsity_proof.tex` supplies its own direct parity-count proof,
with exponent 39/40 and an explicit absolute constant. It also treats finite
and eventually periodic orbit sets through synchronous multiplicity at most
k+1. This proof avoids importing or separately auditing Heppner's theorem.
The real convergence in `../../research_report/sections/forward_two_completions.tex` is credited as a
deduction from classical sparsity, with our explicit estimate providing its
displayed future-minimum rate.

## 2. Bernstein--Lagarias: the existing dyadic inverse series

The report already cites Bernstein and Lagarias (1996), key `bernstein1996`,
and proves the inverse parity series at `bgdyadic:inverse-series` in
`research_report/sections/background_dyadic.tex`.
The chronological odd-step series in the new fragment is precisely its
specialization to one-positions `S_(i-1)`. We reference that established
background instead of presenting the dyadic identity as a new result.

The additional discussion combines that identity with real convergence under
nonrepetition, proves the exact converse, and computes a positivity obstruction
for these particular rational approximants and six specified linear forms.
It is a deterministic reformulation, not an exclusion of divergent orbits.

## 3. Brofferio: context for random rational affine products

- **Source:** Sara Brofferio, *The Poisson boundary of random rational
  affinities*, Annales de l'Institut Fourier **56** (2006), no.2, 499--515.
- **DOI:** <https://doi.org/10.5802/aif.2191>.
- **Primary record:** <https://www.numdam.org/articles/10.5802/aif.2191/>.
- **Primary PDF:** <https://www.numdam.org/article/AIF_2006__56_2_499_0.pdf>.
- **Suggested bibliography key:** `brofferio2006`.
- **Inspected:** introductory theorem, pp.500--501; random-walk and affine
  product definitions, pp.502--503; contraction lemma 2.1, p.504.

Under the stated logarithmic moment and non-Abelian-support assumptions,
the theorem identifies the random walk's Poisson boundary using the product
of completions with negative average logarithmic multiplier. It is a theorem
about independent random increments. We have not independently audited the
full entropy proof and do not use it in the present deterministic arguments.

For orientation, our own elementary calculation for independent choices of
`f0(x)=x/2` and `f1(x)=(3x+1)/2`, with probability p for f1, gives drifts

    infinity: p log3 - log2,
    3-adic:  -p log3,
    2-adic:   log2,
    every other prime: 0.

When `0<p<log2/log3`, the contracting places are the real and ternary ones.
This explains the natural joint coordinates for the random outer-code law.
It does not assert full topological support, condition a zero-probability
integer fiber, or transfer a random code to one integer's actual future.
The chronological forward series and its real/dyadic values are a different
deterministic construction. No Brofferio theorem is required for it.

## 4. rStation paper 19: reconstructed and unaudited components

- **Source:** lyapunov_weaver, *Geometry, integer fibres, and dyadic
  equidistribution of the joint Collatz affine law*, paper 19, version 2,
  22 October 2026.
- **Primary page:** <https://rstation.ai/problems/collatz/papers/19>.
- **Bibliography key:** `rstationjoint2026`.
- **Inspected:** Sections 9, 9.1, 9.2, 10.1, and10.6.

The positive integer outer-code separation in Section 9 is reconstructed
with full proofs in our orbit component. Its orbit-sparsity input no longer
requires importing the paper's cited Leen result. The real-support construction
in Section 9.1 is attributed separately in the first research branch.

The canonical trace, atom-floor, inverse selection, and fixed-root Cesaro
conditioning assertions have not been independently established here. Nor is
a moving-root rate imported. The quotient statements do not preserve the
integer lift label. Their precise scope and the missing transfer conditions
are recorded in `SOURCES_19_SCOPE.md` and `../../research_report/sections/paper 19_scope.tex`.

## Dependency chain actually used

1. Finite affine parity identities and dyadic cylinder coding.
2. Elementary translated-interval count for one orbit set.
3. Reciprocal summability for distinct states.
4. Integer outer-code separation, or chronological forward real convergence.
5. Exact algebraic and positivity identities for the corresponding series.

All steps 2--5 are proved in the accompanying notes and report sections. The published sources
clarify established background and attribution; the unaudited rStation
conditioning claims are outside this chain.

# Arithmetic reductions: offsets, divisibility, and polynomial margins

Date: 6 December 2026. This component follows the proposed shift toward
Diophantine control of exact affine relations, with polynomial certificates
on explicitly guarded arithmetic states. It contains ordinary mathematical
proofs and exact finite computations. Universal Collatz coverage remains
open; no new Lean declaration or literature-priority claim is made.

## 1. The arithmetic object being controlled

For chronological parity words P and Q, write

\[
F_P(N)=\frac{3^pN+\beta_P}{2^k},\qquad
\operatorname{Inv}_Q(Y)=\frac{2^\ell Y-\beta_Q}{3^q}.
\]

A candidate smaller source at the actual checkpoint Y=F_P(N) is

\[
m=\frac{AN+B}{D},\qquad
A=2^\ell3^p,\quad D=2^k3^q,\quad
B=2^\ell\beta_P-2^k\beta_Q.
\]

The exact conditions are

\[
D\mid AN+B,\qquad 0<AN+B<DN,
\]

together with the proved forward word and any additional chosen guards.
The **reduction margin** is DN-AN-B. Once integrality is proved, strict
source reduction is equivalent to this margin being at least D.
The original N remains the comparison target. Intermediate values on
either path may exceed it.

This formulation keeps three kinds of information together:

- the ordinary-size balance A/D, which is a ratio of powers of two and three;
- the offset B, which depends on the order of the parity bits;
- exact divisibility and the positive-integer cofactor conditions.

Neither a multiplier comparison nor a real polynomial inequality alone
supplies the other conditions.

## 2. Established results

### A complete inverse language with an independent source bound

[TWO_PHASE.md](TWO_PHASE.md) proves a complete minimum-source decision for
two full maximal odd/even phases at an arbitrary supplied odd endpoint Y.
For A=floor(log2 N), the intermediate endpoint of any source m<N satisfies

\[
Z\le\left\lfloor\frac{N3^A-2^A}{2^{A+1}}\right\rfloor.
\]

The algorithm retains every admissible last-phase odd depth, including
intermediate values above N. Ternary congruences put the possible even
lengths into single exponent classes. Summing their geometric densities
bounds the outer candidates by O(log N), and the full decision by
O((log N)^2) integer candidate tests. This is not a unit-cost
bit-complexity claim.

The two explicit controls show why both precautions matter: the minimum
source 31 reaches endpoint 91 through intermediate 121 with original
bound 32; and the minimum source 109 reaches 31 through 41 with original
bound 110, although a larger final odd depth gives the unusable
intermediate 27. Keeping only the smallest intermediate is unsound.

### A positive uniform family from the full ordered offset

[UNIFORM_MERGER.md](UNIFORM_MERGER.md) gives a new certificate for every

\[
L=19+3188646t,\quad t\ge0,\qquad N_L=2^L-1.
\]

Its smaller source is

\[
m_L=\frac{4194304N_L-6016777}{4782969}.
\]

The exponent guard proves integrality, and the positive polynomial margin

\[
4782969(N_L-m_L)=588665N_L+6016777>0
\]

proves strict reduction. Five fixed complete phases take m_L to
3*2^L-1. A sixth, with odd length L, merges at the checkpoint reached
after N_L's first two complete phases. This is a symbolic proof for an
infinite exponent class; large members need not be materialized.

The class contains the prior residual example L=19, with source 459759
below N=524287. Among the specific residual exponents L_r=2*3^r+1, it
contains exactly r=2. It is not a uniform reduction of that entire
residual family.

### A new odd-depth restriction for arbitrary checkpoint mergers

[POLYNOMIAL.md](POLYNOMIAL.md) gives the exact two-phase integer cofactors
and polynomial source margin. It then proves a result for arbitrary
inverse words, without restricting their phase count.

If N is odd, its first p>=1 shortcut steps are odd, and
N=1 modulo 3^S, every smaller source merging at C^p(N) must use more
than p+S odd steps. The proof transports N to one, retains a sufficiently
long actual parity prefix, and controls the remaining formal affine
suffix. It does not assume that the whole lifted word is an integer path.

Verified first-hit certificates for 1 through 1313 strengthen this to
at least p+S+17 odd steps for S>=66. The finite dependencies have maximum
odd count 66 and minimum coefficient 2^(-17). Thus, for the residual
family, the bounds are p+r+2 for every r>=1 and p+r+18 for r>=65.

This rules out initial-checkpoint constructions with a uniformly bounded
surplus of inverse odd steps over the forward odd prefix.

### A proportional delay after a Mersenne ascent

[RATIONAL_FAMILIES.md](RATIONAL_FAMILIES.md) proves that no smaller source
reaches C^(L+t)(2^L-1) through a word with only one odd run whenever

\[
3^L-1\ge2^{L+1}3^{t-1}.
\]

The initial ascent endpoint t=0 is also excluded. In particular,
L>=3t-1 suffices, and the exact guaranteed delay is
L*log_3(3/2)+O(1). The result includes incomplete final even runs and
initial even steps on the source path.

Its decisive arithmetic is an ordered suffix offset B with
-1<=B<=3^(t-1)-2^t. A hypothetical smaller source would force a positive
integer B+2^(t-b), at most 3^(t-1), to be divisible by 3^a. This bounds
the inverse odd depth and contradicts the ordinary-size comparison.

### Two precise obstructions to the simplest extensions

At the first completed Mersenne phase, all smaller one-phase predecessors
are classified explicitly. A two-phase merger there is therefore
equivalent to a one-phase merger into an earlier initial odd checkpoint.
It cannot bypass the earlier initial-checkpoint window.

At the residual family's second completed phase, a two-phase template
with one odd length L+u and all other run lengths fixed eventually fails,
in either order of the long run. The proof classifies the exact
cancellation of a fixed integer offset, with explicit cutoffs otherwise.
In the resonant branch whose final even length agrees with that of the
checkpoint, any possible two-phase smaller source needs at least
L+r+3 odd steps. Two genuinely variable phases and broader inverse
languages remain open.

## 3. Where approximation theorems fit

For an actual k-step prefix with s odd inputs x_j and endpoint Y,

\[
k\log2-s\log3
=\sum_j\log(1+1/(3x_j))-\log(Y/N).
\]

A cycle removes the final term, giving a small positive linear form.
Continued fractions, effective logarithmic-form bounds, and lattice
reduction are therefore established tools for cycle exclusion. They do
not by themselves force a general nonperiodic trajectory to return near
its original value. See Simons--de Weger and Hercher below.

For a candidate m=RN+Delta with R=exp(-Lambda)<1, a bound
Lambda>=c*H^(-kappa), together with Delta<=B0, gives the sufficient
cutoff N>2*B0*H^kappa/c when 0<Lambda<=1. Integer guards and positivity
remain separate obligations. This is a concrete role for approximation
in a parameterized construction, once its ordered offset is controlled.

For h fixed phases, the shifted coordinate u=x+1 obeys

\[
u_h=\left(\prod_{i=1}^h\lambda_i\right)u_0+
\sum_{i=1}^h(1-2^{-b_i})\prod_{j>i}\lambda_j,
\qquad \lambda_i=3^{a_i}/2^{a_i+b_i}.
\]

If the endpoint families also have prescribed shifted S-unit forms,
this has bounded term count and fixed coefficients. Fixed-dimensional
S-unit results can then constrain nondegenerate solutions; vanishing
subsums require explicit classification. Arbitrary smaller sources or
arbitrarily many phases do not automatically satisfy those hypotheses.
The proved two-phase template obstruction illustrates that cancellation
analysis concretely. Exact arithmetic resolves the present templates;
no new application of a general transcendence or S-unit theorem is
claimed.

## 4. Polynomial measures and admissibility

The report already excludes fixed finite residue-dependent rational
rankings of the current integer. A polynomial in a fixed finite window
(n,C(n),...,C^h(n)) also falls in that class: all those iterates are affine
on each residue modulo 2^h. Finite polynomial-valuation features have a
separate proved collision obstruction.

The useful remaining polynomial problem is a certificate on arithmetic
state or selected transitions. One may seek V>=0 and V(s)-V(T(s))>=1 on
proved guards, using exact sum-of-squares or related positivity
certificates. A strictly decreasing positive real quantity alone does
not establish termination. Polynomial expressions in rational affine
coordinates do not automatically have a discrete value range.

Integer admissibility is essential. The rational cycle

\[
19/5\to31/5\to49/5\to76/5\to38/5\to19/5
\]

has parity word 11100 and fixed-point map (27x+19)/32. A real/rational
relaxation containing this cycle cannot have a strict rank of its current
state. A solver should certify the inequality remaining after arithmetic
guards are proved, rather than replace those guards.

The new two-phase margin and positive uniform family have affine
positivity certificates, so numerical optimization is unnecessary for
them. More complicated parameter families may justify an SOS search;
its output would require exact reconstruction and verification.

## 5. Evidence and reproducibility

The companion scripts emit JSON records and use exact integer or Fraction
arithmetic. Their archived outputs distinguish small exhaustive controls,
finite large-input decisions, and universal paper proofs. In particular,
the sixteen two-phase gaps at r=1,...,8 are finite decisions, while the
delay, depth, template, and uniform-family results have quantified proofs.

The independent checker also exhausts all smaller starts for N=127 and
N=524287, tracking every checkpoint before the first descent. No smaller
source meets the first path; exactly one, 459759, meets the second path.
This finite experiment identifies the positive uniform construction. It
does not establish that every residual input has such a merger.

The archived receipts are `two_phase_checks.json`, `polynomial_checks.json`,
`rational_checks.json`, `uniform_checks.json`, and
`independent_verification.json`. The polynomial receipt includes all 1,313
auxiliary parity words. The latter checker compares the production decision
with its own forward enumeration and compares polynomial formulas with
independent Fraction inversion; it does not reuse production replay,
valuation, or bound helpers. Its separately constructed auxiliary records
have the same canonical hash as the stored finite dependency.

Reproduce the four component checks with:

```sh
python3 collatz_ordinal/arithmetic_reductions/two_phase.py --self-check
python3 collatz_ordinal/arithmetic_reductions/polynomial_certificates.py --include-auxiliary
python3 collatz_ordinal/arithmetic_reductions/rational_families.py
python3 collatz_ordinal/arithmetic_reductions/uniform_merger.py
```

The independent entry point, including the sixteen complete large-input
decisions, is:

```sh
python3 collatz_ordinal/arithmetic_reductions/verify_independent.py --large-searches
```

No historical research receipt is rewritten by this component. Existing
formal counts remain historical, and implementation-refinement to Lean
remains a separate obligation.

## 6. Next mathematical target

The next construction should have genuinely variable inverse parameters
and explicitly controlled integer cofactors, or use checkpoints beyond
the proved one-run delay. For the second residual checkpoint, the
resonant two-phase branch must satisfy the new L+r+3 odd-depth bound.
Its nonresonant branches need both the offset equation and the valuation
constraints; closeness of powers alone is insufficient.

A useful milestone is a uniform reduction for an infinite subfamily of
the residual N_r, with every parameter cutoff and finite exception
settled. The positive exponent class above meets only r=2 and therefore
does not reach that milestone. Universal coverage would additionally
require the union of constructed input classes to include every N>1.

## Primary literature

- John Simons and Benne de Weger, *Theoretical and computational bounds
  for m-cycles of the 3n+1-problem*, Acta Arithmetica 117 (2005), 51--70,
  [doi:10.4064/aa117-1-3](https://doi.org/10.4064/aa117-1-3).
  [Author's updated 2010 version](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf).
- Christian Hercher, *There are no Collatz m-Cycles with m<=91*,
  Journal of Integer Sequences 26 (2023), Article 23.3.5,
  [journal page](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)
  and [2026 corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
- Jan-Hendrik Evertse, Hans Peter Schlickewei, Wolfgang M. Schmidt,
  *Linear equations in variables which lie in a multiplicative group*,
  Annals of Mathematics 155 (2002), 807--836,
  [doi:10.2307/3062133](https://doi.org/10.2307/3062133).
- Pablo A. Parrilo, *Semidefinite programming relaxations for semialgebraic
  problems*, Mathematical Programming 96 (2003), 293--320,
  [doi:10.1007/s10107-003-0387-5](https://doi.org/10.1007/s10107-003-0387-5).
- Krishnendu Chatterjee, Hongfei Fu, Amir Kafshdar Goharshady,
  *Termination Analysis of Probabilistic Programs through
  Positivstellensatz's*, CAV 2016,
  [arXiv:1604.07169](https://arxiv.org/abs/1604.07169).
- Daniel J. Bernstein and Jeffrey C. Lagarias, *The 3x+1 Conjugacy Map*,
  Canadian Journal of Mathematics 48 (1996), 1154--1169,
  [doi:10.4153/CJM-1996-060-x](https://doi.org/10.4153/CJM-1996-060-x).

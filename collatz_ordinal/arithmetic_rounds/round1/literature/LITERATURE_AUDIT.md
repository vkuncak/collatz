# Round 1: what rational approximation does and does not supply

This audit concerns arithmetic_reductions/REPORT.md, Section 3, and research_report/sections/limits_next_steps.tex, the report's final directions section, as read on 2026-12-06. The sources and exact locations are recorded in SOURCES.md. No claim here proves convergence, a smaller-source merger for every residual parameter, or the existence of a new divergent trajectory.

## Findings that affect the research plan

The report is correct that rational approximation has a rigorous role in excluding restricted types of cycles. It should not suggest that a cycle theorem automatically supplies a merger word. Its conditional margin estimate is valid but has not, by itself, supplied the needed offset or congruence bounds.

The S-unit citation needs a sharper qualification: the Evertse--Schlickewei--Schmidt theorem bounds the number of nondegenerate solution tuples. That number is neither an explicit height cutoff nor a procedure for finding a solution. Fixed dimension alone does not provide the endpoint and cancellation hypotheses of the theorem.

There is also a concrete positive outcome. The adjacent ELEMENTARY_COFACTOR.md proves that a broad class of proposed cofactor mergers needs no irrationality estimate for source reduction when its preliminary word is short. This identifies the exact remaining arithmetic construction problem. Round 2 applies a verified Rhin bound to remove that elementary word-budget restriction for powers-of-three cofactors. It is a genuine application with a limited conclusion, rather than a promise that approximation will supply coverage.

## 1. Cycle approximation: the actual missing hypothesis

For a finite actual trajectory from \(N\) to \(Y\), containing \(s\) odd steps among \(k\) total steps, multiplication of the step identities gives
\[
k\log2-s\log3
 =\sum_{\text{odd inputs }x_j}\log\!\left(1+\frac1{3x_j}\right)
  -\log(Y/N).                                               \tag{6}
\]
A cycle removes the endpoint term. If its minimum is at least \(M\), then
\[
0<k\log2-s\log3<\frac{s}{3M}.                                \tag{7}
\]
This is the mechanism behind rational approximation to \(\log_2 3\).

For an arbitrary nondecreasing prefix, \(Y\ge N\), the endpoint term can be large and the logarithmic form can be negative. An exact counterexample to the proposed implication “a long no-descent prefix is near resonance” is
\[
N=2^L-1,\quad C^j(N)=3^j2^{L-j}-1 \quad(0\le j\le L).
\]
Every one of the first \(L\) steps is odd, while
\[
j\log2-j\log3=-j\log(3/2).
\]
Such prefixes have arbitrary length and are farther from zero as their length grows. This does not assert an infinite nonconvergent trajectory.

Even in the cyclic setting, a lower bound \(c\,s^{-\kappa}\) combined only with (7) gives
\[
M<\frac{s^{\kappa+1}}{3c}.
\]
For a fixed empirical lower bound \(M\), this permits arbitrarily large \(s\). It is a lower-period restriction, not a global contradiction. Simons--de Weger additionally derive an exponentially small upper bound on the logarithmic form when the number of local minima is fixed. That extra dynamical estimate makes their effective upper-period bound possible.

A fraction \(k/s\), reduced to \(p/q\), is forced to be a continued-fraction convergent only after proving an inequality such as
\[
\left|p/q-\log_2 3\right|<1/(2q^2).
\]
It is incorrect to infer that property from “long trajectory” or “large minimum” without the associated denominator range.

### What the cited cycle papers establish

In these papers, the parameter \(m\) counts local minima, equivalently alternating increasing odd blocks and decreasing even blocks. It is not the number of odd iterates.

The 2005 published Simons--de Weger paper and its updated author manuscript must be distinguished. The version inspected here is v1.44, dated 2010-08-31, whose exclusion is \(m\le75\). It combines transcendence bounds with continued fractions and lattice methods. Its Section 1.2 explicitly restricts attention to periodic trajectories.

Hercher's 2023 paper proves \(m\ge92\) for a nontrivial cycle. Its Theorem 21 must be read with the 2026 corrigendum, which replaces an invalid intermediate inequality. The corrected argument retains the sum estimate used in the final cycle exclusion; it does not expand that theorem to nonperiodic orbits.

### Check of the corrected convexity step

The corrigendum's maximization can be made precise as follows. For \(h\) consecutive logarithmic coordinates, consider the closure of the cyclic ratio constraints \(x_{i+1}\le\delta x_i\), \(x_i\ge1\), with \(\delta>1\), and \(\sum x_i\ge T\). Its relevant hypothesis is
\[
T>\frac{\delta^h-1}{\delta-1}.
\]
A point with some \(x_i=1\) would have total at most the right side and is therefore infeasible. Since
\[
f(x)=3/(2^x-1)
\]
is decreasing and convex, radial scaling down to total \(T\) preserves the ratio constraints and increases \(\sum f(x_i)\). The resulting domain is compact. At a vertex, the fixed sum and all but one cyclic ratio constraint are active: all ratio equalities would contradict \(\delta>1\). The coordinates are consequently a cyclic permutation of
\[
v,\delta v,\ldots,\delta^{h-1}v,\qquad
v=T(\delta-1)/(\delta^h-1).
\]
This justifies the repaired upper estimate without assuming that an arbitrary convex function attains a maximum on an unbounded polyhedron. It supplies no corresponding cyclic constraint for a nonperiodic merger.

## 2. A multiplier estimate is only one part of a merger

For chronological words \(P,Q\), write
\[
F_P(N)=\frac{3^pN+\beta_P}{2^k},
\qquad
\operatorname{Inv}_Q(Y)=\frac{2^\ell Y-\beta_Q}{3^q}.
\]
Then
\[
m=RN+\Delta,\qquad
R=2^{\ell-k}3^{p-q},\qquad
\Delta=\frac{2^\ell\beta_P-2^k\beta_Q}{2^k3^q}.               \tag{8}
\]
A real estimate for \(R\) does not impose divisibility or positivity of \(m\), and it does not bound the chronological offset \(\Delta\).

If \(R<1,\Delta\le0\), reduction is already immediate once \(m>0\) is integral. If \(R\ge1,\Delta\ge0\), reduction is impossible. An effective lower bound on \(1-R\) is useful in the remaining contraction case \(R<1,\Delta>0\), after proving a sufficiently small offset. The report's implication
\[
0<\Lambda\le1,\quad R=e^{-\Lambda},\quad
\Lambda\ge cH^{-\kappa},\quad \Delta\le B_0
\quad\Longrightarrow\quad
N>2B_0H^\kappa/c\ \Rightarrow\ m<N
\]
is correct. Its hypotheses must be instantiated, including integrality and positivity.

In unrestricted merger problems, \(R<1\) is not even necessary. For example, \(N=3\) reaches 1 through \(P=11000\), and \(m=1\) reaches 1 through \(Q=(10)^5\). Formula (8) gives \(R=32/27>1\); the negative offset still gives \(m=1<3\). This example uses a repeated trivial cycle and is only a counterexample to a universal multiplier-only rule. The cofactor theorem proves an additional setting where necessity does hold.

### The existing successful family is not near resonance

Its exact source formula is
\[
m=\frac{2^{22}N-6016777}{3^{14}}.
\]
Here
\[
\frac78<\frac{2^{22}}{3^{14}}<\frac89,\qquad \Delta<0.
\]
Hence \(N-m>N/9\) as soon as the source is positive. No approximation theorem is needed for that margin. The difficult achievements of the family are its congruence class, the actual word, and the common later checkpoint.

Replacing integer comparisons by floating-point logarithms would weaken a fixed-word verification. Logarithmic forms are valuable when a uniform estimate for unbounded exponents is required; Round 2 gives such an application.

## 3. The precise content of the S-unit citation

Evertse--Schlickewei--Schmidt, Theorem 1.1, fixes nonzero coefficients \(a_i\), a characteristic-zero field, and a subgroup \(\Gamma\subset(K^*)^n\) of finite rank \(r\). It bounds the number of tuples satisfying
\[
a_1x_1+\cdots+a_nx_n=1,\qquad x\in\Gamma,
\]
with no nonempty proper vanishing subsum, by
\[
\exp\big((6n)^{3n}(r+1)\big).                                \tag{9}
\]
This is an explicit count. It is not a bound for the heights of those tuples. Also, if every coordinate independently lies in the rational \(\{2,3\}\)-unit group, the ambient product group has rank \(2n\), not rank two. A specific monomial parametrization may have smaller rank.

Here is a direct obstruction to interpreting (9) as a uniform height cutoff. For every integer \(T\ge1\), the cyclic subgroup generated by
\[
(2^T,\,1-2^T)\in(\mathbb Q^*)^2
\]
has rank one. Its generator solves \(x_1+x_2=1\) nondegenerately and has arbitrarily large height as \(T\) grows. The dimension, rank and coefficients are fixed; the group varies. A bound depending only on dimension and rank cannot bound those heights. Alternatively, fix the group generated by powers of two in both coordinates and let the coefficient of \(x_1\) be \(2^{-T}\): \((2^{T-1},1)\) solves \(2^{-T}x_1+x_2/2=1\). A uniform count still cannot bound height independently of coefficients.

For one fixed equation in one fixed group, finiteness of nondegenerate tuples implies that a finite maximum height exists. The quoted theorem does not compute it or certify that a finite search has reached it. Effective S-unit solving is a separate task with further arithmetic input.

### Application checklist for the phase formula

For \(h\) full phases, shifted coordinates satisfy
\[
u_h=\left(\prod_{i=1}^h\lambda_i\right)u_0+
 \sum_{i=1}^h(1-2^{-b_i})\prod_{j>i}\lambda_j,\qquad
\lambda_i=3^{a_i}/2^{a_i+b_i}.
\]
If both endpoints have fixed-coefficient unit forms, expand the summands and move the constant term to the right:
\[
u_h-\left(\prod_i\lambda_i\right)u_0
-\sum_{i=1}^{h-1}\prod_{j>i}\lambda_j
+\sum_{i=1}^{h}2^{-b_i}\prod_{j>i}\lambda_j=1.                \tag{10}
\]
This has \(2h+1\) terms, fixed coefficients and a fixed finite-rank ambient group when \(h\) and the endpoint forms are fixed.

To turn (9) into a useful claim about our parameters one must additionally establish:

- That both endpoint forms really have the prescribed unit representation; an arbitrary positive integer source does not.
- That varying exponents or cofactors have not been placed in “fixed” coefficients.
- That distinct parameter tuples give distinct normalized unit tuples, or else classify their fibers.
- That all vanishing subsums are classified; they can carry infinite families.
- That any claimed exhaustive search has an effective height bound, not merely a solution-count bound.

For the known positive family, the preliminary target plus one equals \(3\cdot2^L\), but the source plus one is generally not an S-unit. At the original second checkpoint, \(W+1=(3^{L+1}+2^D-1)/2^D\) is also not automatically a single S-unit. Thus neither relevant equation presently satisfies both endpoint hypotheses merely because its phase count is fixed.

The correct strategic use of S-unit theory is to classify a specifically derived bounded-term equation, including its cancellation strata. It is not currently an existence or coverage argument for the residual \(N_r\).

## 4. Concrete follow-up directions

1. Apply the verified universal Rhin inequality to the exceptional close-power regime. Round 2 proves an exact power-gap lemma and uses it to extend the cofactor source criterion from the elementary budget to all \(t\le L\), for \(K=3^h\). This is a small but actual use of rational approximation.
2. Use that criterion in construction searches: seek chronological words and cofactor targets with \(3^h2^t<3^q\), enforce the exact residue of \(2^t(3^h2^L-1)-\beta_Q\) modulo \(3^q\), and separately prove the tail merger. The main missing theorem is arithmetic coverage.
3. Before invoking S-unit finiteness, derive a single explicit instance of (10) that includes an infinite residual subfamily. Decide whether it has nondegenerate solutions, exact cancellations, or a varying free source. Reject an ill-fitting encoding early.
4. Use continued fractions only when an independently proved endpoint/offset estimate forces a narrow interval. A numerical list of good approximants alone imposes no such interval on actual trajectories.

The audit changes the emphasis from “advanced theorems might help” to a theorem with a verified external hypothesis and a specified conclusion. It also identifies where those theorems still do not supply the missing proof.

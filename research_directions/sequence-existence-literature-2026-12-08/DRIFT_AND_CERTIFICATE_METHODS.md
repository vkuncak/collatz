# Drift, complete covers, and checkable merger certificates

Date: 8 December 2026. This is a literature-guided research proposal with two
elementary certificate lemmas proved below. It does **not** establish coverage
of the unresolved sources or a proof of Collatz. Primary texts were searched and
the specific sections identified below were read. This is not a reproduction of
the papers' computational proofs or a complete audit of their proofs.

## 1. Recommendation and relation to existing work

The highest-value next step is to combine **a complete residue-class cover**
with **exact forward or two-arm merger leaves**. Automated ranking methods can
then address recurring unresolved states. Difference inequalities are a third,
quantitative option, provided their counted witnesses retain the original
source, size restriction, and sufficient-set condition.

These are changes in how techniques would be used, not a claim that the cited
literature was previously unknown to this project:

| Existing use | Proposed change |
|---|---|
| Applegate--Lagarias tree counts calibrate the integral inverse generator in [the tree literature note](../tree-approximation-plan/LITERATURE.md). | Use the complete prefix-code organization and certificate search of their separate stopping-time paper to retain every unresolved residue class. Replace its closure predicate with a checked smaller-source merger. |
| Yolcu--Aaronson--Heule mixed-base rewriting underlies [the report's rewriting section](../../research_report/sections/rewriting_barriers.tex), including exact administrative costs and fixed-block countdowns. | Search for certificates for a guarded merger resolver, keeping its source and target arithmetic. Do not restart a search for the already-excluded feature-only ranks. |
| [The long-ascent analysis](../sufficient-set-mergers-2026-12-08/ascent/LONG_ASCENT_TRANSFER.md) already isolates the missing sparse-progression estimate in the proposed density argument. | Keep a relative exceptional bound as an explicit obligation. Ambient drift or inverse-tree growth is not a substitute for that bound. |

The current contract is the shortcut map

\[
T(n)=\begin{cases}n/2,&2\mid n,\\(3n+1)/2,&2\nmid n,\end{cases}
\qquad S=\{n>0:n\equiv20\pmod {27}\}.
\]

A leaf must prove that its original input reaches one, or provide

\[
T^p(x)=T^q(y),\qquad 0<y<x,\qquad y\in S.                 \tag{1}
\]

Both chronological parity words and both clocks must be retained. A smaller
predecessor outside \(S\) is insufficient. A finite-base system consisting only
of smaller direct ancestors is also insufficient: the obstruction is proved in
[the exact coverage note](../recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md).
Forward leaves and genuine two-arm leaves are therefore essential candidates.

For the current stress class, retain both units \(u\in\{1,2\}\), every
\(h\ge15\), and all positive sources satisfying

\[
x\equiv20+u3^{17}\pmod {3^{18}},\qquad
\operatorname{parityprefix}(x)=(111100)^h0000011.             \tag{2}
\]

For each fixed \((h,u)\), parity coding and CRT give one progression modulo
\(M_h=3^{18}2^{6h+7}\). The prescribed finite prefix stays above its own
source; this is not a nonconvergence result. The existing recursive constructor
misses the entire exact annulus \(v_3(x-20)=17\), not just a finite sample.

The [annulus calibration](../annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md)
supplies six proved progression leaves at \(h=15,16,53\). They fix respectively
23, 31, 14, 20, 72, and 135 additional binary digits beyond (2). They certify
smaller returns **by** their stated clocks on each progression; first-return
minimality was established only for the six least sample inputs. They do not
cover the complementary refinements or all \(h\).

## 2. Method one: complete prefix-code certificates

### Inspected primary result

Applegate and Lagarias, *Lower bounds for the total stopping time of 3x+1
iterates*, [arXiv:math/0103054v1](https://arxiv.org/pdf/math/0103054),
Definitions 3.1--3.3, Theorem 3.1, and Section 4, use finite complete ternary
prefix codes to certify inverse paths. Their greedy search replaces each open
class by all three next digits and halts only when every class is certified.
It is not guaranteed to halt. Its stated completeness concerns their specified
ones-ratio certificates.

Theorem 3.1(i) assumes a positive target not divisible by three and not on a
cycle; a certificate yields infinitely many predecessors with the required
ones-ratio. Part (ii) uses a stronger branching certificate to obtain a power
lower bound for predecessor counts. These conclusions do not assert a smaller
member of \(S\) for each source.

### Proposed transfer: a cover whose leaves prove (1)

Use a node to denote an exact source set, not a list of representative
trajectories. For fixed \(h\), initialize the two complete CRT classes in (2).
Each binary split must retain both lifts; each ternary split must retain all
three lifts consistent with the parent. A split may discard a child only after
an exact proof that its defining congruences and integer inequalities are
inconsistent. Record that proof and the empty child.

Close a child only with a whole-class witness of (1), or with a proved
reaches-one certificate. Store an explicit inventory of the remaining open
children. The sum of closed class densities is useful bookkeeping, but neither
a large percentage nor a limiting percentage of one closes an infinite
exceptional branch.

The same organization can accommodate different moduli and overlapping known
families, but overlaps must be resolved into a cover before a claim that every
input is handled. Canonical least-significant-digit cylinders make inclusion
and splitting exact. A finite covering code also covers compatible infinite
digit strings. That is a sufficient combinatorial cover; an arbitrary infinite
3-adic or 2-adic path, by itself, need not represent a positive integer or obey
the required ordinary size inequality.

For unbounded \(h\), a list of fixed-\(h\) searches is not a finite uniform
certificate. One needs a finite collection of parameterized states with a
proved recurrence, or a separate induction lemma transporting both membership
and merger witnesses. Such a lemma must account for the newly exposed residue
alternatives. The finite-word search remains useful for proposing those
transitions and finding counterexamples to an incorrect proposal.

### Exact two-arm progression leaf lemma

This elementary lemma specifies a checker interface. It generalizes the
existing one-arm progression extensions; it does not assert that the needed
word pairs exist for every class.

For a finite chronological parity word \(P\), write

\[
T_P(z)=\frac{3^{o_P}z+C_P}{2^p},
\qquad p=|P|,
\]

where \(o_P\) counts its ones and \(C_P\ge0\) is its formal affine constant.
Starting with \(C_\varnothing=0\), appending a zero leaves the constant
unchanged; appending a one to a length-\(j\) prefix sends it to
\(3C+2^j\). A formal affine word is not yet an actual orbit word.

**Lemma 1.** Let \(a,b,M,N\) be positive integers with

\[
a\equiv b\equiv20\pmod {27},\quad M\equiv N\equiv0\pmod {27},
\quad b<a,\quad N\le M.                                  \tag{3}
\]

Suppose \(P\) and \(Q\) are actual parity words on every member of
\(X_v=a+Mv\) and \(Y_v=b+Nv\), respectively, for \(v\ge0\). If

\[
\begin{aligned}
2^q(3^{o_P}a+C_P)&=2^p(3^{o_Q}b+C_Q),\\
2^q3^{o_P}M&=2^p3^{o_Q}N,\qquad q=|Q|,
\end{aligned}                                             \tag{4}
\]

then \(T^p(X_v)=T^q(Y_v)\) and \(0<Y_v<X_v\) with \(Y_v\in S\) for every
\(v\ge0\).

**Proof.** Equation (4) equates the constant and linear coefficients of the
two affine endpoint expressions after clearing their positive denominators.
Thus their values agree for every \(v\). Positivity and membership follow
from (3). Finally
\(X_v-Y_v=(a-b)+(M-N)v>0\). Actualness supplies the asserted orbit
interpretation. \(\square\)

The actualness premise is itself finite and exact. Track the integer constant
and slope at every step. If an intermediate value is \(A+Bv\), its specified
parity \(\epsilon\) holds for all \(v\ge0\) precisely when
\(A\equiv\epsilon\pmod2\) and \(B\equiv0\pmod2\). Apply the corresponding
even or odd affine step and continue. Starting positivity makes every actual
iterate positive. Equivalently, for a fixed shortcut word and an integer
source, terminal integrality certifies all intermediate parity guards; see
[the terminal-integrality lemma](GENERALIZED_CERTIFICATES.md#lemma-1-terminal-integrality-certifies-the-whole-word).
For the source progression, it suffices to check
\(2^p\mid3^{o_P}a+C_P\) and \(2^p\mid M\), and similarly for the target
word. These are uniform terminal-integrality conditions for every parameter
value. Checking one representative establishes only its own word; matching
two formal rational endpoint expressions alone need not establish their
integrality. Neither should be confused with terminal integrality on the
whole progression, which does suffice for actualness. The source guard (2),
or any other retained guard, must also hold on the complete progression.

Empty \(Q\) gives the existing forward-return case; empty \(P\) gives a direct
ancestor. Allowing both arms to be nonempty permits a different mechanism from
the constructor already excluded on the annulus. The sufficient inequalities
in (3) deliberately include equal slopes: a positive constant gap still proves
strict size on every lift.

For fixed \(P,Q,p,q\), all coefficients in (3)--(4) are fixed integers and the
progression constraints are integer-linear equations, inequalities, and
congruences. This is a suitable bounded SAT/SMT synthesis problem. If word
choices are encoded too, the search remains a bounded problem. A solver result
should be exported as these exact data and rechecked independently; a solver's
failure on a word bound excludes only that search template.

## 3. Method two: guarded rewriting and ranking certificates

### Inspected primary result

Yolcu, Aaronson, and Heule, *An Automated Approach to the Collatz Conjecture*,
[arXiv:2105.14697v3](https://arxiv.org/pdf/2105.14697v3), is the 49-page
version dated 31 December 2022 associated with the 2023 journal article.
Theorem 3.17 proves equivalence between termination of their mixed
binary--ternary rewriting system and Collatz convergence. Auxiliary rules
preserve positive-integer value and terminate; dynamic rules simulate the
shortcut map.

Theorem 2.15 gives relative-termination criteria using a well-founded strict
order, a compatible weak order, the required symbol monotonicity, strict
interpretations of one rule set, and weak interpretations of the other.
Sections 2.3 and 4 implement matrix-based certificates with SAT. Theorems 3.8
and 3.10 exclude particular natural-matrix approaches to the unary encoding,
not all encodings or all ranking methods. Restricted results do not prove
termination of the full Collatz system.

### Proposed transfer: rank the resolver while preserving its meaning

A useful resolver state can contain the original \(x\), a current forward
endpoint, a candidate target expression, both accumulated words, and the exact
residue/inequality guards. Administrative transitions may refine or normalize
that description. Arithmetic transitions must preserve a proved implication
from the eventual leaf witness to (1) for the **same original source**.

This distinction matters for the repeated expanding return

\[
F(z)=T_{111100}(z)=\frac{81z+65}{64},\qquad
17F(z)+65=\frac{81}{64}(17z+65).                            \tag{5}
\]

At a compatible positive integer, \(v_2(17z+65)\) decreases by six. This is
the already-proved fixed-block countdown in the report. It certifies that a
particular repeated block ends even while its ordinary values increase. It
does not control switching to another block, resetting a counter, or finding
a smaller \(S\)-target after the exit. An ordinal-valued rank does not remove
the need to prove those transitions decrease its value.

**Lemma 2 (complete guarded resolver).** Suppose a finite or finitely
presented state system has the following proved properties:

1. Its initial states cover the desired positive-integer sources, including
   every retained parameter value.
2. Every nonterminal reachable state has a successor applicable to its actual
   integer data. All retained nondeterministic choices used by the resolver
   preserve the same proof obligation; residue splits cover every alternative.
3. Every terminal state carries a valid reaches-one or smaller-\(S\) merger
   witness, with sound witness transport back to its initial source.
4. Every transition weakly decreases a rank in a well-order; designated progress
   transitions strictly decrease it. No infinite reachable path consists,
   from some point onward, solely of nonprogress transitions.

Then every initial source has a finite valid reduction certificate.

**Proof.** Follow the resolver for the actual input. By property 2 it cannot
stop at a nonterminal state. An infinite path must contain infinitely many
progress transitions by property 4. Weak decreases between them and strict
decreases at them would give an infinite descending sequence in a well-order,
which is impossible. The path therefore reaches a terminal state; property 3
supplies its valid original-source certificate. \(\square\)

For a concrete implementation, property 4 can be checked by a matrix or
lexicographic ranking witness together with termination of the remaining weak
subsystem. Merely orienting some rules strictly and the others weakly does not
prove whole-system termination. A rank on a search procedure is useful only
when its coverage, nonblocking behavior, and leaf soundness are also proved.

No resolver satisfying these hypotheses for all of (2) has been constructed.
The next mathematical obligation is a transition across the first exit that
retains the original target and has a justified decrease or a closed leaf.
This is more specific than asking a prover to discover Collatz termination
from an unguarded collection of affine identities.

The expressions \(2^{6h}\) and \(81^h\) in (5) are not automatically handled
by ordinary Presburger arithmetic when \(h\) is unbounded. A valid uniform
implementation needs a proved macro identity and induction, or an explicitly
verified symbolic representation with its own semantics. Replacing these
expressions with independent integer variables and omitting their relation
would lose the source contract.

## 4. Method three: difference inequalities for counted witnesses

### Inspected primary result

Krasikov and Lagarias, *Bounds for the 3x+1 problem using difference
inequalities*, [arXiv:math/0205002v1](https://arxiv.org/pdf/math/0205002),
Theorem 2.2, converts a feasible solution of its specific linear-program
family \(L_k^{NT}(\lambda)\), \(k\ge2\), \(1\le\lambda\le2\), into

\[
\phi_k^m(y)\ge\Delta_1c_k^m\lambda^y,\qquad
\Delta_1=(4\max_m c_k^m)^{-1},\qquad y\ge0.
\]

The functions, their positive monotone behavior, and their difference
inequalities are part of that theorem's setup. Theorem 6.1 gives, for each
fixed positive \(a\) with \(3\nmid a\), at least \(X^{0.84}\) distinct
predecessors below \(X\) once \(X\ge X_0(a)\). The threshold depends on the
target. The treatment of advanced arguments is part of the proof; arbitrary
truncation of the inequalities is not justified.

### What would make this useful here

A source-dependent witness count could be

\[
N_x(H)=\#\{y\in S:0<y<x,\ \exists p,q\le H,
                    \ T^p(x)=T^q(y)\}.                    \tag{6}
\]

A lower bound of at least one for each required \(x\), at a stated possibly
source-dependent horizon, would close the existence obligation. An ambient
predecessor growth exponent does not imply this. In particular, substituting
the moving target \(a=F^h(x)\) and the size cutoff \(X=x\) into a fixed-target
asymptotic theorem leaves its threshold and all of the \(S\)-filter unproved.

To pursue (6), first derive inequalities on a complete guarded graph from
actual disjoint integer branches. Keep \(h\), the source-size cutoff, and the
target congruence in the state; distinguish counts of paths from counts of
distinct \(y\). State boundary values and the valid domain of every shifted
argument. Only then search for a positive subsolution. Any numerical feasible
solution should be converted to exact rational or certified algebraic
inequalities, with the full recurrence and boundary proof retained.

This is a conditional research interface. No such recurrence or positive
uniform lower bound for (6) is supplied here. The near-term complete-cover
method is easier to certify because each closed leaf includes its witness.

## 5. What drift and cycle results can and cannot supply

### Relative density must survive the actual modulus

The existing long-ascent note already audits a concrete use of Inselmann's
[2024 version](https://arxiv.org/html/2402.03276v3#S2), Definition 2.6 and
Lemma 2.13. The lemma assumes an exceptional-count exponent \(D>0\); its
simultaneous translation range requires \(0<\eta<D/(2-D)\), and its new
exponent is \(D(1+\eta)-2\eta\). These quantified hypotheses cannot be
replaced with density one. No new audit of that preprint's full main theorem
is claimed here.

The following elementary calculation explains the same issue for (2). Let
\(E(X)\) count exceptions among all positive integers at most \(X\). For an
arithmetic progression of modulus \(M\) with \(X/M\) large, its relative
exceptional proportion is at most

\[
\frac{E(X)}{X/M+O(1)}.
\]

Thus \(E(X)=o(X)\) transfers to each **fixed** progression. If instead
\(E(X)\le C X^{1-D}\), the resulting bound is of order
\(CMX^{-D}\), with the denominator error retained near the first sample.
For \(M=M_h=3^{18}2^{6h+7}\), this need not become small as \(h\) grows.
In particular, a least CRT representative is not a large sample from its
progression. A zero-density exceptional set can contain an entire sufficiently
sparse sequence of such representatives.

Ordinary descent below \(x\) also does not by itself give (1): its endpoint
need not belong to \(S\). Statistical laws for free parity digits apply on
their exact finite residue-enumeration window. They do not make the future
bits of a fixed, already selected positive integer independent random choices.
The report's existing long-ascent proposition gives a sharper quantitative
obstruction for its particular deadline; it should be reused rather than
rebranded as a new limitation on every density method.

### Linear forms in logarithms require the cycle hypothesis or a replacement

Simons and de Weger, *Theoretical and computational bounds for m-cycles of the
3n+1 problem*, [author version 1.44, 31 August 2010](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf),
Sections 1.1--1.3, study periodic positive orbits with a specified number of
local minima. They combine cycle-derived upper bounds for a logarithmic
linear form with transcendence and Diophantine-approximation lower bounds.
The inspected introduction explicitly restricts the argument to periodic
orbits. This updated author version is distinct from the 2005 journal
version; no current-record numerical bound is needed here.

The elementary algebra identifies the missing input. A closed parity word
would give

\[
T_P(x)=x\quad\Longrightarrow\quad
(2^{|P|}-3^{o_P})x=C_P.                                   \tag{7}
\]

An unrestricted expanding run or a merger between different sources does not
satisfy (7). Using a cycle bound on a divergent path would require an additional
proved closing relation or a different height-controlled linear form. Excluding
specified cycles therefore does not supply the universal merger certificate.
This route remains a separate cycle tool unless that missing relation is found.

## 6. Concrete next checkpoint and success criterion

The next deliverable can be a small exact verifier and an explicit open cover,
without assuming that the search will complete:

1. Encode the two source classes (2), then import the six calibrated leaves
   using Lemma 1. Recheck their existing words and coefficient conditions;
   preserve the distinction between a guaranteed return by a clock and a
   first-return claim.
2. Permit genuine word pairs \(P,Q\). Search bounded pairs or selected macro
   templates, and export every successful whole-class witness in the form
   (3)--(4). Both target membership and its strict size belong to the checker.
3. Split unsuccessful classes exhaustively and publish the open leaves with
   exact moduli. Do not silently remove a branch because bounded search failed.
4. Seek one first-exit transition uniform in \(h\), with complete residue
   alternatives, sound word transport, and a justified rank decrease or terminal
   certificate. Check the claimed base cases and prove the induction step
   symbolically. A bounded search can suggest this lemma, but cannot replace it.

A successful fixed-\(h\) cover is a uniform theorem over the sources at that
\(h\). A successful finite inductive resolver can be uniform in \(h\). Either
would be stronger than the present selected refinements. Coverage of (2) would
still cover only this stress class; the rest of \(S\) and the sufficient-set
bridge must remain in the global proof obligation.

### Primary-source inspection ledger

| Source | Version and inspected scope | Role here |
|---|---|---|
| [Applegate--Lagarias stopping-time paper](https://arxiv.org/pdf/math/0103054) | arXiv v1, 2001; Definitions 3.1--3.3, Theorem 3.1, Section 4. | Complete certificate covers and honest semidecision scope. |
| [Yolcu--Aaronson--Heule](https://arxiv.org/pdf/2105.14697v3) | Full 49-page v3, 31 December 2022; Theorems 2.15, 3.8, 3.10, 3.17 and relevant interpretation sections. | Sound rewriting, checkable ranking witnesses, encoding-specific limits. |
| [Krasikov--Lagarias](https://arxiv.org/pdf/math/0205002) | arXiv v1, 2002; Theorems 2.2 and 6.1 and their setup. | Quantitative inverse-witness counting with explicit hypotheses. |
| [Inselmann](https://arxiv.org/html/2402.03276v3#S2) | v3, 13 August 2024; Definition 2.6 and Lemma 2.13 reread. | The already-recorded relative-density transfer requirement. |
| [Simons--de Weger](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf) | Author version 1.44, 2010; Sections 1.1--1.3. | Cycle-only scope of the logarithmic-form argument. |

The fresh search also located the [primary Terras publication record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/30/3/101028/a-stopping-time-problem-on-the-positive-integers)
and an indexed excerpt of Theorem 1.17. The full scan could not be reopened
through the available reader, so no newly audited claim depends on its exact
stopping-time conventions here. No recent unreviewed claim of a Collatz proof
is used as a dependency.

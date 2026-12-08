# Inverse languages, sufficient sets, and actual sequence certificates

Date: 8 December 2026.

## Outcome and scope

The most useful additional search method located here is Stérin's exact
regular-language description of ancestors with a **fixed number of odd
steps and any number of even steps**. For a fixed actual descendant, it
can be intersected with the conditions that the ancestor belongs to
\(S=\{x>0:x\equiv20\pmod{27}\}\) and is smaller than the original source.
This gives a complete existence test under an odd-step budget, without
an arbitrary total target-arm length cutoff.

It does not prove that some budget succeeds for every source. A second
useful method is an exact finite-graph potential certificate for all
paths in a sound abstraction. It can exclude actual divergent paths;
a surviving projected cycle cannot establish an actual positive orbit.

This note separates cited theorems, elementary deductions proved here,
and proposed implementation work. No new coverage of the remaining
annulus or proof of Collatz is claimed. Both clocks below use
\[
T(n)=\begin{cases}n/2&n\text{ even},\\(3n+1)/2&n\text{ odd}.\end{cases}
\]
A certificate for the current induction has the complete form
\[
x,y\in S,\qquad 0<y<x,\qquad T^t(x)=T^d(y),\qquad t,d\ge0.
\tag{1}
\]
Membership, size, and actual evaluation of both arms are separate
requirements.

## 1. Primary literature: precise usable statements

### M12: Monks, Monks, Monks, and Monks

**Source:** *Strongly sufficient sets and the distribution of arithmetic
sequences in the 3x+1 graph*, arXiv:1204.3904v2; Discrete Mathematics
313 (2013), 468-489.
[Version record](https://arxiv.org/abs/1204.3904v2);
[primary PDF](https://arxiv.org/pdf/1204.3904v2).

The definitions on printed p.16 and **Theorem 6.4**, pp.22-23, say that
every divergent positive orbit and every nontrivial positive cycle
meets \(20\bmod27\). They do not say every convergent orbit visits it.
**Proposition 6.5(a)**, pp.23-25, gives a sufficient criterion: after
deleting target residues and edges on no cycle, every remaining simple
cycle has odd-edge fraction strictly below \(\log2/\log3\).

**Theorem 4.1**, p.7, also bounds an admissible back-tracing vector from
a positive integer coprime to 3 into a prescribed progression. Its
vector length counts odd inverse steps, not total steps or target
size. It supplies no inequality \(y<x\).

**Use:** retain the reduction to S and compile cycle-weight tests into
exact potentials. Ordinary progression sufficiency cannot replace
the smaller-S obligation.

### M06: Kenneth M. Monks

**Source:** *The sufficiency of arithmetic progressions for the 3x+1
conjecture*, Proceedings of the American Mathematical Society 134
(2006), 2861-2872.
[Author-hosted primary preprint](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf).

**Theorem 1.1**, preprint p.2, proves sufficiency of every nonconstant
progression \(A+B\mathbb N_0\), \(A\ge0,B>0\), using its positive
members. Sufficiency means every positive integer merges with some
member. Section 3 constructs actual admissible paths.

This is a positive-integer existence theorem, not merely a congruence
solution. The progression member can be larger than the source.
Applying it to a subprogression of the annulus changes the set on
which convergence must be proved; it does not give a decreasing
reduction of an individual source.

### SW92: Jeffrey Shallit and David Wilson

**Source:** *The “3x+1” Problem and Finite Automata*, Bulletin of the EATCS
46 (1992), 182-185.
[Author-hosted primary PDF](https://cs.uwaterloo.ca/~shallit/Papers/wilson.pdf);
[author publication list](https://cs.uwaterloo.ca/~shallit/papers.html).

**Theorem 3.1**, Section 3, preprint p.3, makes the set of integers
reaching 1 with exactly \(i\) odd operations before first arrival at 1
a 2-automatic set, for each fixed \(i\ge0\). The paper initially uses
the unshortened map; the odd-operation count agrees with the shortcut
convention when inserted even operations are accounted for.

Fixed odd budgets can have exact finite automata despite unbounded
even runs. Regularity of every level does not imply regularity,
decidability, or universal coverage of the infinite union.

### S20: Tristan Stérin

**Source:** *Binary expression of ancestors in the Collatz graph*,
arXiv:1907.00775v4, 28 August 2020; Reachability Problems 2020,
LNCS 12448, 115-130.
[Version record](https://arxiv.org/abs/1907.00775v4);
[primary PDF](https://arxiv.org/pdf/1907.00775v4);
[publisher chapter](https://doi.org/10.1007/978-3-030-61739-4_8).

The introduction on p.2 defines
\(\mathcal E\operatorname{Pred}_k(z)\) using exactly k odd steps and
arbitrarily many even steps. **Theorem 1**, stated on p.3 and proved
on pp.12-13, constructs a regular expression for this language for
every fixed \(z,k\in\mathbb N\). Restricting to positive z and y gives
actual positive-integer ancestors.

The displayed construction has \(2^k3^{k(k-1)/2}\) branches and
alphabetic width \(O(2^k3^{k(k+1)/2})\). Large k is costly; existence
of a representation is not cheap search.

**Use:** add the exact residue and size filters in Section 2. The
theorem supplies neither a forward meeting point uniform in the
source nor a sufficient odd budget.

### LW13: Thijs Laarhoven and Benne de Weger

**Source:** *The Collatz conjecture and De Bruijn graphs*, Indagationes
Mathematicae 24 (2013), 971-983.
[Primary preprint](https://arxiv.org/pdf/1209.3495);
[publisher record](https://doi.org/10.1016/j.indag.2013.03.003).

**Theorem 2.1**, preprint p.3, identifies the modular Collatz graph at
modulus \(2^k\) with the binary de Bruijn graph. **Theorem 3.1**, p.4,
extends the conjugacy to the 2-adic integers.

This justifies exact finite parity coding. The infinite object is
in \(\mathbb Z_2\); it need not be an ordinary positive integer.
A graph cycle or compatible infinite word is therefore not an actual
positive-orbit existence certificate. See the
[companion parity note](PARITY_AND_SYMBOLIC_METHODS.md).

### A25: Mohammad Ansari

**Source:** *Recursive sufficiency for the Collatz conjecture and
computational verification*, Notes on Number Theory and Discrete
Mathematics 31(3) (2025), 471-480.
[Publisher's primary PDF](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf).

**Definition 1.3**, p.473, requires a smaller merging integer for
every integer outside a recursively sufficient set. **Theorem 2.1**,
pp.475-476, proves the corresponding finite-interval induction.
**Remark 2.1**, p.476, explains why ordinary progression merge
sufficiency does not give this order-sensitive conclusion.

The paper permits the smaller integer to lie anywhere in
\(\mathbb N\). Our S-restricted induction needs the smaller target
in S, or a separate transfer retaining strict size. Its sieve
claims are not imported as a cover of our annulus.

### KL03: Ilia Krasikov and Jeffrey C. Lagarias

**Source:** *Bounds for the 3x+1 Problem using Difference Inequalities*,
Acta Arithmetica 109 (2003), 237-258.
[Primary preprint](https://arxiv.org/pdf/math/0205002);
[version record](https://arxiv.org/abs/math/0205002).

**Theorem 2.2**, preprint p.5, converts feasible linear-program
solutions for the stated difference-inequality system into counting
lower bounds. **Theorem 6.1**, p.16, proves that for each fixed
positive a not divisible by 3, at least \(X^{0.84}\) positive integers
up to X reach a, once \(X\ge X_0(a)\).

These count actual ancestors and model proof-producing optimization.
They do not cover every source, impose our progression conditions,
or give an S-ancestor below a prescribed original x. The threshold
depends on a, so one cannot silently substitute a growing target
\(a=z(x)\).

This targeted search goes beyond the existing Monks sufficient-set
and Applegate-Lagarias tree references. It is not an exhaustive survey.

## 2. Complete search under a fixed odd-step budget

Fix an actual original source \(x\in S\), a nonnegative forward clock t,
and the exactly evaluated descendant \(z=T^t(x)>0\). Form
\[
\mathcal L(x,z,k)=
\mathcal E\operatorname{Pred}_k(z)
\cap\{\operatorname{bin}(y):y\equiv20\pmod{27}\}
\cap\{\operatorname{bin}(y):0<y<x\}.
\tag{2}
\]
Binary encodings here are finite canonical positive-integer words.
Normalize any leading-zero convention in an implementation.

For fixed \((x,z,k)\), (2) is an exact decidable language-emptiness
problem. The congruence filter uses a 27-state remainder automaton,
updating \(r\) to \(2r+b\bmod27\) on most-significant-first input.
The bounded positive interval is a finite regular language, or can
use a length/lexicographic comparator with the fixed binary word for x.
Finite intersection preserves regularity. These closure deductions
are elementary additions here, not further claims quoted from S20.

If (2) is nonempty, an accepted word gives a smaller S-member with
an actual arm to z using exactly k odd steps. Recover and independently
evaluate its full arm before publishing (1). If empty, (2) excludes
every such ancestor, including all placements and lengths of even
runs. This is stronger than failure under a chosen total-length cap.

Finite union over \(0\le k\le K\) is exact for an odd budget K.
Finite union over chosen actual forward clocks is exact for those
clocks. Neither proves success at some unbounded clock or budget.

The boundaries are precise:

- Emptiness at one descendant says nothing about later descendants.
- A fixed-z language is not already an automaton for varying \(z_h(r)\).
- An infinite union over k is not automatically regular.
- A smaller ancestor outside S does not pass (2).

A practical implementation could intersect size and residue filters
lazily before expanding the full expression. That is a proposed
optimization, not a proved complexity improvement. The S20 branch
count argues for a small-odd-budget pilot.

For a whole progression, compile every witness's two words into
affine maps, prove full cylinder validity and size inequalities, and
retain all complementary classes. A covering result must establish
exhaustiveness. The existing
[six progression extensions](../annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md)
illustrate the verification step, not exhaustiveness. The lead's
[generalized certificate construction](GENERALIZED_CERTIFICATES.md)
handles fixed-word compilation separately.

## 3. Exact odd-budget gate for the repeated-return class

This is an elementary necessary inequality for the proposed search,
not a result attributed to a cited paper.

Assume the positive integer x has the actual initial word
\[
W_h=(111100)^h0000011,\qquad h\ge0,
\]
and put \(z=T^{6h+7}(x)\). The inherited exact block maps are
\[
F(x)=\frac{81x+65}{64},\qquad
G(v)=\frac{9v+160}{128},\qquad z=G(F^h(x)).
\]
Consequently
\[
z=A_hx+B_h,\qquad
A_h=\frac{3^{4h+2}}{2^{6h+7}},\qquad B_h>0.
\tag{3}
\]
The actual-word hypothesis matters: arbitrary future parity letters
are not asserted to belong to a fixed x.

### Proposition: odd budget versus forward delay

Suppose \(0<y<x\) is an integer, \(\sigma,d\ge0\), and
\[
T^d(y)=T^\sigma(z).
\]
If k counts odd inputs on this actual d-step arm from y, then
\[
\boxed{2^\sigma(3/2)^k>A_h,}
\tag{4}
\]
or, using integers only,
\[
\boxed{2^{\sigma+6h+7}3^k>2^k3^{4h+2}.}
\tag{5}
\]
Membership of y in S is not needed for this necessary bound.

**Proof.** For odd n, \(T(n)+1=\tfrac32(n+1)\). For even
\(n>0\), \(T(n)+1\le n+1\). Thus
\[
T^d(y)+1\le(3/2)^k(y+1)\le(3/2)^k x,
\]
where integrality and \(y<x\) give the last inequality.
Every step also satisfies \(T(n)\ge n/2\), so
\[
T^\sigma(z)+1>z/2^\sigma>A_hx/2^\sigma.
\]
Combining these bounds proves (4), hence (5). QED.

For an immediate meeting at z, exact comparisons give:

| Repetitions h | Necessary odd count at \(\sigma=0\) |
|---:|---:|
| 15 | \(k\ge3\) |
| 16 | \(k\ge3\) |
| 53 | \(k\ge25\) |

These are necessary thresholds, not successful budgets. Fixed K
together with a fixed bound on \(\sigma\) cannot cover unbounded h,
even with arbitrarily many target-arm even steps. If \(\sigma\)
grows, (4) only gives the displayed tradeoff; it does **not** force
k to grow in that case. The earlier total-arm-length lower bound
alone would not justify this odd-specific conclusion.

### Exact source information at the post-exit node

The lead's normalization supplies a useful input to either an
ancestor language or a modular graph. On the exact annulus
\[
x=20+3^{17}u,\qquad u>0,\quad3\nmid u,
\]
the actual repeated block implies
\[
q=\frac{17x+65}{64^h}\in\mathbb N,\qquad v_3(q)=4,
\]
since \(17x+65=405+17\cdot3^{17}u\). Write \(q=81r\),
with \(3\nmid r\). Then
\[
x=\frac{81\cdot64^h r-65}{17},\qquad
z=\frac{3^{4h+6}r+2135}{2176},\qquad
v_3(2176z-2135)=4h+6.
\tag{6}
\]
The original target x, the binary-word and integrality conditions,
and the exact annulus remain part of the input. Formula (6) does
not license arbitrary free choices of r.

For any fixed s with \(s\le4h+6\),
\[
z\equiv2135\cdot2176^{-1}\pmod{3^s}.
\tag{7}
\]
Here \(3\nmid2176\), so the inverse is legitimate. This is a
necessary residue condition, not a source-complete replacement
for (6). It gives a common post-exit residue only in the stated
precision range.

## 4. Exact graph certificates and their limits

### 4.1 Sound abstraction and strongly connected components

A parity-labelled modular graph has an edge \(a\to b\) labelled
\(\epsilon\in\{0,1\}\) when a source with that residue and parity
can take the corresponding branch to b. Every actual trajectory
projects to a path. An infinite projected path need not lift to
an ordinary positive integer.

For a new residual graph, state the source conditions, abstraction
map, and stopping condition. Remove a state or edge only if it is
outside the actual reachable set, cannot occur in the relevant
infinite tail, or has a valid stopping certificate on its entire
domain. A successful sample or free parity choice proves none of
these conditions.

The directed acyclic graph of strongly connected components implies
that any infinite path eventually stays in one component. Edges
on no directed cycle can be omitted for this eventual-tail question.
Integer realizability remains a separate question.

### 4.2 Integer potentials replace floating-point cycle tests

Let G be a finite graph containing the actual eventual tails at issue.
Suppose \(p\ge0,q>0\) are integers with \(3^p<2^q\), and a rational
function f on its vertices satisfies on every parity-labelled edge
\[
q\epsilon-p\le f(a)-f(b).
\tag{8}
\]
Set \(C=\max f-\min f\). Every length-L path with o odd edges obeys
\[
qo-pL\le C,\qquad
\frac{3^o}{2^L}\le
3^{C/q}\left(\frac{3^{p/q}}2\right)^L.
\tag{9}
\]
This follows by telescoping. Conversely, if all cycle sums of
\(q\epsilon-p\) are nonpositive, take f at each vertex to be the
maximum weight of a path beginning there, including the empty path.
Removing nonpositive cycles bounds that maximum by a simple path;
extending by an edge proves (8). Thus a rational cycle-mean threshold
admits a finite exact potential certificate.

Retaining the additive term in the actual Collatz map is essential.
Put \(D=3^{C/q}\) and \(\lambda=3^{p/q}/2<1\). Apply (9) to every
suffix of an actual trajectory. Each odd step contributes \(1/2\)
before the following multipliers, so
\[
n_L\le D\lambda^L n_0+
\frac{D}{2}\sum_{j=0}^{L-1}\lambda^j
\le D\lambda^L n_0+\frac{D}{2(1-\lambda)}.
\tag{10}
\]
An actual trajectory remaining in G is eventually bounded and
cannot be divergent. Excluding all nontrivial positive cycles
requires an additional cycle argument or an exact check of the
resulting finite range.

Failure to find f, or a cycle with excessive graph weight, does
not prove a divergent positive orbit. It can identify a weak
abstraction or an obstruction to this particular potential.

### 4.3 Modulo 27: a necessary ordinary-integer filter

The frozen
[sufficient-set proof](../sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md)
already contains an exact potential reconstruction. The fresh check
exposes an important implementation boundary:

1. Delete residue 20 from the unit graph modulo 27 and prune only
   edges outside cycles. This leaves **13 vertices and 20 edges**,
   including the odd self-loop at 26.
2. A positive orbit at 26 avoiding 20 would have to remain odd forever.
   Its even exit goes to 13, and either branch from 13 goes to 20.
   An infinite odd run would require \(2^j\mid n+1\) for every j,
   impossible for positive integer n.
3. After this actual-integer exclusion, the recurrent graph has
   12 vertices and 19 edges. The potential below verifies
   \(2\epsilon-1\le f(a)-f(b)\) on every edge.

| f | Residues |
|---:|---|
| 2 | \(1,7,19,25\) |
| 1 | \(2,11,14,23\) |
| 0 | \(4,8,17,22\) |

This reconstructs an existing result; it is not new coverage.
Proposition 6.5(a)'s raw cycle test does not pass with the 26-loop
present. The ordinary-integer exclusion must remain explicit.

### 4.4 The concrete residual graph experiment

Seed a post-exit abstraction from the full conditions (6), not a
freely chosen terminal residue. Keep enough binary information for
each transition to contain all compatible actual inputs. Mark a
cell successful only with a smaller-S certificate for the whole cell.

Try (8) on the remaining recurrent components. If it fails, identify
the exact obstructing cycles, test ordinary-integer realizability,
and refine source-dependent conditions. The repeated \(111100\)
branch has multiplier \(81/64>1\); silently deleting it to obtain
a height-decreasing potential is invalid.

Ordinary S-hitting is insufficient for (1): there may be many
larger S-returns. A smaller-S graph argument must also preserve
a sound relation to the original x, or prove another well-founded
reduction. A residue graph alone forgets that order.

## 5. Proposed next experiment and success criteria

Use the six recorded least sources at \(h=15,16,53\), with both
annulus units, as reproducibility controls, not a coverage claim.

1. At the actual post-exit node, use (5) to choose the first possible
   odd budget. At \(h=15,16\), k=3 gives a small pilot. At h=53,
   the immediate lower bound k=25 warns against expanding the
   full expression indiscriminately.
2. Permit specified extra actual forward steps \(\sigma\), update
   the threshold, and intersect with S and \(y<x\). Record empty
   and nonempty results per fixed input, clock, and budget.
3. Recover both words of a witness. Compile exact progression
   validity and size conditions, recording the covered refinements.
4. Preserve all complementary classes. Uniformity in h requires
   an exhaustive parameterized cover or a genuinely decreasing
   transition on the remainder. A rising success percentage
   cannot replace that proof.

No automaton or new ancestor search was implemented for this
literature task. The fixed-input decision specification is complete;
its parametric coverage stage remains an explicit obligation.

The companion parity note treats the quantifier boundary in detail.
In this very stress family, every finite number of repetitions has
positive representatives in each annulus unit class, while infinite
repetition would force \(17x+65=0\). Its compatible 2-adic value
\(-65/17\) is not a positive integer. Existence for every finite
prefix cannot be promoted to a single positive infinite realization.

## 6. Reading and verification record

Sources are primary papers, author-hosted copies, and publisher
records. Search aggregators located documents but supply no theorem
used here.

For M12, the arXiv record identifies v2 as revised on 20 April 2012.
The retained 35-page PDF has SHA-256
84f8274c630c73d0886b5352dfcd261a6f9d027a9d474ab0e422234e17a78d8a.
Its cover prints 27 November 2024; this printed date is distinct
from the version-history date. Printed pages 16, 22, and 23 were
directly viewed as local rendered images in this task.

Other theorem statements and definitions were read from primary
documents' extracted text at the locators above. Web screenshot
requests for S20 and SW92 produced placeholders, not usable images,
so they are not counted as visual inspections.

Fresh exact arithmetic reconstructed the 13-node raw recurrent graph,
the 26-loop, and the filtered 12-node/19-edge graph, checking every
potential inequality. The six existing calibration inputs also
verified (3), (6), and the threshold values in the table. These
small controls check transcription; the ordinary proofs above
establish the uniform deductions. No historical test suite, Lean
proof, full trajectory to one, or external peer review was replayed.

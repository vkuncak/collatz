# 7. Symbolic trajectories, rational generators, and termination certificates

The project's symbolic and ordinal work serves two purposes. It gives exact languages in which a finite trajectory or merger can be certified, and it identifies what a proposed global termination argument would have to prove. These are different achievements. A total constructor may return a coverage gap; a total rational generator may miss a requested integer; an exact ordinal rank may describe a deliberately enlarged call graph rather than a Collatz orbit.

Throughout this chapter $T$ is the shortcut map. Its extension to rationals with odd denominator uses numerator parity after reduction. A finite actual path from a positive integer stays among positive integers. The unrestricted extension to $\mathbb Z_2$ is used only where stated.

## 7.1. Finite words and infinite positive-integer trajectories

Let $w=(w_0,w_1,\ldots)$ be an infinite binary word. For every integer $k\ge1$, its prefix $(w_0,\ldots,w_{k-1})$ has exactly one source residue modulo $2^k$; denote the least nonnegative representative by $r_k\in\{0,\ldots,2^k-1\}$. Compatibility gives

$$
r_{k+1}=r_k\quad\hbox{or}\quad r_k+2^k.
$$

**Theorem R1 — the ordinary-integer realization criterion.** A compatible infinite parity word is the parity sequence of a positive ordinary integer if and only if its least source residues $r_k$ are bounded and eventually stabilize at a positive integer. Existence of positive representatives for every finite prefix does not imply this condition.

**Proof.** The displayed recurrence makes $r_k$ nondecreasing. A bounded nondecreasing integer sequence stabilizes, say at $n$. Every prefix then has source residue $n$, so uniqueness of finite parity coding makes the word the actual parity sequence of $n$. Conversely, if $n>0$ realizes the word, then $r_k=n$ whenever $2^k>n$. Stabilization at zero represents zero, which is excluded. $\square$

The $2$-adic interpretation packages all compatible prefixes into a point, regardless of ordinary size. With odd positions $d_0<d_1<\cdots$,

$$
Q(x)=\sum_{j\ge0}(T^j(x)\bmod2)2^j,
\qquad
\Phi\left(\sum_i2^{d_i}\right)=-\sum_i\frac{2^{d_i}}{3^{i+1}}.
$$

These are inverse isometries on $\mathbb Z_2$, and $Q\circ T$ is binary shift composed with $Q$. The sums converge $2$-adically. A compactness argument produces such a point, not necessarily a positive integer. See [Bernstein–Lagarias, Section 1](https://websites.umich.edu/lagarias/doc/bernstein.pdf) and the project's elementary [background_dyadic.tex](../research_report/sections/background_dyadic.tex).

For example, $P=111100$ acts by $(81x+65)/64$. The first $h$ copies occur exactly when $2^{6h}\mid17x+65$. Each finite condition has infinitely many positive solutions, including solutions in either prescribed ternary annulus by CRT. Infinite repetition would require $17x+65=0$, selecting $x=-65/17$. This is not a positive integer. Conversely, appending an exit changes the problem: exclusion of infinite repetition does not establish convergence after that exit.

A finite residual cover can prove all positive inputs covered. It is also legitimate to leave infinite branches and prove that none satisfies R1. One must prove that exclusion for **every** unresolved branch. A finite automaton with branching generally admits nonperiodic paths; finding a cycle in it does not classify all paths or prove integer realizability.

## 7.2. Rational codes and eventual periodicity

An element of $\mathbb Z_2$ is rational with odd denominator exactly when its binary expansion is eventually periodic. Conjugacy therefore gives

$$
Q(x)\in\mathbb Q\cap\mathbb Z_2
\quad\Longleftrightarrow\quad
(T^j(x))_{j\ge0}\text{ is eventually periodic}.
$$

The converse assertion “rational seed $x$ implies rational code $Q(x)$” is not established in general. It is the classical periodicity problem, and even eventual periodicity of every positive integer orbit would still require exclusion of nontrivial positive cycles.

For positive integers there is a sharper exact criterion:

$$
T^t(n)=1\text{ for some }t
\quad\Longleftrightarrow\quad
3Q(n)\in\mathbb Z
\quad\Longleftrightarrow\quad
Q(n)\text{ has reduced denominator }3.
\tag{7.1}
$$

Here $\mathbb Z$ means ordinary integers. Membership in $\mathbb Z_2$ is automatic and gives no conclusion.

To check (7.1), the orbit of $1$ has code $-1/3$. A finite prefix followed by that orbit gives $Q(n)=P-2^t/3$, with denominator exactly three. Conversely, shifting a code $a/3$ updates its integer numerator to $a/2$ if even and $(a-3)/2$ if odd. Every numerator eventually enters $\{-3,-2,-1,0\}$, whose inverse-conjugacy images are $\{-1,2,1,0\}$. A positive integer orbit cannot enter $-1$ or $0$, so it reaches $1$. This proof also makes the denominator condition effective once an ordinary rational code has been supplied; it does not calculate that code for an arbitrary starting integer.

### A factor-complexity interface

Let $p_w(n)$ count the distinct length-$n$ factors in a parity word. The report proves the following rational-height restriction.

**Theorem R2 — complexity required of a nonperiodic rational seed.** If the seed of a non-eventually-periodic parity word is $A/B$, with $B>0$ odd, then

$$
p_w(n)>\frac{n-\log_2(|A|+B)}{\log_2(3/2)},\qquad
\liminf_{n\to\infty}\frac{p_w(n)}n\ge\frac{\log2}{\log(3/2)}.
\tag{7.2}
$$

**Proof.** An eventually periodic word $UV^\infty$, with $|U|=u$, $|V|=p$, has rational seed $Z/D$ with $\max(|Z|,|D|)<3^{u+p}$. If it agrees with $A/B$ through $q$ parity bits, isometry gives $2^q\mid AD-BZ$ in the ordinary integer sense. Unless the seeds agree, therefore

$$
2^q<(|A|+B)3^{u+p}.
$$

Among factors starting at $0,\ldots,p_w(n)$ two coincide at $i<j\le p_w(n)$. Repeating the block between them gives agreement for $j+n$ bits, including when the factors overlap. Equality of seeds would make the whole word eventually periodic, contrary to the hypothesis. Thus $2^{j+n}<(|A|+B)3^j$, which yields (7.2). $\square$

In particular, a Sturmian word, with complexity $n+1$, cannot have a rational seed. The report also converts an appropriately low-complexity **actual finite Mersenne tail** into descent. That statement retains a genuine periodic equality alternative and a separate bound on possible positive cycles. It does not prove that arbitrary bad tails have low complexity. Chapter 5 develops the rational-height, substitution and Padé interfaces; the complete source is [rational_tails.tex](../research_report/sections/rational_tails.tex).

## 7.3. A total rational generator is not a total inverse solver

Let $\mathcal B=\{b>0:3\nmid b\}$ and define

$$
G(1)=1,\qquad
G(b)=2G(b/2)\quad(b\text{ even}),
$$

$$
G(b)=\frac{2G((b+3)/2)-1}{3}\quad(b>1\text{ odd}).
\tag{7.3}
$$

**Theorem R3 — exact generator soundness and coverage equivalence.** The recursion defines a total $G:\mathcal B\to\mathbb Z[1/3]$. Every output follows a finite actual rational trajectory to one. A positive integer $n$ occurs as an output if and only if its Collatz orbit reaches one.

**Proof.** Both child indices lie in $\mathcal B$ and are smaller: an odd index other than one is at least five. Ordinary induction on $b$ proves totality. If $y=u/v$ with odd $v$, the constructors $2y$ and $(2y-1)/3$ have respectively even and odd reduced numerators, and their legitimate $T$-steps return $y$. This gives the finite trajectory to one.

Conversely, take a supplied positive integer trajectory ending at its first visit to one. Assign index one there and reconstruct backwards: an even predecessor gets index $2b$, and an odd predecessor gets index $2b-3$. In the latter case the child value exceeds two, excluding child indices one and two; hence the new index is positive. Both constructions preserve nondivisibility by three and satisfy (7.3). This constructs an index for every already terminating integer. $\square$

For example, the decreasing index path $23,13,8,4,2,1$ generates $3,5,8,4,2,1$. Outputs can also be nonintegral or negative. In fact $G(b)=\Phi(-b/3)$, so $G$ is injective. The unique index of a terminating positive integer is $-3Q(n)$. Finding such an index for **every** requested $n$ remains equivalent to Collatz; enumerating indices only semidecides membership in the terminating basin.

The report quantifies the enumeration cost. Exact depth-$h$ index levels, for $h\ge2$, contain $2^{h-2}$ elements, whereas their integer outputs are sparse. An independently checked depth-eight inverse table gives

$$
\#\{b\le B:G(b)\in\mathbb Z\}<3B^{\log_2(26)/8}.
$$

A stronger asymptotic benchmark follows from published inverse-tree counts. These restrict exhaustive index cutoffs, not every targeted inversion algorithm. See [rational_coverage.tex](../research_report/sections/rational_coverage.tex) and [the inverse-tree literature audit](../research_directions/tree-approximation-plan/LITERATURE.md).

**Theorem R4 — denominator clearing has an independent natural rank.** Every positive element of $\mathbb Z[1/3]$ reaches a positive integer under rational $T$.

**Proof.** Represent it by $(a,m)$ meaning $a/3^m$, without requiring lowest terms. While $m>0$, the representation updates are

$$
(a,m)\mapsto(a/2,m)\quad(a\text{ even}),\qquad
(a,m)\mapsto((a+3^{m-1})/2,m-1)\quad(a\text{ odd}).
$$

The positive integer $W=a+3^m$ strictly decreases: the even drop is $a/2$, and the odd new rank equals $W/2$. Thus the stage reaches $m=0$. $\square$

This proves only denominator clearing. It leaves the ensuing integer orbit. Extending the claim to every odd denominator would be false: $1/5,4/5,2/5$ is a rational cycle.

### Finite tree approximants

Fix a positive integer $N$. For each integer $k\ge1$, let $P_k(N)$ denote the integer encoded by the first $k$ actual parity bits of $N$, using the parity-coding convention of this section, and define

$$
b_k(N)=\min\{b\in\mathbb Z_{>0}:3\nmid b,\ b\equiv-3P_k(N)\pmod{2^k}\},\qquad
g_k(N)=G(b_k(N)).
$$

These are computable from finite data whether or not $N$ is known to terminate. The admissible index sets are nested, so $b_k$ is nondecreasing. Isometry gives $g_k\equiv N\pmod{2^k}$. A bounded sequence $b_k$ stabilizes and forces $N=G(b)$; conversely a generator index of $N$ bounds every $b_k$. Hence

$$
\sup_k b_k(N)<\infty\quad\Longleftrightarrow\quad N\text{ reaches }1.
$$

These are best approximants for the chosen index order, not necessarily for ordinary rational height. Their terminal anchors are among $1,2,4$. Once $2^k\ge N$, integrality of $g_k$ is already equivalent to reaching one by time $k$. The approximation construction therefore calibrates the missing coverage question rather than weakening it. See [TREE_APPROXIMATION.md](../research_directions/tree-approximation-plan/TREE_APPROXIMATION.md).

## 7.4. Expanding blocks can have exact countdowns

For a nonempty word $P$, suppose

$$
F_P(n)=\frac{An+\beta}{d},\qquad A=3^s>d=2^k,
\qquad E_P(n)=(A-d)n+\beta.
$$

**Theorem R5 — exact local countdown and common-center switching.** The number of consecutive complete actual copies of $P$ from a positive input is

$$
\left\lfloor\frac{v_2(E_P(n))}{k}\right\rfloor.
$$

More generally, any dictionary of expanding blocks sharing a common affine fixed point has a common natural-valued countdown; arbitrary compatible switching among its blocks takes at most its initial value in shortcut steps.

**Proof.** The parity cylinder is exactly $d\mid An+\beta$, equivalently $d\mid E_P(n)$. Direct substitution gives

$$
E_P(F_P(n))=\frac A dE_P(n),
$$

so each compatible copy lowers its valuation by exactly $k$. This proves the exact count. For two blocks write $\delta_P=A_P-d_P$. Sharing a fixed point means $\delta_P\beta_Q-\delta_Q\beta_P=0$, hence $\delta_PE_Q=\delta_QE_P$. The deltas are odd, so the defect valuations agree. Every applied block lowers this common value by its positive length. $\square$

The conclusion is exhaustion of that dictionary, not arrival at one. For example, the common-center dictionary $\{1,11,111\}$ can consume an initial odd run and stop at $3^h-1$, much larger than its start $2^h-1$.

Changing centers is the obstruction. Put $K_{PQ}=\delta_P\beta_Q-\delta_Q\beta_P$. Then

$$
\delta_PE_Q(n)=\delta_QE_P(n)+K_{PQ}.
$$

Off the equality $v_2(E_P(n))=v_2(K_{PQ})$, the new valuation is their minimum. At equality, cancellation can reset it arbitrarily high. For prefix-free block dictionaries every maximal switch to a different block can occur only at such a resonance. The incoming complete valuation vector can be fixed while the outgoing countdown grows without bound.

There are even exact feature collisions. For the dictionary $[110,101,011,111]$,

$$
4331\xrightarrow{110}4873\xrightarrow{101}5483
$$

has valuation vector $(4,1,0,2)$ at both endpoints, both with bit length 13 and residue 43 modulo 64. A function of those features cannot strictly decrease along the entire segment, whatever ordinal values it takes. Sources: [switching_barriers](../collatz_ordinal/switching_barriers/REPORT.md) and [switching_geometry](../collatz_ordinal/switching_geometry/RESULTS.md).

## 7.5. Two broad barriers to simple one-step ranks

**Theorem R6 — finite polynomial-valuation features cannot rank every step.** Fix finitely many nonzero integer polynomials and a dyadic modulus. There are $1<n<m$ joined by a nonempty actual shortcut segment avoiding one, with the same bit length, the same residue modulo that modulus, and equal $2$-adic valuations of every listed polynomial at the two endpoints. All those polynomial values are nonzero. Therefore no function of those features strictly decreases on every nonterminal shortcut step, even into an arbitrary well-order.

**Proof outline of the inherited constructive theorem.** Take expanding blocks $1^h0^{k_h-h}$, where $k_h=\lfloor h\log_2 3\rfloor$. Their slopes lie between one and two and their rational fixed points are distinct. Choose a fixed point at which none of the finitely many polynomials vanishes; only the total polynomial degree bounds the excluded choices. Force the source sufficiently close to this point modulo a large power of two. Polynomial valuations then equal their nonzero fixed-point numerator valuations at both endpoints. The same congruence preserves the prescribed residue. Finally choose a sufficiently large member of that congruence class near the bottom of a dyadic size interval; slope less than two ensures that both endpoints have the same bit length. This is a finite effective construction, not an assumption about a hypothetical trajectory. Full bounds and proof are in [rewriting_barriers.tex](../research_report/sections/rewriting_barriers.tex).

This excludes a fixed feature language for strict one-step descent. It leaves history, the original target, unbounded families of counters, and selected checkpoints available.

**Theorem R7 — a finite residue-dependent tuple of rational functions cannot rank every step.** Fix a modulus $M$ and a finite tuple of real rational functions on each residue class modulo $M$. The resulting tuple cannot strictly decrease lexicographically on every nonterminal shortcut step. The same holds for the fully accelerated odd map.

**Proof.** Put $L=2M=2^e q$, with $q$ odd and $e\ge1$. Arbitrarily large pairs

$$
n_+=2Lt-1,\qquad m_+=3Lt-1
$$

are odd, both $-1\pmod M$, and joined by one increasing step of either map.

For a decreasing path choose $a=e$ and $b$ such that $2^b\equiv1\pmod q$ and $2^{a+b}>3^a$. CRT gives arbitrarily large positive odd $u$ with

$$
u\equiv0\pmod q,\qquad3^a u\equiv1-2^b\pmod{2^{b+e}}.
$$

Then $n_-=2^a u-1$ and $m_-=(3^a u-1)/2^b$ are both odd and $-1\pmod M$. The exact word is $1^a0^b$, and $m_-<n_-$ for sufficiently large $u$. The whole path stays above one; for the accelerated odd map it takes $a$ steps.

A nonconstant rational function is eventually strictly monotone, since its derivative has fixed sign beyond finitely many roots and poles. On residue $-1$, take the first nonconstant coordinate. If increasing, the expanding pair contradicts strict lexicographic decrease; if decreasing, the contracting path does. Earlier coordinates are constant at both endpoints. If all coordinates are constant, either pair gives equal endpoint tuples. $\square$

The functions need not take ordinal values for this obstruction: even ordinary lexicographic numerical decrease is impossible. The result does not exclude more complicated ranks or ranks restricted to a suitable guarded checkpoint system. See [rational_rank_obstruction.tex](../research_report/sections/rational_rank_obstruction.tex).

## 7.6. Mixed-base rewriting: exact semantics and the surviving obligation

The mixed-base encoding uses symbols representing $f(x)=2x$, $t(x)=2x+1$, and $j(x)=3x+j$ for $j=0,1,2$, applied from the seed one. Administrative rules change the representation without changing the decoded integer. The terminal rules $fR\to R$ and $tR\to2R$ implement the even and odd shortcut branches. This is an exact termination reformulation developed from [Yolcu–Aaronson–Heule](https://arxiv.org/pdf/2105.14697), not a new arithmetic termination theorem.

The report constructs an exact administrative normalization cost $A(w)$: sum the binary lengths of the decoded prefixes before ternary symbols. Administrative steps lower it by one. Adding $v_2(N(w))$ also handles the even dynamic rule. The odd rule can increase this cost; its increase is explicitly computed rather than hidden in the encoding.

An administrative-invariant rank factors through the decoded integer, because every word normalizes to the same canonical binary representation. More generally, any well-ordered rank weakly decreasing on administrative steps and strictly decreasing on dynamic steps restricts, on canonical words, to a rank $\rho(Tn)<\rho(n)$. Conversely, an arithmetic rank $\rho$ lifts to

$$
\omega\cdot\rho(N(w))+A(w),
$$

where finite normalization work is subordinate to the arithmetic decrease. This identifies the missing obligation precisely. Introducing representation changes does not remove the need to control the actual dynamic step. The exact administrative-cost theorem and feature barriers are ordinary proofs with executable checks in [rewriting_barriers.tex](../research_report/sections/rewriting_barriers.tex).

## 7.7. Certificate hierarchies: termination with an explicit gap outcome

The historical selectors are total procedures returning one of: terminal input, a checked first-descent certificate, or an explicit gap. Their independently total and sound base already certifies every even input above one, and every input congruent to one modulo four. It also contains the recorded odd-run, pumped, phase-pullback and fixed suffix families. The frozen base catalog matters: silently adding a later family would invalidate claims about minimum successful tiers. The theorem below uses its independent totality, soundness and even-input coverage; the strict-tier examples additionally use its exact frozen contents.

At a higher tier, retain the original target $N$. Extract one actual maximal odd run and following even run. If it has not crossed $N$, request a lower-tier certificate at its endpoint $y\ge N$. Replay that **supplied finite word**, clipping at the first crossing of $N$. If it does not close the target, its endpoint satisfies $N\le z<y$, so the drain continues from a smaller checkpoint. The target does not change to $y$.

**Theorem R8 — independent totality and witness-relative completeness.** Every fixed-tier selector in this hierarchy terminates. Successful outputs are sound original-target descent certificates. If an input has a descent witness of at most $t$ shortcut steps, some tier at most $t$ succeeds. Consequently the union of tier acceptance sets is exactly the first-descent set.

**Proof.** Induct on the tier. All lower-tier calls terminate; each same-tier drain continuation decreases the positive checkpoint, and every replay has a supplied finite length. This proves totality, even when a gap is returned. Actual word composition and comparison with the retained target prove soundness.

For completeness, induct on the available witness length. The initial phase either crosses the target, or consumes a positive part of the known witness and leaves a shorter descent witness from its endpoint. The induction hypothesis supplies a lower-tier source. That source follows the same deterministic orbit: if it spans the original crossing, clipping detects it; otherwise the remaining known witness becomes shorter. No lower-tier gap can occur along this finite construction, and the independently terminating drain closes the target. $\square$

The union equality does not make an increasing-tier search total: a universal successful tier bound is still missing. The frozen hierarchy has strict finite tiers, witnessed by explicitly terminating cylinders beginning $(110)^t1^h0(10)^{2h}$ with the source's stated bounds on $h$. Strictness says each finite tier misses some **terminating** inputs, not that one input misses all tiers. See [selectors.tex](../research_report/sections/selectors.tex).

### What the ordinal call ranks measure

For resolver states $R_r(n)$ and drain states $D_{r+1}(N,y)$, the abstraction permits lower-tier calls and continuation to smaller $y$. If setup may reset to **any** positive $y$, its intrinsic ranks are

$$
\rho(R_r(n))=\omega r,\qquad \rho(D_{r+1}(N,y))=\omega r+y,
$$

with global height $\omega^2$. Unbounded branching at a reset causes the limit ordinal. With the setup restriction $y\le N^2$, exact natural ranks instead are

$$
H(R_0(n))=0,\quad H(R_r(n))=n^{2^r}+2r-1\ (r\ge1),
\quad H(D_{r+1}(N,y))=y^{2^r}+2r.
$$

Every edge decreases the displayed rank, and choosing maximal resets and unit continuations attains these path lengths. The actual maximal odd/even phase endpoint was subsequently proved to satisfy $0<y<n^2$. Thus its dependency interface fits the natural-ranked abstraction. This is not a bound on Collatz stopping time or a guarantee of selector acceptance.

Likewise, on the already terminating stopped Collatz basin, intrinsic rank is the finite first-hit time and global height is $\omega$. Artificial finite multiset copying can produce an $\omega^\omega$ choice root; this measures the added copying relation. It is not a proof-theoretic lower bound for Collatz. Sources: [call_ranks.tex](../research_report/sections/call_ranks.tex), [ordinal_calibration.tex](../research_report/sections/ordinal_calibration.tex), and [formal cycle 10](../collatz_ordinal/formal_cycle10/FORMAL_RESULTS_CYCLE10.md).

## 7.8. The complete guarded resolver theorem

Chapter 4 gives the sufficient-set merger contract. The general termination implication must also account for transitions that merely refine a description.

**Theorem R9 — complete guarded resolution with weak and strict progress.** Consider a state system for certificate construction. Assume:

1. Initial states represent every source in the claimed domain, including every retained parameter value.
2. Every reachable nonterminal state has an applicable successor. All allowed successors preserve the original proof obligation. Any unresolved alternatives remain part of the successor's obligation.
3. Every terminal state has a valid certificate, and every transition has a proved transport rule taking a successor certificate back to its predecessor's obligation.
4. A rank into a well-order weakly decreases on every transition and strictly decreases on designated progress transitions.
5. The subsystem of nonprogress transitions has no infinite path from a reachable state.

Here a transition is unary at the level of proof obligations: a certificate for the whole successor obligation proves the whole predecessor obligation. If a state represents a union of residue classes, choosing one class does not satisfy this hypothesis. A finite exhaustive case split may be encoded by a successor that retains the conjunction of all child obligations. Alternatively it needs a separate well-founded proof-tree argument discharging every child; a single path does not prove the union.

Then every initial source has a finite valid certificate.

**Proof.** Follow applicable transitions from an initial state, using the resolver's policy. A finite execution cannot stop at a nonterminal state by assumption 2. If it were infinite, assumption 5 implies infinitely many progress transitions: otherwise the tail after the last one would be an infinite nonprogress path. Along the progress subsequence, weak decreases between strict decreases produce an infinite strictly descending sequence in the well-order, which is impossible. The path therefore ends at a terminal state. Its certificate transports backwards along the finite path by assumption 3, proving the original obligation. Assumption 1 gives the claimed domain-wide conclusion. $\square$

It is not enough to orient some transitions strictly and the others weakly. An infinite weak-only loop defeats termination. It is not enough to terminate while returning a gap, either. For the Collatz application, leaves must reach a proved convergent base or supply a genuinely smaller obligation inside the justified induction domain. A formal affine identity without its parity, integrality, positivity, target-membership and size guards is not such a leaf.

The source-preserving state should retain the original input, current endpoint, accumulated words, candidate target and exact guards. Parameters such as $64^h$ and $81^h$ cannot be replaced by unrelated variables in an arithmetic solver. A uniform macro transition needs a proved identity and an induction preserving those relations. The current repository supplies the fixed-word compiler and several guarded components; it has not constructed a complete resolver for every source in the residual annulus, let alone all sufficient-set members. See [DRIFT_AND_CERTIFICATE_METHODS.md](../research_directions/sequence-existence-literature-2026-12-08/DRIFT_AND_CERTIFICATE_METHODS.md).

## 7.9. What has been checked, and what remains a theorem obligation

The project has several distinct verification layers:

| Layer | Established role | Boundary |
|---|---|---|
| Ordinary mathematical proofs | Infinite-family certificates, local countdowns, rank obstructions, generator image and density theorems | Each theorem retains its stated hypotheses and coverage domain |
| Exact executable checkers | Replay words, check integer identities, guards, finite tables and stored certificates | Finite success does not establish an unproved universal coverage claim |
| Internal Lean developments | First-descent/termination equivalences, basin and checkpoint interfaces, affine transport, call ranks, actual phase guards and quadratic reset bounds | These implications do not discharge universal first descent or selector success |
| Receipts, hashes and build logs | Identify files, versions, execution results and preservation scope | A receipt is provenance, not a mathematical proof |

The historical internal Lean work is carried out in the set-coded universe of the pinned `jech-formal` development, with explicit `[ConLeche.SetTheory V]` hypotheses and its documented bootstrap assumptions. The audit records report no added `sorry` or new axioms in those modules; the usual reported kernel dependencies include `propext`, `Classical.choice`, and `Quot.sound`. The representation audit is not a consistency or conservativity theorem for the ambient set theory. The phase interface does not implement every concrete selector choice, clipping policy or coverage decision. See the initial [FORMAL_RESULTS.md](../collatz_ordinal/formal/FORMAL_RESULTS.md), subsequent cycle reports, and their individual receipts.

The independent [Lean 4.37 project](../lean/README.md) uses natural numbers in the standard library. It proves the bounded first-hit search, cycle sufficiency and the executable first-return correspondence of S30. The rank decreases up to the next stop. It can grow again after a return, so the search does not prove global termination.

The next symbolic research milestone is consequently specific: exhibit a complete residual transition system and prove either its well-founded progress under R9, or that every unresolved infinite branch fails ordinary positive-integer realization under R1. Existing one-block countdowns, low-complexity exclusions and finite language decisions are useful components. A new argument must connect them to all actual surviving sources and account for changes of block, counter resets and target transport.

## 7.10. When a longer window cannot help

A tempting Cantor normal form assigns powers of $\omega$ to digit patterns and uses their counts as coefficients. Longer windows retain more order. Could some fixed length suffice?

**Theorem R10 (equal profiles across growth).** Fix a radix, a maximum window length $k$, a modulus and finitely many nonzero polynomial valuation tests over the relevant $\mathbb Q_p$. There are arbitrarily large pairs $n<m$ on one forward shortcut segment with identical counts of every digit substring of length at most $k$, identical first and last $k$ digits, length, residue and all the tested valuations. Separate pairs work across **a single genuine landing**, either in the section or directly on the index $F$. Any fixed number of landings works as well.

For a small binary example, the 19 steps

$$
 2^{21}+2^{12}+127\quad\longrightarrow\quad 2^{21}+2^{15}+127
$$

move an isolated one by three places. The short windows see a one and its surrounding zeros, but lose its position. [Lean checks](../lean/Collatz/WindowRank.lean) all counts through length seven in ordinary binary and six when the left marker replaces the leading one. The segment dips to 1,420,031, so this example on its own only excludes cutoffs up to that value.

### The reusable argument

Compare multiplication by $A=2^t$ and $B=3^o$. Track both carries as the input digits are read. Recording the last $k-1$ digits turns each edge into a difference of window counts. Summed over all edges the difference is zero. A closed walk of difference $v$ can be subtracted from sufficiently many copies of the whole graph. An Euler circuit of the remainder has difference $-v$. Thus digit blocks can **cancel** one another.

The harder part is showing that the needed correction lies in this group. [Report §83](../research_report/sections/sequence_patterns.tex) uses coprime carry grids to show that every required difference is available. High digits set the common length and prefix, low digits enforce the trajectory, and a separated middle block cancels the count mismatch. The [full construction](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) gives at least $b^N/N^C$ examples at each sufficiently large length $N$ in base $b$, for a constant $C$ depending on the tests. Grouping digits gives simultaneous examples for binary, octal and hexadecimal.

No choice of ordinal codomain can distinguish identical profiles. [`WindowRank.obstruction`](../lean/Collatz/WindowRank.lean) proves this for any well-founded relation. The all-window construction is a written proof. It leaves open representations that retain the order of distant blocks, grow the window with the integer, or combine multiplicatively independent radices. It also leaves open a decrease at suitably chosen variable times.

## What termination of a return search gives

The [general sparse theorem](../lean/Collatz/Sparse.lean) supplies an executable return for each index, including any index on a hypothetical nontrivial cycle. The rank or time bound used by one call can increase again on the following call. In particular S34 exhibits arbitrarily long increasing runs. The [modified map](../lean/Collatz/Modification.lean) has a different termination argument. From every start above 1 an actual value drops below the start within the allowed budget. Iterating this descent proves convergence for that modified map.

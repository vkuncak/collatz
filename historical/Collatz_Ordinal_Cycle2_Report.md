# Collatz from the viewpoint of ordinals: executed research results

Updated 6 December 2026 · Research cycle 2 · Includes a revised plan and reproducible source bundle

## Outcome

The second cycle sharpened the role of ordinals and produced new arithmetic and formal results. The strongest strategic conclusion is that **the current certificate machine already has an explicit natural-number ranking when its selector is fixed and independently total**. Its remaining failure is incomplete coverage. Larger ordinals may still help organize unresolved obligations, but increasing the range of this existing ranking does not prove those obligations.

Completed additions are:

1. A kernel-checked identification of the canonical rank on the stopped ordinary Collatz terminating basin with least hitting time, and a proof that the basin has exact internal height $\omega$.
2. A kernel-checked conditional theorem turning a total internal ordinal checkpoint graph, universal finite coverage, and universal checkpoint progress into termination.
3. Exact compression of the earlier rank below $\omega^3$ to one below $\omega^2$, and then to a natural-number rank for a fixed valid selector that may report a gap.
4. An original-target transport checker and new independently bounded symbolic families, including classes containing 7 and 27.
5. An exact input-dependent valuation rank for consecutive repetitions of any fixed expanding parity block.
6. Stronger explicit barriers to ordinal templates based only on local substring frequencies, together with a precise semantic quotient and conditional lifting theorem for the rewrite representation.

These are progress on the attached research program. They do not establish universal Collatz termination, identify its proof-theoretic ordinal, or claim priority over the research literature. The revised plan is **Collatz_Ordinal_Revised_Plan.md**. The first-cycle report is preserved in the bundle as **Collatz_Ordinal_Cycle1_Report.md**.

## 1. Conventions and proof status

The ordinary map is $T(n)=n/2$ for even $n$ and $T(n)=3n+1$ for odd $n$. Arithmetic experiments mainly use the shortcut

$$
C(n)=
\begin{cases}
n/2,&n\text{ even},\\
(3n+1)/2,&n\text{ odd}.
\end{cases}
$$

Executions stop at 1. Affine formulas may describe unrestricted iteration; reaching 1 before the stated endpoint already settles termination.

The mixed binary–ternary rewriting rules are those supplied in the plan and studied by Yolcu, Aaronson, and Heule. Their work establishes the simulation/termination framework; the exact potentials, constructions, and checks below are developed and audited in this project. [Author-hosted paper](https://emreyolcu.com/research/rewriting-collatz.pdf).

| Evidence category | What it establishes here |
|---|---|
| Kernel-checked internal theorem | Lean checked the stated theorem over the explicit Jech/ConLeche set-theory interface |
| Mathematical proof with executable checks | A general argument is written out; exact finite tests independently exercise its implementation |
| Bounded experiment | The recorded finite cases were checked; this alone establishes no universal claim |

The affine/rewrite checker soundness proofs, compressed ranking, new arithmetic families, local valuation theorem, and window barriers are presently in the second category. They have not been represented as kernel-checked internal Lean theorems.

## 2. Exact intrinsic rank and the formal checkpoint bridge

### 2.1 The basin has height exactly omega

Let

$$
B_T=\{n>0:\exists k\ T^k(n)=1\},
$$

and orient the stopped relation by

$$
y\prec n\quad\Longleftrightarrow\quad n>1\ \text{and}\ y=T(n).
$$

On $B_T$, let $\tau(n)$ be the least number of ordinary steps to 1. The formal development proves

$$
\tau(1)=0,\qquad
\tau(n)=\tau(T(n))+1\quad(n\in B_T,\ n>1).
$$

The graph of $\tau$ satisfies the exact Chapter 2 rank equation, not merely a decreasing inequality. Uniqueness of the canonical well-founded rank then identifies the two graphs.

Every pointwise rank is finite. Conversely, every internal finite rank occurs, since

$$
\tau(2^k)=k.
$$

With height defined by the supremum of successor ranks, this gives

$$
\operatorname{height}(B_T,\prec)
=\sup_{n\in B_T}(\tau(n)+1)=\omega.
$$

The proof of well-foundedness on $B_T$ uses the least hitting time of a member of a nonempty subset. It does not assume global Collatz termination. The more general basin construction works for any positive-preserving deterministic map with a distinguished terminal input.

The principal new declarations include:

- **basin_rank_eq_hittingTimeGraph**
- **ordinaryBasinHeight_eq_omega**
- **ordinaryBasinRank_one**
- **ordinaryBasinRank_successor**
- **ordinaryBasinRank_power_two**

“Unconditional” here means that no universal Collatz premise or global well-foundedness premise is used, beyond the explicit ambient set-theory interface and the stated definitions. The least-time definition is noncomputable and its rank properties are restricted to the terminating basin. Its default value outside that basin is not a global descending measure.

This calibrates the specified relation. It does not prove $B_T=\mathbb N_{>0}$, exclude a useful large-ordinal proof, or bound the strength required for a uniform termination theorem. The earlier expanded multiset process can still have a root rank $\omega^\omega$ because it adds arbitrarily many copies and branching. Its mathematical calibration remains in the first-cycle report; its internal formalization remains pending.

### 2.2 The checkpoint hypotheses are now formalized

The theorem **checkpoint_transfer_from_ordinal** assumes:

1. An actual internal ordinal $\alpha$ and a total internal function graph $\rho:K\to\alpha$.
2. For every positive start $n$, finite reachability of 1 or of some checkpoint in $K$.
3. For every checkpoint $s$, finite reachability of 1 or positive-length finite reachability of a checkpoint $t$ satisfying $\rho(t)<\rho(s)$.

It concludes universal termination.

Coverage may use zero steps when the start is already a checkpoint. Progress to a lower checkpoint must use positive steps. The theorem asks for existential finite witnesses, not a uniform running-time bound or an assumed computable witness selector. It also does not construct an executable ordinal evaluator. An intended arithmetic application must supply its checkpoint domain and, where appropriate, prove it consists of positive integers.

The proof is well-founded induction on the checkpoint relation, followed by the coverage step. A concrete global Collatz instance of the premises has not been supplied. Choosing $K=\{1\}$ makes coverage the original conjecture. Choosing $K=B_T$ with the newly identified hitting-time rank also leaves coverage equivalent to the conjecture, since reaching $B_T$ already implies reaching 1.

### 2.3 Formal verification record

Two new modules, **CollatzBasinRank.lean** and **CollatzCheckpoints.lean**, add 37 theorems and 5 definitions: 42 audited public declarations. Together with the 92 first-cycle declarations, the record contains 134 audited declarations, comprising 108 theorems and 26 definitions.

The build used Lean 4.36.0 and Jech companion revision

    d1e620e5f5ba43c73579f1689542a2fde6886944

The ordinary upstream build succeeded; the three prior modules and two new modules compiled with warnings treated as errors. The audit checked 17 new representation roots and the internal-use exclusions recorded in the receipt. No new Collatz axiom or unfinished proof was introduced. The recorded kernel axioms are the standard **propext**, **Classical.choice**, and **Quot.sound**; the ambient **[ConLeche.SetTheory V]** hypothesis and upstream bootstrap assumptions remain explicit.

The bundle includes source hashes, build logs, the axiom audit, a peer-review note, and replay instructions. Before packaging, all recorded source/log hashes and all three prior dependency hashes were checked again.

## 3. Exact work eliminates the need for a large rank in the existing machine

### 3.1 Administrative work and arithmetic cost

For a legal word $w=L\,u\,R$, decode the initial $L$ as 1, binary digits $f,t$ as $x\mapsto2x$ and $x\mapsto2x+1$, and ternary digits $0,1,2$ as $x\mapsto3x+j$.

The first cycle proved an exact administrative potential

$$
\mathcal A(w)=
\sum_{\text{ternary digits in }w}
\operatorname{bitlength}(\text{decoded prefix before that digit}).
$$

Every administrative rewrite preserves the decoded integer and lowers $\mathcal A$ by exactly one. The even boundary rule leaves $\mathcal A$ unchanged. The odd boundary rule at $n>1$ raises it by $\operatorname{bitlength}(n)-1$.

Consequently a fully normalized binary implementation of one shortcut step has exact rewrite cost

$$
c(n)=
\begin{cases}
1,&n\text{ even},\\
\operatorname{bitlength}(n),&n>1\text{ odd}.
\end{cases}
$$

Define $S(n,r)$ as the sum of these costs over at most $r$ shortcut steps, stopping early at 1. This is a total finite computation bounded by the supplied integer $r$. It does not search until termination.

### 3.2 An exact unit-decrease potential

A certificate state retains an original anchor $a$, the remaining arithmetic steps $r$, a word $w$, and a checked certificate proving eventual descent below $a$. Put

$$
W(a,r,w)=\mathcal A(w)+S(\operatorname{decode}(w),r).
$$

Every actual rewrite within the certified block lowers $W$ by exactly one.

For an administrative step only $\mathcal A$ changes. For a dynamic step at $n>1$, $\mathcal A$ changes by $c(n)-1$, while

$$
S(n,r)=c(n)+S(C(n),r-1).
$$

Adding the two changes gives $-1$. At an early arrival at 1, $\mathcal A=0$ and the stopped suffix cost is zero even if the certificate has unused formal steps.

At remaining budget zero, $W$ may include residual administrative work. Renewal retains that word, so this work is carried forward. Thus $W$ is an exact unit-decrease potential for rewrites, not necessarily the count of rewrites before a renewal chosen prior to normalization.

### 3.3 Rank below omega squared

For arbitrary valid certificate annotations,

$$
\Psi(a,r,w)=\omega a+W(a,r,w)<\omega^2
$$

strictly decreases on every rewrite and renewal. Rewrites lower the finite part. At renewal the checked certificate establishes a new anchor $m<a$, and the decrease in the coefficient of $\omega$ dominates any finite new work.

This sharpens the previous bound below $\omega^3$. No necessity or minimality claim for $\omega^2$ is made.

### 3.4 Natural flattening for a fixed selector

Now fix a deterministic, independently total selector $\sigma$. For each $m>1$, it returns either a valid certificate covering $m$ or an explicit gap. The machine must always use that same selected certificate at $m$.

If $\sigma(m)$ has length $k(m)$, set

$$
B(m)=S(m,k(m));
$$

put $B(m)=0$ at a gap. Define the finite prefix sum

$$
F(a)=\sum_{2\le m<a}(B(m)+1)
$$

and the natural-valued measure

$$
N(a,r,w)=F(a)+W(a,r,w).
$$

This is independently total: the sum uses finitely many calls to a total selector and each suffix cost has an explicit finite bound. It may be computationally expensive for large anchors.

Within a block, $N$ drops by one. On renewal from $a$ to $m<a$, the word is unchanged and the old remaining budget is zero, so

$$
W_{\rm new}-W_{\rm old}=B(m).
$$

Meanwhile,

$$
F(a)-F(m)=\sum_{m\le j<a}(B(j)+1)\ge B(m)+1.
$$

Therefore $N_{\rm new}<N_{\rm old}$. No worst-case bound on the administrative representation at entry is needed: its contribution cancels exactly.

The fixed-selector assumption matters. The argument does not provide a uniform finite budget for arbitrary changing certificate annotations. It applies to a selector proved valid and total independently of Collatz, even though that selector may return gaps.

The resulting termination statement concerns the annotated partial machine. It may terminate by exposing a coverage gap. The ranking alone does not establish that every arithmetic input reaches 1. This is why the revised plan directs effort toward coverage and controlled changes of unresolved obligations.

## 4. Arithmetic transport and new uniform families

### 4.1 Preserve the original target under composition

If two valid parity blocks have affine maps

$$
F(n)=\frac{A n+b}{2^k},
\qquad
G(y)=\frac{M y+c}{2^j},
$$

their composition is

$$
G(F(n))=\frac{MA n+Mb+2^k c}{2^{k+j}}.
$$

The transport checker recomputes each block and the concatenated word, checks parity compatibility, and applies the strict endpoint test against the original start. For a cylinder whose least eligible representative is $m$, that test is

$$
2^K>3^S,\qquad (2^K-3^S)m>B.
$$

It then holds for every eligible larger member of the cylinder. Intermediate block endpoints may grow; the final target remains the original $n$.

Two negative controls are retained. First,

$$
7\to11\to17\to26\to13\to20\to10
$$

contains a valid downstream descent $13\to10$, but does not descend below 7. The word $111010$ has affine map $(81n+73)/64$ and is rejected. One additional even step gives the accepted word $1110100$, with denominator 128.

Second,

$$
7\to11\to17\to26\to13\to20\to10\to5\to8
$$

has affine map $(243n+347)/256$. Its coefficient is below one, yet its endpoint exceeds 7. The exact checker margin is

$$
(256-243)\cdot7-347=-256.
$$

This example is also given by Rozier and Terracol. Their discussion emphasizes the distinction between endpoint descent and coefficient contraction; the stronger coefficient stopping-time assertion is a conjecture, not a premise available to this checker. [Primary paper, introduction](https://arxiv.org/html/2502.00948v5).

### 4.2 A family with an interrupted odd run

For every $h\ge2$, try $1\le q\le h$ in order. Put

$$
r=(3^{h+1})^{-1}\pmod{2^{q+2}},
\qquad
\Delta=2^{h+q+2}-3^{h+1},
$$

using the positive inverse residue. Choose the first $q$ satisfying

$$
\Delta>0,\qquad \Delta r>2^{q+2}-1.
$$

Every positive integer in the class

$$
n\equiv2^h r-1\pmod{2^{h+q+2}}
$$

then has parity word $1^h01\,0^q$ and satisfies

$$
C^{h+q+2}(n)=
\frac{3^{h+1}n+(3^{h+1}-2^h)}{2^{h+q+2}}<n.
$$

To verify the word, write $n=2^h a-1$ with $a=r+2^{q+2}t$ and $t\ge0$. The first $h$ odd steps give $3^h a-1$. The inverse congruence implies $3^h a\equiv3\pmod4$, so this value has exactly one factor of two. One even and one odd step produce $(3^{h+1}a-1)/4$, after which $q$ more even steps are valid. The chosen inequality rearranges to descent below $2^h a-1$ for every $a\ge r$.

The constructor is independently total. At $q=h$,

$$
\Delta=4^{h+1}-3^{h+1}
=\sum_{j=0}^{h}4^{h-j}3^j
\ge4^h\ge2^{h+2}>2^{h+2}-1.
$$

Since $r\ge1$, this trial succeeds. There are at most $h$ finite arithmetic trials, with no unbounded orbit search.

| $h$ | Selected $q$ | Certified class | Block length |
|---:|---:|---|---:|
| 2 | 1 | $11\bmod32$ | 5 |
| 3 | 2 | $7\bmod128$ | 7 |
| 4 | 2 | $175\bmod256$ | 8 |
| 5 | 3 | $287\bmod1024$ | 10 |
| 6 | 4 | $2239\bmod4096$ | 12 |
| 7 | 4 | $4223\bmod8192$ | 13 |

The case containing 7 gives the explicit identity

$$
C^7(128a+7)=81a+5<128a+7\qquad(a\ge0).
$$

These classes are disjoint across $h$, because $v_2(n+1)=h$. They are disjoint from the previous odd-run family because that family requires at least two even steps after the initial odd run, whereas the new family has exactly one before the next odd step.

### 4.3 A bounded extension theorem

Every nonempty parity prefix $p$ of length $K$ admits a full-class descent extension $p0^q$ with

$$
0\le q\le K+1.
$$

For its affine data, induction on the word gives

$$
A\le3^K,\qquad b\le3^K-2^K.
$$

Appending $q=K+1$ even steps gives denominator $2^{2K+1}=2\cdot4^K$. Its difference from $A$ exceeds $b$, so the strict least-representative test succeeds for eligible positive starts above 1. Searching the finite range finds a possibly shorter extension.

Thus every dyadic cylinder contains a successful certified subcylinder. The union of the full 2-adic cylinders associated with all accepted finite certificates is open and dense in the 2-adic topology. This statement concerns all available finite certificates, not just the families chosen by the current structural selector or the set of eligible ordinary integers.

This does not provide coverage of a prescribed positive integer: its actual next parity cannot be chosen to agree with the convenient extension. The infinite all-odd path represents the 2-adic value $-1$, illustrating why a bare refinement tree need not be well founded. The local valuation theorem below excludes fixed expanding repetition for each positive input, but does not control arbitrary switching.

### 4.4 A pumped family containing 27

Let $U=110$ and fix the 56-bit seed

    V = 11111010110111011110100111011011111100111100010101000100

For each $t\ge1$, append a bounded number of zeros to $U^tV$ using the extension theorem. This gives a family

$$
(110)^tV0^{q_t},\qquad 0\le q_t\le3t+57.
$$

At $t=1$, no appended zeros are needed. The certificate covers

$$
27\bmod2^{59},
$$

has 37 odd steps, and its affine offset is

$$
1100931843921811423.
$$

Its endpoint at 27 is 23. Selection recovers the parameter directly from

$$
v_2(n+5)=3t+2,
$$

so it does not search indefinitely over $t$. The distinct initial patterns make the pump classes pairwise disjoint and disjoint from the earlier structural families.

This deliberately chosen family is useful as a checked grammar and transport example. Its density contribution is only about $1.98\times10^{-18}$; it supplies no general switching theorem.

### 4.5 Quantitative scope of the extended selector

The compact structural selector's density increases from approximately

$$
0.85686274883794563
\quad\text{to}\quad
0.90122549767589126.
$$

The new interrupted-odd-run family contributes about $0.04436274883794563$. The report's exact rational partial sum through $h,t\le64$ and its upper bound are stored in the transport result JSON. The uncomputed tail is at most

$$
2^{-65}+\frac1{7\cdot2^{248}}.
$$

This bound applies to the exact rational partial sum, not to the rounded decimal displays, whose rounding error can be larger.

The existence of natural density follows from the disjoint periodic classes and the uniform tail-cylinder bound. The displayed approximations are not a new best finite-sieve density: the first cycle's depth-20 sieve already certified

$$
\frac{15957}{16384}\approx0.97393798828125.
$$

The improvement is to the compact unbounded structural selector.

With fallback disabled, the exact audit on $2,\ldots,100000$ was:

| Outcome | Count |
|---|---:|
| Supported by the prior structural selector | 85,689 |
| Newly supported by the interrupted-odd-run family | 4,437 |
| Newly supported by the pumped family | 1 |
| Explicit coverage gaps | 9,872 |

The first gaps are 31, 39, 47, 59, 63, 71, 79, and 91. These are limitations of this selector, not divergent trajectories.

## 5. A local valuation rank for every fixed expanding block

### 5.1 The general theorem

Fix a nonempty parity word $P$ of length $k$, with $s$ odd symbols and affine data

$$
F_P(n)=\frac{A n+b}{d},\qquad A=3^s,\quad d=2^k.
$$

Assume $A>d$. Set

$$
\delta=A-d,\qquad E_P(n)=\delta n+b.
$$

For every integer $n>1$, $E_P(n)>0$, and $\delta$ is odd. Compatibility with $P$ is equivalent to $d\mid E_P(n)$: modulo $d$, the defect has the same numerator as the affine map, whose integral residue is exactly the parity cylinder of $P$.

After one compatible copy,

$$
E_P(F_P(n))
=\frac{A}{d}E_P(n).
$$

Since $A$ is odd,

$$
v_2(E_P(F_P(n)))=v_2(E_P(n))-k.
$$

It follows that the exact number of consecutive complete copies of $P$ is

$$
t_P(n)=\left\lfloor\frac{v_2(E_P(n))}{k}\right\rfloor.
$$

For each remaining copy the required divisibility holds. After exactly this many, the remaining valuation is less than $k$, so the next copy is incompatible.

The endpoint can be calculated directly:

$$
n_t=\frac{A^t(E_P(n)/d^t)-b}{\delta}.
$$

The division is integral for this $t$. It can also be checked using $A\equiv d\pmod\delta$ and the oddness of $\delta$. Each compatible copy strictly increases its input, since

$$
F_P(n)-n=\frac{\delta n+b}{d}>0.
$$

Such a complete block from $n>1$ cannot cross terminal 1: under unrestricted continuation a path reaching 1 stays in $\{1,2\}$, contradicting a block endpoint strictly greater than its start.

This is a total finite macro operation computed from the given integer and word. No claim about the total length of a full Collatz trajectory is used.

### 5.2 Two useful special cases

For $P=1$,

$$
E_P(n)=n+1,\qquad t_P(n)=v_2(n+1).
$$

For $P=110$, the affine map is $(9n+5)/8$, so

$$
E_P(n)=n+5,\qquad
t_P(n)=\left\lfloor v_2(n+5)/3\right\rfloor.
$$

Thus 27 admits exactly one consecutive $110$ block, ending at 31. The input 31 then admits exactly five odd steps, ending at 242.

In 2-adic terms, infinite exact repetition would force the defect to vanish and select the fixed point $-b/\delta$. For an expanding block this is a negative rational, not a positive input. The finite valuation proof is the input-dependent version needed by the proposed obligation calculus.

### 5.3 What this theorem leaves open

Local ranks can reset when the selected block changes. For example,

$$
27\xrightarrow{11}62\xrightarrow0 31\xrightarrow{11111}242
$$

raises the odd-phase budget from 2 to 5 while retaining the original descent target below 27. Finite completion of each phase gives no bound on the number of phase changes.

Even the combined feature tuple

$$
\left(v_2(n+1),\left\lfloor v_2(n+5)/3\right\rfloor,
\operatorname{bitlength}(n)\right)
$$

cannot give a global one-step rank: along

$$
12\to6\to3\to5\to8
$$

both endpoint tuples equal $(0,0,4)$. Any function of just this tuple takes equal endpoint values.

For class-level reasoning, the maximal collapse count must remain guarded. The same cylinder $3\bmod4$ contains starts 3, 7, and 15, whose odd-run counts and endpoints differ. A pointwise maximal collapse cannot be treated as one fixed affine transformation of that entire class.

The next mathematical target is a well-founded comparison that controls such switches and resets, with exhaustive guards and finite local operations.

## 6. What the rewrite representation contributes and which templates fail

### 6.1 Exact semantic quotient

Every legal word administratively normalizes to the unique binary word representing its decoded positive integer. Administrative equivalence classes are therefore exactly positive integers.

Consequently any interpretation invariant under administrative changes factors as

$$
Q(w)=\rho(\operatorname{decode}(w)).
$$

This is a finite normalization argument and uses no Collatz assumption.

More generally, if $Q$ is weakly decreasing on all administrative rules and strictly decreasing on each dynamic rule, then

$$
\rho(n)=Q(\operatorname{binary}(n))
$$

is a strict arithmetic one-step rank. Follow one dynamic step and then a finite administrative normalization.

Conversely, an independently total strict arithmetic ordinal rank $\rho$ lifts to a strict rank for all eleven rules on legal canonical words by

$$
Q(w)=\omega\cdot\rho(\operatorname{decode}(w))+\mathcal A(w).
$$

The multiplication has $\omega$ on the left. Administrative steps lower the finite part. If $\rho(n')<\rho(n)$, then

$$
\omega\rho(n')+\mathcal A(w')
<\omega(\rho(n')+1)
\le\omega\rho(n),
$$

so an arithmetic step absorbs every finite administrative increase.

This is a conditional equivalence, not a construction of the missing arithmetic rank. Rewriting may still expose useful combinatorial structure for discovering such a rank; its administrative equivalences alone do not bypass the arithmetic obligation.

### 6.2 Explicit window-frequency barriers

Let $H_k(w)$ record the frequency of every substring of lengths 1 through $k$, including the left and right markers. The following exact paths have distinct binary endpoints with identical $H_k$:

| $k$ | Start | Endpoint | Shortcut steps | Elementary rewrites |
|---:|---:|---:|---:|---:|
| 1 | 14 | 11 | 2 | 4 |
| 2 | 38 | 44 | 3 | 11 |
| 3 | 2683 | 3019 | 3 | 25 |
| 4 | 12198 | 11582 | 8 | 68 |
| 5 | 319911 | 316295 | 65 | 760 |

The last endpoint words are

    LfftttffffttftfftttR
    LffttftfftttfffftttR

They also have equal binary count and decoded bit length, and satisfy

$$
\mathcal A=D=i=d=0
$$

at both endpoints. Here $D=\mathcal A+v_2(n)$ is the exact ten-rule rank from the first cycle, $i$ counts binary-before-ternary inversions, and $d$ counts ternary digits.

Write $b_{\rm bin}$ for the binary-digit count, to distinguish it from an affine offset. No ordinal function of only $(H_5,\mathcal A,D,i,d,b_{\rm bin},\operatorname{bitlength}(n))$ can be strict on every rewrite, or weak on every administrative step and strict on every dynamic step. Along the verified path such a rank would have to decrease, but its two feature descriptions are identical.

These are explicit bounded-window obstructions, not a theorem for all window lengths. Each witness is distinguished at the next window order; no global shortest-witness claim is made. The obstructions do not exclude checkpoint measures that may increase inside a block, or every possible weak/eventual-strict scheme.

The endpoint prefixes and suffixes of length $k-1$ also match, so the frequency collision survives common surrounding string contexts. The JSON contains every elementary rewrite, the arithmetic paths, and the common feature tables.

## 7. Executed verification and integrated behavior

### 7.1 New Python evidence

The second-cycle driver completed eight jobs: four test suites and four exact experiment replays.

| Test suite | Test groups | Main independent checks |
|---|---:|---|
| Arithmetic transport | 7 | Recomputed composition, symbolic classes, disjointness, invalid target and endpoint controls |
| Rewrite quotient and barriers | 6 | 499 binary macrosteps, 781 mixed representations, conditional lifting, all collision traces and false witnesses |
| Compressed integration | 5 | Independent cost schedules, two rewrite strategies, early terminal handling, renewals, gaps, selector validation |
| Expanding blocks | 4 | 3,822 word/input comparisons, long manufactured repetitions, invalid inputs, feature collision |
| **Total added** | **22** | All passed |

The original 22 passing test groups and their execution records are preserved. The bundle therefore contains 44 groups across the two recorded cycles; the new driver does not silently overwrite the first-cycle receipt.

The transport replay checked the structural selector on $2,\ldots,100000$ and exact density partial sums. The local-collapse replay recorded 10 cases, 38 full block copies, and 104 directly checked shortcut steps, plus the four-edge feature collision. The rewrite replay reconstructed all five full window witnesses.

### 7.2 Combined selector and ranking replay

With fallback disabled, the new structural selector integrates directly with both the $\omega^2$ bound and the natural-number rank.

| Start | Original selector | Extended selector | Extended arithmetic result |
|---:|---|---|---|
| 7 | Gap at 7 | Reaches 1 | 11 shortcut steps |
| 27 | Gap at 27 | Reaches 1 | 70 shortcut steps |
| 31 | Gap at 31 | Gap at 31 | No structural certificate supplied |
| 95 | Gap after reaching 91 | Gap after reaching 91 | 8 shortcut steps, then an exposed gap |

Each case was checked under leftmost and rightmost rewrite schedules. Additional runs began from mixed representations of 7, 11, 42, and 17. In total, 24 runs checked 1,172 ranked events: 1,120 rewrites and 52 renewals. Twelve runs reached 1 and twelve deliberately exhibited coverage gaps; none hit the event limit.

For 27, both schedules use 367 rewrites and six renewals. Rightmost scheduling includes renewals before all administrative work is normalized, exercising the exact cancellation used in the natural-rank proof.

These finite results validate the implementation of the stated constructions. They are not evidence that the remaining gaps are impossible or that a global switching rank exists.

## 8. Revised research priorities

The complete revised plan gives acceptance criteria. Its main change is to focus on a finite language of obligations retaining the original start, exact affine/cylinder information, valuation guards, and any independently justified priority.

The next high-value theorem would describe a nontrivial guarded family for which block switches preserve the original target and strictly lower an independently defined priority. It should also state exactly which inputs remain outside the family. A finite phase graph without its arithmetic guards is insufficient, and arbitrary refinement must not create an infinite sequence of stuttering steps.

The next formalization task is internal soundness of the affine checker and transport composition. That would turn a successful certificate into a theorem of class-wide descent inside the same universe as the checkpoint interface. It remains distinct from proving that every input obtains such a certificate.

A global application must ultimately supply all three checkpoint premises: a total internal ordinal-valued graph, universal finite coverage, and universal finite progress. The current natural flattening and local valuations explain which parts are already finite and which reset/coverage mechanism is still missing.

## 9. Reproduction and source map

From the extracted bundle root:

    python3 verify_research.py
    python3 verify_cycle2.py

Python 3.10 or newer is sufficient; the scripts use the standard library. The original driver handles the first arithmetic suite's working directory. The new driver writes its own logs and hashes every Python research dependency and generated second-cycle result file.

Lean replay instructions are in the two formal results documents. The archive contains the new research modules and verification records; it does not duplicate the upstream repository or the Lean toolchain.

| Location | Main content |
|---|---|
| collatz_ordinal/formal | Original internal dynamics, equivalences, basin and finite-history groundwork |
| collatz_ordinal/formal_cycle2 | Exact basin rank/height and conditional checkpoint transfer |
| collatz_ordinal/arithmetic | Original exact affine certificate checker and first family |
| collatz_ordinal/transport | Original-target composition, new uniform families, selector and density evidence |
| collatz_ordinal/rewriting | Rewrite semantics and exact administrative/ten-rule potentials |
| collatz_ordinal/rewrite_cycle2 | Quotient/lifting proofs and complete window-collision traces |
| collatz_ordinal/integration | Original annotated certificate machine |
| collatz_ordinal/integration_cycle2 | Exact work, compressed ordinal/natural ranks, integrated traces |
| collatz_ordinal/obligations | General expanding-block valuation theorem and pointwise collapse |
| collatz_ordinal/ordinals | Finite Cantor-polynomial code and first-cycle copy-rank calibrations |
| verification and verification_cycle2 | Separate reproducibility receipts and logs |

## References and provenance

- User-supplied **Ordinal descent for the Collatz conjecture** plan, 6 December 2026, and the first-cycle report preserved in this bundle.
- Riho Terras, *A stopping time problem on the positive integers*, Acta Arithmetica 30 (1976), 241–252. [Publisher record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/30/3/101028/a-stopping-time-problem-on-the-positive-integers). Historical stopping-time framework; no unproved coefficient stopping-time claim is assumed.
- Emre Yolcu, Scott Aaronson, and Marijn J. H. Heule, *An Automated Approach to the Collatz Conjecture*. [Author-hosted primary paper](https://emreyolcu.com/research/rewriting-collatz.pdf). Source of the mixed-base rewriting framework.
- Olivier Rozier and Claude Terracol, *Paradoxical behavior in Collatz sequences*, Discrete Mathematics 349, 115167 (2026), DOI 10.1016/j.disc.2026.115167. [Author manuscript, version 5](https://arxiv.org/html/2502.00948v5). Source attribution for the contraction-versus-endpoint example and the distinction from the coefficient stopping-time conjecture.
- [Jech Set Theory Formal Companion, pinned revision](https://github.com/vkuncak/jech-formal/tree/d1e620e5f5ba43c73579f1689542a2fde6886944). Chapter 2 supplies the internal ordinal/rank machinery used by the new modules.

All general results asserted for the new code have proofs in the component reports. The main report separates these from finite checks and the subset actually kernel checked. No universal coverage proof has been obtained.

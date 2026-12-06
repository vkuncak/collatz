# Collatz from the viewpoint of ordinals: revised research plan

Version 3 · 6 December 2026 · revised after three executed research cycles

## 1. Objective and governing decision

Construct a measure, read from an integer or a finite representation of a state, with an independent totality proof, and use it to establish termination of every positive Collatz trajectory. A successful checkpoint method must prove both universal finite coverage and finite progress from every checkpoint. The ordinal bound should follow from the construction.

The completed cycles change the allocation of effort. Administrative rewriting has exact natural-number budgets. The existing certificate machine admits a rank below $\omega^2$, and for any fixed independently total partial selector it admits an explicit natural-number rank. The stopped ordinary Collatz relation on its terminating basin has canonical height exactly internal $\omega$, now kernel checked.

Cycle 3 supplies actual guarded transfers into previously proved classes and a sharper switching analysis. Blocks sharing one rational fixed point have a common natural rank under arbitrary switching. In a prefix-free dictionary, every switch between distinct exhausted maximal phases is resonant: the two terms in the valuation-transfer identity have equal valuations and can cancel to expose a much larger new budget. A policy that excludes resonance would exclude all such cross-block transitions.

A constructive general obstruction also rules out every strict one-step rank based solely on finitely many polynomial 2-adic valuations, bit length, and a fixed low-bit residue, regardless of ordinal range or nonlinear combination. This is a restriction on that template, not on all natural-valued ranks or all ordinal methods.

Accordingly, the main research task is **coverage and progress through unresolved arithmetic obligations**. Enlarging the ordinal notation used for already bounded work does not supply either missing assertion. Larger ordinals remain available if a concrete new dependency or branching rule requires them; the results do not bound Collatz's proof-theoretic strength.

Use the shortcut

$$
C(n)=
\begin{cases}
n/2,&n\text{ even},\\
(3n+1)/2,&n\text{ odd}.
\end{cases}
$$

Executions stop at 1. Unrestricted affine identities are permitted when stated explicitly; an earlier visit to 1 already discharges termination.

## 2. Completed milestones and their exact status

| Workstream | Completed result | Status and remaining limitation |
|---|---|---|
| Internal foundations | First descent, stopped well-foundedness, and termination equivalences; ordinary/shortcut basin agreement; finite histories and powers of two | Kernel checked in the internal Jech universe |
| Intrinsic rank | Canonical basin rank equals least hitting time; ordinary basin height is exactly $\omega$ | Kernel checked on the terminating basin; no universal coverage claim |
| Checkpoint bridge | Total internal ordinal graph plus universal finite coverage and checkpoint progress imply termination | Kernel checked conditional theorem; concrete Collatz premises remain open |
| Affine certificates | Parity, residue, affine constants, least representative, and strict endpoint checked | Internal endpoint and composition soundness now kernel checked under explicit identities; full parity/residue checker soundness pending |
| Arithmetic transport | Compose blocks while retaining the original descent target | Implemented and checked, including rejection of target changes and contraction-only false positives |
| Uniform families | Original odd-run family, new interrupted-odd-run family, and a pumped family containing 27 | Independently total constructors; incomplete structural coverage |
| Rewrite costs | Exact administrative potential and exact binary-to-binary arithmetic cost | Mathematical proofs and executable checks |
| Integrated rank | Exact unit work potential; rank below $\omega^2$; natural flattening for a fixed selector | Proven for the annotated partial machine; a gap remains a gap |
| Local expanding patterns | Exact valuation rank and maximal collapse for every fixed expanding parity block | Proves finite escape from that block; no bound on switching |
| Template barriers | Explicit collisions for all substring frequencies through length 5, including exact administrative features | Excludes specified stepwise templates; does not exclude checkpoint measures |
| Guarded switching families | Two uniform pullbacks through actual maximal odd/even runs into fixed known tails; generic suffix transfer; one-phase source lookup | Independently total, nonrecursive selector; first remaining gap 159 |
| Common-centre switching | A shared defect valuation decreases by the exact number of shortcut steps under arbitrary block choices | Complete termination bound for that restricted dictionary; dictionary stopping may occur above 1 |
| Distinct-centre switching | Prefix-free switches are necessarily resonant; arbitrary resets and full-vector collisions are constructible | Local countdowns and their fixed aggregations do not control the switching calculus |
| General valuation barrier | Constructive collision for any finite list of nonzero integer polynomials, fixed low-bit residue, and bit length | Excludes arbitrary ordinal functions of those features as strict one-step ranks |

The current bundle records 22 Python test groups in each of three cycles, for 66 groups across the recorded executions. The internal formal development has 92, 42, and 21 audited public declarations from the successive cycles, for 155 in total. These counts describe verification work, not the strength of a Collatz result.

## 3. Retain the original arithmetic target

An obligation starts at a positive integer $a>1$. Until that obligation closes, its numerical target remains $x<a$, even if the current value $x$ greatly exceeds $a$.

For a parity word of length $k$ and $s$ odd steps, retain

$$
x=\frac{3^s a+b}{2^k},
$$

together with its exact residue guard. Composing with $(3^u x+c)/2^j$ must produce

$$
\frac{3^{s+u}a+3^u b+2^k c}{2^{k+j}}.
$$

For a cylinder with least eligible representative $m$, closure requires the full strict inequality

$$
2^k>3^s,\qquad (2^k-3^s)m>b.
$$

Neither a later descent below an intermediate value nor a slope below one supplies this conclusion. Keep the following permanent regressions:

- $7\to11\to17\to26\to13\to20\to10$: the last two steps descend below 13, but the endpoint exceeds 7.
- $7\to11\to17\to26\to13\to20\to10\to5\to8$: the slope is $243/256<1$, but the endpoint exceeds 7. The exact margin is $-256$.

The second example is also discussed by Rozier and Terracol. Their paper distinguishes stopping time from coefficient stopping time; the conjectured identification must not be used as a lemma. [Paradoxical behavior in Collatz sequences](https://arxiv.org/html/2502.00948v5).

## 4. Proposed language of obligations

Use a finite state containing the original target $a$, the current integer or affine expression, the cylinder and any valuation guards, the current parity block, and a finite budget or an independently justified priority. Symbolic class states and pointwise states must be distinguished.

| Operation | Required evidence | Status |
|---|---|---|
| Close | A reached 1, or an exact original-target endpoint inequality | Implemented for affine certificates |
| Compose | Recomputed affine constants and joint parity compatibility | Implemented |
| Split | An explicit refinement guard; the child actually containing the given input | Elementary operation; terminating policy not yet supplied |
| Collapse a fixed expanding block | The exact valuation formula, repeat count, and endpoint; preserve the original target | Implemented pointwise |
| Transfer | A proved target-preserving implication to another guarded obligation | Uniform fixed-tail pullbacks, suffix transfer, and one actual-phase transfer implemented; repeated-transfer coverage remains open |

Splitting must not be an unrestricted stuttering rule. Even a fixed positive integer admits infinitely many redundant dyadic refinements. Either a policy chooses a finite useful refinement, or an independent budget must bound these operations.

Maximal pump collapse is input-dependent. On the cylinder $3\bmod4$, starts 3, 7, and 15 have maximal odd runs of lengths 2, 3, and 4, ending at 8, 26, and 80. A single fixed affine map does not describe this maximal collapse on the whole unrefined cylinder. Retain an indexed valuation guard or refine appropriately.

### Local progress already available

For an expanding parity block $P$ of length $k$, write

$$
F_P(n)=\frac{A n+b}{d},\quad A=3^s>d=2^k,\quad
E_P(n)=(A-d)n+b.
$$

For every $n>1$, the exact number of consecutive complete copies of $P$ is

$$
t_P(n)=\left\lfloor\frac{v_2(E_P(n))}{k}\right\rfloor.
$$

Each copy lowers the numerator valuation by $k$, and the endpoint is

$$
n_t=\frac{A^t(E_P(n)/d^t)-b}{A-d}.
$$

This supplies an independently finite local operation. It does not imply arithmetic descent: every such expanding copy increases the integer.

### Main missing theorem

Find a family of guarded obligations and an independently defined priority $\sigma$ such that every admitted nonclosed obligation has an applicable operation, every local operation finishes, and every change of block that leaves the original target unresolved lowers $\sigma$. Operations preserving $\sigma$ need a separate finite budget. The new one-phase transfer rule has proved cases of this mechanism, but downstream lookup is deliberately finite and nonrecursive. Repeated lookup is not justified by the fact that each local phase finishes.

For two block defects $E_P=\delta_P n+b_P$ and $E_Q=\delta_Q n+b_Q$, the exact identity is

$$
\delta_PE_Q=\delta_QE_P+K_{PQ},
\qquad K_{PQ}=\delta_Pb_Q-\delta_Qb_P.
$$

When $K_{PQ}=0$, a shared valuation already controls arbitrary switching. When it is nonzero, a valuation larger than the nonresonant bound can arise only at $v_2(E_P)=v_2(K_{PQ})$. In a prefix-free maximal-phase dictionary every distinct-block switch has exactly this equality. The next construction must handle these guarded cancellation cases.

An ordinal-valued $\sigma$ is welcome if its definition and decreasing comparisons are established independently. Its codomain should be selected after understanding the resets it must control.

The concrete reset

$$
27\ \xrightarrow{11}\ 62\ \xrightarrow{0}\ 31\
\xrightarrow{11111}\ 242
$$

shows why locally terminating odd phases do not compose automatically: their budgets reset from 2 to 5 while the original target remains below 27. A finite graph of phase names alone loses the arithmetic guards. Conversely, a cycle in an abstract phase graph need not be a realizable positive-integer orbit.

## 5. Next execution milestones and acceptance criteria

### Priority 1: progress through repeated guarded transfers

The previously highlighted inputs 31, 39, 47, 59, 63, 71, 79, and 91 now have structural certificates and reach 1 in integrated replays. Use the remaining gaps beginning with 159, 199, 231, 239, 303, 327, 359, and 367 as diagnostics. Also retain 1819: its initial odd-run budget 2 resets to 11 while the original target remains unresolved.

Seek a uniform rule that handles a class of repeated resonant transfers or a justified closure of the current source grammar. A finite discovery search may suggest the rule; it is not its proof. The next acceptance criterion is stronger than adding another one-phase tail: every recursively invoked obligation must be demonstrably smaller under an independently defined relation.

Accept a proposed theorem only after supplying:

1. Explicit guards and a finite representation of each admitted obligation.
2. A proof that the selected operation applies to every member of that guarded family.
3. Exact target-preserving transport and a proof of finite local completion.
4. An independently defined comparison showing progress across budget resets and any recursive source dependencies.
5. A description of the complement, with coverage gaps still exposed.

This milestone is deliberately narrower than universal coverage. The cycle-3 pullbacks already supply uniform positive examples; the next theorem should explain how a controlled class of their dependencies can be iterated.

### Priority 2: internal soundness of the arithmetic checker

The internal endpoint criterion and exact original-target composition are now checked. The principal statement is $m\le n$, $Am+b<dm$, $dx=An+b\Rightarrow x<n$, with all parameters internal finite ordinals. A positive-even family is instantiated from the actual shortcut definition.

Next formalize the parity-word syntax and affine recurrence, exact residue correspondence, and the least eligible representative. Connect them to the new endpoint interface and to certificate records mirroring the executable acceptance predicate. Retain the certificate format's fixed original target.

Acceptance means a kernel-checked theorem that every accepted certificate proves the asserted class-wide descent. A wrapper around Python execution or a finite verification list does not meet this criterion.

### Priority 3: instantiate the checkpoint interface

The existing theorem requires an actual ordinal $\alpha$, a total internal function graph $\rho:K\to\alpha$, finite coverage of every positive start by 1 or a checkpoint, and, from every checkpoint, finite reachability of 1 or positive finite reachability of a strictly lower-ranked checkpoint.

Coverage may use zero steps to an already present checkpoint. Progress to a lower checkpoint must use positive steps. The abstract theorem has existential finite witnesses, not an assumed uniform computable bound. For the intended arithmetic instantiation, also specify that checkpoints are positive integers or rigorously encoded arithmetic states.

Prove the premises independently of the termination conclusion. Choosing $K=\{1\}$ merely moves Collatz into the coverage hypothesis. Choosing the terminating basin with its least-hitting-time rank does the same: reaching that basin already entails termination. Well-founded recursion is legitimate when its smaller recursive dependencies have been justified.

### Priority 4: extend the ordinal language only for a demonstrated need

Use natural counters for bounded work and lexicographic or multiset priorities for proved dependency structures. Introduce hereditary Cantor or stronger constructors only when a concrete rule requires the added expressive power. For each extension, give its code set, evaluator, well-founded order, and the previously failing comparison that it resolves.

The expanded multiset-root calibration at $\omega^\omega$ remains a useful formalization exercise. Its mathematical proof is already recorded; the internal formalization remains pending and has lower priority than coverage and checker soundness.

## 6. Permanent negative tests and limits

Every proposed global stepwise rank must be tested against the marker-inclusive window collision

$$
319911 \xrightarrow{65\text{ shortcut steps}}316295.
$$

Its binary endpoint words have the same substring frequencies through length 5, the same bit length and binary count, and $\mathcal A=D=i=d=0$. An ordinal function of only these features cannot be strict on every rewrite, or weak on all administrative rules and strict on every dynamic rule. This statement does not exclude checkpoint-only measures that may increase within a block.

The candidate local feature tuple

$$
\bigl(v_2(n+1),\lfloor v_2(n+5)/3\rfloor,\operatorname{bitlength}(n)\bigr)
$$

also repeats at the endpoints of $12\to6\to3\to5\to8$. Thus these two local pump counters plus bit length do not provide a global one-step rank.

The stronger cycle-3 theorem makes this uniform over all finite polynomial counter choices. For any nonzero integer polynomials $f_1,\ldots,f_s$ and fixed $r$, it constructs $1<n<C^k(n)=m$ with

$$
\operatorname{bitlength}(n)=\operatorname{bitlength}(m),\quad
n\equiv m\pmod{2^r},\quad v_2(f_i(n))=v_2(f_i(m)).
$$

Hence adding a finite number of further polynomial valuation counters cannot repair this strict one-step template. For the two counters $n+1,n+5$ and residue modulo16, one witness is $8423\to12635\to18953\to28430\to14215$.

Inside the prefix-free maximal-phase dictionary $[110,101,011,111]$, the distinct witness $4331\to4873\to5483$ has equal endpoint valuation vectors, active block label, bit length13, and residue43 modulo64. This excludes ranks from those features on that restricted phase relation too. Neither theorem excludes arbitrary checkpoint or history-dependent measures.

Every finite parity prefix has a certified extension with at most its length plus one appended even steps. This establishes a dense set of available successful subcylinders. It does not prove that a prescribed input follows one of them. The infinite all-odd branch corresponds to the 2-adic value $-1$; its exclusion for each positive input needs an input-sensitive argument such as the local valuation bound, and other switching branches remain.

Keep mathematical proofs, executable finite checks, and kernel-checked internal theorems labeled separately. Do not describe a partial selector's termination at a gap as Collatz termination. Do not infer proof-theoretic strength from the size of an auxiliary ordinal bound.

## 7. Reproduction and deliverable policy

The companion report explains the completed third cycle in detail. The source bundle preserves the two earlier cycles, including their reports and verification receipts, and includes the new proofs, formal modules, counterexamples, and integration traces.

From the extracted bundle root:

    python3 verify_research.py
    python3 verify_cycle2.py
    python3 verify_cycle3.py

The three commands reproduce the respective cycles separately. The later receipts record source/result hashes. Lean replay instructions and pinned dependency information are in the three formal results documents.

### Change log from the initial plan

- Promoted universal coverage and controlled block switching to the primary research objective.
- Completed the exact internal basin-rank calibration and the conditional checkpoint bridge.
- Replaced the integrated $\omega^3$ upper bound by a sharper $\omega^2$ bound and a natural flattening under a fixed selector.
- Added original-target transport, independently bounded symbolic families, and exact expanding-block collapse.
- Strengthened the count-template obstruction to explicit window-frequency obstructions through length 5.
- Added policy requirements for refinement and valuation guards for symbolic collapse.
- Retained larger ordinals as a possible tool whose necessity must be demonstrated by the next concrete construction.
- Completed two uniform actual-phase transfer families and generic suffix closure; all eight highlighted cycle-2 gaps now have certificates.
- Formalized internal affine endpoint and composition soundness, leaving parity/residue construction explicit.
- Proved arbitrary common-centre switching finite, and isolated unavoidable resonance for distinct prefix-free phases.
- Replaced the isolated valuation-feature counterexample by a constructive theorem for every finite polynomial valuation list.
- Promoted controlled repeated transfers and recursive proof dependencies to the next positive milestone.

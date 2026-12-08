# Independent initial reassessment: source arithmetic, conditioning, and residual carries

Date: 2026-12-08. Repository read: `/workspace/scratch/40257adf18ad/collatz`.

This memo freezes my assessment before opening any designated next-step plan. It is an independent mathematical reading of the assigned report material, not a new proof of residual descent, an external peer review, or a replay of the numerical/Lean certificates. Statements called proved below are statements accompanied by proofs in the material read; numerical receipts are identified as reported finite evidence.

## 1. Assessment and recommendation

The report has found a real arithmetic bottleneck, but its exact reformulations should not be mistaken for a mechanism that resolves it. The genuinely discriminating conditions are **the complete dyadic source, ordinary positive-integer realization, the ordered offset, and the original target**. The ensemble theorems are substantial and carefully scoped. The carry and interior-cell theorems are especially useful because they prove that several apparently stronger approximations still omit exactly the information that decides the actual word.

The strongest strategic next theorem suggested by this pass is a **source-specific first coefficient crossing within the already safe offset budget**, allowing its horizon to grow much faster than linearly in `L`. Its precise statement appears in §5. It would use a conclusion weaker than the fixed `4L` tail-balance condition while retaining an existing rigorous route from coefficient crossing to actual descent. I would preserve the current fixed horizon as a demanding benchmark, rather than assume that every useful arithmetic theorem must meet it.

If work remains at the fixed horizon, the appropriate theorem is exact exclusion of the source-selected discrete middle numerator, for **all** noncrossing totals. That is a correct local objective, but by itself it is very close to restating the desired stopping-time assertion. A new proof would need an additional source-dependent inequality or invariant; interval optimization, generic complexity, small coprime moduli, and sublinear backward depth have now been shown insufficient in precisely stated senses.

I do not see, in this assigned material, a proved source-specific mechanism that currently makes either positive theorem likely. The report is much stronger at identifying what a proof must retain, and at disproving inadequate relaxations, than at producing an all-index growth estimate for the actual residual source. That is a reason to change the demanded quantitative horizon when evaluating possible mechanisms, not evidence that the residual descent claim is false.

### Independence disclosure

I did not open `CONTINUATION.md`, `research_report/README.md`, `limits_next_steps.tex`, `subsequent_plan.tex`, `source_selection_next.tex`, or `paper173_compression_target.tex`. I also did not open the related-review directory README or its integration note.

There was indirect exposure to recommendations in expressly permitted material. `residual_bridge_problem.tex`, `interior_cell_arithmetic.tex`, and several other mathematical sections describe their own preferred continuation. The permitted `LAGARIAS_1985.md` and `LAGARIAS_1990.md` notes quote references to the previous continuation/source-account target and mention unsupported late-note claims. I read those notes as authorized, without following their plan links. Thus this is independent of the designated plan files, not a claim that the mathematical report and permitted literature notes contain no editorial recommendations. My ranking below was chosen from the mathematical strengths and obstructions, and deliberately does not adopt the fixed horizon as mandatory.

## 2. What has actually been established

Write

\[
L=2\cdot3^r+1,\quad N=2^L-1,\quad
H=(3^{L+2}+c_r)/64,\quad b=v_2(H),\quad z=H/2^b,
\]

where `c_r=29` on the odd branch and `13` on the even branch. `N` is the original target; `H` and `z` are later actual checkpoints. Distinguishing them matters throughout.

| Statement | Status and quantifiers | What it does not imply |
|---|---|---|
| The initial actual word has length `L+6`, odd count `L+2`, and has not crossed coefficient one. | Uniform theorem, `parity:checkpoint`, `actual_parity.tex`. | No statement about the later actual valuation sum. |
| The checkpoint map on each parity branch of `r` is a bijective dyadic isometry. | Uniform theorem, `parity:isometry`. Every finite word has exactly one parameter class. | Small ordinary parameter is not shown to select a balanced long word. |
| `A_r(4L) <= floor(17L/8)` implies first descent by `5L+6`. | Uniform conditional theorem, `parity:balance`. | The premise remains unproved for all `r`; it is stronger than merely having a descent. |
| `(E_r^+(q))^2 <= 2rq` for all `r>=1`, `1<=q<=8192`. | A genuinely all-index bounded-window theorem supported by a finite rectangle and the trivial bound outside it, `gap:finite-excess`. | It does not control the growing endpoint `q=4L`. |
| The same excess estimate and the balance condition hold on the stored ranges through `r=12`. | Reported exact finite evidence. | No inductive or asymptotic inference. |
| Fixed-total primitive Fourier decay holds uniformly on compact means above `log_2 3`, with the stated cylinder and pair-total variants. | Uniform ensemble theorems, `passage:fixed-sum`, `tiltrenewal:fixed-sum`, `sourcecyl:fourier`, `sourcecyl:logarithmic`. | The actual source is not a random sample from any of these laws. |
| Full terminal odd integrality selects exactly the actual Syracuse word. | Exact equivalence, `passage:source-filter`, `sourcecarry:lattice`. | It provides no favorable value of its total. |
| Partial source bits plus the source-height interval select exactly zero or one word. | Exact equivalence and exact mass, `height:selection`. | There is no ordinary-height averaging gain below the mass of that selected word. |
| Within `r>=4`, `n<=3L-2`, actual survival above `N` is equivalent to the original coefficient barriers. | Uniform equivalence, `carryprune:barrier`, using the first-crossing theorem. | It does not establish that the barrier fails. |
| Real extrema, backward lift, slack occupation, and parameter precision formulas are exact. | Uniform identities/necessary tests in the stated classes. | Their formal feasible classes generally contain nonactual words and nonintegral endpoints. |
| Short additional actual prefixes exclude selected retained cells. | Reported exact finite certificates in `separated_block_certificates.tex` and `interior_cell_arithmetic.tex`. | They do not yet give a uniform source-precision bound or eliminate the bulk of carries. |

The first-crossing theorem is more flexible than the particular linear carry range. I inspected its statement and proof excerpt separately: `arithmetic_approximation.tex`, `approx:crossing` and `approx:crossing-budget`. At a first crossing with `K` odd inputs it bounds the offset by `K 3^(K-1)`, and guarantees actual descent if the starting value exceeds

\[
\tau(K)=\frac{K3^{K-1}}{2^{\lceil K\log_2 3\rceil}-3^K}.
\]

The report supplies both a polynomial sufficient threshold and the exact integer sufficient budget

\[
2^{133}K^{143}\le(3N)^{10}.
\]

This theorem does not assert that a crossing occurs, but it means the offset-transfer part need not restrict a new crossing theorem to a linear horizon.

## 3. Mechanisms that genuinely distinguish the actual problem

### 3.1 Original-target coefficient crossing controls the ordered offset

At a first coefficient crossing, every preceding multiplier is at least one. This restricts the positions of the odd inputs and bounds each contribution to the numerator. That ordering information is what makes the first-crossing theorem materially stronger than saying that the endpoint coefficient contracts. The robust product criterion in `parity:robust-multiplier` is another valid route when there is a fixed contraction margin.

The retained target is essential. `height:debt` measures the remaining cost after a censored prefix by

\[
y_n=\Lambda\zeta+F_m,\qquad
F_m<N-\Lambda\zeta.
\]

If the right side is nonpositive, no positive offset can make the endpoint descend. The actual `r=2` example in `height:residual-example` has a strongly contracting three-letter tail of mean `8/3`, yet its multiplier alone still places the endpoint above the original `N`. A theorem about contraction from `H`, `z`, or a rational restart must explicitly repay the initial growth from `N`.

### 3.2 Positive integer realization is a strong arithmetic condition

The full source congruence is

\[
B_n\equiv2^s-3^n z\pmod{2^{s+1}}.
\]

The extra bit supplies terminal oddness, and then forces every intermediate valuation to be exact. Merely integral terminal state modulo `2^s` does not suffice. The carry formulation `F_n=delta_z+2J` is the same complete condition, not an independent weakening.

This is why a real formal path can satisfy every original coefficient and height guard yet fail to be an actual integer orbit. The explicit finite-lifting example in `carrylift:countermodel` misses the integer endpoint by precisely the first allowed nonzero dyadic–ternary grid spacing while retaining all its stated formal guards.

### 3.3 Integer discreteness gives useful global restrictions, with a genuine directional gap

The exact products over distinct odd states in `constraint:sixth-power` and `constraint:ninth-power` use ordinary integer spacing and the absence of later multiples of three. They are stronger than generic real/2-adic trajectory identities. The resulting record theorem forces unbounded multiplier records on an aperiodic positive integer orbit; `constraint:multiplier-periodicity` proves that bounded cumulative multipliers, convergence of those multipliers to zero, and eventual periodicity are equivalent.

These are substantial structural facts. They do not choose the direction of a multiplier-band exit, and eventual periodicity does not identify the cycle as `1,2`. Increasing expansion excursions remain compatible with the aperiodic alternative. A new theorem would have to use the residual source to rule out that alternative or control the relevant target score.

### 3.4 The parameter map is exact but offers no precision amplification

The nested-power isometry makes the residual parameter available as an exact coordinate. The double dyadic logarithm in `paramcarry:double-log` is useful bookkeeping. It preserves, rather than amplifies, source precision. The identity

\[
v_2(U_{\epsilon,b}(a)-u)=b+s+v_2(X-Y)
\]

in `paramcarry:defect` locates the first missing parameter bit. The small ordinary size `u=O(log L)` gives no upper bound on the ordinary representative of the inverse class of an arbitrary formal word. A small source representative cannot be replaced by the ordinary inverse of the nested real exponential.

This coordinate can support a future arithmetic height theorem, but no such theorem follows from isometry alone.

### 3.5 Actual source exposure can remove a prescribed cell

The exact headroom identity in `blockcert:loss` is a genuine source-sensitive operation. Revealing actual cumulative positions consumes a nonnegative, exactly computable part of the maximal endpoint budget for the same cell. It preserves the original target and makes no claim that the required numerator is already attainable.

For the reported `r=4, J=71` cell, the selected suffix is excluded at actual prefix 19, and the endpoint independently of suffix at prefix 32. This is qualitatively stronger than exhibiting a formal approximation to that endpoint. But the table of interior cells is more sobering: some low cells remain until the actual first descent, while others require a substantial fraction of the actual prefix. The finite data therefore support using headroom as a useful certificate, not assuming uniformly short source exposure.

## 4. Proved obstructions to weak relaxations

These obstructions should be kept separate; each refutes a particular transfer or method, not residual descent itself.

### 4.1 Averaging and conditioning

1. **Density and Haar statements do not select these parameters.** The ordinary residual input family is extremely sparse, and all ordinary integer parameters are Haar-null. Fixed word-length residue statistics do not control the parameter-dependent endpoint `4L_r` (`background_density.tex`, `parity:isometry`). The permitted Lagarias 1985 note strengthens the diagnosis: at a residual first coefficient crossing, `N_r` is exactly the least representative left potentially exceptional by the surveyed cylinder theorem. This is a derived comparison in that note, not a new independent primary-source verification here.

2. **Full source conditioning is a point mass.** At fixed `z,n,s`, at most one composition passes the source filter, so every conditional Fourier coefficient has magnitude one (`passage:source-filter`). No complete-source mixing theorem is available in the proposed form because it would be false.

3. **Primitive cancellation does not imply fine-scale total variation.** `passage:tv-obstruction` gives distance tending to one for mean `8/5 > log_2 3`, from a support-size bound. At low mean, even primitive cancellation itself fails: `passage:low-mean` supplies a coefficient bounded below for `s/m<=21/20`.

4. **Deep conductors retain a real resonance.** The high-conductor obstruction `sourcecyl:barrier`, residual-source resonance `realoffset:residual-resonance`, and the boundary results in `deep_conductors.tex` identify a real profile instead of uniformization. The restrictions on the mean in those theorems matter. In particular, non-Haar periodization proved for means at least two cannot be silently used for all deficient residual means, whose upper limiting mean is `32/17<2`.

5. **Small probability still leaves many words.** A fixed inverse-power bound multiplied by an exponentially large fiber cannot yield an integer count below one. Even the elementary exponential ensemble descent theorem `sourcecyl:ensemble-descent` leaves an exponentially growing upper bound on exceptional representatives before division by the ensemble size. The issue is arithmetic selection, not lack of another qualitative almost-all statement.

6. **The selected height has unavoidable atom-scale discrepancy.** `height:granularity` gives a lower discrepancy of at least `1/(2M_0)` whenever the actual word is present. A general distribution theorem cannot uniformly remove this point without also using the adverse path event.

### 4.2 Real localization, suffixes, and moduli

7. **Recovering a carry is different from proving integrality.** An `O(log L)` suffix decodes an already integral carry from an `O(L)` list. Lifting a formal endpoint requires the strict grid condition

   \[
   h+k\log_2 3>s+\log_2 W.
   \]

   The sharp example `carrylift:countermodel` attains the first nonzero spacing. With a linear number of unobserved binary divisions, logarithmic ternary depth and an `O(L)` real window do not suffice (`carrylift:crt`, `carrylift:retainedspacing`).

8. **The optimal interval itself cannot exclude the last noncrossing total with a substantial middle left.** `residualexact:thirteen` proves width greater than two with thirteen steps left after a complete prefix; `residualexact:fourteen` covers a general censored cylinder. The interval must therefore contain an odd endpoint above `N`. This is an obstruction to that real hull, even if the hull is optimized perfectly. It is not an attainability theorem for the discrete numerator set.

9. **Sublinear suffix depth retains a linear bulk.** `bridgefront:bulk` and `bridgefront:count` construct guarded positive backward suffixes for a central band and show that `k=o(m)` retains `Omega(m)` endpoints. The test already retains both middle extrema, total checks, the stated congruences, and original-target guards. Increasing a logarithmic or other sublinear suffix search cannot by itself eliminate this bulk.

10. **Approximation can occur in the prescribed cell, with small-modulus agreement.** `cellround:saturation` is stronger than a generic narrow-interval example: it reserves switches and places formal words within the actual prescribed interior carry cell, preserving the actual prefix, fixed suffix, total, barriers, and each coprime modulus within the stated budget. Its infinite residual progression shows that this is not merely an isolated small example. These words do not satisfy the missing complete source congruence. The conclusion is individual-modulus coverage, or combined coverage only when the least common multiple fits the budget; it is not an obstruction to all growing-modulus or intermediate-state sieves.

11. **Small offset does not force simple formal words.** `slack:spike-family`, `slack:complexity-control`, and `slack:saturation` retain even linearly many source bits in the stated regime, a fixed suffix, and formal guards, while giving a large low-offset family with high factor complexity and fixed-modulus saturation. The exact carry phase is not imposed. The proper conclusion is that those relaxed premises do not yield the desired compression theorem.

12. **Zero carry is possible in actual pre-descent residual prefixes.** The report's exact controls include `r=5,n=660,J=0`, and analogous `r=4,6` pre-descent examples. A theorem excluding zero carry at every near-crossing prefix is already false. Such a claim must use the fixed objective or another additional source-dependent hypothesis; “small carry implies a long high-slack excursion” is a valid identity but is not an exclusion.

The sparse-slack theorem is positive but modest: at the fixed objective it forces two positive interior slacks and a strict loss `Gamma/6`. Its own budget does not force an unbounded number there. The reported candidate counts change by at most one in the four displayed cases. An already observed prefix with two defects subsumes that count premise (`slack:sparse`, `slack:two-defects`).

## 5. Is a fixed linear horizon too strong?

There are three different assertions:

1. Every residual input eventually descends below `N_r`.
2. Every residual input descends by a fixed constant times `L_r`.
3. Every unrestricted canonical tail satisfies the particular endpoint count `A_r(4L_r)<=floor(17L_r/8)`.

The report proves a route from (3) to (2), and (2) implies (1). The converses have not been proved. Even an earlier descent need not require this particular later tail count. Similarly, excluding actual survivors at `n=floor(17L/8)` is a more targeted condition than excluding every actual deficient-total word: deficient words that already descended are irrelevant.

The fixed linear bound is therefore **stronger than needed**, in a precise logical sense. The read material does not show it is false or even empirically implausible. All twelve reported full cases satisfy the balance target with room. The bounded-window excess certificate is also encouraging but has a different quantifier. Neither establishes the proposed rate.

The reason to relax the horizon is not merely philosophical. The first-crossing transfer already tolerates a much larger odd-count budget. Define the exact integer

\[
B_{\rm safe}(L)=\max\bigl(\{0\}\cup\{B\in\mathbb Z_{\ge1}:
2^{133}B^{143}\le[3(2^L-1)]^{10}\}\bigr).
\]

For sufficiently large `L`, this is of order `2^(10L/143)` up to fixed multiplicative constants. The following is a concrete new target:

> **Safe-budget residual crossing.** There is an `r_0` such that, for every `r>=r_0`, the actual orbit of `N_r` has a first coefficient crossing, and the number `K_r` of odd inputs through that first crossing satisfies `K_r<=B_safe(L_r)`.

Together with `approx:crossing-budget` and finite treatment of `r<r_0`, this gives actual residual descent. It allows polynomial horizons of any fixed degree in `L`, many subexponential horizons, and a range of exponential horizons. A simpler sufficient version is `K_r<=2^(eta L_r)` for some fixed `0<eta<10/143`, for all sufficiently large `r`.

This remains a difficult unproved source-specific theorem. It is not a consequence of an eventual crossing with no quantitative control: for a crossing outside the safe budget the ordered-offset sign would need separate treatment. Nor does residual descent alone establish universal Collatz convergence without the project's separate coverage argument.

The existing carry equivalence must not be carried to these longer horizons merely by changing `n` in its statement. Its published range is `n<=3L-2`. A larger-horizon argument can instead invoke the general crossing theorem directly, or reprove the barrier/cycle/height estimates with an explicit larger budget. The generic affine identities and source filter remain exact at arbitrary finite length; the particular local caps and sparse-slack numerical constants may require new bounds.

## 6. Ranked alternatives with exact targets and early failure criteria

### Rank 1: Safe-budget actual first crossing, with a flexible horizon

**Exact target.** The theorem in §5, or a stronger source-specific statement that implies it. The word must be the actual itinerary of the stated `N_r`, and the coefficient must include the known initial growth, not restart at `z` with coefficient one.

**Why first.** It uses a proved, unusually generous offset-transfer budget and avoids committing the source arithmetic to a particular linear deadline. It also avoids asking a global distribution theorem to distinguish a singleton.

**What a new mechanism must supply.** A restriction on the actual cumulative valuations, a source-sensitive record argument, or a well-founded certificate that forces the original coefficient across one within the budget. The current report supplies none of these uniformly; the proposed theorem is a research target, not a deduction.

**Early failure criterion.** Reject a purported proof as soon as its decisive inequality holds only in a free word ensemble, after replacement of the source by a rational periodic completion, or after resetting the original multiplier debt. An unbounded-time crossing statement also fails to meet this target unless its offset is controlled independently. Test local claims against the reported actual low-carry prefixes: those already refute several tempting universal drift/excursion assertions. No such test was run in this pass.

### Rank 2: Exact source-dependent exclusion of the discrete middle, across every surviving total

**Exact target.** Keep `r>=4`, `Gamma_0>1`, `n=floor(17L/8)`, the true source `z`, and every original barrier. For every `n<=s<=U_n`, exclude all positive compositions satisfying the complete source congruence and those barriers. Equivalently, after retaining a genuine actual prefix and a guarded backward suffix, show

\[
2^u Z-3^m x\notin\mathcal A_{m,u}(\bar U)
\]

for every candidate endpoint and compatible total, with the endpoint and source data kept from the same ordered word. Cases where normalization has already descended are handled separately.

**Why second.** This retains exactly the arithmetic event that the obstructions leave unresolved, and the short cell certificates demonstrate that source exposure can discriminate. It also makes proof obligations auditable. However, stated without an additional inequality or invariant, it is essentially the fixed stopping-time problem in different coordinates.

**Required novelty of mechanism.** A uniform source-dependent relation that removes discrete holes or carries without decoding a linearly long actual prefix for each input. Merely implementing full forward membership is trajectory replay: `bridgefront:forward` proves this directly.

**Early failure criterion.** Stop if the proposed lemma sees only the optimized interval, a sublinear suffix, generic factor complexity, or small coprime endpoint congruences; the report constructs countermodels for those information sets, including inside prescribed cells. Stop also if it handles only `s=U_n` and silently claims all deficient totals. Deeper coefficient depths `e=U_n-s` can have much larger carry windows. A proof confined to the top edge must state that limitation.

### Rank 3: A genuinely source-dependent loss or occupation bound at the fixed objective

**Exact candidate theorem.** For fixed constants `h>=0` and `c>0`, prove that any complete-source actual survivor at `n=floor(17L/8)`, `s=U_n` satisfies

\[
N_h=\#\{1\le i<n:U_i-S_i\le h\}\ge c n.
\]

The exact carry identity would then force

\[
J+1>\frac{c n\Gamma_n}{3\,2^{h+2}},
\]

removing a positive proportion of the low carry range. A complementary source-dependent off-barrier loss bound can remove a high-offset range through `slack:deficit` or the exact binary optimization. Such bounds would be partial progress unless their excluded ranges cover every candidate.

**Why only third.** The occupation representation retains order and gives an explicit consequence, and it is better scoped than demanding generic low complexity. But a lower occupation density does not follow from the one-sided slack motion; long actual high-slack excursions occur. It is a candidate missing source theorem, not an available positive tendency. The displayed fixed constants are to be established, not guessed from the ensemble model.

**Early failure criterion.** The statement must use its fixed horizon and full source. A proposed version for all near-crossing prefixes must pass the reported `r=5,n=660,J=0` control: at `h=3`, any proposed `c>2/660` is already false because only two interior positions have slack at most three. That single example does not disprove every smaller positive constant. A proof using the spike family's relaxed hypotheses fails because those hypotheses allow all interior slack to be logarithmically high. Showing two off-barrier positions repeats the existing theorem and does not approach a positive-density occupation bound.

### Rank 4: Fourier decay with a positive linear amount of division-budget slack

**Exact target.** For a fixed compact `K` inside `(log_2 3,infinity)` and fixed `epsilon>0`, prove arbitrary fixed inverse-power primitive decay for

\[
u/m\in K,\qquad m<k\le (u-\epsilon m)/\log_2 3.
\]

This is the open analytic region stated in `deep_conductors.tex`, with the parameter range nonempty as appropriate. Conditional translated versions would follow from the exact suffix law.

**Why fourth.** It is a clear, non-tautological mathematical theorem beyond the current result, and the present boundary counterexamples do not refute it. It may be worthwhile independently. It does not, on its own, get below one source-selected word, and therefore is not the strongest immediate route to residual descent.

**Early failure criterion.** Do not move the modulus in the old renewal induction and leave the triangle boundary argument unchanged: the extra `k-m` survives near the end of the strip. Do not enlarge the target to the near-budget resonance band, or drop compactness of the mean; the report gives genuine counterexamples. Before adopting it as the main Collatz task, specify an exact bad-event count whose new bound would be below one. Without that conversion it remains an ensemble theorem.

### Rank 5: The original fixed-endpoint parity-balance or excess estimate

**Exact target.** Prove `A_r(4L)<=floor(17L/8)` for every `r`, or the stronger endpoint excess bound `(E_r^+(4L))^2<=8rL` for `r>=6` together with the finite small cases.

**Why last in this strategic ranking.** It has the clearest finite evidence and a clean implication, so it remains an excellent benchmark. It imposes the most specific deadline and distributional margin among the stopping targets listed here. The exact parameter classifier supplies no control on this diagonal choice. The rank is about choosing a new research obligation, not about the truth probability of the conjecture.

**Early failure criterion.** Any argument using only fixed-`q` binomial counts or the `q<=8192` theorem has changed the quantifier. Any proof using only repetition restrictions has omitted nonrepetitive words. A finite failure of the balance target would refute this target but would not refute eventual residual descent or the safe-budget crossing target.

## 7. Additional lessons from the permitted literature notes

The useful contributions are scope diagnostics, not new pointwise estimates.

- The Lagarias 1985 review identifies the residual integer as the least representative of its first-crossing cylinder. Thus proving descent for every other representative may leave precisely this source untreated. Its cycle comparison also correctly retains the open-segment endpoint term before using no-descent guards and a logarithmic-form lower bound.
- The Lagarias 1990 review distinguishes a rational periodic completion for every word from actual agreement with the prescribed source. Its odd-valuation version costs the terminal extra bit. Negative-anchor precision bounds control uninterrupted shadows at a fixed anchor, not arbitrary later revisits or the accumulation of source-dependent defects.
- Numerator occupancy estimates over families of words are not exclusion theorems for the source-selected word. The modulus hypotheses in those estimates also prevent using them interchangeably with ternary Fourier results.

I did not independently inspect those primary historical articles during this pass. Their exact algebraic comparisons can be followed in the permitted notes, but their bibliographic theorem attributions remain the notes' source audit.

## 8. Actual read coverage and verification limits

All of the following report files were read in full, including every nested input in the assigned set. A truncated initial combined display was repaired by rereading the affected part of `rational_constraints.tex`; no skipped mathematical section is represented as read.

### Main assigned sections

- `research_report/sections/background_density.tex`
- `research_report/sections/rational_constraints.tex`
- `research_report/sections/actual_parity.tex`
- `research_report/sections/parity_gap.tex`
- `research_report/sections/first_passage_offsets.tex`
- `research_report/sections/source_cylinders.tex`
- `research_report/sections/source_height_gap.tex`
- `research_report/sections/residual_carry_pruning.tex`
- `research_report/sections/residual_bridge_problem.tex`
- `research_report/sections/separated_block_certificates.tex`
- `research_report/sections/interior_cell_arithmetic.tex`

### Nested main-section inputs

- `conductor_corollary.tex`
- `paired_bridges.tex`
- `conditional_obstructions.tex`
- `source_cylinders_core.tex`
- `source_logarithmic_precision.tex`
- `source_equidistribution.tex`
- `exact_source_descent.tex`
- `height_selection_and_debt.tex`
- `carry_lifting.tex`

All names in this and the next two lists are under `research_report/sections/`.

### Assigned appendices

- `tao_uniform_renewal.tex`
- `source_arithmetic_appendix.tex`
- `source_gap_appendix.tex`
- `carry_precision_appendix.tex`
- `residual_extrema_appendix.tex`
- `residual_parameter_appendix.tex`
- `residual_slack_appendix.tex`
- `separated_block_moduli.tex`

### Nested appendix inputs

- `real_offsets_moments.tex`
- `real_offsets_profile.tex`
- `source_equidistribution_proof.tex`
- `source_interval_windows.tex`
- `real_exact_mean.tex`
- `real_lower_tails.tex`
- `real_support_carries.tex`
- `deep_conductors.tex`
- `carry_lifting_appendix.tex`

This is 37 complete report files, comprising the 7,144 lines reported by the initial file count.

### Additional permitted or targeted supporting reads

- Full `LAGARIAS_1985.md` and `LAGARIAS_1990.md` in `/workspace/scratch/40257adf18ad/collatz-related-review/research_directions/related-work-dyadic-holomorphic-2026-12-08/`. The truncated beginning of the 1990 note was reread separately. Together these are 1,083 lines.
- The `approx:crossing` statement, proof, budget, and neighboring threshold/envelope discussion in `research_report/sections/arithmetic_approximation.tex`, approximately lines 565–683, inspected to assess a relaxed horizon. I did not read that whole file in this pass.

### Deliberately withheld

- `/workspace/scratch/40257adf18ad/collatz/CONTINUATION.md`
- `/workspace/scratch/40257adf18ad/collatz/research_report/README.md`
- `research_report/sections/limits_next_steps.tex`
- `research_report/sections/subsequent_plan.tex`
- `research_report/sections/source_selection_next.tex`
- `research_report/sections/paper173_compression_target.tex`
- The related-work review directory README and its report integration note.

No repository file was edited, no publication action was taken, and no broad tests, new trajectory experiments, or Lean replay were performed. Reported receipt totals and finite control values were read, not independently recomputed. This memo is the frozen initial assessment; comparison with the designated plan is a separate subsequent phase.

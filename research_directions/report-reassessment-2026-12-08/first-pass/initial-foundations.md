# Independent first-pass assessment: foundations, certificates, and ranks

Date: 8 December 2026. Scope: the report sources listed at the end of this memo, before consulting the designated immediate-next-step material. This memo is frozen after its first completed write. It is an assessment of the mathematical direction, not a replacement report chapter or a claim to have rerun its recorded computations.

## 1. Judgment before reading the plan

The strongest prospective route in the material reviewed is **source-specific actual trajectory arithmetic that forces a first coefficient crossing within a quantitative budget**, or an equally explicit reduction below the retained original target. The positive reason is concrete: the report has already bounded the ordered affine offset at the first crossing and made that bound polynomial in the odd count. A proof of a sufficiently early actual crossing would therefore finish a real descent argument rather than merely certify another representation of the problem. The strongest negative reason is also concrete: nothing reviewed proves the required crossing for an arbitrary prescribed member of the residual family, and neither finite-prefix equidistribution nor exclusions of simple words imply its signed parity balance.

My second choice is **adaptive construction of smaller sources at later actual checkpoints**, with inverse descriptions whose complexity is allowed to grow and whose ternary guards are built into the construction. The exact integer source test and complete limited-template decisions are useful starting points. However, the existing negative results make another fixed catalogue, a fixed pump expression, or a polynomial parametrization of finitely many runs an implausible general continuation for the designated residual anchors.

I would not prioritize further intrinsic-rank calculations, larger ordinal codomains, exhaustive enumeration of the rational generator, or incremental enlargement of the old phase/tail grammar as the principal route to a Collatz proof. Their existing achievements are genuine, but their established conclusions stop before the missing arithmetic coverage premise. This judgment does **not** exclude all ordinal methods, all inverse methods, or all grammars; it concerns the specific information and transition relations actually studied here.

This ranking is relative, not a prediction of imminent success. Confidence is high in the distinction between proved infrastructure and unproved coverage, moderate in the ranking of these directions, and low that the reviewed results currently contain a near-complete route to universal Collatz. A theorem for the sparse family `N_r = 2^(2*3^r+1) - 1` would be important family progress; no reviewed reduction makes it sufficient for all positive integers.

## 2. What is established, and what is an equivalent reformulation

Paths below are relative to `/workspace/scratch/40257adf18ad/collatz/research_report/` unless otherwise specified.

### 2.1 The finite certificate calculus is substantive and reusable

`sections/guarded_descent.tex`, labels `red:certificate`, `cert:parity`, `cert:inverse`, `cert:sound-complete`, `red:source-map`, and `cert:pullback`, gives a precise certificate language. With actual forward word `P` from `N`, a proposed inverse word `Q`, and common checkpoint `Y`, the candidate is

\[
m=\operatorname{Inv}_Q(F_P(N)).
\]

For a bare parity word, positive integral inversion is sufficient for its actual unrestricted path. Additional maximality, lower-bound, or stopped-execution guards remain separate obligations. For an affine first-descent certificate the least member of the guarded residue class must pass the strict endpoint test, not merely a larger sampled member. Pulling every source guard back through the whole accumulated prefix retains a valid class in the original variable.

These are nontrivial correctness and reuse results. They prevent recurrent mistakes: replacing the original target by a larger local checkpoint, dropping the ordered offset, silently weakening a guard when clipping a word, or checking only an integral terminal expression without the additional language hypotheses. The small controls at `cert:compose` and `cert:cutoff` exhibit actual failures of slope-only or local-descent reasoning.

`sections/arithmetic_reductions.tex`, `arith:integer-test`, packages the same mechanism as

\[
m=(AN+B)/D,\quad D\mid AN+B,\quad 0<AN+B<DN,
\]

with exact margin `D(N-m) = (D-A)N-B`. A positivity identity can solve the margin while leaving divisibility completely unresolved. That separation should remain central to any new construction.

By contrast, `red:induction` says universal reduction coverage, universal first descent, and Collatz are equivalent. It is the correct completion theorem; it is not evidence that the required certificates are available. A certificate for one family transfers convergence to a smaller obligation. It proves convergence for every family member only if those smaller obligations are also closed. `limits:minimum` properly distinguishes a least nonterminating input from a minimum *on* a hypothetical nontrivial cycle: a smaller source can feed a cycle from outside it.

### 2.2 Total constructors have honest gap outcomes

`sections/selectors.tex`, `hier:totality`, proves that each fixed-tier selector terminates, and successful outputs are sound on guarded dyadic classes. Its drain continues only through a supplied finite descent word and retains `N`; the strict continuation `N <= z < y` independently bounds the same-tier loop.

The coverage theorem `hier:relative` is explicitly relative:

\[
\bigcup_r A_r=\{n>1:\exists k\ge1,\ C^k(n)<n\}.
\]

A known witness of at most `T` shortcut steps implies acceptance at tier `T`. This does not provide a tier bound for an arbitrary input. Searching unboundedly through the tiers is a semidecision unless an independent success theorem is supplied. The strictness result `hier:strict` shows that no fixed finite tier suffices for that frozen hierarchy, but every displayed separating class already has a finite successful tier and an explicit descent. It supplies no input that fails at every tier.

`sections/actual_phases.tex`, `phase:square`, `phase:clipping`, and `phase:budget-complete`, provides the more flexible finite tool: actual maximal phases are independently finite, their first halved checkpoint is below `n^2`, clipping finds the first crossing of the retained target, and a prescribed phase budget is complete for descents within that budget. Its step bound is

\[
3(2^P-1)(B-1)+2P.
\]

No theorem bounds the successful `P` for every input. The `n_38` example is informative: broadening to actual maximal phases removes the old structural `1100` admission failure, but it still needs 123 phases for first descent. Tool completeness for a finite horizon is different from a bound on the horizon.

### 2.3 The dyadic and rational constructions locate, rather than discharge, coverage

`sections/background_dyadic.tex`, `bgdyadic:conjugacy` and `bgdyadic:inverse-series`, supplies exact equivalence between `k` matching parity bits and congruence modulo `2^k`, plus the classical inverse series. Its precision statements need no real boundedness of the orbit. `bgdyadic:orbit-rationality` says rationality of `Q(x)` is equivalent to eventual periodicity of the actual orbit, and implies rationality of `x`. The converse rational-image assertion is the Periodicity Conjecture, not a proved preservation law.

`sections/rational_coverage.tex`, `rat:total`, constructs a genuinely total injective rational generator `G` by a decreasing ordinary integer index. But `rat:coverage` identifies its positive integer image with the already terminating basin. The denominator-three criterion `rat:denominator-three` is exact:

\[
n\text{ reaches }1\iff 3Q(n)\in\mathbb Z,
\]

where `Z` means ordinary integers. On that basin the decreasing index is `-3Q(n)`. Proving this is an ordinary integer for every positive `n` is the missing coverage theorem, not a consequence of the conditional decrease.

There is one unconditional arithmetic termination result here that should not be underrated: `rat:denominator-clear` proves that every positive element of `Z[1/3]` reaches a positive integer, using `a+3^m` for the specified representation transitions while `m>0`. Its scope stops exactly when the integer problem starts. It cannot be extended to all positive odd-denominator rationals: the `1/5,4/5,2/5` cycle retains denominator five.

The nested `sections/tree_approximation.tex` gives finite computable approximants for any `N`, but `treeapprox:stabilization` makes bounded index exactly equivalent to convergence. For `2^k >= N`, `treeapprox:finite-hit` makes integrality of the selected approximant exactly equivalent to a hit by time `k`. Denominator cancellation there is a precise detection mechanism, not an independently weaker criterion.

The nested `sections/background_reconstruction.tex`, `bgapprox:reconstruction-height`, sharpens the warning. Bounded reconstruction height of `N` is automatic; bounded height of `Q(N)` would prove eventual periodicity, still requiring cycle selection; bounded compatible generator index would prove membership in the basin of one. The distinct minima cannot be exchanged. The primitive Collatz inverse matrices have determinants 2 and 6, so Euclidean termination of ordinary continued fractions is not transferred by the analogy alone.

### 2.4 Arithmetic restrictions add real information

Several results go beyond restatement:

- `smaller:inverse-decision` completely decides a smaller direct ancestor within the one-odd-run template, including the incomplete `b=0` case. `arith:two-phase` extends this to two full phases with `O((log N)^2)` integer candidate tests, retaining possible intermediates above `N`. These are candidate-count assertions, not unit-cost bit complexity claims.
- `arith:uniform` constructs a six-phase smaller-source merger for every exponent `L ≡ 19 mod (2*3^13)`. Its exact guard and margin prove an infinite class. Its intersection with the designated `L_r` is **only `r=2`**. It must not be presented as uniform progress across those residual indices.
- `smaller:ternary-depth` and `arith:checkpoint-depth` force inverse odd depth from congruence to one modulo powers of three. At initial odd checkpoint `p` of `N_r`, the bound is at least `p+r+2` odd steps, strengthened to `p+r+18` for `r>=65` using the explicitly supplied finite first-hit paths. These inequalities are not statistical extrapolations.
- `approx:two-phase-classification` classifies every smaller two-complete-phase source at the specific second checkpoint `W_r`: final even length `d=D`, deficit `1<=K<=r`, `c=L_r+1-K`, `a=K+h`, even `b` with `v_3(b)=K-1`, and the exact resonant integer test `3^h > 2^(h+b+1)`. The removal of the offset from this test is justified by integer spacing in that branch; it is not a general affine rule.
- `approx:algebraic-bands` genuinely applies a full algebraic-root approximation argument: it excludes `K=r` for every `r` and requires `3^(7K-6r) < 10^21(r+1)^3` for every surviving two-phase source. It combines a uniform large-parameter bound with finite exact small cases. It does not eliminate the substantial interior deficit region or inverse words with more phases.
- `approx:crossing` bounds the ordered offset at a first coefficient crossing by `s*3^(s-1)`, and, using the stated Rhin estimate, gives a polynomial exceptional-size threshold. This is the positive bridge with the clearest remaining dynamical premise.

These claims retain their external-input and evidence boundaries: Yu and Rhin are theorem inputs, not established by the finite controls; the report says the Rhin statement was checked in Siefken's research application and the original chapter's full proof was unavailable. This first pass has not independently re-audited those primary papers or the stored finite inventories.

## 3. What the negative results tell us to stop expecting

### 3.1 Increasing a fixed grammar is not a coverage argument

The infinite family theorems in `structured:pattern-exclusions` are substantial within their quantified scope: motifs have width at most sixteen and exclude the all-ones case; defects satisfy `1<=c<=65535` and exclude `1,5,17`. They arise from verified contracting rational-center prefixes plus finite exceptions. Their remaining negative centers have no contracting prefix and force unbounded first-descent times along increasingly accurate positive lifts (`structured:dichotomy`).

`structured:complete-tails` then shows that even the whole first input-dependent alternating tail can fail to repay the earlier expansion. `structured:reset-obstruction` shows a whole congruence class where a maximal `1100` phase occurs before the grammar permits it, regardless of the number of allowed tail stages. This is a raw-language obstruction, not a public-selector or divergence theorem.

`sections/families_parsers.tex` proves exact tiers and finite budgets for specified languages, with real guard subtleties: terminal maximality needs an extra parity bit; a bare tail must start above one; the connector cap `b<=B` is an admission condition, not a trajectory law; the adaptive burst bound is proved for the named subclass, not all generic descending burst words. The general maximal-phase verifier already avoids the particular `1100` defect. More grammar engineering becomes mathematically decisive only when paired with a successful input-derived bound or a covering theorem.

### 3.2 The residuals evade entire inverse descriptions

`smaller:explicit-obstruction` excludes **all** one-phase direct ancestors of every `N_r`, with no fixed bound on run lengths. `smaller:forward-window` restricts possible one-phase mergers inside the initial odd ascent to `p=1,...,r`; the recorded 8606 tests cover only `r=1,...,8`. `arith:first-checkpoint` shows that allowing two phases into the first completed phase merely returns to this same initial-checkpoint window. `arith:delay` excludes one-odd-run mergers for a proportional window after the ascent, with sufficient condition `L>=3t-1`.

At cofactor anchors `A_(r,k)=3^k*2^L_r-1`, `approx:anchor-depth` is especially constraining: each fixed `(Q,k)` can hit at most one residual index. `approx:word-families` rules out infinitely many hits from a fixed single-pump family for fixed `k`, from fixed bounded expressions with odd-containing pumps at `k=1`, and from finitely many runs with fixed polynomial lengths in `3^r`. The restrictions differ and must not be conflated: the bounded-expression result does not allow arbitrary pure-even pumps, and its anchor is specifically `k=1`.

The remaining two-phase region is not small merely because two boundary mechanisms are excluded. `approx:yu` requires `log b > sqrt(1+r/10^15)-1`; this excludes every polynomial `b` eventually but leaves exponential-scale lengths. The algebraic root degree grows exponentially with `r-K`, producing the explicit degree cone rather than a full contradiction. Thirty-six complete finite-parameter gaps are evidence against the simple two-phase strategy, not a uniform theorem.

### 3.3 Finite-feature ranks fail for reasons that ordinals cannot repair

`sections/rewriting_barriers.tex`, `rw:exact-work`, proves exact administrative normalization work. The odd dynamic rule replenishes its budget (`rw:odd-replenishment`). `rw:lift` shows that a full rewrite potential of the stated kind restricts to a strict arithmetic potential; supplying the latter is the unresolved part. Repackaging the arithmetic in strings does not automatically weaken that obligation.

The local countdown `bar:countdown` is exact for repeated expanding blocks. The common-center theorem `bar:common-center` even handles arbitrary switching within a common-fixed-point dictionary. But exhausting that dictionary may simply end at an uncovered state. With distinct centers, every maximal switch in the specified prefix-free calculus is resonant (`bar:forced-resonance`), and reset depths are unbounded with the whole incoming finite valuation vector fixed.

The polynomial-valuation collision theorem `bar:polynomial-collision` excludes any rank depending only on a fixed finite list of polynomial valuations, a fixed dyadic residue, and bit length, into **any** strict well-order. `sections/rational_rank_obstruction.tex`, `constraint:rational-rank`, likewise excludes fixed finite residue-dependent tuples of real rational functions for every shortcut or odd-accelerated step. These are rigorous reasons not to search the same feature space with a more elaborate ordinal formula. They leave history, retained targets, unbounded features, and selected checkpoint relations open; they do not show those alternatives work.

`sections/call_ranks.tex` computes exact height `omega^2` for arbitrary resets and `omega` for quadratically bounded resets. The difference is caused by the allowed call graph, including unreachable states and infinite setup branching. `sections/ordinal_calibration.tex`, `cal:basin`, computes the exact hitting-time rank on the already terminating ordinary basin; artificial copying produces larger ordinals without new arithmetic information. The conditional checkpoint-transfer interface still requires total rank, universal finite coverage, and universal finite progress. None of these facts is a proof-theoretic lower bound for Collatz or a reason to seek larger ordinals next.

### 3.4 Density and large computations do not fill the pointwise gap

`sections/density.tex` carefully proves densities of named accepted subsets, including control of the infinite union of cutoff exceptions (`dens:prefix-cover`). Those results quantify actual gains. They are not densities of entire selectors, and first-descent subset density is not by itself a convergence theorem for that subset.

`sections/inverse_density.tex`, `smaller:density-obstruction`, gives positive-density failure of the whole one-phase inverse template within its stated ambient classes. This complements the explicit residual obstruction and rules out a belief that merely lengthening that template will asymptotically cover everything.

`rat:sparse-indices` shows the cost of exhaustive generator enumeration: integer outputs are sparse among indices. The stronger quoted inverse-tree asymptotic sharpens that search restriction, but neither bound prohibits a targeted inversion method. It gives no reason to expect a simple exhaustive cutoff to provide the missing universal cover.

`sections/search_evidence.tex` and `sections/evidence.tex` distinguish complete local interval coverage, individually huge trajectories, uniform family certificates, and compressed cycle exclusions. The distinction is essential. The recorded historical Lean layers support internal semantics, arithmetic transport, phase construction, and call ranks. Serialization, full parser behavior, source priority, provenance, and return events do not all have a completed refinement theorem. No new mathematical direction follows from counting tests or declarations.

## 4. Effect of the newly reviewed Bernstein and Lagarias work

I read the substantive mathematical portions of the permitted per-paper reviews, but deliberately did not read their final recommendations. Their new contribution to this assessment is primarily a sharper audit of transfer conditions, not a new convergence theorem.

The Bernstein review, Sections 2–5, confirms the state/code direction, the distinction between iterating `Phi` and iterating Collatz, and the clock conversion from a shortcut word of length `k` with `s` odd steps to `k+s` ordinary steps. The permutation-cycle lifting results for `Phi mod 2^n` do not bound the arithmetic orbit. The denominator-three criterion is classical, and a full-measure dyadic claim would not settle all positive integers, which themselves form a null set.

Its source-specific residual specialization is useful but not a parity-balance theorem: for each branch of the parameter, the checkpoint map and its parity code induce finite isometries, so every fixed finite word occurs at one appropriate parameter residue. Exact binomial counts at fixed length do not control the one prescribed parameter at the moving horizon `4L_r`. In particular, there is no uniform prohibition of bad finite words at a fixed length. A source-size or parameter-size argument must do additional work.

The Lagarias review, Sections 1–7, reconstructs the unique rational periodic completion

\[
p_w=B_w/(2^{|w|}-3^{s(w)}).
\]

The actual finite-prefix condition for a prescribed source is still `z ≡ p_w mod 2^|w|`. A repeated exact valuation word with division total `S` needs the extra terminal bit: `v_2(z-p_W)>=kS+1` for `k` copies. For a negative anchor `p_W=-u/d` and positive integer source `z`, this gives the real source-height budget

\[
kS+1\le v_2(dz+u)\le\log_2(dz+u).
\]

This is a rigorous local budget, and a good consistency check on proposed resets or repeated blocks. It does not bound the sum over an unbounded sequence of changing anchors. Zero-defect blocks at a fixed center preserve the same chronological completion, so they cannot be counted as newly independent approximations. The period denominator, coprime to six, is also different from the chronological completion denominator dividing `d*3^i`; those height accounts cannot be merged without proof.

The numerator-counting bounds are aggregate occupancy bounds, with coprimality restrictions that matter. They do not force the uniquely selected source word to be absent. In particular, canceling powers of three modulo the counting modulus does not transfer to a modulus `3^k`. This supports prioritizing a source-specific arithmetic estimate rather than treating a counting theorem as the missing pointwise selection theorem.

The Bernstein review's Section 6 also gives a useful limit on the complex viewpoint: for the selected cosine interpolation its integer derivative multiplier equals the parity-word coefficient, but adding `sin(pi*z)G(z)` preserves every integer trajectory and changes derivatives. That bridge recovers an existing parity quantity; it provides no new bound on it. I did not assess the separate holomorphic review in this assignment.

## 5. Ranked directions and falsifiable targets

### Rank 1: force an actual coefficient crossing for the prescribed source

**Proof target.** For the designated residual family, prove that an actual first coefficient crossing occurs with at most

\[
S_r=2^{\lfloor(10L_r-133)/143\rfloor}
\]

odd steps for all sufficiently large `r`, and settle the remaining finite inputs. This is precisely the sufficient budget `approx:residual-budget` under `approx:crossing`; it retains the original target `N_r`. A cleaner but stronger candidate test is `s_cross(N_r)<=L_r^2` for all sufficiently large `r`, with an explicit cutoff. Any fixed polynomial bound in `L_r` would eventually lie inside the existing sufficient budget. I am proposing this as a falsifiable research target, not asserting it as a conjecture already supported by a proof.

The published-in-report linear target `A_r(4L_r)<=floor(17L_r/8)` is sufficient, but is substantially stronger than what this first-crossing route actually needs. It would be a mistake to let failure of that particular sharp estimate retire the weaker crossing program. Likewise, an unsigned mismatch count, a finite word-complexity exclusion, or a typical-source drift estimate does not prove this target.

**What would count as progress.** A deterministic inequality that retains the exact source, controls enough of the cumulative signed parity contribution to force a multiplier below one, and has explicit quantifiers in `r` and the growing horizon. Alternatively, prove the original integer margin directly at a concrete actual endpoint. A complete counterexample to a proposed polynomial or linear bound would refute that quantitative target without refuting Collatz or the broader crossing program.

**Bottleneck and evidence against.** Exact finite parameter isometry permits arbitrary finite bad words; the actual source selection at growing precision is the hard part. The report supplies no mechanism that rules out an exceptionally long actual expanding prefix of a prescribed `N_r`. Long lifts near negative rational centers prove that bounded-prefix and fixed-block reasoning cannot suffice. The recorded actual successes through `r=12` are useful controls, not an induction.

**Why ranked first.** It uses a positive theorem that has already separated and paid the affine-offset cost. A successful new source-dependent estimate would produce descent immediately. It does not spend most of its effort excluding another certificate language that might never have covered the source.

### Rank 2: build adaptive smaller-source mergers beyond the excluded inverse templates

**Proof target.** Construct an explicitly defined family `P_r,Q_r,m_r` for infinitely many unbounded residual indices, and ideally all sufficiently large ones, such that `P_r` is an actual prefix of `N_r`, the complete guards of `Q_r` hold, and

\[
D_r\mid A_rN_r+B_r,\qquad
0<A_rN_r+B_r<D_rN_r.
\]

Here `A_r,D_r,B_r` are the unreduced integer reduction data of `P_r,Q_r`, not the report's unrelated tail odd-count notation. A first milestone must hit unboundedly many residual indices, not just another exponent class whose intersection with `L_r` is finite. A successful all-`r` theorem would give reduction certificates for this family; universal Collatz still requires closure outside it.

The construction should make the ternary congruence and positive margin simultaneous design constraints. Its word description must visibly escape the exact hypotheses of `approx:word-families` if it uses those cofactor anchors: e.g. genuinely growing phase structure or arithmetic digit-dependent lengths, rather than relabeling a fixed pump expression. Later actual checkpoints are legitimate alternatives, but cannot be freely selected formal endpoints. If the source path has an intermediate checkpoint above `N_r`, it must be retained as in `arith:two-phase`.

**What would count as progress.** An infinite new residual-index family with an independently bounded construction and exact margin is a real constructive gain. A uniform source bound or an amortized parameter descent for the constructor would be more valuable than increasing its finite search cap. Conversely, a proved failure of a proposed adaptive parametrization should be treated as a reason to change the parametrization, not as evidence against Collatz.

**Bottleneck and evidence against.** The one-phase route is uniformly excluded at `N_r`; shallow inverse depth and early checkpoints are excluded in wider settings; each fixed prefix/anchor pair covers at most one `r`; several broad variable descriptions have only finitely many hits. The successful six-phase merger and the complete finite decision algorithms show the method is real, but they do not presently suggest how to satisfy the growing ternary requirement while keeping the source below the retained target.

**Why ranked second.** It directly targets the universal certificate interface and can use congruence arithmetic unavailable to forward slope estimates. It has, however, much stronger accumulated counterevidence against its currently manageable descriptions than the first-crossing target has against its full actual-word formulation.

### A useful supporting problem, with lower priority for the main goal

The universal statement “there is no smaller two-complete-phase source at `W_r` for any `r>=1`” is a precise falsifiable arithmetic problem suggested by the 36 recorded full decisions and the boundary exclusions. A proof would settle the entire remaining `(r,K)` region or a counterexample would identify the first surviving mechanism. Its value is diagnostic. It is an **exclusion** theorem, so solving it does not itself supply a descent or a smaller obligation. The exponential degree cost in `approx:algebraic-bands` explains why merely repeating the boundary method is unlikely to settle the interior without an additional idea.

## 6. Limits of this first pass and confidence

I independently followed the displayed elementary arguments, compared quantifiers, and checked how the claimed mechanisms would enter the final induction interface. Several longer results are presented in the report as proof mechanisms, key reductions, finite inventory dependencies, or cited deep inputs. I have not independently verified all linked source notes, rerun any computational receipt, rebuilt Lean, or certified the report's entire theorem graph. This memo therefore evaluates the report at its stated proof boundary rather than promoting all recorded evidence to a fresh audit.

The report is unusually explicit about most limitations. My criticism is strategic: extensive rigorous infrastructure and many infinite exclusions do not yet combine into a source-selection theorem. The strongest missing step remains an assertion about the actual orbit of the prescribed positive source, at a horizon that grows with that source, with the initial expansion still charged to the original target. Confidence in this diagnosis is high. Confidence that the first ranked target is the best use of the next research cycle is moderate, since other report directions were assigned to other reviewers and a useful new source-specific estimate may change the ranking. No withheld plan has influenced this memo.

## 7. Reading record and withholding record

### Report files actually read

The following 24 source files were read, including their displayed proofs. The two parser/density files were first read with proofs extracted separately, then their omitted proofs were read as a second pass. The two nested inputs were discovered from the permitted files; no main report or README was needed.

1. `sections/introduction.tex`
2. `sections/background_dyadic.tex`
3. `sections/guarded_descent.tex`
4. `sections/background_termination.tex`
5. `sections/rational_coverage.tex`
6. `sections/tree_approximation.tex` — nested input of rational coverage.
7. `sections/selectors.tex`
8. `sections/actual_phases.tex`
9. `sections/structured_families.tex`
10. `sections/smaller_obligations.tex`
11. `sections/background_approximation.tex`
12. `sections/background_reconstruction.tex` — nested input of approximation background.
13. `sections/arithmetic_reductions.tex`
14. `sections/arithmetic_approximation.tex`
15. `sections/families_parsers.tex`
16. `sections/density.tex`
17. `sections/inverse_density.tex`
18. `sections/call_ranks.tex`
19. `sections/ordinal_calibration.tex`
20. `sections/rewriting_barriers.tex`
21. `sections/rational_rank_obstruction.tex`
22. `sections/search_evidence.tex`
23. `sections/evidence.tex`
24. `sections/arithmetic_supplement.tex`

Permitted new-review sources were read at these paths:

- `/workspace/scratch/40257adf18ad/collatz-related-review/research_directions/related-work-dyadic-holomorphic-2026-12-08/BERNSTEIN_1994_1996.md`: lines 1–576, covering the mathematical audit through Section 7. Section 8 recommendations and concluding audit receipt were not read.
- `/workspace/scratch/40257adf18ad/collatz-related-review/research_directions/related-work-dyadic-holomorphic-2026-12-08/LAGARIAS_1990.md`: lines 1–610, covering the assessment and mathematics through Section 7. The final reading-cautions/recommendations and review record were not read. The opening assessment was explicitly within the allowed file; it does not contain the report's designated immediate-next-step section.

No linked source note was opened merely because a report source command referenced it. The reviews contain links or references to continuation material; those links were not followed. Mathematical specializations stated inside the permitted reviews were read as part of the reviews themselves.

### Explicitly withheld and unopened

- Every `CONTINUATION.md`, including the project and related-review continuation records.
- `/workspace/scratch/40257adf18ad/collatz/research_report/README.md`.
- `sections/limits_next_steps.tex`.
- `sections/subsequent_plan.tex`.
- `sections/source_selection_next.tex`.
- `sections/paper173_compression_target.tex`.
- The related-work review directory's `README.md` and report integration note.
- As an extra precaution, the final recommendation sections of the two permitted reviews listed above.

The permitted report sections themselves contain cross-references to future work and summaries of missing premises; these were necessarily seen. None of the designated plan files was consulted, and this memo was written before any comparison with them. No repository file was changed, no external material was published, and no broad test or Lean rerun was performed.

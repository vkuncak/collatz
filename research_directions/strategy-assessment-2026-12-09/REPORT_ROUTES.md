# Assessment of the preserved endpoint and Mersenne routes

Date: 9 December 2026. Prepared from the consolidated repository for the current comparative assessment. This note is a reading and mathematical-scope assessment, not a new proof, experimental run, Lean replay, or independent external review.

## Conclusion

Keep smaller-source mergers inside the sufficient set `S = {x > 0 : x = 20 mod 27}` as the main proof search. Its induction objective has a published route to every possible counterexample. The older endpoint program has substantial exact results, but its remaining steps are not merely technical cleanup: it lacks a prescribed-source occupation bound, then still needs other endpoint cases and a global coverage/closure argument.

Among the older routes, retain two sharply defined secondary projects. First, an adaptive inverse construction should produce original-target descent or a smaller-source merger on an **explicit unbounded Mersenne parameter family**. Second, a source-sensitive forward argument may aim at the broad first coefficient-crossing budget, rather than the much stronger existing linear endpoint deadline. Do not restart generic lattice optimization without a theorem using information that the saturated congruence lattice has discarded.

The main research value of the older work is its exact interfaces and carefully scoped barriers. They tell us what a new idea would have to prove and rule out several tempting substitutes for that proof.

## 1. What is already established in the report

The relevant work is already incorporated into the 484-page edition. A directory with a late name is not automatically a result outside the PDF: `endpoint_progress.tex` includes the full-exposure, endpoint-height, endpoint-band and endpoint-selection results; `critical_reassessment.tex` states their remaining gaps. Later recursive sufficient-set, annulus-forward and sequence-existence material is outside this edition and is assessed separately by the other lanes.

### Growing families really have been excluded

The strongest older endpoint theorem is the attained maximum and all-completion exclusion for interrupted cumulative-cap families. One concrete corollary covers `K = 2 floor(3m/8)` positions, partitioned into positive even blocks with at most `floor(m/200)` restarts, for `m >= 3049`, provided every block satisfies its all-prefix cumulative cap. Every remaining completion then misses the retained central band. These are uniform theorems over growing families, not merely observations at sampled parameters.

The same work identifies the formal coverage threshold: with a specified sublinear restart schedule, the boundary lies at `K = 2m/3` capped positions. Below it by a fixed proportional margin, suitable formal near-completions remain. This explains why improving a finite cap calculation without bringing in new source information can stop helping.

What is not proved is that **every actual surviving word of the prescribed source belongs to one of those capped families**. Cap exit, dictionary escape, and leaving a previously excluded language are not descent events.

Sources:

- `research_report/sections/interrupted_envelopes.tex`, especially `envnew:interrupted-exclusion`, `envnew:restart-budget`, `envnew:asymptotic`.
- `research_report/sections/growing_switch_exclusion.tex`.
- `research_report/sections/critical_reassessment.tex`, `reassess:inventory` and `reassess:ranking`.

### There are genuine results about the prescribed actual trajectory

For the retained source family

\[
r=4+2^{54}j,\quad L=2\cdot3^r+1,\quad
z=(3^{L+2}+13)/128,\quad N=2^L-1,
\]

the certified prefix has `p=16`, `S_p=51`, and `m=floor(17L/8)-p`. The actual source has a shallow-free initial odd-checkpoint window

\[
H_r^{\rm early}\sim\frac{(\log 3)r}{\log r},
\qquad m\sim\frac{17}{4}3^r.
\]

This theorem assumes no later original-target guards. At the first nonbase parameter it certifies 243,437,817,695,702 further odd steps without a shallow visit. The accumulated normalized carry on the certified window is exponentially small in `L`; an adaptive stopping-time version extends the initial control when the actual valuation budget permits it.

The absolute size of this certificate is impressive, but the relevant relative statement is `H/m -> 0`. It gives no linear occupation deficit on the full required horizon. Once elapsed height is of order `L`, the inherited scalar logarithmic bound admits more than the entire available valuation budget. Summing that pointwise bound therefore cannot produce the missing amortized estimate.

The actual carry identity is

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=\frac{2^L C_i}{3^{L+i+2}},\qquad
e_{i+1}-e_i=\frac1{3\Gamma_i}>0.
\]

It measures accumulated occupation near the original target. It is not by itself a decreasing potential or an upper bound.

Sources:

- `research_report/sections/source_occupation_arithmetic.tex`, `earlynew:window` and `earlynew:window-scale`.
- `research_report/sections/source_upper_dynamics.tex`.
- `research_report/sections/source_upper_precision.tex`.
- `research_report/sections/source_upper_progress.tex`.

### The unclosed numerical gap is substantial

For the old cut `q=p+floor(3m/4)`, write `E=e_(q+1)-e_(p+1)`. The existing bounds have these leading coefficients:

| Statement | Leading coefficient of `m` | Scope |
|---|---:|---|
| Initial source-window bound transported to the cut | 0.181705 | Actual trajectory, guards through the cut |
| Upper bound additionally using the complete central endpoint | 0.16151556 | Full retained endpoint contract |
| Necessary lower bound for retained loss failure | 0.01927944 | The retained loss-failure hypotheses |
| Convenient sufficient upper target | 1/60 = 0.01666667 | Would contradict loss failure for `m >= 2593` |

Thus the presently available whole-horizon upper estimate is roughly an order of magnitude above the useful target. Obtaining an exponentially small prefix estimate has not solved this gap, because the uncontrolled tail has linear length.

Source: `research_report/sections/source_upper_transfer.tex`.

## 2. The exact lattice result and the missing source theorem

At an eligible actual anchor `a`, put `E_a=3^(L+a+2)` and `P_i=S_i+8`. A short guarded window necessarily contains a valuation-one step. Four weighted rows — the anchor, the witness and its successor, and a retained final endpoint — generate the full congruence lattice

\[
\mathcal L_{a,B}
=\{(u,v)\in\mathbb Z^2:v+E_a u\equiv0\pmod{2^B}\}
\]

at every precision in the proved admissible interval. More rows at the same anchor and precision cannot add independent congruences or produce a smaller lattice. Later endpoints can offer more precision, but their coefficient and height costs must remain attached to that precision.

Separately, the prescribed-source arithmetic gives the direct-pair bound

\[
B < \mathcal K H(r+2),\qquad
\mathcal K=1672036692832000,
\]

for odd pairs satisfying the congruence, with `H` the reduced bit height and the stated precision cap. The exact-zero case is handled separately using `B<4L` and the large reduced height of `(1,-E_a)`; it cannot simply be assumed absent.

To obtain a contradiction from excessive actual charge one would need to prove that it forces an eligible anchor and precision with a coprime odd pair satisfying

\[
|u|,|v|<2^{h_B},\qquad
h_B=\left\lfloor\frac{B}{\mathcal K(r+2)}\right\rfloor\ge2.
\]

**That implication is not a consequence of lattice generation.** Generation supplies an integer representation with unrestricted coefficients. Generic residue pigeonhole supplies bit height approximately `B/2`; the sufficient threshold is `B/(K(r+2))`. The issue is not a modest lattice-reduction constant. Many anchors remain dependent powers of the same source and cannot be treated as independent trials.

The full-exposure continuation improves the interface. A violation of `W* <= 21000m` forces many shallow terminal anchors, including late ones with `a >= ceil(L/3)`. At such a late anchor the generic pigeonhole vector is nonzero. That removes one genuine obstruction, but does not improve its height to the required scale. Dyadic normalization of an even vector also loses precision and does not remove the height problem.

Two further proven diagnostics matter:

- The direct terminal row has reduced height `H > L/2` and precision-to-height ratio below 8, far short of the sufficient arithmetic threshold.
- Accurate integer or rational endpoint recentering leaves a large reduced height or an exact-zero expression. The endpoint label changes an integer lift inside the same congruence lattice; narrowing the real band alone does not create the tiny pair.

Sources:

- `research_directions/precision-constrained-lattice-2026-12-08/NEXT_SOURCE_STEP.md`.
- `research_directions/source-cofactor-relations-2026-12-08/NEXT_SOURCE_STEP.md`.
- `research_directions/endpoint-height-selection-2026-12-08/NEXT_SOURCE_STEP.md`.
- `research_report/sections/endpoint_height.tex` and `endpoint_selection.tex`.

### A precise condition for reopening this route

Reopen when there is a source-dependent theorem of one of these forms:

1. Under the **complete actual retained endpoint contract**, heavy charge forces the tiny odd primitive pair above, with all retained precision and reduced heights proved.
2. The prescribed source directly satisfies `W* <= 21000m` (or `5 B* <= m`) for the new full-exposure ledger, without a small-pair detour.
3. A source-sensitive occupation/carry bound is strong enough to contradict the older loss-failure lower bound.

These ledgers and hypotheses are different. The old cutoff-nine sufficient bound is `W_(<=9) <= 2100m`; the new full-exposure `W*` is a repartitioned ledger, not the old quantity with an appended tail. Guarding through the old cut does not imply the actual terminal endpoint contract. Requiring exclusion of every first overweight prefix would also be stronger than the stated endpoint-filtered objective.

## 3. Source arithmetic that is not yet fully exploited

There is remaining mathematical information, but no known quantitative transfer from it to a contradiction.

**The incoming state and ordinary parameter.** The complete source has fixed `C_0=13`, and actualness requires

\[
v_2(3^{L+i+2}+C_i)=S_i+7.
\]

Positive integral cofactors do not enforce this condition. At shallow anchors, the canonical inverse residue has precision exceeding the bit length of the nonnegative parameter `j`; it is therefore the actual integer `j` with zero higher binary digits. Exact source curvature and inverse slopes make these constraints available. A future argument should use their joint relation to the ordered word, rather than count the dependent zero refinements as independent rarity events.

**Cross-anchor source dependence.** The fixed-anchor lattice discards ordered-word information. A coupled argument across separated anchors could in principle preserve that information. Eliminating the source in a linear combination often eliminates the desired arithmetic leverage too: an identically zero coefficient of the incoming source power is not a source-preserving approximation theorem. Any proposed surviving combination must keep a nonzero source coefficient and bound the height after full reduction.

**Odd source divisibility.** There is an exact fixed odd divisor `D` with `z_j = z_0 mod D`, transportable along each complete word. Full shallow-state strips contain more than `L_j^2` representatives per residue class for `j>=2`, so fixed-modulus capacity in those strips cannot give the desired linear occupation bound. This does not rule out narrow endpoint intervals or a growing/combined modulus. Those alternatives still need a uniform bound on the number of relevant word-dependent cells and careful common-factor accounting.

**Multiplicative structure of adjacent cofactors.** The report proves an explicit conditional carry certificate using unit equations. If a positive fraction of selected adjacent pairs `(C_i,C_(i+1))` lies in `K` cosets of a rank-`rho` multiplicative group with `K^2 2^(16rho)=o(m)`, the carry target follows asymptotically. This is a rigorous transfer, but the needed low-rank coverage is unproved. The additive recurrence does not put the cofactors into the group generated by `2,3,13`; short program descriptions do not imply low multiplicative rank. Without a new reason for such coverage, this is an auxiliary conditional route rather than the leading experiment.

Sources:

- `research_directions/source-cofactor-relations-2026-12-08/NEXT_SOURCE_STEP.md`.
- `research_directions/precision-constrained-lattice-2026-12-08/strategy/FIXED_ODD_SOURCE_DIVISOR.md`.
- `research_report/sections/source_upper_arithmetic.tex`.
- `research_report/sections/critical_reassessment.tex`, `reassess:ranking`.

## 4. The broader crossing objective deserves a secondary lane

For a first coefficient crossing with `s` odd steps, the proved offset-transfer theorem gives

\[
2^{133}K^{143}\le(3N)^{10},\quad s\le K
\quad\Longrightarrow\quad
\text{crossing gives descent below the original }N.
\]

For `N=2^L-1`, a conservative available budget is

\[
K_{\rm safe}(L)=2^{\lfloor(10L-133)/143\rfloor},\qquad L\ge14.
\]

Every fixed polynomial bound on the actual crossing odd count or shortcut time in `L` would fit eventually. This is much more permissive than demanding the current roughly linear endpoint deadline. The offset implication is already available; the missing theorem is that the prescribed actual trajectory crosses at all within that budget.

A plausible research milestone is therefore an explicit unbounded parameter family with a proved crossing bound that fits `K_safe`, followed by its finite exceptions. Do not silently extend the existing carry/barrier estimates beyond their proved `n<=3L-2` range: a longer-horizon argument must use the general crossing theorem or reprove its intermediate estimates.

The complementary inverse milestone is similarly concrete. The historical adaptive testbed uses ordered blocks `1^a0^b`, `1<=a<=3`, `1<=b<=4`, followed by `100`; its short length permits exact modular evaluation without constructing `N_r`. It must pass both

\[
3^s\mid2^t(3\cdot2^{L_r}-1)-\beta,
\qquad 3^s>3\cdot2^t.
\]

The first is divisibility; the second supplies the strict smaller-source slope. Arbitrarily long integral inverse prefixes are already available, but the simple one-odd-step construction fails the slope gate. A worthwhile result would give an explicit parameter progression and a computable word rule passing both gates uniformly. Finite samples or termination of an unrestricted search are insufficient.

Sources:

- `research_report/sections/critical_reassessment.tex`, `reassess:crossing`.
- `historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md`, Section 3.

## 5. Ranking and stop criteria

| Priority | Direction | Why pursue it | A meaningful next theorem | Stop or redirect if |
|---|---|---|---|---|
| Main | Smaller-source mergers inside the sufficient set | A complete ordered cover would reach every possible counterexample; current exact compiler and residual families give concrete obligations | An unbounded two-arm/forward family with every complementary residue class retained, eventually a complete well-founded resolver | Progress consists only of fixed-depth percentages, unconstrained inverse ancestors, or individual cylinders without a residual cover |
| Secondary proof lane | Adaptive actual Mersenne merger or broad first crossing | Directly addresses an actual integer and the original target; the broad crossing budget is already adequate | Uniform original-target descent or smaller-source merger on an explicit unbounded parameter set | A new result excludes another formal language without explaining actual membership, or only improves a rigid deadline |
| Conditional reopening | Prescribed-source occupation or coupled word/source arithmetic | Could close one declared endpoint case using existing exact transfer theorems | Full actual-survivor `W*`/block-count bound, or a proved heavy-charge-to-tiny-pair implication | It discards `C_0=13`, terminal oddness, the ordered word, or the original target; it resets the source at each block |
| Auxiliary | Adjacent-cofactor low-rank coverage or growing odd moduli | There are exact sufficient transfers and some unexploited arithmetic | Quantitative coverage/cell-count bound for the actual source | Low multiplicative rank is inferred from an additive recurrence or a short description; a fixed broad strip is counted again |
| Preserve, pause | Generic fixed-anchor lattice, more rows, ordinary height search | Saturation and height diagnostics have already identified the missing input | New source-dependent structure that is absent from the generic lattice | Only a new basis, more dependent anchors, or ordinary `B/2`-height vectors are obtained |

The secondary directions can produce valuable mathematics, but they are not equivalent in global proof relevance to the sufficient-set objective. The report correctly separates: finite checks; growing-family exclusion; all actual candidates in one endpoint contract; one infinite source-family descent theorem; descent of every Mersenne-family member; and universal Collatz coverage. The older results principally reach the growing-family level, together with unconditional actual-source initial-window constraints. Even descent below each Mersenne start would not by itself establish closure to one or cover every positive integer.

The recommended allocation is therefore to use the old results as tested interfaces and diagnostic constraints, while putting the main constructive effort into the sufficient-set residual cover. A new source-sensitive upper bound is worth a separate lane only when it explicitly carries the prescribed arithmetic into one of the sufficient conclusions above.

## 6. Should source bits, complexity, or nonlinear ranks be promoted?

**Source bits are the most relevant unspent information within the endpoint program, but currently supply an encoding rather than a bound.** The actual parameter's zero high binary digits, exact source curvature and terminal-odd congruence discriminate actual sources from formal words. The report already excludes a marked formal family because its long early valuation-three ramp cannot be actual. It does not show that excessive carry in every full retained survivor forces a nonzero high inverse bit. A proof of precisely that implication would warrant reopening; another lift calculation or another encoded-word bijection would not. This is a conditional secondary lane, not a stronger global objective than sufficient-set coverage. Source: `research_report/sections/source_bit_progress.tex` and `research_directions/source-bit-forcing-2026-12-08/NEXT_SOURCE_TASK.md`.

**The complexity/finite-coordinate route is a more substantive alternative than further generic lattice optimization, but remains high risk.** The report reconstructs an attributed finite local-complexity theorem: for fixed `A>0`, `0<eta<=1`, and denominator exponent `b>=0`, there exist qualitative constants `K,X_0` such that an odd-denominator rational `x` with reduced denominator at most `|x|^b` and at most `A n` distinct length-`n` factors in its first `K n` parity bits, where `n=floor(log_2 |x|)`, descends in absolute value below `|x|^eta` within that window. It does not prove that actual Mersenne tails meet this complexity premise, and it does not give numerical `K,X_0`.

The abstract finite-coordinate interface must retain the exact order of its choices. Across unbounded scales `k`, it requires a **fixed finite coordinate list of rational S-integers**, one fixed exponential height bound, a strict weighted real-size gap below the source, actual telescoping remainders, and normalized endpoint binary valuation growing without bound as a group cutoff is increased. The list, its dimension and its height constant are fixed before choosing that cutoff. The constants of individual slope sequences may depend on each fixed group index. One-step groups supply a fixed list but no positive normalized precision at a fixed cutoff; arbitrary length-`k` groups supply precision but not a fixed list. Uniform `O(k)` logarithmic heights of a moving list do not substitute for fixed coordinates. The report gives a countermodel starting at the exact residual source that satisfies several relaxed size/divisibility properties but fails actual Collatz parity guards.

A useful next theorem would derive a fixed arithmetic description of macroscopic **actual** blocks from original-target non-descent, or supply a quantitative growing-dimension replacement that pays every dimension and denominator cost. The sparse-offset target is particularly explicit: fixed many `{2,3}`-unit terms with a fixed rational coefficient set, controlled logarithmic heights and real sizes for an actual inverse offset. The elementary odd-run formula has all the desired bounds except the fixed term count. Unbounded odd-run count does not itself rule out another compression; neither high odd density nor non-descent supplies that compression. This lane merits a narrowly specified structural lemma, not promotion to the main search absent such a mechanism. Sources: `research_report/sections/paper173_descent.tex`, `paper173_interface.tex`, `paper173_compression_target.tex`, and `research_directions/structured-parity-approximation/paper173/subspace/NEXT_INTERFACE.md`.

**“Try a nonlinear rank” must identify what information and transition relation change.** The finite-feature collision theorem excludes every function, including nonlinear functions and ordinal-valued functions, of a fixed finite list of polynomial 2-adic valuations, a fixed dyadic residue and bit length, if it must strictly rank every nonterminal shortcut step. It constructs actual expanding segments whose endpoints have exactly the same features. Nonlinearly recombining the same finite features therefore cannot evade the obstruction. A separate theorem excludes a fixed finite lexicographic tuple of rational functions of the current integer selected by a fixed residue modulus, for both shortcut and odd accelerated steps.

These are scoped obstructions, not a theorem against all ranks. History, the retained original target, unbounded digit/valuation information, or selected certificate checkpoints remain outside them. In particular, a well-founded resolver of the sufficient-set residual cover could use the original source size plus structural state at certificate checkpoints; it need not decrease on every Collatz step. That is the productive setting for a rank search because it serves a concrete coverage obligation. An unrestricted proposal for a new nonlinear potential without a transition invariant has no current advantage over the existing program. Sources: `research_report/sections/rewriting_barriers.tex`, `bar:polynomial-collision` and `bar:no-fixed-valuation-rank`; `research_report/sections/rational_rank_obstruction.tex`, `constraint:rational-rank`.

# Foundations comparison after unsealing the report's plan

Date: 8 December 2026.

The first-pass assessment was completed and frozen before this comparison. Its SHA-256 is `578a755d2c4fb527045cf8ec67d357fdb7a7cb9838f078809c6f23036da9c25c`. The root synthesis was also frozen before phase two, with SHA-256 `07182ab67dcb2cf4da8767ea5c433f840c0bbd7ce4085f42d3b4d60d0d471316`. Nothing in either frozen artifact has been modified by this task.

## 1. Verdict: substantial agreement, with a narrower next deliverable

The actual plan already makes the principal distinctions reached in the independent first pass. It prioritizes the actual residual source, retains the original target, identifies the single-word precision problem, rejects fixed-template inverse expansion as a general solution, and treats ranks and rational reconstruction as infrastructure. The first pass therefore independently supports the report's central strategy; it does not justify describing that strategy as a newly discovered redirection.

In particular, **the broad first-coefficient-crossing option was already stated explicitly**. `research_report/sections/limits_next_steps.tex`, equation label `limits:crossing-target`, gives exactly

\[
s\le 2^{\lfloor(10L_r-133)/143\rfloor}
\]

for the first actual coefficient crossing measured from `N_r`, and immediately says that any fixed polynomial bound on crossing time in `L_r` would eventually suffice. The first-pass suggestion to consider `s_cross(N_r)<=L_r^2` is an instance of that existing option, not a new theorem, a newly found relaxation, or a mechanism for proving it.

The latest in-report task is more concrete than the first pass's strategic ranking. `limits:source-selection-next` asks for two precisely stated candidates on the same surviving interior carry cells: one using the full specialized source account at separated phase changes, and one using the earliest unverified source bit of a switch construction. It already says to stop enlarging the exhausted small-modulus relaxation and to reconsider growing inverse certificates if both candidates yield only old identities or linear trajectory replay. I endorse this order, subject to a sharper numerical acceptance contract below.

The change I recommend is chiefly **operational**: designate one predeclared interior band and one explicit inequality whose proof would exclude it, and require the approximation branch to produce a bound usable in that inequality. This prevents another round of correct coordinate identities, prime-support restrictions, or finite decoding data from being mistaken for progress on the selected word. The broad crossing target remains a strategic fallback, not a replacement for this concrete near-term test.

## 2. What the existing plan already gets right

| Independent first-pass finding | What the unsealed plan already says | Assessment |
|---|---|---|
| Actual-word control matters more than a formal contracting word. | `limits:balance-target`, `limits:crossing-target`, and the surrounding discussion distinguish actual itineraries from freely selected words. | Agreement. |
| The ordered offset is controlled at first crossing; the existence and timing of that crossing remain open. | `limits:crossing-target` invokes `approx:crossing` conditionally and includes the polynomial alternative. | Agreement; no novelty claim for the first-pass relaxation. |
| The retained original target cannot be replaced by the normalized checkpoint. | `limits:candidate-reduction`, Stage 1 of `limits:subsequent-plan`, and `limits:specialized-source-cost` retain both `N` and `z`. | Agreement. |
| Dyadic isometry and fixed-precision binomial counts do not control the diagonal growing horizon. | The discussion after `limits:excess-target` says the ordinary size of the specific parameter must enter. | Agreement. |
| A new inverse construction must escape the fixed-description obstructions. | The complementary-direction subsection asks for growing phase count, new parameter dependence, or later actual checkpoints, and an infinite residual-index family. | Agreement, including the exact fact that the six-phase family meets `L_r` only at `r=2`. |
| Bounded reconstruction or generator index can merely repackage the goal. | Stage 1, Stage 2A, and the decision rules in `limits:subsequent-plan` explicitly calibrate these quantities and reject reconstruction of the known source as progress. | Agreement. |
| Fixed local valuations do not control resonant resets. | Stage 2A retains source height; `limits:source-selection-next` invokes the two-parameter reset counterexample. | Agreement. |
| A density or ensemble bound is not a one-source exclusion. | The single-source precision subsection requires a bad-word count strictly below one or direct incompatibility, and explains why polynomial discrepancy still leaves exponential count error. | Agreement. |
| Sparse compression is not supplied by no descent or high odd density alone. | The finite-coordinate subsection records the biased-word obstruction and artificial recurrence countermodel; `p173int:target` is explicitly unproved and makes no plausibility claim. | Agreement. |
| Residual descent would not prove universal Collatz. | The global completion subsection and Stage 3 of `limits:subsequent-plan` state that separation explicitly. | Agreement. |

The plan has also advanced beyond its older Stage 1 specification. `heightdiag:benchmark` records the common exact diagnostics, while `heightdiag:reset-family` and `cellround:saturation` refute the first relaxed candidate lemmas. Restarting those benchmark or small-modulus investigations as though they were untouched would disregard the current state of the report.

## 3. Corrections and limits to the proposed crossing relaxation

### 3.1 A broader sufficient target is not a new source estimate

`approx:crossing` proves that an actual first coefficient crossing with odd count at most `S` produces descent if

\[
2^{133}S^{143}\le(3N)^{10}.
\]

The explicit residual budget `approx:residual-budget` is stated for `L_r>=14`; the strategy still requires an actual crossing inside the budget and a separate treatment of any omitted finite indices. The coarse formula is asymptotically generous, not uniformly useful for the smallest residuals: it gives `S_2=1` and `S_3=4`, whereas the report's sharper finite envelope permits much larger budgets. The arithmetic relaxation and the finite-envelope computation are already available tools.

A polynomial candidate such as `s_cross<=L_r^2` must include the existence of the crossing. It cannot mean only that every crossing observed in a finite sample satisfies the bound. At a first coefficient crossing, `t=ceil(s log_2 3)`, so a polynomial bound on `s` or on that crossing's shortcut time has the same asymptotic role. If one works from `z` or `H_r` instead, the canonical prefix and its initial growth must be added before applying the criterion for `N_r`.

### 3.2 The current carry theorems do not automatically reach the broader horizon

The exact survival/barrier equivalence used by the current discrete carry reduction has the stated range `r>=4`, `n<=3L-2`, together with complete actualness and all original-target guards. Its objective is `n=floor(17L/8)`, where `n` counts odd transitions after the normalized checkpoint. That is a different clock and a different range from an arbitrary polynomial or exponentially large shortcut/odd-count crossing horizon measured from `N_r`.

Consequently, “allow more time” is not a cost-free modification of the existing middle-set theorem. A route that actually uses the broader budget must re-establish its guard equivalence, source-height accounting, offset bounds, and any approximation hypotheses at the enlarged horizon. The first-pass ranking remains reasonable as a strategic choice, but it overstated the practical change if interpreted as an immediately available weaker version of the same carry argument.

### 3.3 The report's latest task is already a restrained response to failed relaxations

The latest subsection does not demand an unmotivated sharp balance inequality in one jump. It asks for a new source-dependent restriction in a fixed interior class, with an explicit stop rule. This is a better next deliverable than merely restating the broad crossing goal. The independent assessment should therefore support the current task and improve its acceptance criteria, not replace it with a less specified global target.

## 4. Latest in-report task versus unrecovered continuation claims

The distinction in `CONTINUATION.md` is explicit and should remain explicit in any revised report or task description.

### Established report baseline

- `heightdiag:determinant` proves the reduced determinant and cancellation bounds at a phase change.
- `heightdiag:intrinsic-cost` gives `2^E_i C_i=P_i+zD_i`, with `C_i` a positive odd integer and the stated coprimality.
- `heightdiag:reset-family` gives a **generic actual prefix with one nonzero reset and two free parameters**:
  \[
  z_{j,h}=(2^{6j+5}h-11)/3,\qquad h\equiv1\pmod{18}.
  \]
  Its fixed completed rationals and determinant permit arbitrarily large new precision, and `h=19^b` permits an unbounded outgoing cofactor with fixed post-reset prime support. The incoming support is not claimed fixed.
- The finite-dictionary escape result is qualitative, with an explicitly ineffective cutoff in the report's residual consequence. It does not give an effective uniform exclusion at every guarded checkpoint.
- `cellround:saturation` proves that a real half-unit cell, a known source prefix, a suffix congruence, and the specified linear auxiliary-modulus budget can all be satisfied by formal models. Their missing full dyadic source condition is decisive.

### Announcements that remain recovery targets

The continuation record says the complete statements and proofs have not been recovered for:

1. The claimed `r>=30` conclusion at every guarded checkpoint for each of four centers.
2. A claimed variable-prime support-weight bound.
3. Claimed residual constructions with two separated resets.

These announcements are not premises. The generic one-reset family does not establish a residual-source two-reset family. A cofactor lower bound does not exclude powers of 19 or imply that prime support grows. Nor may the known `r>=4`, `n<=3L-2` guard range be silently assigned to an unrecorded logarithmic-form theorem.

The latest *in-report* next task is `limits:specialized-source-cost` plus the forced-block comparison in `limits:source-selection-next`. The continuation's proposed recovery work can contribute to it only after the nonzero form, exponents, heights, quantitative theorem, checkpoint range, actualness, and target guards have been reconstructed. An announced explicit cutoff cannot determine those missing hypotheses retrospectively.

## 5. A concrete next inequality: uniform loss in the retained central band

The following is a proposed proof contract, not a proved lemma. It makes the current interior objective quantitatively reviewable and provides one way to reject a candidate estimate that adds no strength.

### 5.1 Freeze the source, band, and clock

Use the already certified infinite class from `cellround:saturation` and its following subsection:

\[
r=4+2^{54}j\quad(j\ge0),\qquad
L=2\cdot3^r+1,\quad N=2^L-1,\quad
z=(3^{L+2}+13)/128.
\]

This class retains the actual sixteen-valuation prefix with `p=16`, `t=S_p=51`, and endpoint `x`, with `b=1` and `Lambda<1/12`. Fix

\[
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad
m=n-p,\quad u=s-t,\quad
\Lambda=3^m/2^u,\quad\Gamma=\Gamma_n\in(1,2).
\]

Let `A=B_max(m,u)/2^u` denote the sharp maximum *offset* after the prefix, using the report's `bridgefront:extrema`. Fix the reference suffix depth `k=9` to declare the retained band, and write

\[
a=1+\Lambda,\qquad c=\Gamma(7k-1)/3,\qquad
W=A-c-a>0.
\]

The target band contains every odd `Y>=N`, `3∤Y`, with

\[
a+W/3\le Y-\Lambda x\le a+2W/3.
\tag{C1}
\]

The depth `k` declares a band already known to survive the bounded-suffix relaxation; it will **not** restrict which suffixes an accepted exclusion rules out.

### 5.2 Derive the exact required gain before seeking a theorem

Without fixing a suffix, the sharp upper endpoint is `M_p=Lambda*x+A`. Every `Y` in (C1) has initial headroom

\[
\mathcal H_p(Y)=M_p-Y\le A-a-W/3=c+2W/3.
\tag{C2}
\]

Take the explicit calibration cut

\[
q=p+\lfloor3m/4\rfloor<n.
\]

If the actual prefix through `q` remains feasible for the fixed horizon and total, `blockcert:loss` with no fixed suffix gives

\[
\mathcal L_{p,q}
=2^{-s}\sum_{i=p+1}^{q}3^{n-1-i}(2^{U_i}-2^{S_i})\ge0.
\]

For `delta_i=U_i-S_i` and `theta_i={(L+i+2)log_2 3}`, this is exactly

\[
\mathcal L_{p,q}
=\frac{\Gamma}{3}\sum_{i=p+1}^{q}
2^{-\theta_i}(1-2^{-\delta_i}).
\tag{C3}
\]

These formulas are deductions from the existing extrema, not themselves the proposed advance. The new candidate statement is:

> On the stated growing residual class and explicit domain, either the actual prefix through `q` is infeasible for a surviving word at `(n,s)`, or the source-specific weighted loss in (C3) is strictly greater than `c+2W/3`.

The constant `3/4` is a proposed calibration choice, not a theorem or an empirical law. It makes the candidate falsifiable; a proof may use another predeclared linear fraction if its exact threshold and source requirements are supplied. Failure of this candidate would reject that quantitative choice, not Collatz or the general source-arithmetic route.

If proved, (C2) and `blockcert:headroom` would exclude **every endpoint in (C1), independently of its suffix**, at the specified horizon and total. This is stronger and easier to assess than excluding a selected backward construction. It remains a critical-total, one-parameter-class milestone, not all deficient totals or uniform residual descent.

### 5.3 Why this is a useful test of the approximation branch

The existing plan asks for a combined bound on `C_i,P_i,D_i` at two separated phase changes under the same carry conditions. A successful such bound must now do one of two things: prove the new lower bound (C3), or establish a discrete incompatibility for every remaining required numerator in this same band. Merely changing (C3) into a center-defect sum is not an added inequality: `blockcert:center-loss` states that the change of center rescales the same headroom difference.

Similarly, eliminating `z` from two copies of

\[
2^{6+b+E_i}C_i=2^{6+b}P_i+(3^{L+2}+c_r)D_i
\]

recovers the existing determinant. A logarithmic-form proposal must exhibit a nonzero expression and a quantitative upper/lower comparison with a positive net margin after charging `P_i,D_i,C_i`, the source size, and any growing prime or center lists. No small-height premise for these varying quantities follows merely from the displayed equality. If a method supplies only a lower bound on `C_i`, it must additionally explain why that lower bound forces loss or incompatibility in the frozen band; size alone does not rule out `C_i=19^b`.

This contract does not demand only a short prefix. The plan already proves each exposed feasible coordinate contributes less than `Gamma/3`; hence `o(m)` coordinates cannot consume headroom of order `Gamma*m`. A successful proof of (C3) may control a linear number of positions **symbolically in aggregate**. Decoding those positions separately for every input would produce further trajectory data but no uniform estimate. A genuinely discrete hole or early infeasibility certificate is an acceptable alternative to aggregate loss.

## 6. Acceptance and stop criteria

### Accept as a new source-arithmetic result

- A proof or counterfamily has a predeclared source class, original target, horizon, total, prefix, band, and suffix quantifier. The parameter range and all feasibility hypotheses are explicit.
- A positive result proves a strict inequality such as (C3) above (C2), or excludes the exact discrete numerator set; it is stronger than the already sharp interval and auxiliary-modulus relaxation.
- A band exclusion covers every compatible suffix, or is labelled accurately as a fixed-suffix result. It is not silently promoted to endpoint exclusion.
- The source-bit cost, dictionary growth, prime growth, and denominator/cancellation costs appear in the proof. Overlapping conditions on the same source digits are not counted as independent gains.
- A claimed effective theorem supplies a computable cutoff and certified remaining cases. An ineffective eventual theorem is recorded at that weaker scope rather than presented as a completed all-parameter statement.
- The existing genuine `r=5,n=660,J=0` surviving prefix is retained whenever it falls inside the proposed hypotheses. The positive-cycle, finite `(1,2)` shadows, generic reset family, and rejected J71 formal word remain controls against changed domains or lost actualness.

### Stop or reformulate the current candidate

- The proposed gain is only the determinant identity, `2^E C=P+zD`, center-loss equality, reconstruction of `N`, or bounded-index equivalence in new notation.
- A log-form bound has a degree/height/prime-set cost at least as large as the required saving. Stating the external theorem without a net inequality is not progress on the source selector.
- The conclusion is new-prime escape or cofactor growth with no route to the frozen carry band, or depends on an unrecovered late claim.
- The method uses the known linear small-modulus budget already defeated by `cellround:saturation`, or repeatedly enlarges a sublinear suffix cutoff while leaving `bridgefront:bulk` intact.
- The purported uniform estimate amounts to full forward decoding over a linearly long prefix for each input. Existing `bridgefront:forward` already explains that equivalence.
- An explicit actual counterexample or parameterized control refutes the candidate's stated range. Retain that counterexample as a meaningful negative result; do not keep weakening the range without naming the changed target.

If both the specialized-account and forced-block candidates stop for these reasons, follow the report's own decision rule: reassess a growing inverse-certificate construction before expanding the same computation. The first inverse milestone should supply exact smaller-source certificates on unboundedly many `r`, not another fixed-prefix class with finite intersection. Complete exclusion of the remaining two-phase deficit region is a separate diagnostic theorem, not a substitute for that positive construction.

## 7. Sparse compression and global routes after this comparison

`p173int:target` remains an alternative sufficient route, but its decisive premise is fixed-term compression with constants and coefficient set independent of `r`. The displayed boundary-unit representation already has small real units and linear logarithmic height; its `2R_r(t)` terms are the unresolved part. The lower bound on actual run count does not refute compression by cancellation, but it does prevent relabelling the boundary sum as a fixed list. I would promote this branch only after identifying an additional exact structure that could actually reduce its dimension. Repeating the available height estimates does not address the missing condition.

The chronological real/dyadic formulation is also carefully limited in the plan. A local-product power saving can prove transcendence only under its stated algebraic-target framework; transcendence of an unrestricted real limit is not an orbit contradiction. Fixed-prime and finite-center restrictions do not establish coverage of all bad orbits. These observations agree with the first-pass caution about reformulations and do not warrant a new priority above the explicit source-selected interior task.

Overall confidence remains high in the scope assessment and moderate in research prioritization. The plan comparison reduces the apparent disagreement: the report already contains most of the strategic safeguards. The useful revision is an explicit numerical proof contract and a strict distinction between an inequality that changes exclusions and an identity that only explains them.

## Reading record for phase two

Read in `/workspace/scratch/40257adf18ad/collatz-report-integration/`:

- `CONTINUATION.md`.
- `research_report/sections/limits_next_steps.tex`.
- `research_report/sections/subsequent_plan.tex`.
- `research_report/sections/source_selection_next.tex`.
- `research_report/sections/paper173_compression_target.tex`.
- Supporting definitions and proofs in `research_report/sections/approximation_height_round.tex`, `research_report/sections/interior_cell_arithmetic.tex`, and `research_report/sections/separated_block_certificates.tex`.
- Selected definitions, exact recursion, and bounded-suffix theorem in `research_report/sections/residual_bridge_problem.tex` (lines 1–116 and 199–330).
- Labels only were located in `research_report/sections/height_selection_and_debt.tex`; its full contents were not read for this comparison.

No recovery note was promoted to a theorem premise. No publication, broad tests, Lean rerun, or modification of existing source statements was performed. This comparison file is the only file written by this phase-two task.

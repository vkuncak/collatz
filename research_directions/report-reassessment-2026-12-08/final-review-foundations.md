# Focused final review: foundations and aggregate-loss contract

Date: 8 December 2026.

## Scope and result

Read-only review of `research_report/sections/critical_reassessment.tex`, with targeted comparisons against `approx:crossing`, `approx:residual-budget`, `blockcert:loss`, the central-band definitions in `cellround:section`, and the stopping-time notation in `classical:least-representative`.

**Result:** no substantive mathematical error was found in the copied aggregate-loss formulas or safe crossing budget. No new proposed inequality was presented as an established theorem. This was a focused review of the revision, not a renewed audit of the historical report, its computational receipts, or its formal proofs.

## Aggregate-loss check

For `W=A-c-a` and the declared central band,

\[
\mathcal H_p(Y)=A-(Y-\Lambda x)
\le A-a-W/3=c+2W/3.
\]

At critical total `s=U_n`, with no suffix fixed, the upper positions are `V_i=U_i`. The existing loss formula therefore becomes

\[
\mathcal L_{p,q}=\frac{\Gamma}{3}
\sum_{i=p+1}^{q}2^{-\theta_i}(1-2^{-\delta_i}),
\quad \delta_i=U_i-S_i,
\quad \theta_i=\{(L+i+2)\log_2 3\}.
\]

The identity and `L_(p,q)<Gamma*(q-p)/3` are established consequences of the prior extrema. The strict lower bound `L_(p,q)>c+2W/3` is explicitly **unproved**. If established on the declared domain, it would exclude the entire band independently of suffix. The proposed cut `q=p+floor(3m/4)` is a calibration choice, not a theorem about actual trajectories.

Optional clarity improvements identified in the review:

- State `t=S_p=51` and `m=n-p` explicitly; the earlier loss subsection uses a different local convention for `m`.
- Say that `k=9` declares the band only and that the aggregate-loss test fixes no suffix.
- Define prefix infeasibility relative to the full no-suffix completion class at the fixed horizon and total, not one selected backward suffix.
- State the prospective uniform parameter quantifier explicitly, or name a cutoff and retain its finite exceptions.

## Crossing budget and comparison with the old plan

The implication `sigma(N)=omega(N)`, conditional on the actual first crossing and `2^133 K^143 <= (3N)^10`, agrees with `approx:crossing` and the preceding notation. The conservative budget `2^floor((10L-133)/143)` is correctly restricted to `L>=14`. The eventual polynomial alternative is correctly described as a target whose actual crossing premise remains unproved.

The old-plan comparison is fair: it acknowledges that `limits:crossing-target` already contained the broad budget and the polynomial alternative. The revision changes emphasis and acceptance criteria; it does not claim discovery of a new descent criterion. It also preserves the warning that the current finite-horizon carry equivalence cannot be extended merely by substituting a larger horizon.

One optional wording clarification is to distinguish the already certified indices below the displayed budget's range from any additional exceptional indices introduced by a future uniform estimate. The latter are not automatically covered by the existing finite records.

## Proof-status boundaries

The aggregate inequality and its three-quarter cut are proposed, the sparse-compression condition remains unproved, and unrecovered late announcements remain unavailable as premises. The new switch decoder is separately stated and proved only for its fixed family; the text correctly requires exhaustive coverage before treating it as descent.

No report source, frozen first-pass memo, or comparison memo was modified by this review. No broad tests, historical Lean replay, or external publication occurred.

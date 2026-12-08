# Final source-arithmetic review of the integrated reassessment

Date: 2026-12-08.

I read all 494 lines of `research_report/sections/critical_reassessment.tex`, then rechecked the source definitions and exact loss identity in `separated_block_certificates.tex`, `interior_cell_arithmetic.tex`, and the fixed-total maximum/rotation normalization in `residual_carry_pruning.tex`. This review did not alter the report, the initial memo, or the comparison memo. No numerical rerun, trajectory experiment, broad tests, or Lean replay was performed.

## Verdict

No substantive mathematical correction was found in the decoder, aggregate-loss normalization, headroom comparison, or source/horizon/target qualifiers. The loss candidate is explicitly unproved and is correctly limited to the certified parameter class, critical total, and declared interior band. The text separately requires all remaining cells, compatible suffixes, all `n<=s<=U_n`, and other residual parameters before asserting the fixed-horizon theorem.

Two optional clarifying sentences would make the derivation easier to audit without changing its mathematics:

1. Before the aggregate-loss equality, say that on a feasible extension, at `s=U_n` with no fixed suffix, the old maximizing positions satisfy `V_i=U_i`.
2. In the decoder, say explicitly that at round `j`, `Theta_j` is known modulo `2^(M-3j)`; `M>=3q` ensures at least three bits remain at every active round.

Both facts already follow from the displayed definitions and recurrence. They are exposition recommendations, not missing hypotheses invalidating the statements.

## 1. The aggregate-loss normalization matches `blockcert:loss`

The old formula is

\[
\mathcal L_{p,q}
=2^{-s}\sum_{i=p+1}^{q}3^{n-1-i}
\bigl(2^{V_i}-2^{S_i}\bigr).
\]

The new candidate fixes no suffix, so the old suffix length and total are zero. At the critical total `s=U_n`,

\[
V_i=\min\{U_i,U_n-n+i\}=U_i.
\]

Indeed, each increment of `U` is at least one, hence `U_n-U_i>=n-i`. The chosen cut `q=p+floor(3m/4)`, with the cell section's `m=n-p`, lies strictly below `n`. On the feasible-extension branch, `S_i<=U_i`, so `delta_i=U_i-S_i>=0`.

Writing

\[
T_0=L+6+b,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-T_0,\quad
\Gamma=\frac{3^{L+n+2}}{2^{T_0+s}},\quad
\theta_i=\{(L+i+2)\kappa\},
\]

gives the exact term identity

\[
2^{-s}3^{n-1-i}2^{U_i}
=\frac{\Gamma}{3}\,
\frac{2^{\lfloor(L+i+2)\kappa\rfloor}}{3^{L+i+2}}
=\frac{\Gamma}{3}2^{-\theta_i}.
\]

Since `2^(S_i-U_i)=2^(-delta_i)`, the integrated formula

\[
\mathcal L_{p,q}
=\frac{\Gamma}{3}\sum_{i=p+1}^{q}
2^{-\theta_i}(1-2^{-\delta_i})
\]

is exactly the original loss. There is no missing factor involving the known-prefix total `t`, the remaining multiplier `Lambda`, or `2^s`. The formula uses full-word cumulative positions throughout. The shifted tail description is already incorporated in the baseline endpoint `Lambda x+A`.

This reduction to `V_i=U_i` is special to the chosen no-suffix, critical-total candidate. If a suffix is fixed or a smaller total is used later, the original `V_i=min(U_i,s-v-(n-k)+i)` must be restored; the simplified expression should not be exported unchanged to those classes.

## 2. The headroom and central-band implication are correct

The cell notation gives

\[
W=A-c-a,\qquad
a+W/3\le Y-\Lambda x\le a+2W/3.
\]

Consequently the old maximum endpoint `M_p=Lambda x+A` has headroom

\[
c+W/3\le M_p-Y\le c+2W/3.
\]

If a feasible actual-prefix extension has loss strictly greater than `c+2W/3`, the new sharp maximum lies below every endpoint in the declared band. This is independent of any particular backward suffix because the baseline maximization fixes no suffix. The strict comparison in the proposed candidate is therefore the correct direction and is sufficient for the entire stated band.

The per-coordinate bound `loss term<Gamma/3` is valid. The proposed fraction `3/4` is correctly described as a calibration choice, not an established or optimal cutoff. The candidate remains a missing source-specific estimate: computing the same sum by replaying a linear number of actual valuations does not prove its uniform version.

The alternative of actual-prefix infeasibility is correctly retained. The report does not apply the loss equality to an infeasible extension. Within the stated residual horizon, a failed original coefficient barrier has the already proved descent consequence; a failure relative to the fixed completion class also excludes that class.

## 3. Decoder precision and endpoint matching are correct

For a fixed base and fixed outside-slot valuations, the increment

\[
\Delta_j=2^{t+3j+1}3^{n-p-2j-2}
\]

is correct. Initial division by `2^(t+1)` reduces the full modulus `2^(s+1)` to `2^(s-t)=2^M`. Multiplication by the stated odd inverse reduces the switch contribution to `(8/9)^j`.

At round `j`, the modulus is `2^(M-3j)`. The residue modulo eight must be zero or one, and therefore forces the next switch. Subtraction makes division by eight legitimate; the quotient is well-defined modulo the next smaller power. After `q` rounds, the remaining zero congruence has exactly modulus `2^(M-3q)`. Modulus one when `M=3q` is correctly treated as automatic.

The full congruence uses an odd candidate endpoint, so it is the complete source filter, including terminal oddness. Its accepted word can have another odd endpoint differing by an even integer; the final exact numerator equality is correctly retained in the general proposition.

The half-unit-cell corollary is sound: an odd integral endpoint in `[Y,Y+1/2)` must equal `Y`. The subsequent minimum observation is also correct because all switch increments are positive. The text appropriately explains why decoding a fixed, already localized nonactual family may contribute no exclusion beyond its exact base gap.

The warning about a changing interpolation base is essential and has been preserved. The no-exhaustiveness warning is explicit both before and after the proposition.

## 4. Cross-consistency and scope

- The aggregate-loss task quantifies over a full sharp no-suffix completion class in the declared band. The decoder task concerns one fixed-base family. The text does not substitute the latter for the former without an exhaustive covering theorem.
- The aggregate candidate uses the existing fixed horizon and critical total. The broader safe-budget crossing objective is separately strategic; its intermediate carry estimates are not silently extended to a polynomial horizon.
- The conservative `K_safe(L)=2^floor((10L-133)/143)` satisfies the stated integer sufficient budget for `L>=14`. It is not claimed that the actual crossing meets it at every such `L`; existence within budget is explicitly the missing theorem, with finite exceptional indices separate.
- The Theorem E discussion correctly says that the report's own first-crossing theorem already handles the least representative's offset within its budget. It does not introduce a second offset obligation there.
- Descent of the residual family is kept separate from convergence of that family to one and from universal coverage. The level distinction is correct.
- All surviving totals `n<=s<=U_n` remain explicit in the required extension. The text notes that windows grow farther from crossing and does not infer that a critical-total subband result settles those cases.

The integrated section preserves the needed mathematical distinctions and accurately describes the new propositions as diagnostics rather than a uniform source-selected exclusion.

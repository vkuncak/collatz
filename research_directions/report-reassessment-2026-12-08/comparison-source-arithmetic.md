# Source-arithmetic comparison after the independent freeze

Date: 2026-12-08.

This is phase two. The independent initial memo remains unchanged at `/workspace/scratch/40257adf18ad/tmp/report-reassessment/initial-source-arithmetic.md`, SHA-256 `7875a1988c843877cf35b0aec565d39f4adab4d695e12b2a58d569bb7c329b1e`. The parent reports that its synthesis was also frozen before this comparison, SHA-256 `07182ab67dcb2cf4da8767ea5c433f840c0bbd7ce4085f42d3b4d60d0d471316`.

I have now read `CONTINUATION.md` and the report sections `limits_next_steps.tex`, `subsequent_plan.tex`, `source_selection_next.tex`, and `paper173_compression_target.tex` in `/workspace/scratch/40257adf18ad/collatz-report-integration`. I also read and checked the new `classical_connections.tex`. This file is the only repository file written by this review. No broad tests, trajectory experiments, Lean replay, or publication were performed.

## 1. What the comparison changes

The existing plan is considerably more careful than a short description of “solve the residual carry problem” would suggest. Most of my first-pass safeguards are already explicit in it. They should be retained and credited, rather than presented as newly discovered corrections.

| First-pass concern | What the designated plan already says | Comparison result |
|---|---|---|
| A fixed linear horizon is stronger than eventual descent. | `limits:crossing-target` already gives the safe odd-count budget `2^floor((10L-133)/143)` and explicitly states that any fixed polynomial crossing-time bound in `L` would eventually suffice. | My preferred flexible-horizon target is a **reprioritization of an existing alternative**, not a new mathematical target. |
| Keep the actual source and the original target distinct. | The staged plan explicitly distinguishes the normalized source `z` from `N_r`, and states how to prepend the canonical prefix when changing source coordinates. | Retain; no correction needed. |
| Generic mixing cannot select the final word. | The plan states the point-mass obstruction, atom-scale precision, exponential fiber count, source-height selector, and the original-target debt. It labels deeper Fourier decay an auxiliary result. | This is agreement, not a newly identified gap in the plan. |
| Optimized intervals and short suffixes cannot remove the bulk. | The plan uses the discrete middle set, requires a predeclared interior band, and gives the exact upper-headroom loss bound showing why sublinear exposure cannot consume a linear budget. | Retain; the plan already distinguishes a discrete exclusion from interval refinement. |
| Small-modulus richness must be tested in the correct cell. | `source_selection_next.tex` explicitly incorporates the interior-cell saturation theorem and says to stop enlarging the understood relaxation. | Retain. |
| One selected suffix or critical total is insufficient. | Stage 2B demands every compatible suffix and middle for its interior milestone. Stage 3 and `limits:residual-reconciliation` explicitly demand all remaining cells and all deficient totals, including larger windows away from crossing. | Retain these quantifiers. My first-pass warning should not be phrased as something the plan forgot. |
| A coordinate identity or full decoder is not a new exclusion. | The plan says to stop or revise if the outcome is the same determinant identity or the same linear replay cost. | Retain. |
| Sparse compression must be a proved property of actual bad words. | `paper173_compression_target.tex` labels its bounded-term representation unproved, retains actual no-descent, separates it from bounded run count, and keeps effectiveness and finite exceptions separate. | Correctly scoped. Nothing in my assigned first pass supplies its missing compression premise. |

The actual change of emphasis I recommend is narrower: **promote the already listed safe-budget crossing alternative from a fallback to an equal research objective when a source-dependent method has a natural longer timescale**. The first-pass theorem budget and `limits:crossing-target` differ only by a conservative rounding/constant choice, not by a new mechanism. A proposed arithmetic estimate should be assessed against both the fixed objective and that broader existing budget before being rejected for missing `4L`.

The plan also already permits an independently sufficient global criterion in Stage 2A, and offers growing inverse certificates as a complementary direction. It is therefore not correct to say it logically requires every successful method to meet the linear horizon. The latest continuation checkpoint nevertheless directs the immediate approximation work back to `n=floor(17L/8)`. Rebalancing that immediate allocation is the substantive strategic change.

The recovery claims in `CONTINUATION.md` remain unproved research leads. In particular, the announced `r>=30` cutoff, variable-prime weight estimate, and residual two-reset construction are not premises for this comparison. The checkpoint correctly says they must be recovered or independently proved.

## 2. Which present branch has the clearer transfer?

The **earliest missing source-bit / block branch** has the clearer immediate transfer to a particular endpoint. Its output can be a failed congruence or an exact numerator mismatch for

\[
B_{\rm req}=2^sY-3^nz,
\]

or the corresponding middle numerator `2^u Z-3^m x`. That is directly the arithmetic condition for reaching the proposed odd endpoint. Once an exhaustive family of relevant words has been covered, rejecting that condition removes the endpoint.

The **cofactor-account branch** currently has one additional logical step. A new bound on `C_i,P_i,D_i` or a pair of phase changes must first be shown to force one of those endpoint exclusions, a sufficient original-target crossing, or a smaller-source certificate. Merely eliminating the source between accounts gives the existing determinant identity; a new lower cofactor bound does not itself identify a forbidden carry. The plan recognizes both facts. A cofactor theorem can still be the source of a useful block restriction, but its endpoint consequence should be written before substantial computational expansion.

This preference does not imply that a switch family covers all actual middles. It does not. Rejecting a single fixed-base family, even for infinitely many residual parameters and in the correct cell, is a **restricted-family diagnostic** until an exhaustive covering theorem is supplied. The plan's requested uniform interior milestone remains stronger: it must exclude every compatible suffix and middle in the specified band.

## 3. A concrete proved diagnostic: the three-bit switch decoder

The following gives an explicit version of the triangular source-bit test proposed in `source_selection_next.tex`. It is elementary algebra, not a new uniform residual exclusion. Its main value is that a proposed source-specific lemma has a precise object to bound or refute.

### Proposition: exact decoding for one fixed-base switch family

Fix a positive odd source `z`, full length `n`, total `s`, and a fixed initial valuation word of length `p` and total `t`. Immediately after this prefix reserve `q>=1` consecutive slots. Each slot is either `(1,2)` or `(2,1)`. Every valuation outside the slots is fixed, including the entire remaining middle and any suffix. Assume

\[
n\ge p+2q,\qquad M:=s-t\ge3q.
\]

Let `B_0` be the full ordered numerator of the word choosing `(1,2)` in every slot, and let `epsilon_j in {0,1}` select `(2,1)` in slot `j`, indexed from zero. Then

\[
B_{\epsilon}=B_0+\sum_{j=0}^{q-1}\epsilon_j\Delta_j,
\qquad
\Delta_j=2^{t+3j+1}3^{n-p-2j-2}.
\tag{1}
\]

For an odd candidate endpoint `Y`, put

\[
B_{\rm req}=2^sY-3^nz,\qquad D=B_{\rm req}-B_0.
\]

First check `2^(t+1) | D`. If this fails, no pattern can satisfy

\[
B_{\epsilon}\equiv B_{\rm req}\pmod{2^{s+1}}.
\tag{2}
\]

If it holds, define

\[
\Theta_0\equiv
3^{-(n-p-2)}\frac{D}{2^{t+1}}\pmod{2^M},
\tag{3}
\]

where the inverse of three is modular. At round `j`, `0<=j<q`, the working value is defined modulo `2^(M-3j)`, whose exponent is at least three. Require

\[
\Theta_j\bmod8\in\{0,1\}.
\tag{4}
\]

If this fails, (2) is impossible. Otherwise its residue forces `epsilon_j`, and the next value is

\[
\Theta_{j+1}\equiv
9\frac{\Theta_j-\epsilon_j}{8}
\pmod{2^{M-3j-3}}.
\tag{5}
\]

After all slots, impose the remaining condition

\[
\Theta_q\equiv0\pmod{2^{M-3q}}.
\tag{6}
\]

When `M=3q`, this final congruence modulo one is automatic. Equations (3)–(6) are necessary and sufficient for (2), and identify at most one pattern. For that pattern, the general endpoint test is still the exact integer equality

\[
B_{\epsilon}=B_{\rm req}.
\tag{7}
\]

**Proof.** The two-letter numerators are `5` and `7`, with common length two and total three. Prefix and suffix composition therefore give (1). Every increment is divisible by `2^(t+1)`, proving the initial necessary divisibility test.

After this division and multiplication by the odd inverse in (3), congruence (2) becomes

\[
\Theta_0\equiv
\sum_{j=0}^{q-1}\epsilon_j(8/9)^j\pmod{2^M}.
\tag{8}
\]

All terms after the first are divisible by eight. Reduction modulo eight therefore forces (4) and the first bit. Subtracting that bit, dividing by eight, and multiplying by nine gives the same equation for the remaining slots at three fewer bits of precision. Division is well-defined modulo the displayed smaller power, independently of the chosen representative. Induction gives (5), with (6) precisely the remaining zero condition. This proves necessity, sufficiency, and uniqueness.

Since `Y` is odd, (2) is the complete terminal-odd source congruence. If it holds, the word is actual from `z`, but its odd endpoint may in general be `Y+2a` for a nonzero integer `a`. Equality with the particular endpoint is exactly (7). The initial source-prefix divisibility can be automatic when the fixed data already retain the relevant complete prefix, but keeping it explicit prevents using the decoder outside that domain. □

### Restricted half-unit-cell corollary

If it is separately proved that **every** endpoint in the fixed family satisfies

\[
X_{\epsilon}=\frac{3^nz+B_{\epsilon}}{2^s}
\in[Y,Y+1/2),
\tag{9}
\]

then acceptance of the complete congruence already implies `X_epsilon=Y`. Indeed, it makes `X_epsilon` an odd integer, and `Y` is the only odd integer in (9). In this restricted setting (7) is redundant; in the general diagnostic it must be retained.

There is an additional elementary limitation in this particular positive-switch family. The all-`(1,2)` base is its minimum endpoint. Under (9), if that minimum is strictly above `Y`, the whole family is already excluded by odd integrality. If its minimum equals `Y`, every nonempty switch pattern is strictly above it. Thus the decoder may add no exclusion to a fully localized, fixed finite example whose exact base gap is already known. Its possible research value lies in a **uniform symbolic source restriction or in a broader family**, not in repackaging those already certified nonactual samples.

### Fixed base versus changing interpolation base

The proposition holds with one fixed `B_0`. The report's interpolation construction may select a new middle before the switches are applied. Each different interpolated middle changes `B_0`, hence `Theta_0` and all subsequent arithmetic. A rejection for one such base is not a rejection for the others. If the middle is recomputed after exposing a forced bit, either restart the calculation with the new base and prove preservation of the earlier constraints, or prove a uniform statement over all permitted bases. It is invalid to keep the old recurrence while changing its numerator.

The recurrence itself costs `q` successive source-digit checks. Without a symbolic bound on its rejection, it is another form of linear decoding, not the uniform estimate requested by the plan.

## 4. A proposed next task and its exact descent transfer

The next task should be to formulate a **source-specific rejection predicate for (3)–(6)** on one explicitly specified growing family, with fixed rules for the prefix, the outside-slot word, parameter class, total, and candidate endpoint. A useful first result is a theorem identifying a forced forbidden residue modulo eight at a bounded or symbolically controlled round. Its hypotheses must use the actual residual source form; the known isometry alone is not such a predicate.

This task has a precise success test: it must reject a family not already excluded by the exact base endpoint, or prove a new uniform restriction on the prescribed source's forced pattern. If it only reproduces a known first bad bit for a fixed finite word, or requires all `q` rounds for every input, it remains an explanatory diagnostic. That is worth recording accurately, but it is not new descent progress.

### All totals and all word families must remain explicit

For the existing finite objective, keep

\[
r\ge4,\quad n=\lfloor17L/8\rfloor,\quad
T_0=L+6+b,\quad
U_i=\lfloor(L+i+2)\log_2 3\rfloor-T_0.
\]

Handle normalization descent separately. Otherwise retain `Gamma_0>1`. Every surviving actual word has a total in the full integer range

\[
n\le s\le U_n.
\tag{10}
\]

For each such `s`, put `lambda_s=3^n/2^s`, let `Y_{*,s}` be the first positive odd integer strictly above `lambda_s z`, and put `delta_s=Y_{*,s}-lambda_s z`. The established maximum gives the necessary candidate list

\[
Y=Y_{*,s}+2J,\qquad
0\le J\le
\left\lfloor\frac{\mathcal M_{r,n,s}-\delta_s}{2}\right\rfloor.
\tag{11}
\]

A negative upper endpoint means the list is empty. At `s=U_n` the list is `O(L)`. At depth `e=U_n-s`, the coefficient is `2^(e+{(L+n+2)log_2 3})`, so the farther totals cannot be silently assigned the same critical-window size.

Here is the exact transfer that a larger project using the diagnostic would need:

> For every residual parameter under consideration, every total in (10), and every endpoint in (11), provide a proved exhaustive cover of the corresponding guarded formal words by explicitly defined families. For each family prove that either the decoder rejects complete source compatibility or the final exact numerator test rejects that endpoint. Include every compatible suffix if a suffix is fixed in an individual family.

Under this covering hypothesis, no full-source word survives all original barriers at the objective. `carryprune:barrier` then forces an actual coefficient crossing; its proved budget makes this an actual descent. The original canonical prefix remains included. The resulting first crossing has at most `L+n+2<=4L` odd inputs, and the existing comparison with `2^(5L+6)` gives the stated linear descent deadline. The already checked small residual indices are separate finite cases.

**No such exhaustive switch-family cover is established in the material read.** The theorem above is a conditional transfer specification, not a claim that these two-letter slots describe every bad word. Proving a rejection only for the progression `r=4+2^54 j`, only for `s=U_n`, or only for a predeclared interior subband must retain all three restrictions in its conclusion.

### Early rejection rules for the proposed investigation

- Reject a supposed uniform gain that follows from the fixed-base affine identity alone, or that leaves `B_0` dependent on a freely altered middle without paying for that freedom.
- Reject a full-descent claim based on one chosen suffix, one selected interpolated base, a switch subfamily without exhaustiveness, or only the critical total.
- Reject a source-precision claim that is contradicted by the existing actual-prefix cut table or the actual `r=5,n=660,J=0` survivor. The hypothesis must explain why a control lies outside its domain if it excludes that control.
- Do not count a full `q`-round decoder as a compressed argument. A genuine improvement needs a theorem about the residual starting value of the recurrence, not just faster evaluation of the same trajectory information.
- If the only new fact is a cofactor bound, identify exactly which residue rejection, numerator inequality, crossing criterion, or inverse-source certificate follows. Without that step it remains a restriction on the auxiliary coordinates.

If both proposed source-account and block estimates repeatedly return these failures, the existing plan already calls for reassessing growing inverse certificates. My additional emphasis is to reassess the already available longer safe crossing horizon at the same decision point.

## 5. Review of the new classical-connections section

### Mathematical points that check out

1. **Coding direction and clock conversion.** The identities `Q C=S Q` and `C Phi=Phi S` are consistent with the inverse series. For the ordinary odd step, `H(q)=q-1` on odd codes gives the stated conjugacy, and a shortcut prefix with `k` steps and `s` odd inputs expands to `k+s` ordinary steps. The dyadic remainder and the divergent real partial sum on the odd orbit of one have the stated signs and factors.

2. **Rationality direction.** Rational code implies an eventually periodic parity sequence and hence an eventually periodic state orbit. The reverse rationality direction is not asserted as proved. The stronger integer condition `3Q(n) in Z` is properly separated from the automatic dyadic-integrality statement.

3. **Periodic source criterion.** For `Delta_w=2^h-3^s`, the fixed point `p_w=B_w/Delta_w` has odd denominator. The finite-cylinder equivalence is correct, including the exact identity

   \[
   z-p_w=\frac{2^h(z-C^h(z))}{\Delta_w}.
   \]

   Multiplying by the valid residual normalization gives precisely the displayed modulus `2^(h+6+b)`. No terminal oddness bit is needed for a binary word of length `h`; it is separately and correctly added for a valuation word.

4. **Terminal bit and negative anchor.** The valuation-source congruence modulo `2^(S_m+1)` is correct. The `z=5,a_1=2` example really has actual valuation four. For a fixed odd periodic anchor `-u/d`, the characterization `v_2(dz+u)>=kS+1` is correct, as is its positive-integer height bound. It controls contiguous repetitions, not later returns.

5. **Rational cycles and denominators.** The primitive-root period statement, cycle count, examples, denominator loss by one factor of three on an odd step when applicable, and the primitive `3x+d` cycle correspondence are correct. A nonrepeating rational trajectory lies in a fixed discrete lattice and eventually leaves every bounded interval; that dichotomy does not choose periodicity.

6. **Theorem E versus the available crossing theorem.** The residual source is its own least cylinder representative because its first crossing, if any, occurs after `L+6`. The section correctly includes the external theorem's additional threshold and explicitly states that the report's own `approx:crossing` already controls the offset even at this representative within its budget. Thus the unresolved task there is crossing existence/timing, not another proof of the offset inequality. This qualification prevents a misleading historical “exception” from being turned into a new gap in the current theorem.

7. **Counting lemma.** The occupancy bound `(m+1)2^(h-m)` is valid for positive integer modulus `M`, `gcd(M,3)=1`, and `m=min(h,floor(log_3 M))`. For each fixed suffix the residue fixes `B_u`, because `0<=B_u<=3^m-2^m<M`. At a fixed odd count, successive exact dyadic valuations recover all one positions. The all-zero prefix and `m=0` cases give the stated trivial bounds. This is an occupancy upper bound, not a singleton exclusion. Its modulus restriction is correctly distinguished from ternary Fourier analysis.

### Corrections reported to the parent

- In the inverse-series tail-completion discussion, `Q(-c)` is defined only when `c` is dyadically integral. “For arbitrary rational `c`” therefore needs the restriction `c in Q cap Z_2` (or a previously explicit odd-denominator domain). The identity does not apply to a rational with even reduced denominator.
- In the center-defect formula, `C_W` must be the **ordered numerator**, not the normalized real offset. Calling it simply “offset” risks changing the formula by a factor `2^S`.

The parent reports that both clarifications have now been applied. I did not edit the report myself. A minor optional wording improvement is to say explicitly “positive integer modulus `M`” in the counting paragraph; the mathematical convention is already clear in context.

No additional mathematical correction was found in the requested periodic-source, Theorem E, or counting arguments. This does not represent a new independent primary-source audit of the historical papers; the algebra above was checked directly, while the attribution relies on the component reviews.

## 6. Result of the comparison

The correct change is primarily one of **research priority and operational precision**. The old plan already knows the main source-selection obstructions, the original-target debt, the larger safe budget, the need for all totals and suffixes, and the limitations of linear replay. My first pass independently reached those conclusions.

The concrete addition here is the fixed-base three-bit decoder with its full precision bookkeeping and exact endpoint test. It makes the proposed earliest-source-bit task immediately formulable and falsifiable. Its limitations are equally explicit: no changing base without rederivation, no switch-family exhaustion assumption, and no claim that a finite or restricted-family rejection settles every surviving total. The cofactor branch should be judged by whether it supplies a new restriction for this or another equally direct descent interface.

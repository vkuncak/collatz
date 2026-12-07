# Changes of completion: exact determinants and a sharp reset obstruction

## Outcome and scope

This Stage 2A investigation establishes a two-parameter family of **actual positive integer prefixes** on which the reduced completion heights and the primitive determinant remain fixed, while the outgoing dyadic precision and the prime-to-six cofactor can be varied separately. Every shortcut state in the specified prefix remains above its original source. Thus adding reduced determinants to the diagnostic does not supply a source-independent precision bound or a cofactor bound in terms of completion height.

The family extends the report's existing one-parameter resonant reset. The new point is the second, independently variable cofactor parameter, together with the exact primitive determinant and source-height account. The underlying reset phenomenon and the original `h=1` shadow are established inputs, not new discoveries claimed here.

The general determinant, valuation, and cofactor statements below are elementary consequences of finite affine identities. They are proved for arbitrary actual finite prefixes and include centers whose denominators contain three. They are useful consistency and selection constraints; no new retained carry cell is excluded by these identities alone.

No infinite nonterminating integer orbit, algebraic real limit, real approximation error, or uniform residual descent is asserted.

## 1. Conventions and reduced data

Let `z > 0` be an odd integer source, and let

\[
 y_0=z,\qquad 2^{a_{i+1}}y_{i+1}=3y_i+1,
 \qquad a_{i+1}=v_2(3y_i+1),
\]

be an actual finite positive odd trajectory. Put

\[
 S_i=\sum_{j=1}^i a_j,\quad B_0=0,\quad
 B_{i+1}=3B_i+2^{S_i},\quad
 2^{S_i}y_i=3^iz+B_i.
\]

The original descent target is retained separately when it differs from `z`. In the counterfamily below the original target is `z` itself. Complete odd-source precision is `S_i+1`, including the terminal oddness bit.

Choose a reduced positive center

\[
 c_i=u_i/d_i\ge1,\qquad u_i,d_i>0\text{ odd},
 \qquad\gcd(u_i,d_i)=1.
\]

The chronological completion and the corresponding source completion are

\[
 R_i=\frac{d_iB_i+u_i2^{S_i}}{d_i3^i},
 \qquad r_i=-R_i.
\]

Thus `R_i` approximates `-z` dyadically; the benchmark's source completion is `r_i`, with error `z-r_i=z+R_i`. This sign must not be interchanged with the tree completion. At a full odd checkpoint the tree construction uses terminal anchors `1,7/3`, hence chronological centers `-1,-7/3`. Those centers are not in the positive-center hypotheses used here or in the report's finite-dictionary unit theorem.

Define

\[
 Z_i=d_iy_i+u_i>0,\qquad
 e_i=v_2(Z_i),\quad v_i=v_3(Z_i),\quad
 \tau_i=\min(i,v_i),\qquad
 h_i=\frac{Z_i}{2^{e_i}3^{v_i}}.
\]

Every `e_i >= 1`, and `h_i` is a positive integer coprime to six. Write `R_i=P_i/D_i` in reduced form with `D_i>0`.

**Lemma 1 (full reduction and the intrinsic error cofactor).**

\[
 P_i=\frac{d_iB_i+u_i2^{S_i}}{3^{\tau_i}},\qquad
 D_i=d_i3^{i-\tau_i},\qquad
 E_i:=v_2(z+R_i)=S_i+e_i.
\]

The positive odd integer

\[
 C_i:=\frac{P_i+zD_i}{2^{E_i}}
      =3^{v_i-\tau_i}h_i
\]

depends only on the reduced completion and source. In particular,

\[
 \boxed{2^{E_i}C_i=P_i+zD_i},\qquad
 \gcd(C_i,D_i)=1.
\]

**Proof.** Let `A_i=d_iB_i+u_i2^{S_i}`. Since `d_i` is odd and `u_i,d_i` are coprime, `gcd(A_i,d_i)=1`. The source identity gives

\[
 A_i+d_iz3^i=2^{S_i}Z_i.
\]

Consequently `min(v_3(A_i),i)=min(v_3(Z_i),i)`, proving the reduced numerator and denominator. Their cleared source error is `2^{S_i}Z_i/3^{tau_i}`. Removing its exact power of two proves the remaining formulas. Coprimality with `D_i` follows from `gcd(P_i,D_i)=1`. This argument also covers `i=0`. ∎

There is no assumption `3` does not divide `d_i`. In particular, for the benchmark center `5/3`, `Z_i=3y_i+5` is a ternary unit and

\[
 D_i=3^{i+1}
\]

at every checkpoint. Discarding the extra denominator factor would change the height account.

The exact source cost can also be written

\[
 E_i+(v_i-\tau_i)\log_2 3+\log_2 h_i
   =\log_2(P_i+zD_i).
\]

This is a bookkeeping identity, not an independent saving.

## 2. A nonzero change: primitive determinant and cancellation

For one adjacent transition write `a=a_{i+1}` and define the signed integer

\[
 \Delta_i=d_id_{i+1}-3u_id_{i+1}
             +2^a u_{i+1}d_i.
\]

It is `d_i d_{i+1}` times the report's rational phase defect. Define the primitive cross-determinant of the chronological completions by

\[
 J_i=P_{i+1}D_i-P_iD_{i+1}.
\]

Using the source completions `r_i=-R_i` changes the sign of `J_i`, not its absolute value or valuations.

**Lemma 2 (exact determinant).**

\[
 2^a d_i Z_{i+1}=3d_{i+1}Z_i+\Delta_i,
\]

\[
 R_{i+1}-R_i
  =\frac{2^{S_i}\Delta_i}{3^{i+1}d_id_{i+1}},
\]

\[
 \boxed{J_i=2^{S_i}3^{\,i-\tau_i-\tau_{i+1}}\Delta_i.}
\]

When the displayed exponent of three is negative, the expression is interpreted as a rational product; the result is the integer cross-determinant. If `Delta_i != 0`, then

\[
 v_2(J_i)=S_i+v_2(\Delta_i),\qquad
 v_3(J_i)=i-\tau_i-\tau_{i+1}+v_3(\Delta_i)\ge0.
\]

In particular,

\[
 \tau_i+\tau_{i+1}\le i+v_3(\Delta_i).
\]

**Proof.** Substitute the actual odd transition into the shifted numerators. Subtract the two affine completions, then multiply by their reduced denominators from Lemma 1. The denominators `d_i,d_{i+1}` cancel in this last calculation, but their contribution was already retained when reducing the individual completions. Taking valuations proves the claims. ∎

The determinant is nonzero exactly when the completion changes. This distinguishes a change from a visit to the same completion along a zero-defect run. A nonconsecutive return to an earlier rational is also a repeated value, although it may have nonzero changes on the intervening edges; a benchmark should keep both the number of changes and the number of distinct reduced rationals.

The same determinant has the source-centered expression

\[
 J_i=2^{E_{i+1}}C_{i+1}D_i
        -2^{E_i}C_iD_{i+1}.
\]

Since all `C` and `D` here are odd, unequal source precisions force

\[
 v_2(J_i)=\min(E_i,E_{i+1}),
\]

whereas equal precisions force `v_2(J_i)>E_i` on a nonzero change. In particular, a very high outgoing precision does not force a very large determinant when the incoming precision remains low.

For ternary transport put

\[
 A=1+v_3(d_{i+1})+v_i,\qquad B=v_3(\Delta_i).
\]

If `A != B`, then

\[
 v_3(d_i)+v_{i+1}=\min(A,B).
\]

If `A=B`, then `v_3(d_i)+v_{i+1} >= A`; a larger value of this sum requires cancellation of the leading ternary units. Equality of incoming ternary valuations does **not** by itself force a gain, unlike the binary case. Any gain beyond the minimum of the two incoming summand valuations requires this resonance, but the resonance condition supplies no upper bound on further cancellation.

## 3. What cofactors can and cannot retain at a change

**Lemma 3 (common cofactor restriction).** For a nonzero phase defect,

\[
 \gcd(h_i,h_{i+1})\mid\Delta_i.
\]

Equivalently the gcd divides the part of `Delta_i` prime to six. Also

\[
 \gcd(C_i,C_{i+1})\mid J_i/2^{v_2(J_i)}.
\]

On a zero-defect edge the intrinsic quantities `R_i`, `E_i`, `C_i`, and `h_i` are all unchanged.

**Proof.** A common divisor of the two `h` values divides both shifted numerators and hence their integer linear combination `Delta_i`. A common divisor of the odd integers `C_i,C_{i+1}` divides the source-centered determinant and remains a divisor after removing its power of two. On a zero edge the reduced rational, its source error and its exact precision are unchanged. Thus `C_i` is unchanged; stripping its power of three shows `h_i` is unchanged. ∎

For a fixed dictionary and valuations `a<=A_0`, let `M` be the maximum absolute nonzero cleared defect. A common cofactor larger than `M` cannot survive any such nonzero edge. Therefore a path that retains one such divisor in every chosen shifted numerator must follow only zero-defect edges, and the report's existing dyadic budget applies.

This is a precise conditional restriction on cofactor retention. It supplies **no monotonicity of cofactor size** and no condition forcing an arbitrary survivor to retain a large divisor. A divisor may disappear at a change. The family below realizes complete turnover with the smallest possible odd part of the determinant.

## 4. Two independent reset parameters with a fixed primitive determinant

**Theorem 4 (two-parameter surviving reset).** Let

\[
 k\ge0,\qquad h>0,\qquad h\equiv1\pmod{18},
 \qquad E=6k+5,
\]

and define

\[
 z_{k,h}=\frac{2^E h-11}{3},\qquad
 h_0=\frac{2^{E-3}h-1}{3}.
\]

Then `z_{k,h}` is a positive odd integer. Its actual odd valuation prefix is

\[
 (1)\,(1,2)^{2k+1}.
\]

It has `4k+3` odd transitions and total valuation `6k+4`. Every shortcut state in this prefix is at least its **original target** `z_{k,h}`. Label the initial checkpoint by center `1` and all following checkpoints by `5,7,5,7,...,5`.

There are exactly two distinct chronological completions,

\[
 R_0=1,\qquad R_i=11/3\quad(1\le i\le4k+3),
\]

with reduced heights `1,11`. The first edge has

\[
 \Delta_0=8,\qquad J_0=8,
\]

and every later displayed edge has zero defect and zero determinant. The precision and cofactor data are

\[
 E_0=3,\qquad v_0=0,\qquad h_0=(2^{6k+2}h-1)/3,
\]

\[
 E_i=6k+5,\qquad v_i=\tau_i=i-1,\qquad
 h_i=C_i=h \quad(1\le i\le4k+3).
\]

The exact reset and source-cost equations are

\[
 \boxed{2^{E-3}h-3h_0=1},\qquad
 \boxed{3z_{k,h}+11=2^Eh}.
\]

In particular `gcd(h_0,h)=1`.

### Proof of integrality and the actual prefix

Since `E` is odd and `h=1 mod3`, `2^E h-11` is divisible by three. The quotient is odd and at least seven. Moreover

\[
 z_{k,h}+1=8h_0.
\]

The integer `h_0` is odd. Because `E-3=6k+2`, `2^{E-3}=4 mod9`; the assumption `h=1 mod9` gives `2^{E-3}h-1=3 mod9`. Thus `h_0` is not divisible by three. This proves the incoming valuation and cofactor assertions.

The first step has valuation one and endpoint

\[
 x=2^{E-1}h-5,
 \qquad 3z_{k,h}+1=2x.
\]

Put `m=2k+1` and index the subsequent odd states by `x_0=x`. Direct substitution gives

\[
 x_{2j}+5=2^{E-1-3j}3^{2j}h
     \quad(0\le j\le m),
\]

\[
 x_{2j+1}+7=2^{E-2-3j}3^{2j+1}h
     \quad(0\le j<m).
\]

Before each complete block the exponent `E-1-3j` is at least four. These formulas therefore give exact successive valuations one and two, and positive odd endpoints. At the last boundary,

\[
 x_{2m}=2\,3^{4k+2}h-5.
\]

The next valuation is at least two, so another `(1,2)` copy does not start. Its exact value can depend on `h`; no fixed exit valuation is asserted for the whole family.

The first endpoint exceeds the source. Each full `(1,2)` block sends `x+5` to `(9/8)(x+5)`, so its final odd state exceeds its starting state. The intervening valuation-one odd step increases a positive state, and any intermediate even shortcut state before the second odd endpoint is larger than that endpoint. This proves every original-target guard throughout the finite prefix.

### Proof of the reduced approximation assertions

At the first new checkpoint,

\[
 R_1(5)=\frac{1+5\cdot2}{3}=11/3.
\]

The first center transition has defect `1-3+2*5=8`. The subsequent transitions `5 --1--> 7` and `7 --2--> 5` have zero defects. Thus all their chronological completions are the same rational `11/3`.

At checkpoint `i=1+2j`, the cumulative valuation is `1+3j`, and the shifted numerator is

\[
 Z_i=2^{E-1-3j}3^{2j}h.
\]

At checkpoint `i=2+2j`, the total is `2+3j`, and

\[
 Z_i=2^{E-2-3j}3^{2j+1}h.
\]

Consequently `S_i+e_i=E`, `v_i=i-1`, and `h_i=h` throughout. Their reduced denominators are all three, rather than growing powers of three. The primitive determinant from `1/1` to `11/3` is `11-3=8`. Finally the two boxed equations follow from the definitions and also imply coprimality of the incoming and outgoing cofactors. ∎

## 5. Sharp consequences and remaining restrictions

The theorem yields several infinite counterfamilies to tempting uniform estimates.

- **Precision cannot be bounded by reduced heights and the determinant.** Set `h=1` and let `k` grow. The incoming precision is always three, the two heights are always `1,11`, and the determinant is always eight, while the outgoing precision is `6k+5`. The odd part of that determinant is already one.
- **The cofactor cannot be bounded by reduced completion height.** Fix `k` and let `h=19^j`. The outgoing precision and completion stay fixed, while the outgoing cofactor is `19^j`. Every selected shifted numerator after the reset is supported on the fixed set `{2,3,19}`. This does not make the incoming selected shift smooth over that set: for `j>=1`, `h_0>1` is coprime to `6*19`, so it contains a prime outside the set.
- **Nonzero defects do not force cofactor growth.** The ratio `h_0/h=(2^{6k+2}-1/h)/3` tends to infinity with `k`; one fixed determinant causes an arbitrarily large cofactor decrease. The outgoing cofactor is coprime to the incoming one.
- **Large ternary cancellation along the shadow is not a new approximation.** At every later checkpoint, `tau_i=i-1`, but the reduced rational is still `11/3`. The growing cancellation must not be counted as a sequence of improving rational heights.
- **The source-height account is sharp.** The cleared source error is exactly `3z+11=2^Eh`, so the binary precision and logarithmic cofactor exhaust the available numerator-size budget. There is no uniform missing factor in that account.

More quantitatively, for `h=19^j`,

\[
 \log_2 z=E+j\log_2 19-\log_2 3+o(1).
\]

By varying `j` relative to `k`, any limiting allocation between the precision proportion `E/log_2 z` and the cofactor proportion `log_2 h/log_2 z` is possible. Their proportions sum to one. For a positive limiting precision proportion, the displayed prefix length is of order `log z`, so the logarithmic source-height order cannot be removed. This does not claim the numerical constant in the report's phase budget is optimal.

These are finite prefixes, even though the family of parameters is infinite. No member is asserted to fail eventual termination. The source shape is not the residual source `(3^{L+2}+c_r)/2^{6+b}`, and the counterfamily does not have the residual objective's prescribed horizon, total, or carry cell. A theorem using those additional hypotheses is not refuted by this construction.

No real infinite-orbit limit is assigned to the family. In particular the family does not evaluate or refute a product involving an unspecified `alpha-R_i`, and it supplies no algebraicity premise. The finite-prime unit theorem cannot be applied to the first labeled edge merely because the entire subsequent shadow is smooth.

## 6. Transfer to the common benchmark and the next decision

The general lemmas use the same actual word, source, cumulative valuations, ordered offset, and full odd-checkpoint convention as the shared benchmark. The comparison code independently reconstructs each of its 75 actual prefix records and checks the source-completion sign, reduced denominator, cancellation, precision, and cofactor. The four formal records are not used as actual trajectories.

The following fields should remain together on an adjacent-cut record:

- Actual source `z`, retained original target, actual odd endpoints, the ordered word and its first invalid guard when formal.
- `i`, `a_{i+1}`, `S_i`, `S_{i+1}`, `B_i`, `B_{i+1}`, and full source precision.
- Both reduced centers, `Z`, `e`, `v`, `tau`, `h`, and the intrinsic `C`.
- Signed `Delta`, signed primitive determinant with its stated sign convention, both reduced heights, and whether the rational changed.

The cofactor-gcd restriction can certify that a proposed pair of shifted states cannot be joined by a particular labeled transition. If both endpoints and the valuation already come from the same actual transition, the restriction is automatic. It must not be counted as an additional exclusion in that case. The same warning applies to the determinant's ternary-cancellation inequality.

The useful outcome of this round is therefore a **sharp failure lemma**, not a new residual exclusion. Reduced height, determinant size, fixed phase dictionary, and a surviving finite prefix are insufficient hypotheses for a uniform gain. The new source-dependent information must enter through the specific residual source and retained middle cell, or through a separately proved restriction on the cofactor and actual real error. An unrestricted cofactor or a newly growing prime set cannot be omitted from that argument.

The immediate falsifiable test is to run any proposed precision or cofactor bound on this two-parameter family before interpreting a favorable score on the residual records. If the proposed bound also uses the residual source shape or prescribed horizon, state that condition explicitly and keep the present family outside its claimed domain. No new carry exclusions are claimed here.

## 7. Verification and audit trail

`verify_approximation_changes.py` uses exact integers and rational fractions. The recorded run passed **340,660 assertions** across:

- Every positive odd source below 128, through 16 actual odd transitions, with all 16 ordered center pairs from `{1,5,7,5/3}`.
- 90 declared two-parameter reset examples, checking every shortcut state against the original source, both approximation values, both reduced heights, the signed determinant, complete source precision, all cofactors along the shadow, and the final endpoint.
- All 75 actual prefix records of the shared benchmark; four formal records were explicitly excluded from actual-orbit tests.

The receipt records the exact parameter lists, driver hash, and input benchmark hash. The infinite statements are proved above; finite sampling is not their proof. The checks do not establish a new real-error estimate, a fixed-prime hypothesis for the incoming reset, a residual-family membership assertion, or a uniform descent theorem.

Established inputs consulted: the report sections `finite_phase_units.tex`, `chronological_approximants.tex`, `trajectory_bridges.tex`, and the note `research_directions/phase-dictionary-units/RESET_BUDGET_AND_SOURCE_HEIGHT.md`. The two-parameter extension and its exact controls were developed in this draft; no external theorem is needed for their proofs.

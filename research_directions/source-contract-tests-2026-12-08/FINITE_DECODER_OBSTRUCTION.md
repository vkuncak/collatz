# Finite switch decoding on the certified residual parameter class

Date: 8 December 2026.

## Result and decision

The fixed-base three-bit decoder has an exact source coordinate that does
not depend on the candidate endpoint or on the fixed word following its
slots. On the certified class `r = 4 + 2^54 j`, that coordinate is a
bijective dyadic isometry of the ordinary parameter `j`.

Consequently, **every finite binary switch pattern occurs for infinitely
many actual residual sources in this same class**. A specified pattern of
`q` slots occupies exactly one class of `j` modulo `2^(3q)`. The set of
parameters passing all `q` local slot tests has relative natural density
`4^(-q)` in the certified parameter class. All these actual slot prefixes
retain the original target `N`, with coefficient strictly greater than
`18` at every slot checkpoint and intermediate shortcut state.

This is a proved obstruction to a parameter-independent finite forbidden
switch word, or to a uniform constant bound on the first rejecting slot.
It does **not** show that a complete fixed-horizon survivor exists. The
terminal check, exact endpoint equality, all remaining middle positions,
the chosen carry cell, and the critical total are separate constraints.
In particular, the result does not refute rejection at a number of slots
that grows with `L`, or a source-dependent restriction using the entire
fixed-horizon completion.

The underlying checkpoint isometry is an established theorem. The new
content here is its specialization to the declared switch decoder, the
exact reduction of that decoder to a source coordinate, the resulting
parameter cylinders and densities, and explicit retention of the original
target guards. It is a decision about a proposed local mechanism, not a
new descent theorem.

## 1. Acceptance contract retained

The strategic objective remains an actual coefficient crossing relative
to `N = 2^L - 1` inside the proved safe odd-count budget

\[
K_{\rm safe}(L)=2^{\lfloor(10L-133)/143\rfloor},\qquad L\ge14.
\]

Crossing existence is not established by the budget. The concrete
fixed-horizon milestone uses

\[
r=4+2^{54}j,\quad p=16,\quad t=51,\quad
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad k=9,
\]

and the predeclared central band with its original feasibility conditions.
A switch-family rejection is a descent argument only after exhaustive
coverage of all relevant middles, suffixes, carries, and totals has been
proved. No such exhaustive cover is proved here. The missing recovery
claims listed in `CONTINUATION.md` are not used.

The applicable sources are `reassess:contract`, `reassess:decoder`, and
`reassess:crossing` in
[`critical_reassessment.tex`](../../research_report/sections/critical_reassessment.tex).

## 2. The actual prefix and the rescaled parameter isometry

For a nonnegative ordinary integer `j`, set

\[
\begin{aligned}
r(j)&=4+2^{54}j,& u(j)&=2+2^{53}j,\\
L(j)&=2\cdot3^{r(j)}+1,& N(j)&=2^{L(j)}-1,\\
H(j)&=\mathcal H_0(u(j))
 =\frac{27\,9^{9^{u(j)}}+13}{64}.&&
\end{aligned}
\]

The established checkpoint theorem gives

\[
v_2(\mathcal H_0(u)-\mathcal H_0(v))=v_2(u-v).
\tag{1}
\]

Throughout this progression, `b = v_2(H(j)) = 1`, and
`z(j) = H(j)/2` has the actual valuation prefix

\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),
\qquad |P|=16,\quad S(P)=51.
\tag{2}
\]

For any positive valuation word `A = (a_1,...,a_d)`, use the ordered
numerator convention

\[
B(A)=\sum_{i=0}^{d-1}3^{d-1-i}2^{S_i(A)},\qquad S_0(A)=0.
\]

Write `B_P = B(P)`. The actual endpoint of (2) and its new coordinate are

\[
x(j)=\frac{3^{16}z(j)+B_P}{2^{51}},\qquad
h(j)=\frac{x(j)+5}{2}.
\tag{3}
\]

Both are positive integers and `x(j)` is odd.

### Proposition 1. Rescaled source isometry

For distinct nonnegative integers `j,k`,

\[
v_2\bigl(h(j)-h(k)\bigr)=v_2(j-k).
\tag{4}
\]

Consequently `h` extends to a bijective isometry of `Z_2`; in particular,
for each `d >= 0`, `j -> h(j) mod 2^d` is a permutation of the residue
classes modulo `2^d`.

**Proof.** Equation (1) and the definition of `u(j)` give

\[
v_2(H(j)-H(k))=53+v_2(j-k).
\]

Divide successively by `2`, by `2^51` in (3), and by `2` again.
Multiplication by `3^16` does not change the dyadic valuation, and the
fixed additive terms cancel. The total division is by `2^53`, proving
(4). The identity makes the induced maps well-defined and injective on
each finite residue ring. They are permutations because domain and
codomain have the same cardinality. Their compatible inverse limits give
the asserted bijection. This uses no real approximation to the nested
exponential. ∎

The source facts in (1)–(2) are established in `parity:isometry` in
[`actual_parity.tex`](../../research_report/sections/actual_parity.tex)
and the certified progression paragraph in
[`interior_cell_arithmetic.tex`](../../research_report/sections/interior_cell_arithmetic.tex).
The exact prefix is also recorded in
[`residual_parameter_appendix.tex`](../../research_report/sections/residual_parameter_appendix.tex).

## 3. Exact pair dynamics and the parameter cylinders

Encode a slot by `epsilon = 0` for `(1,2)` and `epsilon = 1` for `(2,1)`.
Their formal maps are

\[
x' = \frac{9x+5+2\epsilon}{8}.
\tag{5}
\]

Under `h = (x+5)/2`, equation (5) becomes

\[
h'=\frac{9h+\epsilon}{8}.
\tag{6}
\]

For positive odd `x`, the pair is actual precisely when the right side of
(6) is an integer. More explicitly,

\[
\begin{array}{c|c|c}
\epsilon&h\pmod8&x\pmod{16}\\ \hline
0&0&11\\
1&7&9
\end{array}
\tag{7}
\]

For `x = 11 mod 16`, the first valuation is exactly `1` and the next is
exactly `2`. For `x = 9 mod 16`, they are exactly `2` and `1`. Thus
integrality here includes the exact valuations, including oddness at the
pair endpoint; it is not merely an integral formal two-step endpoint.

For a fixed pattern
`epsilon = (epsilon_0,...,epsilon_(q-1)) in {0,1}^q`, define

\[
E_q(\epsilon)=\sum_{i=0}^{q-1}\epsilon_i9^{q-1-i}8^i,
\qquad
\eta_\epsilon\equiv-9^{-q}E_q(\epsilon)\pmod{8^q}.
\tag{8}
\]

All odd inverses in this note are taken in the stated finite dyadic ring.

### Proposition 2. Every pattern has one exact parameter cylinder

For every `q >= 1` and every binary pattern `epsilon` of length `q`, there
is a unique `j_epsilon mod 8^q` such that the actual residual continuation
immediately after (2) begins with that pattern of pairs. It is determined
by

\[
h(j_\epsilon)\equiv\eta_\epsilon\pmod{8^q}.
\tag{9}
\]

Equivalently, the ordinary residual parameter belongs to the progression

\[
r\equiv4+2^{54}j_\epsilon\pmod{2^{54+3q}}.
\tag{10}
\]

Different patterns determine different cylinders. A particular pattern
has relative natural density `2^(-3q)` in the base progression, and the
set of parameters whose first `q` pairs belong to this slot family has
relative natural density `4^(-q)`.

**Proof.** Iterating (6) formally gives

\[
8^q h_q=9^q h_0+E_q(\epsilon).
\tag{11}
\]

The right side is divisible by `8^q` exactly when (8) holds for `h_0`.
Reduction modulo `8` first forces `9h_0+epsilon_0` to be divisible by
`8`; after division the same argument applies to the remaining slots.
By induction, (11) gives integrality at every pair endpoint, not just at
the final one. Equation (7) then supplies every exact valuation.
Proposition 1 proves existence and uniqueness of (9).

If two patterns first differ at index `i`, their values of `E_q` differ
by a number of exact dyadic valuation `3i`: the leading difference is
`+/- 9^(q-1-i) 8^i`, and all later terms are divisible by `8^(i+1)`.
Thus their residues in (8) differ modulo `8^q`. There are exactly `2^q`
accepted classes among the `8^q` classes of `j`. Their ordinary natural
densities, and their Haar measures in `Z_2`, follow by counting residue
classes. No independence assumption along an individual orbit is used. ∎

An inverse bit lift computes `j_epsilon`: if `j_d` already has
`h(j_d) = eta_epsilon mod 2^d`, exactly one of `j_d` and `j_d + 2^d`
has the required next bit. This uses only the isometry (4), not a scan
through the enormous residual source.

### Proposition 3. The original target guards are retained

Every occurrence supplied by Proposition 2 is actual and remains above
its own original target `N(j)` throughout the certified prefix and the
`q` slots. At every slot checkpoint and intermediate shortcut state,
the coefficient relative to `N(j)` is strictly greater than `18`.

**Proof.** The certified prefix has original coefficient

\[
\Gamma_p(j)=\frac{3^{L(j)+18}}{2^{L(j)+58}}
 \ge\frac{3^{181}}{2^{221}}>24.
\tag{12}
\]

The equality is the report's formula with `p=16`, `t=51`, and `b=1`.
Its growth with `L` is multiplication by `(3/2)^(L-163)`.
The strict numerical bound is elementary: `3^181 > 3*2^270`, so
`3^181/2^221 > 3*2^49 > 2^50 > 24`.
The canonical prefix and (2) are already guarded.

Each completed pair multiplies the coefficient by `9/8`. A pair `(1,2)`
has its smallest coefficient at its starting point. A pair `(2,1)` can
first decrease the coefficient by `3/4`, after which its completed
coefficient is `9/8` times the start. Every additional intermediate
shortcut state lies no lower in coefficient than the relevant terminal
odd checkpoint. Thus the minimum during any slot is greater than
`(3/4)*24 = 18`. The affine offset from `N(j)` is nonnegative, so all
the actual states are greater than `N(j)`. ∎

This is a direct finite-prefix guard calculation. It does not extend the
report's equivalence between arbitrary carry barriers and descent beyond
its stated horizon. If that existing equivalence is to be applied, choose
ordinary representatives of (10) large enough that `p+2q <= 3L-2`.
Every cylinder has infinitely many such representatives.

## 4. What the full fixed-base decoder actually reads

The preceding pair dynamics agree exactly with the decoder in
`reassess:three-bit`, including its terminal oddness convention.

Fix an actual prefix `P` of length `p`, total `t`, and odd endpoint `x`.
Place `q >= 1` slots immediately after it. Let `W` be the **fixed** word
following the slots, with length `ell`, total `v`, and ordered numerator
`C = B(W)`. The empty word has `ell=v=C=0`; otherwise all its valuations
are positive, so `v>=1` and `C` is odd. Write

\[
n=p+2q+\ell,\qquad s=t+3q+v,\qquad M=s-t=3q+v.
\]

Let `B_0` be the full numerator with every slot `(1,2)`, fix an odd
integer `Y`, and set

\[
D=2^sY-3^nz-B_0,\qquad
\Theta_0\equiv3^{-(n-p-2)}D/2^{t+1}\pmod{2^M}.
\tag{13}
\]

### Proposition 4. Endpoint-free local coordinate and exact suffix remainder

The divisibility by `2^(t+1)` in (13) is automatic under these prefix
hypotheses, and

\[
\Theta_0\equiv-\frac{9(x+5)}2\pmod{2^{3q}}.
\tag{14}
\]

Consequently the first `q` tests of the full decoder are exactly the
following local tests, using only `h_0=(x+5)/2`:

\[
T_0=-9h_0,\quad
T_i\bmod8\in\{0,1\},\quad
\epsilon_i=T_i\bmod8,\quad
T_{i+1}=9(T_i-\epsilon_i)/8.
\tag{15}
\]

When a round passes, `T_i=-9h_i` with the actual pair coordinate (6).
If all rounds pass and `x_q=2h_q-5`, the remaining condition is

\[
\Theta_q\equiv
 \frac{9}{3^\ell}\,
 \frac{2^vY-3^\ell x_q-C}{2}
 \pmod{2^v}.
\tag{16}
\]

For a nonempty `W`, the final requirement `Theta_q=0 mod 2^v` is exactly
the complete source congruence for `W` starting at the actual `x_q`.
For the empty word, that requirement is automatic modulo one. The
general endpoint-equality test is still separate.

**Proof.** The ordered numerator of `(1,2)^q` is
`5(9^q-8^q)`. The concatenation formula and actual prefix equation give

\[
\begin{aligned}
B_0&=3^{2q+\ell}B_P
 +2^t\bigl[5\cdot3^\ell(9^q-8^q)+8^qC\bigr],\\
D/2^t&=2^{3q+v}Y
       -3^\ell9^q x-5\cdot3^\ell(9^q-8^q)-8^qC.
\end{aligned}
\]

The last expression is even because `x` is odd and `q>=1`, proving the
initial divisibility. Multiplication by the odd inverse in (13) yields
the exact identity in the dyadic integers

\[
\Theta_0\equiv
 -\frac{9(x+5)}2
 +2^{3q-1}3^{2-2q-\ell}
       \bigl(2^vY+5\cdot3^\ell-C\bigr)
 \pmod{2^M}.
\tag{17}
\]

The expression in parentheses is even: for nonempty `W`, its first
term is even and its other two terms are odd; for empty `W`, it is
`Y+5`. Therefore the correction in (17) is divisible by `2^(3q)`,
proving (14).

Only these lowest `3q` bits are inspected by the `q` active rounds.
Applying the same subtract/divide/multiply recurrence to (14) proves
(15). In (17), the correction is multiplied by `(9/8)^q` after those
rounds, giving

\[
-9h_q+\frac{3^{2-\ell}}2
 (2^vY+5\cdot3^\ell-C)
=\frac9{3^\ell}\frac{2^vY-3^\ell x_q-C}{2}.
\]

This is (16). The numerator divided by two is an integer because both
`x_q` and `C` are odd when `W` is nonempty. Vanishing modulo `2^v`
is equivalent to divisibility of that numerator by `2^(v+1)`, exactly
the source filter including terminal oddness. ∎

In fact, the *entire* source-congruence test is independent of the
numerical value of an odd `Y`, since `2^sY = 2^s mod 2^(s+1)`.
Equation (14) adds the stronger fact that the local slot rounds are also
independent of the trailing word. The exact equality
`B_epsilon = 2^sY - 3^nz` retains the full value of `Y` and remains a
different test.

## 5. The precise obstruction and the limits of the conclusion

### No bounded forbidden-slot theorem on the whole progression

For each fixed `Q`, every one of the `2^Q` switch patterns occurs at
arbitrarily large ordinary residual parameters, and all its slot guards
hold. Thus no one of these finite patterns can be forbidden throughout
the certified progression. There is also no universal constant `Q` such
that a forbidden residue is encountered within the first `Q` slot rounds
for every member of the progression.

This remains true if the declared number of slots grows with `L` and is
eventually at least `Q`: Proposition 4 shows that the first `Q` tests are
unaffected by the later choices. It does not imply passage through *all*
the growing number of slots. The quantifier established here is

\[
\forall Q\ \forall\epsilon\in\{0,1\}^Q\quad
\exists\text{ infinitely many ordinary }r
\text{ realizing }\epsilon.
\]

It must not be exchanged for a statement at `Q = Q(L(r))` or for an
infinite compatible itinerary at one ordinary integer parameter. The
construction changes `r`, hence `L`, the source height, the target,
the critical total, and the available horizon.

### What an exhaustive enlargement would have to preserve

The obstruction is not specific to the two available pairs. For any
fixed positive valuation word `A` of length `d` and total `w`, complete
actualness from the endpoint `x(j)` is the single odd-source class

\[
3^d x(j)+B(A)\equiv2^w\pmod{2^{w+1}}.
\tag{18}
\]

Since `3` is a unit and `B(A)` is odd, (18) determines one odd class
of `x` modulo `2^(w+1)`, one class of `h` modulo `2^w`, and hence by
Proposition 1 one class of `j` modulo `2^w`. Every such word therefore
occurs on infinitely many residual parameters in this certified class.
Its original-target guards hold for all sufficiently large ordinary
representatives: its checkpoint coefficients are bounded below by
`Gamma_p(j)/2^w`, which tends to infinity. For example,
`L >= 163+2w` suffices, because `(3/2)^(2w)>2^w` and (12) holds.

Therefore finitely many allowed next valuations, or a finite collection
of forbidden valuation words, cannot describe **all finite actual
continuations** in this progression. This is still not a refutation of
an exhaustive description that uses additional hypotheses of survival
through the prescribed `n`, the fixed total `s`, and the exact terminal
cell. Those global hypotheses can exclude the actual prefixes constructed
here by their subsequent behavior. They must be explicit in any claimed
cover.

### What remains a viable next target

A useful decoder result must use information not exhausted by these
fixed local cylinders: a rejection depth growing with the parameter,
a relation to the fixed total or the exact endpoint, or a proved
exhaustive covering theorem whose families have independently controlled
complexity. Running all local tests remains the actual pair trajectory
in the affine coordinate (6). The existence of a small relative density
`4^(-q)` in parameter space does not prove pointwise exclusion on the
parameter-dependent diagonal required by the research objective.

No central-band exclusion, no critical-total exclusion, no uniform
crossing bound, and no convergence assertion follows from this note.

## 6. Verification record

The uniform statements above rest on their algebraic proofs. The separate
`verify_decoder.py` driver and `decoder_receipt.json` record exact modular
checks of the finite formulas and boundary conventions. The recorded run
passed **66,371 assertions**, including:

- every parameter residue modulo `8^q` for `q=1,2,3,4`, checking the full
  rescaled-source permutation, its dyadic distances, and the exact `2^q`
  accepted pattern classes;
- all 62 binary patterns for `1<=q<=5`, with inverse parameter lifting
  and independent valuation replay retaining the final oddness bit;
- four declared patterns at each of `q=8,16,32,64`;
- 1,792 full-decoder instances over fixed empty/nonempty tails and odd
  endpoints: 832 reject locally, 248 pass the full terminal test, and
  712 pass the local slots but reject at the terminal test;
- direct comparison with the full `r=4` integer source, independent
  modular evaluation using nested powers of nine, and an integral-even
  endpoint control that must fail the terminal-odd source filter.

The receipt binds the verifier, shared source-helper, and proof file by
SHA-256. These checks do not construct the enormous ordinary residual
sources outside the `r=4` reference, replay a historical Lean suite, or
certify the missing full-horizon theorem.

## Source map

| Input retained | Repository source and exact label or heading |
| --- | --- |
| Current acceptance criteria | `CONTINUATION.md`, “Next concrete decision”; `research_report/sections/critical_reassessment.tex`, `reassess:contract`, `reassess:decoder` |
| Canonical initial word and checkpoint isometry | `research_report/sections/actual_parity.tex`, `parity:checkpoint`, `parity:isometry`; underlying source `collatz_ordinal/actual_parity/structure/STRUCTURE.md` |
| Certified parameter progression and `Gamma_p>24` | `research_report/sections/interior_cell_arithmetic.tex`, “A growing budget on an infinite residual class”; underlying source `research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md`, section 3 |
| Exact sixteen-valuation prefix | `research_report/sections/residual_parameter_appendix.tex`, “A fixed-objective residual control” |
| Full terminal-odd source filter and original target | `research_report/sections/residual_carry_pruning.tex`, `carryprune:source`, `carryprune:barrier-definition`, `carryprune:barrier` |
| Fixed-base decoder and its scope | `research_report/sections/critical_reassessment.tex`, `reassess:three-bit`; underlying comparison `research_directions/report-reassessment-2026-12-08/comparison-source-arithmetic.md`, section 3 |

All additions are confined to this new component. Frozen research sources
and historical verification receipts are not modified.

# Paper 173/v1: geometry audit and exact residual interface

## Status and dependencies

**The finite-excursion geometry and real estimates in Sections 3–4 pass this independent audit.** `paper173_geometry.tex` reconstructs their proofs through the exact telescope supplied to the later arithmetic argument. This component does not itself establish Sections 5–7 or adopt FT without that separate audit. The residual transfers in `paper173_application.tex` name FT as their dependency.

The starting finite graph facts come from the already proved `research_directions/structured-parity-approximation/FACTOR_GRAPH_INTERFACE.md` in the `research/structured-parity-approximation` worktree. The terminal factor is marked even if it also has outgoing edges; the observed walk ends at time `T-k`, retaining the final `k` actual bits. Source details and access limits are in `SOURCES.md`. These are supporting verification and elementary interfaces, not a priority claim.

## 1. The audited bridge

Fix `A, eta, b`. Failure of FT would give actual signed-rational windows with magnitude `X→∞`, reduced odd denominator `d≤X^b`, orders `n=floor(log2 X)`, and lengths `T=K_i n`, where `K_i→∞`. Every state has magnitude at least `X^eta`, while `p_w(n)≤A n`.

The graph interface supplies an order `n/2≤k<n`, boundedly many marks and compressed arc types, and arc lengths `O_A(k)`. After extraction, short arcs have maximum length `ell=o(k)`, while long arcs have lengths in `[a k,L_* k]`, with fixed `a>0` once existence is proved.

The delicate points all check out:

1. **Actual phase alignment.** If periodic extensions of periods `p,q` agree at the same positions for `p+q` bits, then for `0≤i<p` one has `u_i=v_i=v_(i+q)=u_(i+q)`. Extend by `p`-periodicity; the words now share period `q` and a whole period block, hence are identical. No rotation is silently introduced. This elementary lemma suffices without the sharper Fine–Wilf threshold.
2. **Gluing.** Equal marked `k`-factors at distance at most `B ell` give periodic intervals. Repeats in adjacent windows of `B+1` marked visits yield overlaps of at least `k-(B+1)ell≥2B ell`, enough to identify their phases. The final match continues at least `k-(B-1)ell` bits past the excursion endpoint. These bits exist even at the final graph visit because the last `k`-factor remains in the word.
3. **A bounded dictionary, not boundedly many visits.** An entry phase comes from a simple closed short path of at most `B` arcs. At a given exit mark, the future actual factor identifies one exit phase. A long arc, its simple short prefix, and these phases therefore specify one of boundedly many affine pairs, although groups may use those pairs arbitrarily often.
4. **Every fixed number of groups exists.** If an anchor match of length `L` starts at time `t`, a nonzero integer divisible by `2^L` gives

   \[
   L\le(b+1)\log_2X+t\log_2(3/2)+h_k+2,
   \qquad h_k=O_B(\ell+1)=o(k).
   \]

   The anchor is smaller than `X^eta`, so it cannot equal the actual state. The initial block is therefore `O(k)`, and group endpoints obey `t_(j+1)≤(log2 3)t_j+O_(A,b)(k)`. Every fixed endpoint is `O_j(k)` and cannot be terminal infinitely often because `(T-k)/k→∞`. This does not give a bound uniform in a growing index `j=j(k)`.
5. **The coordinate list comes first.** The initial coordinate and the full dictionary have a common height constant `C0` fixed before the later group cutoff. This is the required order of choices in the arithmetic argument.

### Denominator refinement

For a nonempty period word `W` of length `s` and odd count `e`, its anchor is

\[
Q(W)=\frac{3^e g(W)}{3^e-2^s}.
\]

Its reduced denominator is coprime to **6**. If `e≥1`, the displayed denominator is odd and nonzero modulo 3. If `e=0`, the anchor is 0 and reduces to denominator 1; the unreduced displayed denominator need not be prime to 3.

Let `delta_k` equal `d` times the product of the reduced denominators of the bounded anchor list. Then

\[
\log_2\delta_k=\log_2d+o(k),\qquad v_2(\delta_k)=0.
\]

All cleared coordinates lie in `Z[1/3]`. If `theta=lim log2(X)/k` and `Delta=lim log2(delta_k)/k`, then `0≤Delta≤b theta`. **For integer starts, `Delta=0` and `delta_k` is coprime to 6.**

The exact slope identity

\[
m(t)=\frac{X}{|x_t|}\prod_{s<t,\,w_s=1}
 \left|1+\frac1{3x_s}\right|
\le X^{1-\eta}e^{t/(3X^\eta)}
\]

and the weighted-offset sum give leading coordinate rate `Delta+theta` and other fixed-index contribution rates at most `Delta+(1-eta)theta`. This provides a strict guaranteed gap `eta theta`, for signed as well as positive starts. The common multiplier contributes the same `Delta` to all terms.

For every fixed `J`, the exact resulting telescope is

\[
Y_0-\sum_{j<J}M_jY_{R_j}+\sum_{j<J}M_{j+1}Y_{Q_j}
=\delta_kM_Jx_{t_J}.
\]

This is the interface delivered to the separate arithmetic audit.

## 2. Exact residual scales

Write

\[
L=2\cdot3^r+1,\quad N_r=2^L-1,\quad
H_r=(3^{L+2}+c_r)/64,
\]

with `c_r=29` for odd `r` and 13 for even `r`. Both starts are integers, so `b=0`. The known actual prefix from `N_r` to `H_r` has length `L+6`.

| Start | Exact dyadic order | Appropriate FT exponent | Descent target |
|---|---|---|---|
| `N_r` | `n_N=L−1` | `eta=1` | directly below `N_r` |
| `H_r` | `n_H=bit_length(3^(L+2)+c_r)−7` | `eta=log_3 2` | below `H_r^eta<N_r` |

The logarithmic formula for `n_H` includes `log2(1+c_r 3^(-(L+2)))` inside the floor; this small term cannot simply be dropped.

For `kappa=log_3 2`, the elementary bounds

\[
3^{L-2}<H_r<3^{L-1}
\]

give

\[
2^{L-2}<H_r^\kappa<2^{L-1}<N_r.
\]

Descending below `H_r` alone is insufficient. FT with `eta=kappa` at `H_r` does give the original target, and `kappa` is the largest suitable fixed exponent asymptotically: if `eta>kappa`, then `H_r^eta/N_r→∞`.

## 3. The direct-N transfer is cleaner

For finite words `P,V`, separating factor starts gives

\[
p_{PV}(n)\le |P|+p_V(n).
\]

The particular prefix `P_r` starts with `1^L`, so its `L−n+1` all-one factors are identical. For every `n≤L` this improves to

\[
p_{P_rV}(n)\le p_V(n)+n+6.
\]

Fix `A` first and take

\[
K\ge\max\{3,K(A+4/3,1,0)\}.
\]

Increasing an FT multiplier preserves the conclusion and its magnitude threshold: a longer counterexample would restrict to a shorter one. For `r≥2`, put `n=L−1` and `q=Kn−(L+6)≥n`. If the actual `q`-bit tail has `p(n)≤A n`, the original `Kn`-bit word has

\[
p(n)\le An+n+6\le(A+4/3)n,
\]

because `n≥18`. Subject to FT and `N_r≥X0(A+4/3,1,0)`, the original start descends below itself by `K(L−1)`.

The coarser constant `A+2` works from `L+6≤2(L−1)`. The improvement to `4/3` is modest; the main advantage is preserving the original target with `eta=1`. On a hypothetical avoidance segment, the slope bound simplifies to `m(t)≤exp(t/(3N_r))=1+o(1)` at fixed `O(L)` times.

## 4. The quantifier obstruction

Every word of length `Kn` satisfies

\[
p_w(n)\le(K-1)n+1.
\]

Thus an `O(n)` count on an `O(n)` window is automatic if its constant may depend on `K`. **FT fixes `A` first, then selects `K(A,eta,b)`.** Taking `A=K` afterward is circular and does not invoke the same theorem instance.

A meaningful actual premise needs a source-specific count constant independent of the selected horizon: for example, a uniform whole-tail complexity bound, a proved multiscale estimate, or a bounded description with a separate factor-count theorem. None follows from this audit. Odd density is a different statistic, and fixed-precision residue counting does not supply the missing actual count.

The stored `4L` tail occupies only `4L/n_H→4/log2(3)≈2.52` height units. It cannot test an unspecified FT multiplier. Its qualitative magnitude threshold `X0` also leaves an unspecified finite set of residual indices; the computed cases through `r=12` cannot be asserted to cover that threshold.

## 5. Existing explicit budgets

The repository already proves two implications with deadline `5L+6`:

- `A_r(4L)≤floor(17L/8)` implies actual descent below `N_r`.
- At most `4L` factors of length `4L−1` in the first `8L` actual tail bits imply actual descent below `N_r`.

Their uniform actual premises remain open. FT neither establishes those premises nor automatically improves their explicit deadlines. For every `r≥2`, elementary integer bounds give:

| Intended application | Multipliers that fit |
|---|---|
| Direct FT deadline `K(L−1)≤5L+6` | `K≤5` |
| Checkpoint FT deadline `K n_H≤4L` | `K≤2` |
| FT window contained in an available `8L` tail | `K≤5` |

The first uses `(5L+6)/(L−1)=5+11/(L−1)`. The others use `2n_H<4L<3n_H` and `5n_H≤8L<6n_H`, proved for all `r≥2` in the draft, not just the checked indices.

The existing `8L` hypothesis transfers between finite factor orders to

\[
p_w(n_H)\le8L-1-n_H\le5n_H.
\]

But fitting FT would require `K(5,kappa,0)≤5`, which is unknown. Under that same `8L` premise, the existing explicit theorem already gives descent.

## 6. Exact finite controls

Run `python verify_application.py > receipt.json`. It uses only integers and exact fractions, without production replay or bound helpers. The passing receipt records:

- All 510 nonempty period words through length 8: 397 positive anchors, 105 negative, 8 zero; 3,586 phase rotations.
- 17,850 short affine transports with actual signed-rational branch replay.
- 15,876 pairs of period words through length 6 for the used phase-agreement bound.
- 188,412 general prefix-count cases and 94,206 finite-order boundary cases on every binary word through length 10.
- 12,240 cases for the special all-one prefix improvement.
- 320 slope and 2,656 weighted-offset controls on eight signed/positive rational starts.
- 1,488 matching-prefix rational divisibility controls.
- Exact residual heights and the six known suffix steps for `r=1..12`, retaining only bit lengths and budget quotients.

These finite controls check the formulas and boundary conventions. The written proofs supply the general results; the checker does not test FT or prove a uniform actual-tail count.

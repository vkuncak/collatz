# Complete positive-center tails and the retained original target

Date: 6 December 2026. These are elementary parameterized results about
specified initial orbit segments. They sharpen the exit transitions in
`collatz_ordinal/rational_bridge/centers/NOTE.md`; no assertion about the
rest of an arbitrary orbit, literature priority, or formal verification is
made. The original input is retained throughout every comparison.

## 1. What the complete tail must overcome

Use the shortcut map

\[
C(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd}.\end{cases}
\]

Words list chronological parities. Thus `10` means one odd step followed
by one even step. Write `tau(n)=min{k>=1 : C^k(n)<n}`, with value infinity
if there is no such step. For an actual word of length `k` with `s` odd steps,

\[
C^k(n)=\frac{3^s n+B}{2^k},\qquad B\ge0.                 \tag{1}
\]

Consequently a drop below the original positive input requires the
**cumulative** multiplier `3^s/2^k` to be strictly below one. A multiplier
below one alone is not sufficient: the offset in (1) still matters.

**Lemma 1 (the maximal alternating tail).** Let `u>1` be an odd integer
with `u=1 (mod 4)`. Write `u-1=2^M d`, where `d` is positive odd and
`M>=2`. Then the maximal complete alternating tail is `(10)^q`, where
`q=floor(M/2)`, and

\[
C^{2i}(u)=1+3^i2^{M-2i}d\quad(0\le i\le q),\qquad
C^{2q}(u)=1+(3/4)^q(u-1).                              \tag{2}
\]

For `i<q`, the pair-start value is one modulo four. At `i=q`, it is even
if `M` is even and three modulo four if `M` is odd, so another `10` pair
is impossible. This proves both the formula and maximality. If `M` is
odd, the exact shadow of the positive center `1` has one further odd
step; that step increases the value. No value in (2) is one. The
terminal start `u=1` is excluded and must be stopped immediately.

Suppose a preceding actual word has length `k_0` and odd count `s_0`,
and ends at such a `u`. The cumulative multiplier after `q` pairs is

\[
A_q=\frac{3^{s_0+q}}{2^{k_0+2q}}.                       \tag{3}
\]

An exact, convenient necessary condition for `A_q<1` is

\[
5q>19s_0-12k_0.                                       \tag{4}
\]

Indeed `3^{12}=531441>524288=2^{19}`. If `3^s<2^k`, raising to the
twelfth power gives `19s<12k`, which gives (4). Conversely,
`19s>=12k` implies `3^s>2^k` when `s>0`. This test uses only integers.

The multipliers at successive complete-pair endpoints decrease by
`3/4`; inside each pair the odd step increases its multiplier. Therefore,
if every prefix before the tail has multiplier above one and the final
multiplier is above one, no prefix of the whole word drops below the
original target. The same holds for a possible final unmatched odd step.

## 2. Mersenne inputs: the entire first positive-center tail fails

**Theorem 2.** For every odd integer `L>=3`, put `n=2^L-1` and

\[
q=\left\lfloor\frac{1+v_2(L-1)}2\right\rfloor.
\]

The actual initial word through the first maximal alternating tail is

\[
W_L=1^L\,0\,(10)^q,
\]

and its endpoint is

\[
Y_L=1+\frac{3^q(3^L-3)}{2^{2q+1}}.                    \tag{5}
\]

Every nonempty prefix of this word stays strictly above `n`. In
particular, the first-descent time satisfies

\[
\tau(2^L-1)>L+1+2q.                                   \tag{6}
\]

**Proof.** The first `L` steps are odd and end at `3^L-1`. Since `L` is
odd, exactly one even step follows, giving
`u=(3^L-1)/2`. Factoring powers of three gives

\[
v_2(u-1)=v_2(3^{L-1}-1)-1=1+v_2(L-1).
\]

Lemma 1 supplies the word and endpoint. Its cumulative multiplier is

\[
\alpha_L=\frac{3^{L+q}}{2^{L+1+2q}}.
\]

For even `L-1>=2`, one has `1+v_2(L-1)<=L-1`, hence
`q<=(L-1)/2`. Because `3/4<1`,

\[
\alpha_L\ge\frac{3^{(3L-1)/2}}{2^{2L}}>1.
\]

The last expression is `81/64` at `L=3` and increases by a factor
`27/16` when `L` increases by two. The initial odd steps increase their
multiplier, and the subsequent even step and pair endpoints decrease it
only as far as `alpha_L>1`. Equation (1) proves (6) and the prefix claim.

The resource mismatch can also be stated without asymptotic notation:

\[
4^q\le2(L-1),\qquad
\text{contraction would require }5q>7L-12.             \tag{7}
\]

The exact available tail length is logarithmic in the exponent, whereas
the necessary budget is linear. This rules out the **whole
input-dependent maximal tail**, not merely a fixed number of pairs.

The excluded value `L=1` is the terminal input one. This result makes no
claim about even `L`, or about steps after the maximal positive-center
shadow. For example, `n=7` has endpoint `10>7` after the word in this
theorem, and the next even step reaches `5<7`.

## 3. Defect five: an exact small-exception classification

**Theorem 3.** Let `t>=1` be odd and `n=2^{3t}-5`. At the end of its
negative-center shadow and two subsequent even steps, the value is

\[
Z_t=\frac{9^t-5}{4}.
\]

For `t>1`, set

\[
q(t)=\left\lfloor\frac{1+v_2(t-1)}2\right\rfloor.
\]

The actual word through the maximal alternating tail is

\[
W_t=(110)^t\,00\,(10)^{q(t)},
\]

with endpoint

\[
Y_t=1+\frac{3^{q(t)}(9^t-9)}{4^{q(t)+1}}.              \tag{8}
\]

This complete block has a descent below the original `n` exactly for

\[
t\in\{1,3,5,7,9,11,13\}.                              \tag{9}
\]

Here `t=1` is handled by stopping at `Z_1=1`; its word is `11000`, with
no alternating tail. For every odd `t>=15`, every nonempty prefix of
`W_t` is above `n`, and

\[
\tau(2^{3t}-5)>3t+2+2q(t).                            \tag{10}
\]

**Proof.** The center `-5` has period `110`; its exact `3t`-step
shadow ends at `9^t-5`. This is four modulo eight, so its even run has
exactly two steps. If `t>1` is odd, factoring `9^{t-1}-1` gives

\[
v_2(Z_t-1)=v_2(9^{t-1}-1)-2=1+v_2(t-1).
\]

Lemma 1 proves (8). The cumulative multiplier is

\[
\beta_t=\frac{3^{2t+q(t)}}{2^{3t+2+2q(t)}}
        =\frac{(9/8)^t(3/4)^{q(t)}}4.                 \tag{11}
\]

For contraction, (4) requires `5q>2t-24`. This never holds for odd
`t>=15`:

- If `q=1`, then `2t-24>=6>5`.
- If `q=2`, then `t>=17` (the only smaller admissible `t` is 15, for
  which `q=1`), so `2t-24>=10=5q`.
- If `q>=3`, the definition of `q` implies
  `t>=2^{2q-1}+1`. Thus `2t-24>=4^q-22>=5q`. The last inequality
  holds at `q=3` and increases strictly thereafter.

It follows that `beta_t>1`. All prefix multipliers of the cycle `110`
are above one, and every successive full period multiplies by `9/8`.
After the shadow, the even steps and pair endpoints decrease the
multiplier only to `beta_t`. All intermediate odd steps increase it.
Equation (1) therefore proves (10).

The remaining endpoint comparisons in (8) are finite and exact:

| `t` | `q(t)` | Original input `n` | Complete-block endpoint `Y_t` |
| ---: | ---: | ---: | ---: |
| 1 | terminal | 3 | 1 |
| 3 | 1 | 507 | 136 |
| 5 | 1 | 32,763 | 11,071 |
| 7 | 1 | 2,097,147 | 896,806 |
| 9 | 2 | 134,217,723 | 54,481,006 |
| 11 | 1 | 8,589,934,587 | 5,883,948,676 |
| 13 | 1 | 549,755,813,883 | 476,599,842,811 |

Each is below its original input, completing the classification. The
checker replays all parities and checks these comparisons independently.
For `t=1`, the actual orbit is `3,5,8,4,2,1`: first descent occurs at
step four and terminal arrival at step five.

As in the Mersenne case,

\[
4^{q(t)}\le2(t-1),\qquad
\text{contraction would require }5q(t)>2t-24.          \tag{12}
\]

The entire maximal tail extends the previous exit-only closure range by
the single odd parameter `t=13`. It does not close any odd `t>=15`.

## 4. Defect seventeen: an infinite residue subclass

**Theorem 4.** Let `t>=1` satisfy `t=1 (mod 4)` and put
`n=2^{11t}-17`. With `V=11110111000`, the whole initial word through its
first maximal positive-center tail is

\[
V^t\,0\,10,
\]

and its endpoint is

\[
Y_t=\frac{3^{7t+1}-49}{8}.                             \tag{13}
\]

It has a descent below the original input exactly for
`t in {1,5,9,13}`. For every `t=1 (mod 4)` with `t>=17`, none of its
prefixes descends, and `tau(n)>11t+3`.

**Proof.** The period `V` of center `-17` has eleven steps and seven odd
steps. Its `11t`-step shadow ends at `3^{7t}-17`. Since `t=1 (mod 4)`,
`3^{7t}=11 (mod 16)`. The exit is ten modulo sixteen, so one even step
gives `Z=(3^{7t}-17)/2=5 (mod 8)`. Thus `v_2(Z-1)=2`, and Lemma 1
gives exactly one pair and endpoint (13).

Its cumulative multiplier is `3^{7t+1}/2^{11t+3}`. By (4), contraction
would require `5>t-12`, which fails for `t>=17`; at the boundary the
strict inequality `3^{12}>2^{19}` still gives expansion. Every prefix
of `V` has multiplier above one, as do repeated cycles, and the final
three steps decrease the multiplier only to that final expanding value.
This proves nonclosure for the entire infinite remaining subclass.

For `t=1,5,9,13`, the exact comparisons

\[
3^{7t+1}+87<2^{11t+3}
\]

give `Y_t<2^{11t}-17`. These four integer inequalities are checked in
`check_tails.py`, completing the classification within `t=1 (mod 4)`.

For arbitrary odd `t`, the same one-halving exit gives

\[
q(t)=\left\lfloor\frac{v_2(3^{7t}-19)-1}{2}\right\rfloor,
\qquad
\text{contraction would require }5q(t)>t-12.           \tag{14}
\]

No general logarithmic bound for the valuation in (14) is asserted.
Unlike (7) and (12), it does not follow from the factorization of
`a^m-1`. Theorem 4 uses the exact residue subclass where that valuation
is three. Extending this step to all odd `t` needs additional arithmetic
control or a transition that retains the offset and original target.

## 5. Reset inputs: the obstruction survives the rational preperiod

**Corollary 5.** For every integer `j>=1`, let

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad
q_j=1+\left\lfloor\frac{v_2(3j-1)}2\right\rfloor.
\]

The complete prefix through its first maximal alternating tail is

\[
110\,1^{6j-1}\,0\,(10)^{q_j}.
\]

Every nonempty prefix stays above the original `n_j`; in particular,

\[
\tau(n_j)>6j+3+2q_j.                                  \tag{15}
\]

**Proof.** The rational-center preperiod `-13/9 -> -5/3 -> -2 -> -1`
gives the exact positive transition

\[
C^3(n_j)=m_j=2^{6j-1}-1=\frac{9n_j+5}{8}>n_j.
\]

All three prefix multipliers are above one. Apply Theorem 2 to `m_j`
with the odd exponent `L=6j-1`. Its subsequent prefixes are all above
`m_j`, and its tail length is

\[
\left\lfloor\frac{1+v_2(6j-2)}2\right\rfloor
=1+\left\lfloor\frac{v_2(3j-1)}2\right\rfloor.
\]

This proves the corollary while keeping the smaller original reset
target. In particular, applying a locally contracting tail to the reset
exit cannot discharge that target within this complete prefix.

**Scope correction for the earlier one-pair description.** For even
`j`, one has `q_j=1`, which includes the previously studied residual
classes `j=6 (mod 32)` and `j=38 (mod 512)`. A one-pair assertion for
all `j>=1` would be false: `j=3` has `q_j=2`. A first-pair endpoint
formula may still be valid without describing the maximal tail. This
note uses the exact maximal value above.

## 6. What these results add to the next proof obligation

The earlier rational-center exits provide exact local contraction after
long negative-center shadows. The results here decide whether the entire
first positive-center tail can pay for the already accumulated expansion:
it never does for odd Mersenne inputs or their reset preimages; it does
so only for the seven stated odd defect-five parameters; and it does so
only for four parameters in the stated infinite defect-seventeen subclass.
The inequalities retain the original input and cover every intermediate
prefix, so an earlier descent is not hidden by a larger final endpoint.

Any proposed closure proof using these transitions must therefore control
subsequent parity divergence and further phases, or introduce an actual
coalescence with a smaller starting value. A positive-center switch by
itself cannot serve as that proof. The conclusions do not assert
divergence, failure of the public selector, or completeness of the
existing seventy-clause coalescence catalog. No new infinite coalescence
exclusion beyond that catalog is claimed in this note.

## 7. Independent exact checks

Run from the repository root:

```sh
python3 collatz_ordinal/coverage_continuation/centers/check_tails.py
```

The checker uses elementary integer shortcut steps to replay the claimed
words, rejects continuation after reaching one, checks maximality of each
tail, computes first descent within each checked block, and checks all
endpoint and multiplier identities. It also verifies the exact finite
exception comparisons and the three negative-center periods. Its
finite ranges and source digests are recorded in `receipt.json`.
The infinite statements rest on the proofs above, not on extrapolation
from the checked parameter ranges.

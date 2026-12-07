# A concrete sufficient condition on the actual forward parity sequence

The principal reduction is now a single finite-window inequality on
the **actual** tail: after a forced prefix, at most `floor(17L/8)`
odd steps among the next `4L` steps would force descent below the
original `N_r`. The implication is proved for every residual index;
the parity inequality itself remains open uniformly in the index.

A tighter-looking half-balanced `3L` window already fails in finite
examples. It must not be used as an induction hypothesis without
additional restrictions. A separate theorem in `PUMPS.md` gives an
unconditional linear-in-`r` bound on consecutive repetitions of any
expanding parity word at the canonical tail start.

## 1. The canonical tail and exact balance identity

Use the shortcut map `T(n)=(3n+1)/2` for odd `n`, and `T(n)=n/2`
for even `n`. Write

\[
L=2\cdot3^r+1,\qquad N_r=2^L-1,\qquad
c_r=\begin{cases}29&r\text{ odd},\\13&r\text{ even}.\end{cases}
\]

The actual first `L+6` bits are

\[
1^L010001\quad(r\text{ odd}),\qquad
1^L010010\quad(r\text{ even}).                       \tag{1}
\]

They contain `L+2` odd steps and reach

\[
H_r=\frac{3^{L+2}+c_r}{64}.                          \tag{2}
\]

To verify the guards, the first `L` odd steps reach `3^L-1`,
followed by one even step. The next full phase has one odd step
and three even steps for odd `r`, or two even steps for even `r`,
by `v_2(3^{L+1}-1)=5` or `4`, respectively. Taking the next odd
step gives (2) in the odd case. In the even case its value before
one further even step is `2H_r`: `3^(L+2)+13` is divisible by
64 because `L+2==5 (mod16)`. This proves (1) including its last
parity guard. The checkpoint `H_r` itself need not be odd.

For a tail of `q` actual steps, let `a_q` be its odd count. The
full multiplier at that point is

\[
\frac{3^{L+2+a_q}}{2^{L+6+q}}.
\]

With `alpha=log_2 3`, it is below one precisely when

\[
\boxed{q-\alpha a_q>(\alpha-1)L+2\alpha-6.}          \tag{3}
\]

This is an exact identity on the actual sequence, not a stochastic
model of its bits. The forced prefix has no coefficient crossing:
after its first `L` bits, every remaining prefix multiplier is at
least `(3/2)^L*(3/32)>=6561/4096>1`.

## 2. A uniform sufficient target with explicit linear time

**Conditional forward theorem.** For any `r>=2`, if

\[
\boxed{a_{4L}\le\left\lfloor\frac{17L}{8}\right\rfloor,} \tag{4}
\]

then the trajectory of `N_r` descends below `N_r` at some step
no later than `5L+6`. At its first coefficient crossing, the actual
value is already below `N_r`. The case `r=1` descends unconditionally.

**Proof of coefficient crossing.** At the end of this window, put
`s=L+2+a_(4L)` and `t=5L+6`. Equation (4) gives
`8s<=25L+16`. Since `3^25<2^40` and `3^16<2^32`,

\[
3^{8s}\le3^{25L+16}<2^{40L+32}<2^{8t}.
\]

Thus a first coefficient crossing occurs by that step. Its odd count
is at most `s<=4L`, since `L>=7`.

**Proof of actual descent.** The earlier first-crossing theorem
in `../../arithmetic_rounds/round3/polynomial_thresholds/RESULTS.md`
gives the sufficient exceptional-size bound

\[
N_r>\frac{2^{14}s^{15}}3.                            \tag{5}
\]

This bound uses the verified universal version of Rhin's theorem;
it is not a new assertion that a crossing must occur. For `s<=4L`,
(5) follows from

\[
3(2^L-1)>2^{44}L^{15}.                              \tag{6}
\]

It holds at `L=163` by exact integer comparison. It then holds for
every larger integer `L`: the left side more than doubles when
`L` increases by one, whereas
`((L+1)/L)^15<2` for `L>=163`, as certified by
`164^15<2*163^15`. This covers all `r>=4`.

For `r=2,3`, the adjacent checker independently verifies, for every
`1<=s<=4L`,

\[
(2^{\operatorname{bitlength}(3^s)}-3^s)N_r
   >s3^{s-1}.                                     \tag{7}
\]

These are 76 and 220 exact integer comparisons, respectively; no
irrational logarithms are rounded. Equation (7) is precisely the
coarse first-crossing threshold. Finally, for `r=1`, the canonical
checkpoint is `H_1=308`, followed by `154,77<127=N_1`. This proves
the stated finite exception directly. `square`

Condition (4) permits tail odd density `17/32`, slightly above one
half. Proving it uniformly would therefore settle descent for this
particular residual family. It would not by itself prove the full
Collatz conjecture. Neither the finite controls nor a typical-density
heuristic establishes (4) for every `r`.

## 3. A stronger endpoint conclusion for a narrower balance condition

There is a direct conclusion without Rhin if the next `3L` tail
steps happen to contain at most `(3L-1)/2` odd steps.

For any word of length `q` with `a` odd bits, the ordered offset
bound is

\[
F_Q(H)+1\le\frac{3^aH}{2^q}+(3/2)^a.                \tag{8}
\]

Indeed, exchanging adjacent bits `10` for `01` increases the affine
offset while preserving the multiplier. The maximum has all zeroes
before all ones, and its offset is
`2^(q-a)(3^a-2^a)`. This proves (8) regardless of whether the
maximizing formal word is actual for `H`.

Set `L=2ell+1`, `q=3L`, and use `a<=3ell+1` and `c_r<=29` in
(8). After division by `2^L`, its right side is at most

\[
U(\ell)=
\frac{81}{1024}\left(\frac{243}{256}\right)^\ell
+\frac34\left(\frac{27}{32}\right)^\ell
+\frac{87}{1024}\left(\frac{27}{256}\right)^\ell.     \tag{9}
\]

All three terms decrease. Exact rational comparisons give
`U(3)<9/16` and `U(9)<1/4`. Hence the value at the endpoint of
this tail is below `N_r`; for `r>=2`, it is even below `N_r/4`.

This attractive stronger condition is **not uniform** in the
residual family. The independent controls find:

| `r` | Actual tail odd count at `q=3L` | Half-balance upper bound |
|---:|---:|---:|
| 4 | 248 | 244 |
| 6 | 2,230 | 2,188 |
| 7 | 6,599 | 6,562 |
| 8 | 19,698 | 19,684 |

The failure does not imply failure of descent; it only disproves
this particular proposed count condition. More decisively, at `r=6`
the first coefficient crossing is at step `5870`, after
`4L+6=5842`, so even that shorter crossing-time bound is false.

## 4. The forced prefix improves the offset estimate

The exact affine numerator of (1) is

\[
3^{L+2}N_r+\beta_0,
\qquad \beta_0=3^{L+2}+c_r2^L,
\]

with denominator `2^(L+6)`. Suppose a later first coefficient
crossing has `k` additional odd steps, so `s=L+2+k`. Before its
`j`th odd step, at zero-based position `i_j`, lack of an earlier
crossing gives `2^(i_j)<=3^(j-1)`. Each new odd step therefore
contributes at most `1/3` to `beta/3^s`, proving

\[
\boxed{\frac{\beta}{3^s}
\le1+\frac{c_r2^L}{3^{L+2}}+\frac{k}{3}
<\frac65+\frac{k}{3}.}                             \tag{10}
\]

The strict bound follows at `L=7,c=29` and improves thereafter.
This replaces the general `s/3` by a bound depending principally
on the additional odd count. With `t_s=ceil(s log_2 3)`, the same
verified Rhin input consequently gives the sharper sufficient size
condition

\[
N_r>\left(1+\frac{c_r2^L}{3^{L+2}}+\frac{k}{3}\right)
       t_s^{13.3}.                                \tag{11}
\]

Equation (10) is unconditional on the value of `k` but conditional
on the word being an actual first crossing. It helps certify a
crossing once found; it does not generate the missing crossing.

## 5. Verification and the precise remaining target

`verify_forward.py` imports no repository modules and uses exact
integers and rational numbers. Its receipt includes:

- The two integer comparisons proving (6) for every `L>=163`.
- Independent finite threshold checks for `r=2,3`.
- Actual canonical prefixes and `4L` tails for `r=1,...,8`, including
  the counterexamples to the narrower `3L` balance.
- Independent modular controls of the repetition identity from
  `PUMPS.md` for five words and 64 indices.

The actual `4L` parity target (4) passes all eight controls. Those
controls are examples, not an induction in `r`. The remaining proof
obligation is to control the actual count `a_(4L)` uniformly, or to
replace (4) by another rigorously established condition implying the
exact balance inequality (3) within a certified crossing budget.

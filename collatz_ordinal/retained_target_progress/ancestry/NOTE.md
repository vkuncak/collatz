# Ternary depth bounds for arbitrary smaller ancestors

Date: 6 December 2026. These statements concern arbitrary finite parity
words, with any number of phases or even steps. They do not assume
convergence for an unverified integer. The stronger result uses an
explicit finite list of first-hit paths to one, all stored in
`receipt.json` and independently replayed by `check_ancestry.py`.

The conclusions exclude smaller **direct ancestors of the target**.
They do not automatically exclude a smaller input merging at a later
checkpoint of the target's forward trajectory. No literature-priority
or Lean-formalization claim is made.

## 1. Exact wordwise lifting at one

Use the shortcut map on all integers,

\[
C(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.\end{cases}
\]

The unrestricted map is useful for arithmetic proofs even when an
operational execution stops upon reaching one. A chronological parity
word `w` of length `k` with `s` odd steps has affine action

\[
F_w(x)=\frac{3^s x+B_w}{2^k},\qquad B_w\ge0.            \tag{1}
\]

Integers congruent modulo `2^k` have the same first `k` parity
decisions, including when one integer is nonpositive. On a common
branch, their difference is multiplied by `1/2` or `3/2`, reducing
its divisibility by two by exactly one until those decisions are made.
Also, the set of nonpositive integers is forward invariant under `C`.

**Theorem 1 (wordwise lift).** Suppose `N>1` is an integer,
`N=1 (mod 3^S)`, and an actual finite word takes a positive integer
`m` to `N`. If its odd count satisfies `s<=S`, then

\[
\begin{aligned}
a&=m-2^k\frac{N-1}{3^s}\in\mathbb Z_{>0},\\
C^k(a)&=1,\\
m&=a+\alpha(N-1),\qquad
\alpha=\frac{2^k}{3^s}\ge a\ge1.
\end{aligned}                                                       \tag{2}
\]

Consequently `m>=N`: every smaller direct ancestor of `N` requires
more than `S` odd steps.

**Proof.** The divisibility assumption makes `a` an integer and gives
`a=m (mod 2^k)`. The same word is therefore actual at `a`, and (1)
gives its endpoint as one. Nonpositive integers cannot reach one,
so `a>=1`. Substituting the endpoint into (1) gives

\[
2^k=3^s a+B_w,\qquad \alpha=a+B_w/3^s\ge a.
\]

Formula (2) then gives `m>=1+(N-1)=N`. The case `s=0` is included.
A length-zero path has `m=N` and causes no exception.

The auxiliary path from `a` may hit one before the end and continue
around `1 -> 2 -> 1`. This is permissible in an unrestricted
arithmetic witness; it is not a proposed stopped execution.

**Corollary 2.** Every smaller direct ancestor of an integer `N>1`
requires at least `v_3(N-1)+1` odd steps. In particular, for

\[
L=2\cdot3^r+1,\qquad N=2^L-1,
\]

one has `v_3(N-1)=r+1`, and every smaller direct ancestor requires at
least `r+2` odd steps. Indeed `N-1=2(4^{3^r}-1)`, and factoring
powers gives `v_3(4^{3^r}-1)=r+1`.

This strengthens the depth information for the explicit residual
family in `../centers/NOTE.md`, while allowing arbitrary phase shapes.
It complements that note's exclusion of one complete phase with
unbounded odd count; neither statement assumes all longer paths fail.

## 2. A finite-certificate improvement beyond the raw ternary depth

Fix an integer `R>=1` and define

\[
c=(3/2)^R,\qquad K=\lfloor c\rfloor.
\]

Supply a verified **first-hit** path to one for each integer
`a=1,...,K`. Write its shortcut length as `k_a` and its odd count as
`h_a`. The path for `a=1` is empty, with both counts zero. Put

\[
\mu=\min_{1\le a\le K}2^{k_a-2h_a}>0.                 \tag{3}
\]

These are finite certificate hypotheses, not an assumption that every
positive integer converges.

**Theorem 3 (finite-certificate ancestor bound).** Let `N>1` be odd,
let `S>=R`, and suppose `N=1 (mod 3^S)`. If

\[
\boxed{\mu4^S>c3^S+\frac{\max(c-2,0)}2,}              \tag{4}
\]

then no positive `m<N` reaches `N` along a word with at most `S+R`
odd steps. Thus every smaller direct ancestor requires at least
`S+R+1` odd steps. Once (4) holds, it holds for every larger `S`.

**Proof.** A word with at most `S` odd steps is excluded by Theorem 1.
Suppose instead that its total odd count is `s=S+r`, with `1<=r<=R`.
Cut the actual word immediately after its `r`th odd step and call
the intermediate integer `Y`. The suffix contains exactly `S` odd
steps. It may begin with even steps, and `Y` need not be odd.

On an odd step, `C(x)+1=(3/2)(x+1)`; on an even step,
`C(x)+1<=x+1` for positive `x`. The entire prefix therefore satisfies

\[
Y+1\le(3/2)^r(m+1)\le cN,                            \tag{5}
\]

where the last inequality uses the integer strictness `m<N`.

Apply the wordwise lift to the suffix `Y -> N`. It gives a positive
integer `a` and an inverse coefficient `alpha` with

\[
Y=a+\alpha(N-1),\qquad \alpha\ge a\ge1.               \tag{6}
\]

Combining (5) and (6), then using `a>=1`, gives

\[
\alpha\le c+\frac{c-2}{N-1}
\le c+\frac{\max(c-2,0)}{2\,3^S}.                    \tag{7}
\]

The last denominator uses both hypotheses on the target: since `N`
is odd and `3^S` is odd, its positive difference `N-1` is a multiple
of `2*3^S`.

We next show that `a` belongs to the supplied finite certificate set.
The noninteger rational `c=3^R/2^R` has exact denominator `2^R`;
therefore `ceil(c)-c>=2^{-R}`. Since `S>=R`, the correction in (7)
is strictly less than

\[
\frac{c}{2\,3^R}=2^{-R-1}.
\]

Consequently `alpha<ceil(c)`, and the integer `a<=alpha` satisfies
`a<=K=floor(c)`. This step includes even auxiliary integers, which
is why certificates are supplied for **all** integers up to `K`.

The suffix word also takes `a` to one. By determinism, it first
follows the verified first-hit path from `a`. Its remaining word
must consist of copies of `10`, the complete return cycle at one.
If `h_a>S`, no such suffix is possible at all. Otherwise its length
is exactly `k_a+2(S-h_a)`, so its inverse coefficient is

\[
\alpha=\frac{2^{k_a+2(S-h_a)}}{3^S}
=2^{k_a-2h_a}(4/3)^S
\ge\mu(4/3)^S.                                       \tag{8}
\]

Condition (4) says this lower bound is strictly greater than the
upper bound (7), a contradiction. Dividing (4) by `3^S` shows the
left side increases with `S`, while its right side is constant plus
a nonincreasing nonnegative term. Thus every larger `S` also works.

## 3. Exact finite dependencies and thresholds

The stored first-hit certificates cover exactly `a=1,...,656`.
They contain **24,137 shortcut steps and 11,863 odd steps in total**.
The maximum individual shortcut length is `92`, and the maximum
individual odd count is `52`. Every parity word is replayed from its
declared input, rejected if it continues after an earlier hit of one,
and checked to end at one.

These certificates give the following least `S>=R` passing the
sufficient inequality (4):

| `R` | `K=floor((3/2)^R)` | `mu` | Least passing `S` | Source attaining `mu` |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 2 | 1 |
| 2 | 2 | 1 | 3 | 1 |
| 3 | 3 | 1 | 5 | 1 |
| 4 | 5 | 1 | 6 | 1 |
| 5 | 7 | 1 | 8 | 1 |
| 6 | 11 | 1 | 9 | 1 |
| 7 | 17 | 1 | 10 | 1 |
| 8 | 25 | 1 | 12 | 1 |
| 9 | 38 | 1/4096 | 42 | 27 |
| 10 | 57 | 1/4096 | 44 | 27 |
| 11 | 86 | 1/4096 | 45 | 27 |
| 12 | 129 | 1/4096 | 46 | 27 |
| 13 | 194 | 1/4096 | 48 | 27 |
| 14 | 291 | 1/4096 | 49 | 27 |
| 15 | 437 | 1/8192 | 53 | 327 |
| 16 | 656 | 1/8192 | 54 | 327 |

The witnesses have `(k_27,h_27)=(70,41)` and
`(k_327,h_327)=(91,52)`. Their negative differences `k_a-2h_a`
explain the jumps in the sufficient thresholds. The table does not
claim that these are optimal thresholds for the ancestor exclusions.

**Corollary 4.** For every odd integer `N>1` with
`N=1 (mod 3^S)` and `S>=54`, every smaller direct ancestor requires
at least `S+17` odd steps. In particular, for

\[
N=2^{2\cdot3^r+1}-1,\qquad r\ge53,
\]

every smaller direct ancestor requires at least `r+18` odd steps.
Neither these inputs nor their forward orbits need to be materialized.

The threshold hypothesis matters. The actual path
`27 --110--> 31` has two odd steps, while `v_3(31-1)=1`. For
`R=1,S=1`, the strengthened test fails: `4<9/2`. It first passes
at `S=2`, where `16>27/2`. Thus the strengthened conclusion must
not be extended to smaller `S` by dropping condition (4).

## 4. Reproducibility and exact checking

Run from the repository root:

```sh
python3 collatz_ordinal/retained_target_progress/ancestry/check_ancestry.py
```

This constructs and separately replays the finite first-hit certificates,
derives the threshold table with exact rational arithmetic, and writes
`receipt.json`. To replay the stored proof dependencies without
regenerating them or modifying files, run

```sh
python3 collatz_ordinal/retained_target_progress/ancestry/check_ancestry.py --verify-receipt
```

The receipt stores all 656 parity words, their exact counts, a hash of
their canonical serialization, source hashes, and exact threshold
margins. It also records independent checks of arbitrary inverse words,
auxiliary lifts, first-hit paths followed by terminal cycles, the ceiling
estimate, and the threshold guard example. The largest constructed
targets in these checks have fewer than 128 binary digits; the enormous
Mersenne corollary is checked symbolically only.

The finite certificate set is a proof dependency for an infinite
ancestor-depth theorem. It is not a new contiguous Collatz verification
record; the repository already has a much larger verified interval.
The result limits bounded-odd-count direct inverse methods while leaving
unbounded odd counts, mergers at later checkpoints, and first descent
as separate coverage obligations.

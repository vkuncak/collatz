# Every positive integer orbit exits a narrow cumulative-multiplier band

This is a mathematical proof with exact finite checks. It does not prove
first descent: exit can occur through the expanding boundary. No literature
priority or new formalization claim is made.

## 1. Exact odd-state coordinates

Use the unrestricted odd accelerated map

\[
X_{j+1}=U(X_j)=\frac{3X_j+1}{2^{e_j}},\qquad
e_j=v_2(3X_j+1)\ge1,
\]

on positive odd integers, including `U(1)=1`. Let `X_0=N`, set `E_0=0`,
`E_j=sum_{i<j} e_i`, and define

\[
A_j=\frac{3^j}{2^{E_j}},\qquad A_0=1.
\]

Iteration of `X_{j+1}= (A_{j+1}/A_j)(X_j+1/3)` gives

\[
X_j=A_j\left(N+\frac13\sum_{i<j}\frac1{A_i}\right).\tag{1}
\]

All quantities are ordinary rationals. `A_j` is the cumulative forward
affine multiplier, the reciprocal of the report's `rho` at the corresponding
odd checkpoint. Formula (1) retains the original input `N`.

## 2. Finite distinct-state bound

Fix rational numbers `0<m<=1<=M` and put `R=M/m<6`. If the first `t>=1`
odd states are pairwise distinct and all their multipliers `A_0,...,A_{t-1}`
belong to `[m,M]`, then

\[
t-1\le \frac{3(MN-1)}{6-R}.\tag{2}
\]

Indeed, (1) gives `X_j <= MN + R j/3`. There are `t` distinct positive
odd integers, so their maximum is at least `2t-1`. Therefore

\[
2t-1\le MN+\frac R3(t-1),
\]

which is (2). If these states also remain at least `N`, replace `2t-1`
by `N+2(t-1)` to obtain the stronger bound

\[
t-1\le\frac{3N(M-1)}{6-R}.\tag{3}
\]

The spacing of positive odd **integers** is indispensable; these bounds
are not asserted for arbitrary rational or two-adic starting values.

## 3. Unconditional finite band exit

**Theorem.** For every positive odd integer `N` and every fixed band as
above, the unrestricted odd orbit has some `j>=1` with `A_j<m` or `A_j>M`.
An independently computed bound on such an index is `J=T+q`, where

\[
\begin{aligned}
T&=\left\lfloor\frac{3(MN-1)}{6-R}\right\rfloor+2,\\
B&=\left\lfloor MN+\frac R3(T-1)\right\rfloor,\\
q&=\lfloor3B(R-1)\rfloor+1.
\end{aligned}\tag{4}
\]

**Proof.** If the first `T` multipliers do not remain in the band,
there is already an exit. Otherwise (2) forces a repeated odd state:
`X_u=X_v`, with `0<=u<v<T`. Let `p=v-u`. Determinism gives a positive
periodic orbit from `u` onward. Formula (1) bounds every state in that
cycle by the positive integer `B`.

Let `gamma=A_v/A_u` be the affine multiplier of one traversal. Multiplying
the exact ratios around the cycle gives

\[
1=\gamma\prod_{i=u}^{v-1}\left(1+\frac1{3X_i}\right),\qquad
0<\gamma\le\left(1+\frac1{3B}\right)^{-p}<1.\tag{5}
\]

Choose `r=ceil(q/p)`. Then `rp>=q>3B(R-1)`. By Bernoulli's inequality,

\[
A_{u+rp}=A_u\gamma^r
\le\frac{M}{(1+1/(3B))^{rp}}
\le\frac{M}{1+rp/(3B)}<\frac MR=m.
\]

This is a band exit. Moreover, `rp<=q+p-1`, so
`u+rp<=q+v-1<=q+T-2<J`. This proves the explicit bound. The proof does
not need to decide whether the repeated cycle is the known one or a
hypothetical nontrivial cycle. Both have a multiplier strictly below one.

For a stopped orbit, the equivalent operational statement is that the
orbit reaches one or exits the band by the bound. For the unrestricted
orbit, the trivial cycle also eventually lowers `A_j` out of the band.

## 4. Consequence for the near-critical proof route

An orbit cannot remain forever in a fixed cumulative-multiplier band
whose ratio is less than six. In particular, `[1,3]` gives the simple
bound `J=39N+2` odd steps by (4). It excludes an infinite positive-integer
itinerary whose cumulative shortcut multipliers stay in `[1,3]`, since
the odd-checkpoint multipliers form a subsequence of them.

This advances the distinctness argument in a limited direction: exact
integer spacing forces eventual departure from a narrow critical band.
It does **not** show that departures must be downward, that a downward
multiplier crossing satisfies the offset-sensitive original-target test,
or that an orbit cannot visit successively wider bands. Those are the
remaining arithmetic issues. The constant six comes from the bound used
in (1) and odd-integer spacing; no optimality claim is made.

## 5. Exact checks

Run `python3 collatz_ordinal/coverage_continuation/bands/check_bands.py`.
The checker uses elementary positive-integer accelerated steps and exact
fractions to verify (1), the finite counting implications, and every
observed band exit against (4) over a stated finite collection. It also
checks (5) on the known positive cycle, and rejects invalid bands. The
universal theorem rests on the proof above, not on these finite checks.

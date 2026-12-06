# A logarithmic window for single-phase mergers into the initial odd run

This supplementary note keeps the existing generator components unchanged.
It treats forward checkpoints of a Mersenne input, rather than only smaller
ancestors of the original input itself. All claims use exact integer
arithmetic and retain the original comparison `m<n`.

## 1. Necessary checkpoint and phase restrictions

Use the shortcut map `C(x)=x/2` for even `x` and
`C(x)=(3x+1)/2` for odd `x`. Let `L>=2` be an integer and put

\[
n=2^L-1,\qquad
Y_P=C^P(n)=3^P2^{L-P}-1,\qquad 1\le P<L.
\]

These are the odd checkpoints strictly inside the initial odd run. Suppose
a smaller positive source `m<n` reaches `Y_P` in one complete maximal
phase `1^a0^b`, with `a,b>=1`. Write

\[
A_b=\min\{q\ge1:3^q>2^{q+b}\},\qquad
d_P=2\cdot3^{P-1}.
\]

### Theorem 1: the forward-checkpoint window

Every such merger satisfies

\[
\boxed{
a\ge P+A_b,\qquad d_P\mid b,\qquad a\le L-1.
}
\tag{1}
\]

Consequently,

\[
\boxed{P+A_{d_P}\le L-1,}
\tag{2}
\]

and, more simply,

\[
\boxed{L\ge P+2\cdot3^{P-1}+2.}
\tag{3}
\]

Thus only `O(log L)` of the `L-1` odd checkpoints can admit a smaller
one-phase merger, regardless of the inverse phase lengths.

**Proof.** If `a<=P`, the shared odd-branch affine formula and monotonicity
of the original odd run give

\[
2^bY_P=C^a(m)<C^a(n)\le Y_P,
\]

which is impossible. Hence `a>P`. The positive odd value `z=C^P(m)`
is smaller than `Y_P`; its remaining complete phase has word
`1^(a-P)0^b`. The necessary expanding-slope lemma in `NOTE.md` therefore
gives `3^(a-P)>2^(a-P+b)`, proving `a>=P+A_b`.

Inverse integrality says `3^a` divides `2^bY_P+1`. Since `a>P` and
`Y_P=-1 (mod 3^P)`, it follows that `2^b=1 (mod 3^P)`. The exact order
of two is `d_P`, proving the divisibility restriction. For completeness,
`2^b=1 (mod 3)` first forces `b=2u`; then
`v_3(4^u-1)=1+v_3(u)` gives exactly `3^(P-1)|u`.

The source has the form `m=2^a t-1`, with positive odd integer `t`.
Since `m<n`, one has `2^a<=m+1<=n<2^L`, so `a<=L-1`.
The threshold `A_b` increases with `b`, proving (2). Finally,
`A_b>b`, since `3^q<4^q`; substituting `b=d_P` gives (3). QED.

The odd-run-prefix case `b=0` cannot supply a smaller source either.
The same initial comparison first gives `a>P`. Cancelling the shared
`P` odd steps then yields

\[
3^{a-P}(m+1)=2^{a-P}(n+1)=2^{L+a-P},
\]

impossible because `a-P>0`. This exclusion is separate from the
complete-phase theorem.

## 2. A complete finite algorithm in the surviving window

The restrictions above also give a complete decision for the specified
checkpoints and inverse template. For a surviving `P`, put

\[
Q=L-1-P,\qquad
B_P=\operatorname{bitlength}(3^Q)-1-Q.
\tag{4}
\]

The allowed positive `b` are precisely the multiples of `d_P` at most
`B_P`. Indeed, `A_b<=Q` is equivalent to `3^Q>2^(Q+b)`, and (4) gives
the exact largest integer satisfying this strict inequality. Equivalently
`b<log_2(3/2) Q`, but no logarithmic rounding is used in the algorithm.

For each such pair `(P,b)`, compute

\[
a=v_3(2^bY_P+1),\qquad q=a-P.
\]

Retain it exactly when

\[
q\ge1,\qquad 3^q>2^{q+b}.
\tag{5}
\]

The corresponding source is

\[
\boxed{
m=2^a\frac{2^bY_P+1}{3^a}-1.
}
\tag{6}
\]

It is positive, follows the actual complete phase `1^a0^b`, and satisfies
`m<n`. To see the retained-target comparison directly, write

\[
m+1=
\frac{2^{q+b}}{3^q}(n+1)
-\left(\frac23\right)^a(2^b-1)
<n+1.
\tag{7}
\]

Conversely, every smaller one-phase merger satisfies (1), hence lies in
this finite scan. For fixed `(P,b)`, the largest divisibility exponent
`a=v_3(2^bY_P+1)` gives the smallest source; increasing `a` preserves (5).
Therefore (6) finds the exact least source for each pair, and their
minimum is the least source in the whole specified window.

No possible checkpoint is lost by stopping at the first failure of
(2): both `P` and `A_(d_P)` strictly increase. An additional initial
even run from a smaller source adds no new existence case, since its
odd part is smaller still and follows the same complete phase.

### Number of integer candidate tests

Put `sigma=log_2(3/2)`. Across **all** initial odd checkpoints, the
number of tested pairs satisfies

\[
\sum_{\text{surviving }P}\left\lfloor\frac{B_P}{d_P}\right\rfloor
<
\sigma L\sum_{P\ge1}\frac1{2\cdot3^{P-1}}
=\frac{3\sigma}{4}L
<\frac9{20}L.
\tag{8}
\]

Here `B_P<sigma(L-1-P)`, and `sigma<3/5` follows from
`3^5<2^8`. The complete decision therefore needs `O(L)` integer
candidate tests and `O(log L)` forward checkpoints. This is a count of
candidate arithmetic operations, not a unit-cost bit-complexity claim.

## 3. The specified residual family

For

\[
L=2\cdot3^r+1,\qquad r\ge1,
\]

the necessary window (2) consists of **exactly** `P=1,...,r`.
At `P=r+1`, (3) already fails. At `P=r`, put `d=2*3^(r-1)`.
Since `9>8`, `A_d<=2d`, and

\[
r+A_d\le r+4\cdot3^{r-1}\le6\cdot3^{r-1}=L-1.
\]

All smaller checkpoints also satisfy (2) by monotonicity. This is an
exact description of the surviving **necessary** window, not a claim
that a merger exists at any of those checkpoints.

The checker exhausts this window for `r=1,...,8`, with largest
`L=13123`. All 8,606 candidate pairs fail the smaller-source test:

| `r` | `L` | Candidate pairs | Smaller one-phase mergers |
|---:|---:|---:|---:|
| 1 | 7 | 1 | 0 |
| 2 | 19 | 5 | 0 |
| 3 | 55 | 21 | 0 |
| 4 | 163 | 68 | 0 |
| 5 | 487 | 209 | 0 |
| 6 | 1459 | 635 | 0 |
| 7 | 4375 | 1915 | 0 |
| 8 | 13123 | 5752 | 0 |

The exact records are in `window_receipt.json`. These are finite
decisions for the eight specified inputs. Their scope includes
every original checkpoint `1<=P<L`, because Theorem 1 excludes all
checkpoints outside the searched window. They do not decide other
exponents, later forward checkpoints after the initial odd run, or
inverse paths with several odd runs.

## 4. Independent checks and reproduction

Run:

~~~sh
python collatz_ordinal/retained_target_progress/generator/check_forward_window.py
~~~

For `2<=L<=12`, the window algorithm is compared with elementary phase
iteration from **every** smaller odd source, without using the window,
congruence, or valuation restrictions in that second method.

The positive control `L=53` has an actual merger at `P=1,a=5,b=2`.
Its smaller source is

\[
m=2^5\frac{2^{54}-1}{81}-1<2^{53}-1,\qquad
C^7(m)=C(2^{53}-1).
\]

At that exponent, an independent rectangular enumeration checks every
`1<=P<L`, `1<=a<L`, and `0<=b<a`, then compares the resulting minimum
sources with the window algorithm. Thus the checks include a positive
case rather than only empty searches.

For the eight residual inputs, arithmetic uses integers of at most a
few tens of thousands of bits. The receipt stores exact symbolic source
expressions, parameters, sizes, and hashes for any witness, rather than
large decimal expansions. No unrestricted trajectory search or
convergence claim is made.

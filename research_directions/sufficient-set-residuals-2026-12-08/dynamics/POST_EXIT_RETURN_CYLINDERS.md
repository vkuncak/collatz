# Uniform descending refinements of all 63 expanding exit classes

Date: 8 December 2026. New research after the sufficient-set checkpoint.
This note supplies explicit forward returns on finer cylinders; it does
not cover whole exit classes or prove the Collatz conjecture.

Use the shortcut map `T(x)=x/2` for even `x` and `(3x+1)/2` for odd
`x`, and the set `S={x>0:x=20 mod27}`. Keep the original source `x`
as the comparison target throughout. Let

\[
F(x)=\frac{81x+65}{64},\qquad a=81/64,
\]

the exact first-return word `111100` on its parity cylinder. For
`N>=3` and `h>=1`, define

\[
R_{N,h}=\{x>0:x\equiv20\pmod{3^N},\quad
17x+65\equiv0\pmod{64^h}\}.
\tag{1}
\]

The present residual task uses `N=12`. The uniform statements below
also hold for every `N>=3`. Such a source has the exact initial word
`(111100)^h` and endpoint

\[
z=F^h(x)=a^h x+\frac{65}{17}(a^h-1),\qquad z\in S,
\quad z>x\ge20.
\tag{2}
\]

The repeated-word identity and parity cylinders are proved in the
preceding component
`research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md`.
The residual `N=12` class was recorded there as outside the then-current
one-run, five deeper, direct-inverse and two-arm reduction rules. A new
forward rule may nevertheless cover a subset of it.

## 1. Exact exits and a coefficient bound

Conditionally on the first `6h` bits, the next six parity bits take
each of their 64 possible words on one exact binary lift. The word
`111100` continues to `R_(N,h+1)`. Each of the other 63 words is an
exit: it makes `h` the exact number of initial consecutive repetitions.
No random or independence model is used in this statement.

The identity in (2) gives, for every `x>=20`,

\[
\frac{F^h(x)}x
=a^h+\frac{65}{17x}(a^h-1)
\le\frac{81}{68}a^h-\frac{13}{68}.
\tag{3}
\]

### Lemma 1. A convenient uniform binary budget

Put `j=ceil(h/52)`. Then

\[
\boxed{F^h(x)<2^{18j}x\qquad(x\ge20).}
\tag{4}
\]

**Proof.** The exact integer comparison

\[
81^{53}<68\,2^{330}
\tag{5}
\]

implies `rho=a^52/2^18<68/81<1`. Since `h<=52j`,

\[
\frac{81}{68}\frac{a^h}{2^{18j}}
\le\frac{81}{68}\rho^j
\le\frac{81}{68}\rho<1.
\]

Equation (3) proves (4), with its additive offset fully retained. QED.

For any positive `v`, `T(v)<(3/2)(v+1)`. The sharper iterated form is

\[
T^6(v)\le\frac{729}{64}(v+1)-1.
\tag{6}
\]

Indeed `T(v)+1<=(3/2)(v+1)`, with equality at odd inputs, and
iteration gives (6). For `v>=20`,

\[
T^6(v)<\frac{729}{64}(v+1)
\le\frac{15309}{1280}v<16v.
\tag{7}
\]

The condition `v>=20` accounts for the additive offset in this bound.

## 2. A smaller-S return inside every exit class

For a six-bit word `w`, calculate its residue `r_w mod27` starting
from 20 and using the specified branches with the inverse of two
modulo 27. These operations retain a unit modulo three, so `r_w` is
a unit modulo 27. Powers of two have order eighteen modulo 27.
Consequently there is a unique integer

\[
4\le d_w\le21,\qquad 20\,2^{d_w}\equiv r_w\pmod{27}.
\tag{8}
\]

### Theorem 2. Uniform post-exit descending cylinders

For every `N>=3`, `h>=1` and six-bit exit word `w!=111100`, put

\[
j=\lceil h/52\rceil,\qquad k=18j+d_w.
\tag{9}
\]

There is one nonempty source progression modulo

\[
\boxed{3^N\,2^{6h+6+k}}
\tag{10}
\]

whose sources lie in `R_(N,h)` and have exact initial word

\[
\boxed{(111100)^h\,w\,0^k.}
\tag{11}
\]

Every source in that progression has the forward return

\[
\boxed{y=T^{6h+6+k}(x)\in S,\qquad 0<y<x.}
\tag{12}
\]

The word in (11) specifies at least `k` even steps; it does not require
the following step to be odd. Nor is (12) claimed to be the first
smaller-S return on that trajectory.

**Proof.** First, any binary parity word `P` of length `l`, with `o`
odd bits, has an affine form

\[
T_P(x)=\frac{3^o x+C_P}{2^l}.
\tag{13}
\]

Starting with `C=0`, an even bit leaves `C` unchanged, and an odd
bit at position `i`, counting from zero, sends it to `3C+2^i`.
The exact parity cylinder is

\[
x\equiv-C_P\,3^{-o}\pmod{2^l}.
\tag{14}
\]

One can prove (14) by lifting one parity bit at a time. Equivalently,
integrality of (13) forces the first bit, after which the same
argument applies to the shorter word. This is ordinary parity coding
for the shortcut map, not free choice of the actual itinerary at an
already fixed integer.

Apply (14) to the complete word (11). The binary modulus is coprime
to `3^N`, so the Chinese remainder theorem with `x=20 mod3^N`
gives exactly one progression (10), containing infinitely many positive
integers. Every required parity is actual there. Its prefix puts it in
`R_(N,h)` and its unequal exit word excludes a further initial repeat.

Set `z=F^h(x)` and `z'=T^6(z)`. By (4) and (7),

\[
z'<16z<2^{18j+4}x\le2^k x.
\]

The final `k` even steps are actual, so `y=z'/2^k` is positive and
strictly smaller than the original `x`. Its residue is
`r_w 2^(-k)=r_w 2^(-d_w)=20 mod27`, proving membership in the
same sufficient set. QED.

### Exact coefficient certificate for each progression

Let `l=6h+6`, `o=4h+number_of_ones(w)`, and let `C` be the
constant for the word `(111100)^h w`. Appending zeros does not
change `C`. If `x_0` is the least positive source in (10), then

\[
\begin{split}
x&=x_0+3^N2^{l+k}v,\\
y&=\frac{3^o x_0+C}{2^{l+k}}+3^{N+o}v,
\qquad v\ge0.
\end{split}
\tag{15}
\]

The checker verifies integrality and each parity coefficientwise on
selected complete families. The uniform proof gives (12) at every
`h,N,w`, not just these checked values.

### Why these refinements are not an exit-class cover

Before the appended zeros, the fixed exit class has modulus
`3^N2^l`. Its endpoint progression has odd step `3^(N+o)`. Requiring
the next `k` inputs to be even therefore selects exactly **one of
`2^k` binary lifts** of that exit class. All other lifts remain outside
this particular rule. The extra resolution grows with `h` through
`k=18ceil(h/52)+d_w`; it cannot be treated as a fixed fraction or
as automatically satisfied after an exit.

Within the union of the 63 exit classes, the relative density of the
specific refinements (11) is exactly

\[
\frac1{63}\sum_{w\ne111100}2^{-18\lceil h/52\rceil-d_w}.
\tag{16}
\]

This finite congruence count tends to zero as `h` grows. It measures
only the stated sufficient rules, not all sources that descend or
merge. In particular, giving a nonempty refinement inside every exit
class does not solve the complement of any whole class.

## 3. A simpler all-even exit and its exact failure boundary

Without an intervening six-bit exit word, one may require just

\[
(111100)^h 0^{18\lceil h/52\rceil}.
\tag{17}
\]

The proof of Lemma 1, period eighteen modulo 27, and the same CRT
argument give a smaller-S forward return. The first new bit is even,
so the initial repetition count is exactly `h`.

For `N=12,h=1`, an explicit instance is

\[
\begin{split}
x&=5466127371023+8916100448256v,\\
y&=26390333+43046721v,\qquad v\ge0,
\end{split}
\tag{18}
\]

with exact word `111100` followed by eighteen even steps. Both
sources and endpoints have the required residues, and `0<y<x`.
Its initial sources are in the common residual class, so this is a
new forward rule there, rather than a direct smaller ancestor of `x`.

Keeping the extra even run fixed at eighteen is insufficient for
unbounded `h`. In fact

\[
81^{53}>2^{336}.
\tag{19}
\]

Hence for every positive source with exact word `(111100)^53 0^18`,
the endpoint is strictly **larger** than the source: the affine slope
is already greater than one and the offset is positive. CRT with
`x=20 mod3^12` gives infinitely many actual such examples. This is
a failure of that proposed fixed-run rule, not a nonconvergence
example.

## 4. No bounded post-exit merger dictionary can close unbounded h

### Proposition 3. Necessary remaining word length

Let `h>=1` and suppose `x` has the first `h` expanding returns.
If some positive `y<x` satisfies

\[
T^u(y)=T^{6h+t}(x),\qquad u,t\ge0,
\]

then necessarily

\[
\boxed{81^h<2^{6h+t+u},\qquad
t+u\ge\lfloor h/3\rfloor+1.}
\tag{20}
\]

This applies in particular to a smaller member of `S` and to a
forward descent (`u=0`).

**Proof.** For every positive integer `v`,
`v/2<=T(v)<=2v`. Equation (2) and `h>=1` give

\[
T^{6h+t}(x)\ge2^{-t}F^h(x)>2^{-t}a^h x,
\qquad T^u(y)\le2^u y<2^u x.
\]

The first inequality in (20) follows. Also `81^3>2^19`, or
`a^3>2`. Thus `a^h>2^floor(h/3)` (including `h=1,2`), giving
the second integer bound. QED.

For fixed bounds `t<=J` and `u<=K`, this excludes a post-exit merger
certificate once `floor(h/3)>=J+K`. Every one of the 63 exit words
occurs on actual positive sources for arbitrarily large `h`, by the
same CRT construction. Thus bounded words after the exit, with bounded
other merger arms, cannot cover any whole exit pattern uniformly in
`h`.

The scope is essential. A merger at an earlier point of the initial
expanding stretch is not ruled out. A rule with word lengths growing
with `h` is not ruled out. The explicit rules (11) do have growing
length and satisfy this necessary condition. The proposition does
not prohibit unbounded inverse families or a successful well-founded
induction.

## 5. A common leftover and a finite prefix with no descent

The new inverse family in the companion note
`arithmetic/RESIDUAL_INVERSE_FAMILY.md` writes
`x=20+3^12 t` and requires

\[
17+2^{19}t=3^{r-2}w,\qquad r\ge9.
\tag{21}
\]

Consider instead the exact CRT sources

\[
\boxed{x\equiv20\pmod{3^{13}},\qquad
\text{initial parity word }(111100)^h\,0000011.}
\tag{22}
\]

There is one nonempty progression modulo `3^13 2^(6h+7)` at each
`h>=1`, by the same coefficient and CRT proof. In this progression,
`t=0 mod3`, so `17+2^19 t=2 mod3` and (21) is impossible. The
six-bit exit is `000001`; its following odd bit prevents the appended
even run in (11). The immediate even run has length exactly five,
which also prevents the eighteen-or-more even steps in (17).
Thus (22) remains outside these new explicit rules as well as the
older rules excluded by `x=20 mod3^12`. This does not exclude other
mergers or later descent.

The shorter six-bit exit `000001` itself maps `z` to
`(3z+32)/64` and returns to `S`; depending on `h`, it can already
be smaller than the original source. One must not infer a failure
of descent merely from exclusion by the new rules. A useful precise
finite-prefix statement is available for `h>=15`: the exact comparison

\[
3^{60}>2^{95}
\tag{23}
\]

gives `F^h(x)>32x`. Within each complete `111100` block the odd
steps increase, and the final two halvings end above the block's own
start. Hence every positive-time value in the initial expanding
stretch exceeds the original `x`. The next five halvings remain at
least `F^h(x)/32>x`, and the following two odd steps increase again.
Consequently every source in (22) with `h>=15` has **no descent
through time `6h+7`**. This is an exact finite-prefix property on
unbounded CRT families, not a counterexample to eventual descent or
to a smaller-source merger.

## 6. Remaining obligation

The new rules solve exact refinements inside the residual exits. To
complete a reduction of `R_(12,h)`, the other binary lifts must be
covered as well, or mapped into a family with a proved decreasing
measure. The growing-word-length lower bound and the shrinking
refinement count identify constraints on such a construction. Neither
is a source-frequency assumption or a proof that further reductions
are impossible.

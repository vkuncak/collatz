# A smaller ancestor family inside the repeated-return residual

Date: 8 December 2026. Ordinary integer proofs and exact finite controls.
This is new research following the frozen sufficient-set checkpoint. It
does not prove universal merger coverage or the Collatz conjecture.

Use the shortcut map

\[
T(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd},\end{cases}
\qquad S=\{n>0:n\equiv20\pmod{27}\}.
\]

A smaller-`S` certificate for `x` requires a positive `y<x` in the
same set whose forward orbit meets that of `x`. In particular,
`T^d(y)=x` is a valid certificate: its orientation is from the smaller
source to the larger input. The implication from complete smaller-`S`
coverage to Collatz is recorded in the preceding component's
`global/SUFFICIENT_SET_GLOBAL_BRIDGE.md`; it is not re-proved here.

Write inverse operations in the order in which they are applied:

\[
E(z)=2z,\qquad O(z)=\frac{2z-1}{3}.
\tag{1}
\]

An integral `O` input is two modulo three; its output is positive and
odd. Reversing an actual inverse word gives the corresponding forward
parity word, with `E` replaced by `0` and `O` by `1`.

The residual stress family from the preceding checkpoint is

\[
R_h=\{x>0:x\equiv20\pmod{3^{12}},\quad
17x+65\equiv0\pmod{64^h}\},\qquad h\ge1.
\tag{2}
\]

The second condition is exactly the actual initial word `(111100)^h`.
Its map is `F(x)=(81x+65)/64`. These equivalences, including each
parity guard, are proved in
`research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md`.

## 1. How many odd inversions are necessary near 20?

### Lemma 1. Final integrality detects every inverse guard

For an inverse word applied to a positive integer, its final value is
an integer if and only if every intermediate value is an integer. In
that case every intermediate value is positive and every reversed
forward parity is actual.

**Proof.** Before a first failure of integrality, all values are positive
integers. An integral odd inverse has input at least two, so it stays
positive. At a first failed `O`, the reduced denominator is three.
Thereafter a nonintegral value has the form `u/3^j`, with `j>=1`
and `3` not dividing `u`. An `E` sends its numerator to `2u`, which
is still a unit modulo three. An `O` gives numerator `2u-3^j` over
`3^(j+1)`, also with a unit numerator. Thus no later inverse operation
can restore integrality. The converse is immediate. Finally an `E`
output is even, and an integral `O` output is odd, proving the reversed
parity assertion. QED.

### Theorem 2. Uniform odd-inversion lower bound

Let `N>=3` and `x>0` satisfy `x=20 mod3^N`. If a direct inverse word
reaches a member `y` of `S` with at most `N-3` odd inversions, then

\[
\boxed{y\ge x.}
\tag{3}
\]

There is no restriction on its number of even inversions.

**Proof.** An inverse word of total length `d` with `k` odd inversions
has affine form

\[
y(x)=\frac{2^d x-c}{3^k}=\alpha x-\beta,
\qquad c\ge0,\quad\alpha>0,\quad\beta\ge0.
\tag{4}
\]

This follows directly from (1). Since `k+3<=N`, the difference

\[
y(x)-y(20)=\frac{2^d(x-20)}{3^k}
\tag{5}
\]

is an integer multiple of 27. Hence `y(20)` is an integer congruent
to 20 modulo 27. Lemma 1 makes it positive, so `y(20)>=20`.
Equation (4) gives `20 alpha-beta>=20`, hence `alpha>=1`.
Every positive `x=20 mod3^N` has `x>=20`; therefore

\[
y(x)-x=(\alpha-1)(x-20)+y(20)-20\ge0.
\]

QED.

In particular a direct smaller-`S` ancestor for any `x` in (2) must
use **at least ten odd inversions**. This is a necessary condition,
not an assertion that ten suffice.

### Corollary 2.1. No fixed finite direct-word list covers S

For any finite list of direct inverse words, there is `N>=3` such
that every positive integer `x=20 mod3^N` lacks a smaller-`S`
certificate from that list. For every prescribed `h>=1`, arbitrarily
large such inputs can also be required to lie in `R_h`.

**Proof.** Choose `N` at least three more than the largest odd count
in the finite list. Theorem 2 applies to every word. Increase `N` to
at least 12 if the intersection with `R_h` is desired. The congruences
`x=20 mod3^N` and `17x+65=0 mod64^h` have coprime moduli and hence
one infinite positive progression by the Chinese remainder theorem.
QED.

This statement does not exclude a family whose odd count grows with
the input. Nor does it exclude two-arm mergers. A precise control for
the latter distinction is, for every `N>=3` and integer `v>=1`,

\[
x=20+256\,3^N v,\qquad y=20+192\,3^N v,
\qquad 0<y<x,\qquad x,y\in S,
\tag{6}
\]

with actual words

\[
T^8(x)=T^6(y)=1+9\,3^N v,
\quad P=00100010,\quad Q=001000.
\tag{7}
\]

Indeed their affine forms are `(9x+76)/256` and `(3y+4)/64`,
respectively, and `x=20 mod256`, `y=20 mod64` supplies the stated
parities. These inputs are outside `R_h` for `h>=1`, because they are
20 rather than 15 modulo 64. Thus (6) is a scope control, not a new
claim about all residual inputs.

## 2. A fixed prefix followed by an unbounded odd inverse run

Set

\[
P=\mathtt{OEOOOEEEOEOEOOEEEOE}.
\tag{8}
\]

It has length 19 and nine odd inversions. Direct affine composition
gives

\[
P(x)=\frac{2^{19}x-1470946}{3^9}.
\tag{9}
\]

For `x=20+3^12 t`, `t>=0`, this is the positive integer

\[
\boxed{P(x)=27(17+2^{19}t)-1.}
\tag{10}
\]

Lemma 1 shows that the full prefix is actual. To make the constant
check independently reviewable, its base path at `x=20` is

\[
20,13,26,17,11,7,14,28,56,37,74,49,98,65,43,86,172,344,229,458.
\]

The identity behind (10) is
`20*2^19-1470946=458*3^9`. No hypothetical free itinerary is being
assigned to an already fixed source.

### Theorem 3. Uniform residual inverse family

Let `r>=9` be an integer. Suppose `t>=0` and `w>0` are integers with

\[
17+2^{19}t=3^{r-2}w,
\qquad 2^r w\equiv7\pmod9.
\tag{11}
\]

Then the input `x=20+3^12 t` has a smaller member of `S`

\[
\boxed{y=3\,2^r w-1,\qquad 0<y<x,}
\tag{12}
\]

reached from `x` by the actual inverse word `P O^r`. Equivalently,
`T^(19+r)(y)=x` with the reversed exact parity word.

**Proof.** Equation (10) becomes `P(x)=3^(r+1)w-1`. Thus, for
`0<=j<=r`, the subsequent inverse states are exactly

\[
O^j(P(x))=2^j3^{r+1-j}w-1.
\tag{13}
\]

They are positive integers; for `j<r` the next `O` input is two
modulo three. The last value is (12). Its membership in `S` is
equivalent to `2^r w=7 mod9`, since `y+1=3*2^r w`.

For strict size, eliminate `t,w` without dropping the additive term:

\[
y=\frac{2^{19+r}x-
       (1451263\,2^r+3^{9+r})}{3^{9+r}}.
\tag{14}
\]

At `r=9`, `2^28=268435456<387420489=3^18`; increasing `r`
multiplies the slope by `2/3`. The slope in (14) is therefore below
one for every `r>=9`, and the subtracted constant is positive.
Together with (13) this proves `0<y<x`. QED.

The bound `r>=9` is sufficient and is not presented as a necessary
condition for every small exceptional input. Dropping it uniformly
would be wrong: at `r=8`, (11) holds for `t=383`, but its output is

\[
x=203541923<211544831=y.
\tag{15}
\]

### Exact class and leftover description

For each `r>=9`, (11) selects precisely one residue class

\[
t\equiv t_r:=(7\,3^{r-2}2^{-r}-17)\,2^{-19}
\pmod{3^r}.
\tag{16}
\]

All inverses here are in the indicated finite ring. Equivalently,
choose the unit `beta=7*2^(-r) mod9` and require
`17+2^19 t=3^(r-2) beta mod3^r`. This forces the valuation
`v_3(17+2^19 t)=r-2`, so the classes for distinct `r` are disjoint.
Writing `0<=t_r<3^r`, their full source and target progressions are

\[
x=x_r+3^{12+r}v,\qquad
y=y_r+27\,2^{19+r}v,\qquad v\ge0,
\tag{17}
\]

where `x_r=20+3^12 t_r` and `y_r` is given by (12). Positivity of
`w` is automatic for `t>=0`.

For an arbitrary `t>=0`, put

\[
b=v_3(17+2^{19}t),\qquad
w=(17+2^{19}t)/3^b.
\]

The exact test for membership in this proved family is

\[
\boxed{b\ge7\quad\hbox{and}\quad2^{b+2}w\equiv7\pmod9,}
\tag{18}
\]

with `r=b+2`. Its explicit leftovers are `b<=6`, and, for `b>=7`,
the other five unit residues modulo nine. Being outside this rule
does not imply the absence of another smaller merger.

The first class, `r=9`, has `t_9=14234` and

\[
\begin{split}
x&=7564531214+10460353203v,\\
y&=5241303551+7247757312v,\qquad v\ge0.
\end{split}
\tag{19}
\]

The exact inverse word has length 28 and eighteen odd inversions;
its affine map is

\[
y=(268435456x-1130467145)/387420489.
\]

## 3. Every prescribed expanding depth is met

### Corollary 3.1. Uniform intersection with the residual cylinders

For every `h>=1` and `r>=9`, there is one nonempty progression of
sources in `R_h` satisfying (11), modulo `3^(12+r)64^h`.
Every source in it has the smaller-`S` certificate of Theorem 3.

**Proof.** In the parameter `t`, the repeated-word condition is

\[
t\equiv-405(17\,3^{12})^{-1}\pmod{64^h},
\tag{20}
\]

because `17(20+3^12t)+65=405+17*3^12t`. The moduli `3^r` in
(16) and `64^h` in (20) are coprime. Their CRT intersection is one
infinite nonnegative parameter progression, giving the claimed source
modulus. The inherited exact cylinder theorem supplies the initial
`(111100)^h`, and Theorem 3 supplies the direct smaller ancestor.
QED.

One can express the same merger from its expanding endpoint `F^h(x)`:
apply the canonical inverse `(EEOOOO)^h`, then `P O^r`. This full
inverse has `6h+19+r` steps and `4h+9+r` odd inversions. The free
ternary conditions in (16) retain the extra source information; they
are not consequences of the endpoint's fixed residue alone. The
expanding prefix is undone here. It does not itself improve the size
gain in Theorem 3.

For `h=1,r=9`, the least source in this intersection and its target are

\[
x=624725370191,\qquad y=432858984959.
\tag{21}
\]

There are still arbitrarily large residual inputs outside the new
inverse family at every depth. In particular `x=20 mod3^13` means
`t=0 mod3`, so `17+2^19t=2 mod3` and `b=0` in (18).
CRT intersects this entire excluded subprogression with every `R_h`.
This is an exact leftover for this inverse family, not an exclusion
of other post-exit returns or two-arm certificates.

## 4. Status and the remaining arithmetic obligation

The new positive result is one uniform variable-length family with
complete guards, same-set membership, strict size and an intersection
at every expanding depth. The lower-bound theorem explains why a
fixed list of direct words cannot be the universal induction proof.
Neither result covers every `R_h`, every six-bit exit, or every member
of `S`. A complete proof still needs smaller-source certificates for
the explicit remaining inputs, or a different valid induction bridge.

`verify_residual_inverse.py` gives exact coefficient, parity, inverse
integrality, boundary, CRT and leftover controls. Its bounded checks
test the stated identities and scope; the uniform statements above
are proved by the displayed arguments. Its receipt binds this note,
its report fragment and driver, plus the inherited source proofs.
No historical suite, formal proof replay, moving-horizon distribution
claim or universal coverage result is asserted.

# Exact dyadic lifts and an infinite family of smaller sufficient-set mergers

Date: 8 December 2026. Work in the positive integers, with

\[
T(n)=
\begin{cases}
n/2,&n\equiv0\pmod2,\\
(3n+1)/2,&n\equiv1\pmod2,
\end{cases}
\qquad S=\{n>0:n\equiv20\pmod{27}\}.
\]

A smaller-S merger for x in S consists of y in S with 0<y<x and
nonnegative integers a,b such that T^a(x)=T^b(y). The path may run
from y to x; it need not be a forward descent from x. Every statement
below proves such a merger or a precise restriction on a proposed
construction. No universal coverage of S is claimed, and this note
does not reprove the external theorem that S is a sufficient set.

## 1. The exact unit lift, including its size

### Lemma 1. Unique least nonnegative dyadic lift

For every positive integer u with 3 not dividing u, there is a unique
j(u) in {0,...,17} such that

\[
2^{j(u)}u\equiv20\pmod{27}.
\]

All nonnegative lift exponents are j(u)+18t, t>=0. If u already
shares a forward iterate with x, this gives a smaller-S merger exactly
when

\[
2^{j(u)}u<x.                                           \tag{1}
\]

The inequality u<x alone does not suffice. The stronger bound
u<x/2^17 is a sufficient condition for (1).

**Proof.** The consecutive powers of two modulo 27 are

\[
1,2,4,8,16,5,10,20,13,26,25,23,19,11,22,17,7,14.
\]

They are the eighteen distinct units, and the next power is one.
Thus multiplication by u permutes these powers, proving uniqueness
and the period. The lift 2^j u reaches u by j even divisions, so it
shares every eventual forward iterate of u. All larger nonnegative
lift exponents give larger numbers. This proves (1) and its sufficient
bound. If 3 divides u, no dyadic lift belongs to S. QED.

For reference, the residue-to-exponent map is

| u mod 27 | 1 | 2 | 4 | 5 | 7 | 8 | 10 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| j(u) | 7 | 6 | 5 | 2 | 9 | 4 | 1 | 12 | 17 |

| u mod 27 | 14 | 16 | 17 | 19 | 20 | 22 | 23 | 25 | 26 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| j(u) | 8 | 3 | 10 | 13 | 0 | 11 | 14 | 15 | 16 |

### Proposition 2. Canonical dyadic representative

Write u=2^v o, with o odd and 3 not dividing o, and put

\[
\pi(u)=2^{j(o)}o.                                      \tag{2}
\]

Then pi(u) is the least positive member of S on the entire ray
{2^t o:t>=0}. It shares a forward iterate with u and satisfies

\[
\pi(2^t u)=\pi(u)\quad(t\ge0),\qquad
\pi(u)\le2^{17}o.
\]

Thus any merger source u can be replaced by pi(u), and the exact
useful size test is pi(u)<x. A nonnegative lift of the unnormalized
u can miss this smaller representative.

If x belongs to S and v=v_2(x), then

\[
\pi(x)=\frac{x}{2^{18\lfloor v/18\rfloor}}.              \tag{3}
\]

In particular, v_2(x)>=18 already gives a strictly smaller member of
S by forward even divisions.

**Proof.** Lemma 1 applied to o describes every exponent of a member
of S on the ray. The least is j(o). Both u and pi(u) reach o by
even divisions, which proves their merger and the invariance.
If u shares a future iterate with x, that iterate and o have a common
future iterate as well, so the replacement preserves the merger.
For x in S, v is congruent to j(o) modulo 18 and j(o) is the least
nonnegative representative. This gives (3). QED.

### Negative control: the automatic odd predecessor

For x=27k+20, k>=0, the direct odd predecessor

\[
u=\frac{2x-1}{3}=18k+13
\]

is positive, odd, coprime to three and smaller than x, with T(u)=x.
It is never itself in S. Its residues for k=0,1,2 modulo three are
13,4,22, whose least dyadic lift exponents are respectively 17,5,11.
Consequently

\[
\pi(u)\ge32u>x,\qquad 32u-x=549k+396>0.                 \tag{4}
\]

Thus this automatic inverse step cannot be repaired into a smaller-S
merger by merely following its dyadic ray. This is a restriction on
this construction, not on other branches of the inverse tree.

## 2. An exact family of unbounded word lengths

### Theorem 3. The one-run family

Let v>=3 be an integer. Let w be any positive integer satisfying

\[
w\equiv(-1)^v\pmod4,\qquad
2^{v-2}w\equiv7\pmod9.                                \tag{5}
\]

Define

\[
\boxed{x=\frac{3^v w-1}{4},\qquad
       y=3\cdot2^{v-2}w-1.}                           \tag{6}
\]

Then x,y belong to S, 0<y<x, and

\[
\boxed{T^v(y)=x}
\]

with exact parity word

\[
\underbrace{11\cdots1}_{v-2\ {\rm letters}}01.          \tag{7}
\]

The first letter describes the parity of y. These are direct
ancestors of the larger x, hence valid smaller-S mergers.

**Proof.** The first congruence in (5) implies
3^v w=1 modulo four, so x is an integer. Since v>=3,
4x=-1 modulo 27, hence x=20 modulo 27. The second congruence gives
y+1=3*2^(v-2)w=21 modulo 27, so y also belongs to S.

Set h=v-2. The number w is odd. For 0<=i<=h, direct substitution
in the odd shortcut formula gives

\[
T^i(y)=3^{i+1}2^{h-i}w-1.                              \tag{8}
\]

For i<h the displayed state is odd, so every one of those h
shortcut steps is the required odd step. At i=h the state is
3^(v-1)w-1, which is even. The first congruence in (5) also gives
3^(v-1)w=-1 modulo four. Thus this state is exactly two modulo
four; its next even division produces an odd state. The last odd
shortcut step is therefore legitimate, and equals

\[
\frac{3(3^{v-1}w-1)+2}{4}
=\frac{3^v w-1}{4}=x.
\]

This proves (7) with exactly v steps. Positivity follows from w>=1
and v>=3. Finally

\[
x-y=\frac{3(3^{v-1}-2^v)w+3}{4}>0,                    \tag{9}
\]

because 3^(v-1)>2^v for every v>=3, starting from 9>8 and
propagating by multiplication by three versus two. QED.

### Exact test on a given x in S

For x in S put

\[
v=v_3(4x+1)\ge3,\qquad w=(4x+1)/3^v.
\]

The first congruence in (5) then holds automatically. The family
applies if and only if

\[
\boxed{2^{v-2}w\equiv7\pmod9.}                         \tag{10}
\]

When (10) holds, (6) gives the smaller ancestor without an inverse
tree search. The unit w is retained; the valuation v alone does not
imply (10).

## 3. The disjoint residue classes and their exact density

The two conditions on w have a unique positive representative w_v
between 1 and 35 modulo 36. Since powers of two modulo nine have
period six, w_v has period six in v:

| v mod 6 | 3 | 4 | 5 | 0 | 1 | 2 |
|---|---:|---:|---:|---:|---:|---:|
| w_v | 35 | 13 | 11 | 1 | 23 | 25 |

Thus the v-th family is precisely the progression

\[
x=x_v+3^{v+2}t,\qquad
x_v=\frac{3^v w_v-1}{4},\qquad t\ge0,                  \tag{11}
\]

with smaller ancestor

\[
y=y_v+27\cdot2^v t,\qquad
y_v=3\cdot2^{v-2}w_v-1.                               \tag{12}
\]

Some calibrations are:

| v | larger x | smaller y | exact word from y |
|---|---|---|---|
| 3 | 243t+236 | 216t+209 | 101 |
| 4 | 729t+263 | 432t+155 | 1101 |
| 5 | 2187t+668 | 864t+263 | 11101 |
| 6 | 6561t+182 | 1728t+47 | 111101 |

For v=3 the complete trajectory is

\[
216t+209\longmapsto324t+314\longmapsto162t+157
\longmapsto243t+236.
\]

Its orientation matters: the larger x is reduced to the smaller
merger source y, whose forward path reaches x. This first progression
is exactly one ninth of S. The v=4 row is the separate one-twenty-seventh
class, not another description of the same progression.

### Corollary 3.1. Relative natural density one sixth

The union of all progressions (11), v>=3, has relative natural
density exactly 1/6 within S.

**Proof.** Every member of the v-th family has v_3(4x+1)=v,
because (5) makes w a unit modulo three. Hence these progressions
are disjoint. The v-th progression has relative density
27/3^(v+2)=3^(1-v) within S. A finite union through v=V therefore
has relative density

\[
\sum_{v=3}^{V}3^{1-v}
=\frac16-\frac1{2\cdot3^{V-1}}.                        \tag{13}
\]

To justify passing to the infinite union, all omitted members have
3^(V+1) dividing 4x+1. Within S that containing progression has
relative density 3^(2-V), which tends to zero. The lower and upper
density bounds from the finite union and this containing tail
therefore converge to 1/6. QED.

This density concerns a proved collection of reduction rules. It
does not estimate the density of counterexamples, prove that the
complement is empty, or justify independence of successive merger
attempts.

## 4. Exact interaction with the repeating expanding cylinder

The companion dynamics direction studies the exact word 111100,
whose affine endpoint is

\[
F(x)=\frac{81x+65}{64}.
\]

### Proposition 4. The family meets every repeated-word cylinder

For h>=1, a positive x has exact initial word (111100)^h if and
only if

\[
17x+65\equiv0\pmod{64^h}.                              \tag{14}
\]

For every h>=1 and v>=3, the v-th family of Theorem 3 intersects
this cylinder in a nonempty progression modulo
64^h*3^(v+2). All of its members have a smaller-S merger by (6)
while beginning with those h expanding words. For each fixed h,
the union over v has relative natural density 1/6 within the
intersection of S with (14).

**Proof.** At one step, x=64k+15 has the exact trajectory

\[
64k+15,\ 96k+23,\ 144k+35,\ 216k+53,\
324k+80,\ 162k+40,\ 81k+20.
\]

It has word 111100 and endpoint F(x). Conversely the endpoint
formula for this word and integrality force x=15 modulo 64.
This is equivalent to 17x+65=0 modulo 64. The identity

\[
17F(x)+65=\frac{81}{64}(17x+65)                        \tag{15}
\]

now proves (14) by induction. For the reverse implication, at each
stage the remaining divisibility by 64 guarantees the same exact
six-step word. For the forward implication, multiplying the identity
for h steps by 64^h and using coprimality with 81^h gives the
required divisibility.

The v-th family specifies x=x_v modulo 3^(v+2). Since 17 is
invertible modulo 64^h and this modulus is coprime to 3^(v+2),
the Chinese remainder theorem gives exactly one intersection class
modulo their product. It contains arbitrarily large positive members,
so Theorem 3 applies throughout that class.

The S-cylinder itself is one class modulo 27*64^h. For each v,
the intersection class consequently has relative density 3^(1-v)
within it. The classes remain disjoint by v_3(4x+1), and the
containing tail v>V has relative density 3^(2-V) by the same
coprime congruence calculation. The finite-sum and tail argument
of Corollary 3.1 gives 1/6. This is exact counting of congruences,
not a probabilistic independence assumption. QED.

This intersection does not cover every point of any repeated-word
cylinder. It also does not assert that every input remains in S
after arbitrary words outside the displayed cylinder.

### Proposition 5. Every such F endpoint fails the one-run test

If x belongs to S and z=F(x) is an integer, then z belongs to S and

\[
v_3(4z+1)=5,\qquad \frac{4z+1}{3^5}\equiv1\pmod9.       \tag{16}
\]

Consequently z is not in the family of Theorem 3. In particular this
holds after every legitimate positive repetition of 111100.

**Proof.** The exact identity

\[
64(17z+65)=81(17x+65)
\]

has right side divisible by 3^7, because 17x+65 is divisible by
27. Coprimality of 64 with three gives 3^7 dividing 17z+65. Modulo 27
this also gives z=20. Moreover

\[
17(4z+1)=4(17z+65)-3^5.
\]

The right side has exact three-adic valuation five. Dividing by
3^5 and reducing modulo nine gives
17(4z+1)/3^5=-1 modulo nine; since 17=8 modulo nine, its solution
is (4z+1)/3^5=1 modulo nine. At v=5, (10) instead requires this
unit to be two modulo nine. This proves the exclusion. Repetition
preserves S and integrality at every legitimate step, so the same
argument applies at its last step. QED.

This does not exclude a smaller-S merger by another word. In
particular it does not exclude longer inversions using additional
ternary digits of x; the companion search finds such examples.

The input and output statements are different: Proposition 4 concerns
the initial x, whereas Proposition 5 concerns its larger endpoint z.
An arbitrarily long expanding beginning is compatible with a certified
smaller ancestor of the initial point on the explicit CRT subfamilies.

For comparison, the companion deeper merger has source progression
x=15616847+34012224t, t>=0. On this entire progression,
v_3(4x+1)=3 and (4x+1)/27=4 modulo nine. Thus it is disjoint from
the family in Theorem 3, which at v=3 requires the unit to be eight
modulo nine. This verifies disjointness only; the distinct merger's
full inverse-word proof is supplied by that companion note.

## 5. Verification and the remaining obligation

The accompanying exact checker verifies the lift table, dyadic-ray
normalization, automatic-predecessor obstruction, full parity words
and strict size in (6), finite residue counts matching (13), and
the expanding-cylinder exclusion. Its ordinary integer examples
are labelled by their role. It does not extrapolate finite-depth
coverage to an infinite inverse tree.

The uniform results above have ordinary proofs. They do not prove
that every remaining x in S has a smaller-S merger. The next useful
arithmetic theorem would cover a new complete class by such a merger,
or give a well-founded reduction scheme that covers the complement.
The exact size and membership tests must remain part of that theorem.

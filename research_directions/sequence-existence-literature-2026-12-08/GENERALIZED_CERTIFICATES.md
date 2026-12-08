# Generalizing the current sequence certificates

Date: 8 December 2026. Convention throughout:

\[
T(x)=\begin{cases}x/2,&x\equiv0\pmod2,\\(3x+1)/2,&x\equiv1\pmod2.\end{cases}
\]

This note gives ordinary proofs of a reusable fixed-word merger compiler
and a compact coordinate system for the existing expanding-prefix test.
These are elementary reorganizations of known affine/parity machinery,
not new universal Collatz results. The implementation is
[sequence_certificates.py](sequence_certificates.py); the exact controls
are in [validate.py](validate.py) and [validation.json](validation.json).
The [literature synthesis](README.md) explains what additional methods
could supply a uniform coverage argument.

## 1. Three different existence questions

1. **Finite realization:** is there a positive integer with a specified
   finite word and the specified congruences?
2. **A certificate for this source:** for the particular positive x,
   are there words U,V and a positive y in S, with y<x, such that
   `T_U(x)=T_V(y)` and both words are actual?
3. **Uniform coverage:** does every positive source in the target class
   have such a finite certificate, with no exceptional source left over?

The first is decidable by congruences. For a fixed pair of words, the
second reduces to the exact arithmetic below. Enumerating all finite
pairs is a semidecision procedure: a witness is eventually found if one
exists; failure of a bounded search proves no universal obstruction.
The third requires a complete cover or a well-founded argument on every
remaining case. None of the finite controls below establishes it.

Parity coding and the 2-adic conjugacy already appear in the repository
and in Bernstein–Lagarias, §1, equations (1.3), (1.5), (1.6):
https://websites.umich.edu/lagarias/doc/bernstein.pdf . The distinction
between ordinary integers and 2-adic realizations is essential.

## 2. Complete arithmetic for any fixed pair of words

For a finite binary word W of length t and odd count o, form

\[
T_W(z)=\frac{A_Wz+B_W}{D_W},\qquad A_W=3^o,\quad D_W=2^t.
\tag{1}
\]

Start with `(A,B,D)=(1,0,1)`. Appending 0 replaces D by 2D;
appending 1 replaces `(A,B,D)` by `(3A,3B+D,2D)`.

### Lemma 1: terminal integrality certifies the whole word

For an integer z, W is its actual parity prefix if and only if

\[
z\equiv-B_W A_W^{-1}\pmod{D_W}.
\tag{2}
\]

**Proof.** Every actual prefix has an integral endpoint, so the forward
implication follows. Conversely, for a prefix P of length j and suffix Q,
its terminal numerator is
`A_Q(A_P z+B_P)+2^j B_Q`. If it is divisible by `2^t`, then
`A_P z+B_P` is divisible by `2^j`, because A_Q is odd. Thus every
intermediate formal state is integral. At the next branch, integrality
of z/2 forces even z, and integrality of (3z+1)/2 forces odd z. Hence
all guards hold. For z>0 these are actual positive Collatz states. QED.

Let U,V be fixed words and write their triples as `(A,B,D)` and
`(C,E,F)`. Intersect each parity cylinder with S={x>0:x=20 mod27}.
CRT gives unique representatives

\[
x=a+27D i,\quad y=b+27F j,\qquad i,j\ge0,
\tag{3}
\]

where `0<a<27D` and `0<b<27F`. In particular, both full words
are actual for all nonnegative i,j.

The merger equation is exactly

\[
27DF(Ai-Cj)=D(Cb+E)-F(Aa+B).
\tag{4}
\]

### Theorem 2: exact fixed-pair solution set

For any U,V, all pairs `(x,y)` with `x,y in S`, `0<y<x`, and
`T_U(x)=T_V(y)` form either the empty set or one arithmetic
progression in the plane, restricted to a finite interval or ray.
The compiler returns that complete set.

**Proof.** If the right side of (4) is not divisible by 27DF, there
is no solution. Otherwise call its quotient Q. Put `g=gcd(A,C)`.
If g does not divide Q, there is no solution. Otherwise reduce to
`A'i-C'j=Q'`, with coprime A',C'. Let

\[
i_0\equiv Q'(A')^{-1}\pmod{C'},\quad0\le i_0<C',\qquad
j_0=(A'i_0-Q')/C'.
\]

Every integral solution has

\[
i=i_0+C'v,\qquad j=j_0+A'v,\qquad v\in\mathbb Z.
\tag{5}
\]

Positivity in (3) is equivalent to i,j>=0, giving explicit lower
bounds on v. The final strict inequality x-y>=1 is linear in v.
It supplies a lower bound, an upper bound, no additional restriction,
or an inconsistency. Intersecting these conditions gives exactly an
integer interval or ray. Shifting its first parameter to zero gives
`x=x0+dx*v`, `y=y0+dy*v`, `0<=v<=last`, where `last` may be
infinite. There are no discarded cases. QED.

A source refinement `x=r mod m` can be added exactly. Solve
`dx*v=r-x0 mod m`; if the gcd divides the right side, this gives
one parameter class, which is intersected with the existing interval.
The implementation supports arbitrary positive m, including the exact
annulus unit condition

\[
x\equiv20+u3^{17}\pmod{3^{18}},\qquad u\in\{1,2\}.
\tag{6}
\]

This generalizes the earlier base-and-step progression checks to
**both** arms and produces the complete solution set for the selected
words. It does not assert that a finite list of words covers S.

### Calibrations

For the empty source word and target word 101 the compiler gives exactly

\[
x=236+243v,\qquad y=209+216v,\qquad v\ge0.
\]

This recovers the peer's valid one-ninth smaller-S ancestor example.
The compiler also reconstructs all six earlier forward calibrations
when intersected with (6). Their source and target bases and steps
match the frozen receipt exactly. Their target words remain empty;
repackaging them does not turn them into genuine two-arm results.

For a finite list of pairs, membership in their union and in its
complement is an exact finite arithmetic problem. This is the portion
that a Presburger/SMT encoding could also decide. Letting the words or
h range without bound introduces additional quantifiers and powers;
the fixed-word decision does not automatically solve that problem.

## 3. Compress every repeated expanding block

Consider a fixed nonempty word W with `(A,B,D)` as in (1) and A>D.
Set g=A-D>0; g is odd and B>0. Affine iteration gives

\[
T_{W^h}(x)=\frac{A^h(gx+B)-BD^h}{gD^h}.
\tag{7}
\]

### Lemma 3: an exact integer coordinate

For h>=1 and a positive integer x, W^h is actual if and only if

\[
D^h\mid gx+B.
\tag{8}
\]

When this holds, put q=(gx+B)/D^h. Then

\[
x=\frac{D^h q-B}{g},\qquad
T^{h|W|}(x)=\frac{A^h q-B}{g},\qquad q\in\mathbb Z_{>0}.
\tag{9}
\]

**Proof.** Multiply the integer numerator of the composed word by g.
Equation (7) gives its residue modulo D^h as `A^h(gx+B)`.
Both g and A are odd, so both are invertible modulo D^h. Lemma 1
therefore proves (8), and substitution gives (9). QED.

For a fixed source, the repetition count is at most
`floor(v_2(gx+B)/|W|)`. Allowing the source to vary still allows
arbitrarily long prefixes. An infinite pure repetition would require
gx+B=0 in the ordinary integers and hence the negative rational
fixed point -B/g. This excludes the pure periodic word on positive
integers; it says nothing about words that eventually exit the block.
The shifted fixed-point coordinate is classical affine iteration,
consistent with the rational-cycle literature, not a new cycle theorem.

## 4. Exact annulus coordinates, including the exit

For W=111100, `(A,B,D,g)=(81,65,64,17)`. Let
`q=(17x+65)/64^h`. The seven-step exit 0000011 is actual precisely
when the repeated-block endpoint is 96 modulo128, and its affine map
is `(9z+160)/128`. Therefore the entire stress class is equivalent to

\[
\begin{split}
64^h q&\equiv65\pmod{17},\\
81^h q&\equiv33\pmod{128},\\
64^h q&\equiv405+17\cdot3^{17}u\pmod{3^{18}},\qquad u=1,2.
\end{split}
\tag{10}
\]

The moduli are coprime, so this is one nonempty q progression for each
h,u. Conversely, every positive member of that progression gives the
actual word and exact source annulus, with

\[
x=\frac{64^h q-65}{17},\quad
z_h=T^{6h+7}(x)=\frac{9\cdot81^h q+2135}{2176}.
\tag{11}
\]

The ternary condition makes `v_3(q)=4` exactly. Writing q=81r gives

\[
\boxed{x=\frac{81\cdot64^h r-65}{17},\qquad
z_h=\frac{3^{4h+6}r+2135}{2176},\qquad3\nmid r.}
\tag{12}
\]

In particular,

\[
\boxed{v_3(2176z_h-2135)=4h+6.}
\tag{13}
\]

This is additional structure available to an ancestor-language or
residual-state search at the exit. It retains the original descent
target x in (12). Descending below z_h alone would not suffice.

The complete r guards are

\[
\begin{split}
r&\equiv5\cdot64^{-h}\pmod{17},\\
r&\equiv33\cdot81^{-(h+1)}\pmod{128},\\
r&\equiv(5+17\cdot3^{13}u)64^{-h}\pmod{3^{14}}.
\end{split}
\tag{14}
\]

Their dependence on h has period `P=8*3^12=4,251,528`.
Indeed 64 has order4 modulo17, 81 has order8 modulo128, and
`v_3(64^k-1)=2+v_3(k)` gives order `3^12` modulo `3^14`.
The Chinese remainder classes thus repeat with P. **The size factors
64^h and81^h in (12) do not repeat.** This reduces the residue bookkeeping,
not the unbounded inequality or coverage problem.

## 5. What a successful generalized search must certify

A useful search state should retain the original source x, current
actual endpoint, the word or normalized block count, binary guards,
ternary class, and the entire remaining parameter interval. A leaf
closes only with a proved smaller-S merger or a separately proved
convergent base. Splitting a class must record every child, including
those for which no certificate was found.

Fixed-pair compilation can discharge leaves exactly. Ancestor regular
languages can enlarge the searched word family. Finite graph potentials
or mixed-base rewriting certificates could justify that the residual
process cannot continue forever. Those three roles are distinct.

No particular finite graph, well-founded ranking, or complete prefix
code is supplied here for the unresolved annulus. The proposed next
milestone is to produce one such **complete** certificate for a genuine
unbounded subfamily, explicitly recording its complement, and then
attempt a uniform cover. The current six refined progressions remain
calibrations, not evidence of universal completion.

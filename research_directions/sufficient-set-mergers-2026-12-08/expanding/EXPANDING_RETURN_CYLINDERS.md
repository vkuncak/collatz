# Expanding first returns to the residue class 20 modulo 27

Date: 8 December 2026. This responds to the new sufficient-set direction.
It does not extend the earlier endpoint/charge contract.

Use the shortcut map

\[
T(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd},\end{cases}
\qquad S=\{x\in\mathbb Z_{>0}:x\equiv20\pmod{27}\}.
\]

The local goal is to prove that each member reaches 1 or has an orbit
merger with a smaller positive member of this **same** set. This note
does not prove that goal or the separate sufficient-set coverage theorem.

## 1. An exact expanding first return

The parity word `111100` means four odd shortcut steps followed by two
even steps. It is valid exactly when

\[
x\equiv15\pmod{64},\qquad
F(x):=T^6(x)=\frac{81x+65}{64}.
\tag{1}
\]

**Proof.** Four odd steps give `(81x+65)/16`. Requiring the following
two inputs to be even is equivalent to divisibility of `81x+65` by
64, hence to `x=15 mod64`. This residue already supplies the first
four odd inputs. Alternatively one can check the six affine parity
conditions separately. QED.

For an input in `S`, the CRT cylinder is

\[
x\equiv911\pmod{1728}.
\tag{2}
\]

The successive residues modulo 27 are exactly

\[
20,17,26,26,26,13,20.
\]

Thus (1) is a **first** return to `S`, and
`F(x)-x=(17x+65)/64>0`. These returns are expanding; their existence
alone does not prove a decreasing return or a merger.

## 2. Every repetition depth and its exact leftover lifts

Let `h>=0` and let `t_h` be the representative in `1,...,16` of
`15*64^(-h) mod17`. Its values are periodic:

| `h mod4` | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| `t_h` | 15 | 9 | 2 | 8 |

### Theorem 1. Complete repeated-word cylinders

The positive members of `S` whose first `6h` parities are
`(111100)^h` are exactly

\[
\boxed{x_h(u)=\frac{27\,64^h(t_h+17u)-65}{17},\quad u\ge0.}
\tag{3}
\]

Their endpoints are

\[
\boxed{F^h(x_h(u))=
\frac{27\,81^h(t_h+17u)-65}{17}.}
\tag{4}
\]

The source cylinder has modulus `27*64^h`; the endpoint progression
has modulus `27*81^h=3^(4h+3)`.

**Proof.** The affine identity

\[
17F(x)+65=\frac{81}{64}(17x+65)
\tag{5}
\]

shows by induction that exactly `h` valid applications require
`64^h | (17x+65)`. In detail, divisibility by 64 is equivalent to the
parity condition (1), and after one application the remaining dyadic
valuation decreases by six. Also, for `x in S`,
`17x+65` is a positive multiple of 27. Write
`17x+65=27*64^h*t`. Integrality of `x` requires
`64^h t=15 mod17`. Its positive solutions are `t=t_h+17u`, `u>=0`,
giving (3). Iteration of (5) gives (4). The congruence
`81=64 mod17` ensures the latter expression is integral. QED.

The first six least positive inputs are

| `h` | Least input | Least endpoint |
|---|---:|---:|
| 1 | 911 | 1154 |
| 2 | 13007 | 20837 |
| 3 | 3330767 | 6752423 |
| 4 | 399692495 | 1025524820 |
| 5 | 15348191951 | 49840506434 |
| 6 | 218285396687 | 897129115877 |

There is no positive integer with infinitely many repetitions, because
`17x+65` is a fixed positive integer. This observation supplies no
useful descent by itself: the number of expanding repeats is unbounded
as the starting value varies.

For a source already in (3), the next repetition occurs precisely when

\[
t_h+17u\equiv0\pmod{64}.
\tag{6}
\]

There is exactly one continuing residue `u mod64`. The other 63
residues split according to
`v_2(t_h+17u)=j`, `j=0,...,5`, into respectively
`32,16,8,4,2,1` exit classes. Thus the nested search has explicit
leftovers at every depth. These are exact CRT statements, not
independence or mixing assumptions.

More explicitly, the continuing parameters are

\[
u=a_h+64v,\qquad
a_h=\frac{64t_{h+1}-t_h}{17},\qquad
(a_0,a_1,a_2,a_3)=(33,7,30,56),
\tag{6a}
\]

with period four, and `x_h(a_h+64v)=x_(h+1)(v)` exactly.

## 3. Exact inverse words and smaller members of S

Write `E(z)=2z` and `O(z)=(2z-1)/3`. An inverse word is written in
the order it is applied starting from a known later point. `O` must
be integral; it then supplies an odd positive predecessor. `E`
supplies an even predecessor. Reversing the inverse word gives the
forward parity word from the constructed start to that later point.

For a word with `b` total steps and `a` occurrences of `O`, its affine
form is

\[
y=\frac{2^b z-c}{3^a},\qquad c\ge0.
\tag{7}
\]

Starting from a positive integer `z`, if the final expression is an integer,
all preceding inverse divisions are integral. Indeed an uncancelled
factor of three in a denominator cannot disappear under either
`E` or `O`: their multiplication factors have numerator two, and
subtracting an integer cannot remove the nonintegral 3-adic valuation.
All inverse predecessors are then positive. For the explicit families
below the checker uses the stronger, transparent coefficientwise
verification at every step.

The automatic smaller predecessor `(2x-1)/3` of an `x in S` is not
in `S`: its possible residues modulo 27 are `4,13,22`. It is not a
certificate for the requested goal.

One useful baseline is the inverse word `OEO`. It gives
`y=(8x-7)/9`, and `y in S` precisely when `x=236 mod243`, or
`k=(x-20)/27=8 mod9`. That word merges at `x` itself and does not use
the expanding return. Its derivation is also being pursued in the
separate inverse-merger direction.

### Theorem 2. Five explicit expanding-endpoint merger families

In the table below let `k=(x-20)/27`. Assume `x in S`, that its
initial word includes `(111100)^h` for the indicated `h`, and that
`k=r mod19683`. Then

\[
\boxed{y=\frac{16384x-c}{19683}\in S,\qquad 0<y<x,}
\tag{8}
\]

and the displayed inverse word takes `F^h(x)` to `y`. Therefore their
forward orbits merge, providing a valid smaller-`S` certificate on
each full infinite cylinder.

| `h` | `r` | `c` | Inverse word from `F^h(x)` |
|---:|---:|---:|---|
| 1 | 7594 | 38051 | `OEOOOEEEEOOEOEOOOOOO` |
| 1 | 7767 | 40211 | `OEOOOEEEEOOEOOOEOOOO` |
| 1 | 11669 | 39779 | `OEOOOEEOEEEOEOOOOOOO` |
| 1 | 18435 | 25955 | `OEOOEEEEOEOOEOOOOOOO` |
| 2 | 10285 | 22499 | `OEOOOEEEEOOEOEEOOEOOOOOOOO` |

**Proof.** Composing each displayed inverse word with the exact affine
formula for `F^h` gives (8), as ordinary rational algebra. The
congruence `k=r mod19683` is exactly the displayed family's condition
that this expression lie in `20 mod27`. Its modulus also enforces
integrality. The input repeat cylinder supplies the actual integer
endpoint `F^h(x)`. The inverse-word integrality argument above now
proves actualness of all steps. Since `x>=20`, every listed numerator
is positive; since `16384<19683` and `c>0`, it is smaller than `x`.
QED.

For example, the first family has the complete CRT form

\[
\begin{split}
x&=15616847+34012224v,\\
F(x)&=19765073+43046721v,\\
y&=12999359+28311552v,\qquad v\ge0.
\end{split}
\tag{9}
\]

At every `O` in the 20-step inverse word, its incoming constant is
`2 mod3` and its incoming slope is `0 mod3`. Thus the family is
verified coefficientwise for every `v`, not inferred from a finite
trajectory sample. The inverse word has affine expression
`(1048576z-4147091)/1594323`.

The four `h=1` families continue to apply when the input has more
repetitions. The `h=2` family requires the second repeat and similarly
persists at larger depths. None of these five families is asserted to
cover all expanding starts.

## 4. A finite inverse search that keeps the unused ternary classes

The exact endpoint progression in (4) has the form

\[
z=z_h+3^{4h+3}u.
\tag{10}
\]

Maintain a current progression `B+A v`, together with the exact
residue class of the original `u` that it represents. An `E` step
doubles both coefficients. For `O`:

* if `3|A`, it is valid for the whole progression exactly when
  `B=2 mod3`, after which the coefficients become `(2B-1)/3,2A/3`;
* if `3` does not divide `A`, exactly one residue `v=v_0 mod3`
  allows the division. Substitute it, update the original parameter
  cylinder, and retain that class explicitly.

Testing `B+A v=20 mod27` at a candidate endpoint similarly gives
either no class, the entire class, or one explicit refinement. No
discarded residue is counted as solved.

The experiments fix an additional ternary depth `D` and enumerate
all inverse words with at most `4h+D` occurrences of `O` that can
have coefficient at most one when expressed as a function of the
original `x`. A strict coefficient decrease requires

\[
e\le2h+\lfloor D\log_2 3\rfloor-D
\tag{11}
\]

occurrences of `E`; this follows by maximizing the allowed number of
odd inversions in `2^(a+e-6h)3^(4h-a)<1`. Equality of the coefficient
can occur only at `a=4h,e=2h`, which is also included. Integer powers
compute (11), without floating logarithms.

The search records a whole refined cylinder only when its affine
expression satisfies `0<y<x` for **every** member, including its
least positive input. It does not count a merger that needs an
unstated size exception. Coverage is represented as an exact subset
of the source parameters `k mod3^D`; within a fixed repeated-word
cylinder this reparameterization is invertible modulo `3^D`.

The current exhaustive finite counts are:

| `D` | Total classes | `h=0` | `h=1` | `h=2` | `h=3` | `h=4,5,6` (each) |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 729 | 154 | 154 | 154 | 154 | 154 |
| 8 | 6561 | 1541 | 1541 | 1541 | 1541 | 1541 |
| 10 | 59049 | 14425 | 14439 | 14442 | 14442 | 14442 |
| 12 | 531441 | 134532 | 134954 | 135052 | 135054 | 135054 |

Here `h=0` is the corresponding direct-predecessor search on `S`.
The deeper expansions provide a few additional classes at these
specified budgets. The plateau in the last columns is **not** a
theorem for larger `h`, and the uncovered classes are not claimed to
have no other merger. Longer inverse words, different endpoints,
forward descents, and smaller-member mergers elsewhere remain open.

### A common unresolved family for all present constructions

The source class `k=0 mod19683` avoids all five families in Theorem 2,
the `OEO` family, and the direct inverse-`F` class `k=42 mod81`.
It also avoids the full one-run family in the companion arithmetic
note, not merely a finite truncation of that family. Indeed write

\[
x=20+531441t,\qquad t\ge0.
\]

Then

\[
4x+1=81(1+26244t),\qquad
v_3(4x+1)=4,\qquad (4x+1)/81\equiv1\pmod9.
\tag{12}
\]

The one-run criterion at valuation four instead requires this unit to
be four modulo nine. Thus every member of (12) is outside that entire
proved relative-density-`1/6` union. The two-arm merger in the global
note has `k=4 mod48`, hence even `x`; every expanding start for
`h>=1` is odd, so it is outside that family too. One can also see
the incompatibility directly: `k=0 mod19683` gives `k=0 mod3`,
whereas `k=4 mod48` gives `k=1 mod3`.

For every `h>=1`, CRT gives exactly one class of `t mod64^h` for
which (12) also has `(111100)^h` as its initial word. That class
contains infinitely many positive sources. It lies outside all the
listed constructions, including the infinite one-run family. This is
a precise unresolved part of the present reduction rules, not an
actual nonconvergence example or an impossibility result for the
strategy. A different merger or a later forward descent may handle it.

## 5. Verification and remaining task

`verify_expanding_returns.py` reproduces (1)--(11), the residue
itinerary, all repeat cylinders, the 64-lift exit classification,
coefficientwise validity of the five merger families, and the finite
coverage table. Its receipt distinguishes uniform algebraic claims
from bounded search evidence and binds the note and checker.

The next positive task is a merger construction that covers the
remaining residue classes uniformly as repetition depth and ternary
depth grow, or a decreasing induction on a measure that handles the
exit classes. A smaller predecessor outside `S`, a finite coverage
ratio, or the fact that each fixed input eventually leaves this one
expanding word does not establish that induction.

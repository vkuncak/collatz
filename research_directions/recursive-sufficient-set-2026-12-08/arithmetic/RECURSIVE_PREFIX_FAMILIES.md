# Recursive smaller-ancestor families at every ternary depth

Date: 8 December 2026. New ordinary proofs for the next checkpoint.
This note develops the candidate preserved in the frozen
`research_directions/sufficient-set-residuals-2026-12-08/FOLLOWUP_NOTE.md`.
It is not part of that checkpoint or its report. Universal smaller-source
coverage and the Collatz conjecture remain open.

The recursive idea came from the dynamics direction; the arithmetic
direction supplied the exact linear length estimate and the proofs below.
Finite controls are separate from these uniform arguments.

Use the shortcut map and sufficient set

\[
T(n)=\begin{cases}n/2,&n\text{ even},\\(3n+1)/2,&n\text{ odd},\end{cases}
\qquad S=\{n\in\mathbb Z_{>0}:n\equiv20\pmod{27}\}.
\]

Write inverse operations in application order as

\[
E(z)=2z,\qquad O(z)=(2z-1)/3.
\tag{1}
\]

An integral `O` requires input two modulo three and has a positive
odd output. An `E` has an even output. Thus a positive integral inverse
word reverses to an actual forward path, replacing `O,E` by `1,0`.
A path `T^d(y)=x` with `0<y<x` and `y in S` is a smaller-`S`
merger certificate. Its meeting point is the original `x` at time zero
on that orbit; it need not be a forward descent of `x`.

## 1. A prefix with an exact source progression

Fix an integer `N>=3` and put `k=N-3`. Here `N` specifies the
neighborhood `x=20 mod3^N`; it is not required to equal `v_3(x-20)`.
Start with `P_0=EE`, `Z_0=80`, and `D_0=2`. Recursively for
`i=0,...,k-1`, choose `v_i` by the following table and append
`O E^(v_i)`:

| `Z_i mod81` | `O(Z_i) mod27` | `v_i` |
|---|---|---|
| 80 | 26 | 0 |
| 53 | 8 | 6 |
| 26 | 17 | 12 |

In formulas,

\[
P_{i+1}=P_i O E^{v_i},\quad
Z_{i+1}=2^{v_i}(2Z_i-1)/3,\quad
D_{i+1}=D_i+1+v_i.
\tag{2}
\]

Denote the final prefix by `P_N=P_k`, and put `D=D_k`, `Z=Z_k`.

### Lemma 1. Uniform actualness of the recursive prefix

The recursion is defined for every `N>=3`. Its final prefix has `k`
odd inversions and total length at most `2+13k`. For an integer
`U=(Z+1)/27>=1`, it satisfies on the whole nonnegative progression

\[
\boxed{P_N(20+3^N s)=27(U+2^D s)-1,\qquad s\ge0.}
\tag{3}
\]

Every intermediate inverse step in (3) is positive and integral, with
its exact reversed forward parity.

**Proof.** Initially `Z_0=26 mod27`. The three table rows are all
its possible residues modulo 81. Their odd inverse residues are
26, 8, 17 modulo 27, respectively. Since `2^6=10 mod27` and
`2^12=19 mod27`, the selected even inversions return every row to
26 modulo 27. Each odd inverse is integral and positive; all even
inverses preserve positivity. Thus `Z_i>0` and `Z_i=26 mod27`
hold inductively. Each stage adds one odd inverse and at most thirteen
steps, giving the counts.

For completeness, the actualness assertion keeps the source parameter.
After stage `i`, its value is exactly

\[
Z_i+2^{D_i}3^{N-i}s.
\tag{4}
\]

Before the next odd inverse the added term is divisible by three, so
the base input's residue two modulo three is preserved. After that
odd inverse it is `2^(D_i+1)3^(N-i-1)s`; the prescribed even
inverses give (4) at the next stage. Throughout `i<=k=N-3`, these
are nonnegative integer perturbations of the positive base states.
At `i=k`, equation (4) is (3). Every inverse `E` creates an even
state and every integral inverse `O` creates an odd state, which proves
the reversed forward parities. QED.

Every such prefix also has the exact affine form

\[
P_N(x)=\frac{2^D x-C}{3^k},\qquad C\in\mathbb Z_{\ge0}.
\tag{5}
\]

Indeed an `E` multiplies `C` by two, and an `O` at current odd
count `i` replaces it by `2C+3^i`. The initial `EE` has `C=0`.
The sign of `C` will retain the additive term in the size comparison.

## 2. The smaller-ancestor theorem

For the chosen prefix define the sufficient run budget

\[
r_0(N)=\max(3,2D-3k).
\tag{6}
\]

This is a convenient sufficient bound; it is not asserted to be the
smallest run that can work at this prefix or at any particular input.

### Theorem 2. An explicit family at every ternary depth

Let `N>=3`, let `P_N,D,k,U` be as above, and let `r>=r_0(N)`
be an integer. Suppose nonnegative integral `s` and positive integral
`w` satisfy

\[
\boxed{U+2^D s=3^{r-2}w,\qquad 2^r w\equiv7\pmod9.}
\tag{7}
\]

Then the input and target

\[
x=20+3^N s,\qquad y=3\,2^r w-1
\tag{8}
\]

are members of `S`, satisfy `0<y<x`, and obey

\[
\boxed{T^{D+r}(y)=x.}
\tag{9}
\]

The inverse word is exactly `P_N O^r`, with `k+r` odd inversions.

**Proof.** Lemma 1 gives the actual prefix and
`P_N(x)=3^(r+1)w-1`. The next inverse states are

\[
O^j(P_N(x))=2^j3^{r+1-j}w-1,
\qquad 0\le j\le r.
\tag{10}
\]

They are positive integers, and every input to an additional `O`
is two modulo three. The last state is `y`. Since `y+1=3*2^r w`,
the second condition in (7) is exactly its membership in `S`.
Reversal gives (9) with every parity actual.

Using (5), the complete affine expression is

\[
y=\frac{2^{D+r}x-
       \left(2^r C+3^k(3^r-2^r)\right)}{3^{k+r}}.
\tag{11}
\]

The subtracted constant is positive because `C>=0` and `r>=1`.
The budget `r>=2D-3k` implies `2(D+r)<=3(k+r)`, and hence

\[
2^{2(D+r)}\le8^{k+r}<9^{k+r}=3^{2(k+r)}.
\tag{12}
\]

Here `k+r>0`. Thus the slope in (11) is strictly less than one.
Together with (10) and the retained offset this proves `0<y<x`.
QED.

### Corollary 2.1. Linear length on a selected family at every N

The choice

\[
r_*(N)=4+23(N-3)=4+23k
\tag{13}
\]

always satisfies (6). Its certificates have

\[
\boxed{D+r_*\le6+36(N-3),\qquad
       k+r_*=4+24(N-3).}
\tag{14}
\]

**Proof.** Lemma 1 gives `2D-3k<=4+23k`, while (13) is at
least four. Substituting `D<=2+13k` proves (14). QED.

These are length bounds on the exact classes in (7), not on a
certificate for every source in the neighborhood. Larger eligible
`r` are also allowed, without the particular bound (14).

## 3. Complete class description and precise limits

For fixed `N,r` in Theorem 2, (7) is equivalent to the single class

\[
\boxed{s\equiv s_{N,r}:=
 (7\,3^{r-2}2^{-r}-U)2^{-D}\pmod{3^r}.}
\tag{15}
\]

The inverse powers are taken in the indicated finite ring. Equivalently,
choose the unit `beta=7*2^(-r) mod9` and impose
`U+2^D s=3^(r-2) beta mod3^r`. Therefore the valuation is exactly
`v_3(U+2^D s)=r-2`, and the required normalized unit is retained.
The unique least representative `0<=s_(N,r)<3^r` gives

\[
\begin{split}
x&=x_{N,r}+3^{N+r}v,\\
y&=y_{N,r}+27\,2^{D+r}v,\qquad v\ge0,
\end{split}
\tag{16}
\]

where `x_(N,r)=20+3^N s_(N,r)` and `y_(N,r)` is given by (8).
The corresponding `w` is positive automatically, because `U>=1`
and `s>=0`. Thus each class is nonempty and infinite.

For a general `s>=0`, let

\[
b=v_3(U+2^D s),\qquad u=(U+2^D s)/3^b.
\]

Membership in the union of this prefix's proved classes is exactly

\[
\boxed{b+2\ge r_0(N),\qquad 2^{b+2}u\equiv7\pmod9.}
\tag{17}
\]

For fixed `N`, the classes with different eligible `r` are disjoint.
The unused classes have insufficient `b`, or a different normalized
unit. There are always infinite leftovers even when every eligible
`r` is allowed: choose either of the two residues `sigma mod3`
with `U+2^D sigma` nonzero modulo three. Then `s=sigma mod3`
has `b=0`, so it fails (17), since `r_0(N)>=3`. This is a leftover
for that fixed prefix. It is not an exclusion by every other prefix,
other merger rules, or the union over all `N`.

Classes at distinct `N` need not be disjoint. At `N=3`, one has
`P_N=EE`, `D=2`, `U=3`, `r_0=4`. The choice `r=4` gives

\[
x=1154+2187v,\qquad y=911+1728v.
\tag{18}
\]

At `N=4`, the prefix is `EEO`, with `D=3`, `U=2` and `r_0=3`.
The choice `r=3` gives precisely the same full inverse word `EEOOOO`
and the same progression (18). Its forward word is `111100`, so this
case recovers the already known inverse expanding-return rule.

The size requirement cannot simply be omitted. At `N=3`, the
inadmissible choice `r=3` has the actual same-set class `s=21 mod27`.
Its first source and target are

\[
x=587,\qquad y=695>x,
\tag{19}
\]

with inverse word `EEOOO` and actual forward word `11100`.
The membership condition and all guards alone do not imply descent.

## 4. Every expanding depth and every specified finite binary prefix

The exact shortcut word `111100` is equivalent to `x=15 mod64`,
and has map

\[
F(x)=(81x+65)/64,
\qquad 17F(x)+65=(81/64)(17x+65).
\tag{20}
\]

For example writing `x=64v+15` gives intermediate states
`96v+23,144v+35,216v+53,324v+80,162v+40,81v+20`, with precisely
those six input parities. The final integrality condition in (20)
conversely forces `x=15 mod64`. Since 81 is odd, induction shows
that the first `6h` parities are `(111100)^h` exactly when

\[
64^h\mid17x+65.
\tag{21}
\]

This means at least `h` initial repetitions, with no claim about the
next six bits.

### Corollary 4.1. Uniform intersection at every expanding depth

For every `N>=3`, every eligible `r`, and every `h>=1`, one infinite
source progression modulo `3^(N+r)64^h` satisfies Theorem 2 and
(21).

**Proof.** In the parameter `s`, (21) is

\[
s\equiv-405(17\,3^N)^{-1}\pmod{64^h}.
\tag{22}
\]

Its modulus is coprime to that in (15). CRT therefore gives one
nonempty nonnegative parameter progression, with all its inverse
guards, strict size and forward repetition guards already proved.
QED.

There is a slightly stronger exact interface. Any fixed finite parity
word `W` of length `l` and odd count `o` has affine expression
`(3^o x+B_W)/2^l`, and its actual source cylinder is one residue
modulo `2^l`. To see actualness, the last expression's integrality
forces its first parity, since `B_W mod2` is that parity. Applying
the first step reduces to the shorter word, proving all remaining
guards inductively. Thus CRT intersects (16) with **any** specified
finite word `W` in one infinite progression modulo `3^(N+r)2^l`.
This is a statement about varying sources, not a freedom to change
the trajectory of one already fixed integer.

### Corollary 4.2. A selected class inside the previous common remainder

Fix `N>=13`, an eligible `r`, and `h>=1`. The sources from Theorem 2
with additional exact initial word

\[
W=(111100)^h0000011
\tag{23}
\]

form one nonempty progression modulo `3^(N+r)2^(6h+7)`.
They lie in the previous checkpoint's common remainder, have exactly
`h` initial expanding returns, and now have the direct smaller-`S`
ancestor in (8). For `h>=15`, every positive-time value through
time `6h+7` on their own forward orbit is nevertheless greater than
the original `x`.

**Proof.** The preceding cylinder argument supplies the progression.
Its source is `20 mod3^13`, and its six-bit exit `000001` differs
from `111100`, proving the exact initial repetition count. These are
the common-remainder conditions stated in the frozen dynamics note.
For clarity, their finite no-descent property follows directly here.
Equation (20) gives `F^h(x)>(81/64)^h x`, and

\[
3^{60}>2^{95}\quad\Longrightarrow\quad
(81/64)^{15}>32.
\tag{24}
\]

Within each `111100` block the four odd steps increase. The final
two halvings finish above that block's starting value, so every
positive-time state in the repeated stretch is above the original
`x`. For `h>=15` the next five halvings are still at least
`F^h(x)/32>x`, and the two following odd steps increase. The claim
stops at the stated finite time. The smaller ancestor is supplied
independently by Theorem 2. QED.

This coexistence is relevant to the merger induction: no forward
descent on a long specified prefix does not preclude a smaller-source
merger at the original input. For fixed `N,r`, the direct ancestor
word here has length `D+r` independent of `h`. If the meeting point
is moved to `F^h(x)`, the smaller source's arm becomes `D+r+6h`,
so this does not evade the previous lower bound on post-exit merger
lengths.

## 5. Verification and remaining obligation

The accompanying checker verifies the recursive residue table and
affine constants, selected whole source progressions, the exact
integer size budgets, both boundary examples, distinct-`N` overlap,
fixed-`N` leftover units, and CRT intersections. It uses reversed
forward words to cross-check the inverse construction. Its finite
controls do not replace the proofs above, and it makes no exhaustive
coverage claim.

The results prove selected families at every ternary depth and every
finite expanding depth. They cover a specified refinement of the
previous common remainder, including cases with a long initial
no-descent prefix. They do not cover all inputs in that remainder,
all neighborhoods of 20, all exits, or all of `S`. A proof that
every remaining source meets a smaller member of `S`, reaches one,
or satisfies another valid induction certificate is still missing.

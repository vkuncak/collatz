# Exact generator levels and a quantitative obstruction to index search

This note continues the rational coverage formulation in
[`../../rational_bridge/conjugacy/NOTE.md`](../../rational_bridge/conjugacy/NOTE.md).
It proves finite structural and counting results without assuming the
positive integer Collatz conjecture. The generator and its conjugacy are
classical in origin; no literature-priority claim is made here.

The main additional results are:

1. The generator index's first-hit depth is known exactly from its size and
   residue modulo three. Every fixed depth has an explicit complete index
   interval and parity-word parametrization.
2. Once an inverse construction acquires a denominator, it can never return
   to an integer. This gives both an exact congruence description of integral
   words and a sound pruning rule.
3. A completely checked eight-step residue table bounds the number of
   integer outputs obtainable below an index cutoff `B` by

   \[
   O\!\left(B^{\delta}\right),\qquad
   \delta=\frac{\log_2 26}{8}<1.
   \]

   Consequently an index cutoff `B=X^alpha` cannot cover all integers up to
   `X` for large `X` when `alpha<8/log_2(26)`. This is an obstruction to a
   proposed search budget, not evidence for a nonterminating trajectory.

## 1. The exact depth and complete finite levels

Use the shortcut map on odd-denominator rationals, with parity given by
the numerator in an odd-denominator representation. Let

\[
\mathcal B=\{b\in\mathbb Z_{>0}:3\nmid b\},
\qquad
G(1)=1,
\]

and, for `b>1`,

\[
H(b)=
\begin{cases}b/2,&b\text{ even},\\(b+3)/2,&b\text{ odd},\end{cases}
\qquad
G(b)=
\begin{cases}2G(H(b)),&b\text{ even},\\
(2G(H(b))-1)/3,&b\text{ odd}.
\end{cases}
\]

The arguments strictly decrease and remain in `B`. The two rational
constructors have the indicated parity and return their child under `C`.
Let `h(b)` be the first `H`-hit of index one, counting `h(1)=0`.

### Theorem 1: exact depth

For every `b` in `B`,

\[
\boxed{h(b)=\min\{h\ge0:2^h\ge b,\quad 2^h\equiv b\pmod3\}.}
\tag{1}
\]

In particular, it is `ceil(log_2 b)` or that integer plus one. This does
not require computing a Collatz orbit or evaluating `G(b)`.

**Proof.** Temporarily extend `H` at one by the same odd formula, so that
one and two form a cycle. If the first `h` index parities are
`epsilon_0,...,epsilon_(h-1)`, then

\[
2^h H^h(b)=b+3P_h,
\qquad
P_h=\sum_{j<h}\epsilon_j2^j,
\qquad 0\le P_h<2^h.
\tag{2}
\]

Thus `H^h(b)=1` implies both conditions in (1). Conversely, if those
conditions hold and `h>=1`, (2) gives `0<H^h(b)<4`; the iterate is not
divisible by three and is congruent to one modulo three, so it is one.
The case `h=0` is immediate. Taking the first such time proves (1).
Powers of two alternate between the two nonzero residues modulo three,
giving the stated one-bit uncertainty. QED.

### Corollary 2: every fixed level is explicit

The levels at depths zero and one are `{1}` and `{2}`. For every `h>=2`,

\[
\boxed{\{b:h(b)=h\}
=\{2^h-3P:0\le P<2^{h-2}\}.}
\tag{3}
\]

There are exactly `2^(h-2)` indices at this level. Their first `h` parity
words consist of every possible length-`h-2` binary prefix followed by
`00`.

**Proof.** The preceding possible time of the required parity is `h-2`.
Thus first depth `h` is equivalent to

\[
2^{h-2}<b\le2^h,\qquad b\equiv2^h\pmod3.
\]

Substitute `b=2^h-3P` and use (2). The strict lower endpoint gives
`P<2^(h-2)`, so its last two chronological bits are zero. QED.

These depths are also the **first** times at which the rational values
`G(b)` reach one. Indeed, at index depth at least two the last indices are
`4,2,1`, with values `4,2,1`. An earlier rational visit to one could only
continue around `1,2`, and could not subsequently visit four. The two
small depths are direct. Consequently two different indices cannot have
the same output: equal outputs have the same first-hit time and the same
parity word, which recovers the same `P` and then the same `b` in (3).

This gives an exact quantitative distinction between **index magnitude**
and **output stopping depth**:

\[
2^{h-2}<b\le2^h\quad(h\ge2).
\tag{4}
\]

Searching indices in increasing order is therefore exponential in the
depth being covered. Equation (4) makes no bound on that depth in terms
of the magnitude of an arbitrary positive integer output.

## 2. Complete arithmetic tests and hereditary integrality

Let `w` be a chronological word of length `k`, with `s` odd bits at
positions `d_0<...<d_(s-1)`. Its affine offset is

\[
B_w=\sum_{i=0}^{s-1}2^{d_i}3^{s-1-i},
\qquad C^k(n)=\frac{3^s n+B_w}{2^k}.
\]

For a level-`h` generator word, the endpoint is one, so

\[
\boxed{G(2^h-3P)=\frac{2^h-B_w}{3^s}.}
\tag{5}
\]

This gives complete, finite arithmetic criteria:

\[
G(b)>0\iff B_w<2^h,
\qquad
G(b)\in\mathbb Z\iff B_w\equiv2^h\pmod{3^s}.
\tag{6}
\]

At fixed depth no limiting series or conjectural trajectory behavior is
involved. More importantly, integrality admits the following local rule.

### Lemma 3: a lost denominator cannot be recovered

Write an output in reduced form `y=a/3^m`. If `m>0`, then `3` does not
divide `a`, and the inverse constructors satisfy

\[
2y=\frac{2a}{3^m},
\qquad
\frac{2y-1}{3}=\frac{2a-3^m}{3^{m+1}}.
\]

Their reduced denominator exponents are respectively `m` and `m+1`.
Indeed, the two displayed numerators are nonzero modulo three. If `m=0`,
the even constructor stays integral, while the odd constructor is
integral exactly when `a=2 (mod 3)`; otherwise its reduced denominator
exponent is one.

Thus every subtree below a nonintegral output can be discarded when
searching for integer outputs. An integer child has exactly the arithmetic
predecessor rule

\[
y\longmapsto2y,
\qquad
y\longmapsto\frac{2y-1}{3}\quad\text{only if }y\equiv2\pmod3.
\tag{7}
\]

Every integer output of `G` is automatically positive. Its actual integer
orbit reaches one, whereas nonpositive integers remain nonpositive under
`C`. This removes positivity as an additional test on the integral part
of (6). It does not make all rational outputs positive.

### Corollary 3a: exact size/depth relation on the integer part

For every integral output `G(b)`,

\[
\boxed{h(b)=\lceil\log_2 b\rceil.}
\tag{7a}
\]

For `h>=3`, the stronger index restriction is

\[
\boxed{b>5\cdot2^{h-3}.}
\tag{7b}
\]

**Proof.** A positive integer orbit up to its first visit to one has the
final states `8,4,2,1` whenever its length is at least three. The integer
predecessor of four is eight; its other rational predecessor is `7/3`.
Thus the last three parity bits are zero, so `P<2^(h-3)` in (3).
Consequently `b=2^h-3P>5*2^(h-3)>2^(h-1)`. Together with `b<=2^h`,
this proves (7a). The smaller depths have indices `1,2,4` directly. QED.

In particular, the extra-depth alternative in Theorem 1 certifies
nonintegrality. It can be rejected before evaluating the rational output.

### A quantitative index/output comparison

For a positive integer output `n=G(b)` of first-hit depth `h>=2`, let `s`
count its odd inputs before the first one. These odd inputs are at least
three. Multiplication of the actual step ratios gives

\[
3^s\le\frac{2^h}{n}
=\prod_{\text{odd inputs }x_i}\left(3+\frac1{x_i}\right)
\le\left(\frac{10}{3}\right)^s.
\]

Together with (4), this proves

\[
\boxed{\frac{3^s}{4}<\frac bn\le\left(\frac{10}{3}\right)^s.}
\tag{8}
\]

The index/output ratio can therefore be exponentially large in the
number of odd steps. This is separate from a bound on how many integral
outputs an index interval contains.

## 3. Exact finite residue tables for integral inverse words

For a positive integer target `y`, let `F_r(y)` count length-`r` inverse
words whose resulting starting values are integers. These values are
positive, by (7), and different words give different starting values,
because forward iteration has a unique parity word. Intermediate
nonintegrality cannot disappear, by Lemma 3.

The exact recurrence is

\[
F_0(y)=1,
\qquad
F_{r+1}(y)=F_r(2y)
+\mathbf1_{y\equiv2\ (3)}F_r\left(\frac{2y-1}{3}\right).
\tag{9}
\]

Induction shows that `F_r` depends only on `y mod 3^r`. Its complete
finite table is therefore sufficient to bound every positive target,
including targets arbitrarily larger than the table modulus.

There is an independent arithmetic construction of the same table.
Inverting a chronological length-`r` word `w` at endpoint `y` gives

\[
n=\frac{2^r y-B_w}{3^{s(w)}}.
\]

The exact integrality criterion is the single congruence

\[
\boxed{y\equiv B_w(2^r)^{-1}\pmod{3^{s(w)}}.}
\tag{10}
\]

When `s(w)=0`, the modulus is one. Necessity is immediate; sufficiency
also gives integral intermediate states by Lemma 3 and then positive
states by (7). The rational inverse constructors ensure the parity guards
automatically. Thus (10) is a complete description, not a necessary test
with missing admissibility conditions.

### Theorem 4: exact mean and finite block maximum

Over a complete residue system modulo `3^r`,

\[
\boxed{\sum_{y\bmod3^r}F_r(y)=4^r.}
\tag{11}
\]

Indeed, a word with `s` odd bits contributes to exactly `3^(r-s)`
residues in (10), and summing over the words gives
`sum_s binom(r,s)3^(r-s)=4^r`. In particular, the exact mean is `(4/3)^r`.
This is a finite residue average; it is not an assertion about the
frequency of any trajectory behavior among positive integers.

Let `M_r=max_y F_r(y)`. The complete exact tables through `r=8` give:

| `r` | Table modulus | `M_r` | Least maximizing residue |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 |
| 1 | 3 | 2 | 2 |
| 2 | 9 | 3 | 8 |
| 3 | 27 | 5 | 26 |
| 4 | 81 | 7 | 80 |
| 5 | 243 | 10 | 20 |
| 6 | 729 | 14 | 182 |
| 7 | 2187 | 20 | 182 |
| 8 | 6561 | 26 | 1367 |

The code constructs each table once using (9) and independently using
(10), compares every entry, and checks (11). The full eight-step table
is saved in `residue_certificate.json`. These exhaustive finite checks
establish the particular constant `M_8=26`; the reduction to finitely
many residues is the preceding proof.

Even without that table, `M_2<=3` has a short direct proof. If `y=0
(mod 3)`, only doubling is possible at either step. If `y=1 (mod 3)`,
the first step must double and the second has at most two choices. If
`y=2 (mod 3)`, its doubling child has only one next choice and its odd
child has at most two. Thus at most three of the four length-two words
are integral.

Block decomposition gives the unconditional submultiplicative bound

\[
M_{r+s}\le M_rM_s,
\qquad
F_{8q+r}(y)\le26^qM_r\quad(0\le r<8).
\tag{12}
\]

For the generator, the number of integer outputs at depth `h>=2` is
**exactly** `F_(h-2)(4)`: the last two steps are `4,2,1`, and every
integral inverse word from four corresponds to a unique index at that
level. The table maximum in (12) supplies a uniform upper bound, not an
estimate of that level's actual count.

## 4. A rigorous limit on a proposed index cutoff

Let

\[
I(B)=\#\{b\in\mathcal B:b\le B,\ G(b)\in\mathbb Z\},\qquad B\ge1.
\]

Injectivity makes this also the number of distinct integer outputs
obtained by exhaustively checking those indices, regardless of their
output magnitudes. Put `K=ceil(log_2 B)`, and write `K=8q+r`, with
`0<=r<8`. Define `S_r=sum_(j=0)^(r-1) M_j`, with `S_0=0`. From (1),
all these indices have depth at most `K+1`; (12) therefore gives the
fully explicit integer bound

\[
\boxed{I(B)\le U(B):=
2+62\frac{26^q-1}{25}+26^qS_r.}
\tag{13}
\]

Here `sum_(j=0)^7 M_j=62`. The two initial indices are intentionally
overcounted when `B=1`; an upper bound is all that is required. Likewise
some indices in the last included depth may exceed `B`.

A convenient simpler consequence is

\[
\boxed{I(B)<6B^{\delta},\qquad \delta=\log_2(26)/8.}
\tag{14}
\]

For completeness, the eight exact finite comparisons

\[
(25S_r+62)^8<75^8\,26^r\qquad(0\le r<8)
\]

give `U(B)<3*26^(K/8)`. Since `K<log_2(B)+1` and `26^(1/8)<2`,
(14) follows. No numerical logarithmic comparison is needed by the
checker or by the finite certificate.

### Consequence for coverage plans

For a positive integer `X`, if all positive integers at most `X` have
appeared among the indices at most `B`, necessarily

\[
X\le I(B)\le U(B)<6B^{\delta}.
\tag{15}
\]

Hence any proposed uniform cutoff of the form `B<=c X^alpha`, with
fixed `c` and `alpha<1/delta=8/log_2(26)`, fails for all sufficiently
large `X`. This statement is unconditional: at least one integer in the
target interval is absent from that finite image. If it eventually
occurs in the image, its unique index exceeds the proposed budget.
Its absence from a finite search does not decide whether it occurs later.

The simpler two-step argument already gives the weaker exponent
threshold `log_3(4)`. The small residue table improves that particular
obstruction; it does not prove that any polynomial index cutoff is
sufficient, and it does not exclude more targeted arithmetic inversion
that avoids enumerating every intervening index.

### Separate one-level improvement from the mandatory integer tail

The coarse bound (13) remains valid using only Theorem 1. Corollary 3a
allows the last included depth to be reduced from `K+1` to `K` for integer
outputs. Put `L=max(K-1,0)=8q'+r'`, with `0<=r'<8`. The sharper bound is

\[
\boxed{I(B)\le V(B):=
2+62\frac{26^{q'}-1}{25}+26^{q'}S_{r'}\le U(B).}
\tag{16}
\]

The same eight finite comparisons used above give
`V(B)<3*26^(L/8)`. Since `L<=log_2 B`, this also improves the convenient
constant in (14):

\[
\boxed{I(B)<3B^{\delta}.}
\tag{17}
\]

The exponent threshold is unchanged. The checker verifies both (13) and
(16) on every index cutoff in its stated finite range.

## 5. What this proves, and the remaining coverage gap

The exact level formula makes every bounded-depth obligation finite and
explicit. The congruence criterion identifies precisely which words give
integer outputs, and hereditary integrality permits sound pruning of
entire rational subtrees. The count bound rules out an overly small
exhaustive index budget even before attempting to prove its coverage.

None of these statements proves that every requested positive integer
has an index. They characterize and count certified integer outputs;
they provide no independently total bound on the index needed for an
arbitrary requested output. That remains the image-coverage obligation.

## 6. Reproduction and verification scope

Run from the repository root:

```sh
python collatz_ordinal/coverage_continuation/generator/check_generator.py
```

The checker writes only this directory. It uses exact Python integers
and `fractions.Fraction`. It compares the two residue-table constructions
through length eight, directly enumerates rational inverse words for
small target controls, verifies complete generator levels through depth
fourteen by elementary rational forward replay, and checks the exact
depth formula and cutoff bound for all admissible indices through
`2^14`. `receipt.json` records the counts, complete table maxima, and
content hashes. These finite checks accompany the proofs; they do not
replace the universal arguments or assert a new Lean formalization.

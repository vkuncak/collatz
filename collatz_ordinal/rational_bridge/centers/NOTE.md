# Rational centers: exact shadowing, descent transfer, and exit transitions

Date: 6 December 2026. This is a self-contained proof note extending the
finite-prefix interpretation of the repository's pattern certificates.
It makes no literature-priority claim and supplies no proof of universal
Collatz convergence. Statements labeled as theorems below follow from the
given elementary arguments; the remaining global obligation is stated at
the end.

## 1. The rational extension

Let `R=Z_(2)` be the rationals with odd denominator. If `x=p/q` with `q`
odd, its parity is `p mod 2`, independently of the chosen odd-denominator
representation. Define

\[
 T(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.\end{cases}
\]

Both branches preserve `R`. On positive integers this is the shortcut
Collatz map. Here the rational map is continued at one; first descent is
asked only for integer starts `n>1`, and reaching one already establishes
convergence for such a start.

For a nonzero rational with odd denominator, `v_2` is the exponent of two
in its numerator. Set `v_2(0)=infinity`. A parity word of length `k`, with
`s_k` odd bits, has the exact affine action

\[
 T^k(y)=\frac{3^{s_k}y+B_k}{2^k},\qquad B_k\ge0,
\tag{1}
\]

on every input following that word. Start with `B_0=0`. An odd bit at
position `i` changes `B_i` to `3B_i+2^i`; an even bit leaves it unchanged.

## 2. Exact finite shadowing

**Theorem 1.** Let `x` be an odd-denominator rational and `n` an integer.
If `L=v_2(n-x)` is finite, their first `L` parity decisions agree, and
their parity decisions at time `L` differ. For every `0<=k<=L`,

\[
 T^k(n)-T^k(x)=\frac{3^{s_k}}{2^k}(n-x),
 \qquad v_2\bigl(T^k(n)-T^k(x)\bigr)=L-k.
\tag{2}
\]

If `n=x`, they agree indefinitely.

**Proof.** A difference of positive two-adic valuation means equal parity.
On a common branch, the difference is multiplied by either `1/2` or `3/2`.
Its valuation decreases by exactly one. Induction proves (2) until the
valuation becomes zero; then the parities differ. This also shows why the
common affine word must not be extended past time `L` without a new check.

The agreement is arithmetic, not a heuristic resemblance between digit
strings. In particular, the residue condition for a prefix of length `k`
is exactly

\[
 qn\equiv p\pmod{2^k},\qquad x=p/q,\quad q\text{ odd}.
\]

## 3. A general descent-transfer theorem

Define the **first contraction index** of a center by

\[
 \kappa(x)=\min\{k\ge1:3^{s_k}<2^k\},
\]

with value infinity if the set is empty. This concerns the prefix
multiplier, not comparison of the rational center with its own iterates.

**Theorem 2.** Suppose `k=kappa(x)<infinity`. Let `B_k` be the offset in
(1) and put

\[
 H=\max\left(2,\left\lfloor\frac{B_k}{2^k-3^{s_k}}\right\rfloor+1\right).
\tag{3}
\]

Every integer `n>=H` with `v_2(n-x)>=k` has **first** descent at exactly
time `k`.

**Proof.** Theorem 1 supplies the common word. The cutoff (3) is precisely
the strict endpoint inequality `(3^{s_k}n+B_k)/2^k<n`. At every earlier
positive time `i<k`, the multiplier satisfies `3^{s_i}>=2^i`; its offset is
nonnegative. Therefore `T^i(n)>=n`. This proves both descent and leastness.

**Corollary 3: a dichotomy for integer families.** Suppose positive integer
starts `n_j` tend to infinity in ordinary magnitude and
`v_2(n_j-x)` tends to infinity. If `kappa(x)` is finite, their first-descent
times are eventually the constant `kappa(x)`. If `kappa(x)=infinity`, their
first-descent times tend to infinity, allowing infinity itself as a value.

For the second assertion, fix any `K`. Eventually the whole length-`K`
prefix agrees with the center. Every one of its prefix multipliers is at
least one, so none can descend. Since `K` was arbitrary, no uniform finite
time bound is possible. This does not prove divergence of any member.

The repeated-motif and fixed-defect certificates are immediate instances:

\[
 a\frac{2^{wr}-1}{2^w-1}\longrightarrow-\frac{a}{2^w-1},
 \qquad 2^L-c\longrightarrow-c
\]

in the two-adic sense as `r` or `L` increases, while their ordinary values
tend to infinity. Their finite exception checks handle parameters below
the residue and size thresholds.

## 4. A finite decision from an eventual-cycle witness

An eventual-cycle witness means a supplied and verified equality
`T^(mu+m)(x)=T^mu(x)`, with `m>0`. No assertion is made that every rational
center possesses such a witness.

Let the preperiod multiplier be `P`, the complete cycle multiplier be
`G=3^s/2^m`, and let `g_r` be the multiplier of the first `r` bits of the
cycle, with `g_0=1`. At times after cycle entry, the cumulative multiplier
is

\[
 P G^t g_r,\qquad t\ge0,\quad0\le r<m.
\tag{4}
\]

**Theorem 4.** A verified preperiod and one period decide whether
`kappa(x)` is finite.

- If `G<1`, it is finite. Exact integer powers eventually give
  `P G^t<1`, providing a finite search bound without logarithmic rounding.
- If `G>1`, it is infinite exactly when no cumulative prefix through the
  preperiod and the first cycle contracts. Formula (4) shows that later
  traversals only enlarge the corresponding multipliers.

The case `G=1` cannot occur for a nonempty word, since a positive power of
two cannot equal a power of three.

The contracting-cycle case may need more than one traversal. For example,
`-1/9 -> 1/3 -> 1` has preperiod word `11` and multiplier `9/4`.
Its subsequent cycle is `10`, with multiplier `3/4`. The first contracting
cumulative prefix appears after three cycle traversals, at time eight.

The sign of an actual rational cycle explains the cases. If its affine
period map is `(Ay+B)/D`, its cycle point is

\[
 z=\frac{B}{D-A}.
\tag{5}
\]

If the word has an odd bit, `B>0`: a positive cycle has `A<D`, while a
negative cycle has `A>D`. If there are no odd bits, the only cycle point
is zero and its multiplier is `2^(-m)<1`. Thus centers eventually reaching
a positive rational cycle or zero always have a contracting cumulative
prefix. Negative cycles require the finite prefix test just described.

Conversely, every finite binary word determines the rational point (5),
and it follows that word cyclically. The denominator `D-A` is odd.
Modulo `D`, the fixed-point equation gives `Az+B=0`; this is precisely
the unique parity-cylinder residue of the word. Consequently (1) returns
`z` to itself. Its least period may divide the supplied word length.
The parity-cylinder assertion follows by induction: the congruence for a
length-`k` word reduces modulo `2^(k-1)` to its prefix congruence, and the
remaining factor of two forces that prefix endpoint to have the specified
last parity.

For an expanding word, some cyclic rotation has every nonempty prefix
multiplier greater than one: rotate after the least exact cumulative
prefix multiplier. Prefixes without wrap have multiplier greater than one
by minimality; wrapped prefixes gain the full expanding multiplier.
Different positive-length products cannot tie, again by the prime factors
two and three. This supplies a blocking phase of every negative rational
cycle, but there may be more than one. For example, the period `1110`
has both `-19/11` and `-23/11` as blocking phases; the test is not simply
"choose the cycle point closest to zero."

The rational extension has positive noninteger cycles, for example

\[
 \frac15\longrightarrow\frac45\longrightarrow\frac25
 \longrightarrow\frac15.
\]

Thus replacing the integer conjecture by "all positive rationals reach
one" would give a false statement. Rational centers are a description and
transfer tool; the integrality restriction remains essential.

## 5. Exact exits from the three exceptional defect centers

Consider a negative integer center `-c` on a cycle with states
`z_0=-c,z_1,...,z_(m-1)`, period `m`, and `s` odd steps. Let `t_r` count
the odd steps before state `z_r`. For

\[
 n_L=2^L-c>1,\qquad L=tm+r,\quad0\le r<m,
\]

Theorem 1 gives the exact exit formula

\[
 T^L(n_L)=3^{ts+t_r}+z_r.
\tag{6}
\]

Its parity differs from `z_r`; this is the first parity mismatch. The
three obstructing centers in the fixed-defect calculation have:

| Center | Period word | Period length | Odd steps | Multiplier |
|---|---|---:|---:|---:|
| `-1` | `1` | 1 | 1 | `3/2` |
| `-5` | `110` | 3 | 2 | `9/8` |
| `-17` | `11110111000` | 11 | 7 | `2187/2048` |

Each displayed rotation has only expanding prefixes. Formula (6) advances
beyond that entire forced prefix; it does not assume a bounded first
descent.

### 5.1 Mersenne inputs: a switch from center `-1` to center `1`

For `n=2^L-1`, the exit is `3^L-1`. Its complete following even run has
length

\[
 e=v_2(3^L-1)=
 \begin{cases}1,&L\text{ odd},\\2+v_2(L),&L\text{ even}.\end{cases}
\tag{7}
\]

For odd `L>=3`, the odd endpoint is `z=(3^L-1)/2`, and

\[
 v_2(z-1)=1+v_2(L-1).
\tag{8}
\]

It therefore shadows the positive cycle `1,2` for exactly that many
steps. Its maximal alternating tail has
`floor((1+v_2(L-1))/2)` pairs, and a two-step local descent is available.
For even `L`, after the even run the odd endpoint is congruent modulo four
to the odd part of `L`; this determines whether its next center is `1`
or `-1` at the first two parity bits.

For completeness, (7) follows by repeatedly factoring `a^2-1`: for even
exponents, `v_2(3^(2h)-1)=v_2(3^h-1)+v_2(3^h+1)`. At odd `h`, the two
valuations are one and two; at even `h`, the latter valuation is one.
Equation (8) follows from `z-1=3(3^(L-1)-1)/2`.
For the even-exponent residue assertion, induction gives
`(3^(2^h)-1)/2^(h+2)=1 (mod 4)` for `h>=1`; multiplying by the geometric
sum for the odd part of `L` yields that odd part modulo four.

### 5.2 Defect five: an explicit parameter-controlled center switch

For `n=2^(3t)-5`, the cycle exit is `9^t-5`. Its valuation is exactly two,
because `9^t-5=4 (mod 8)`. After those two even steps the odd checkpoint is

\[
 Z_t=\frac{9^t-5}{4}.
\tag{9}
\]

For `t=1`, it is one. For larger `t`,

\[
 \begin{array}{ll}
 t\text{ even}:&v_2(Z_t+1)=1+v_2(t),\\[2pt]
 t\text{ odd}:&v_2(Z_t-1)=1+v_2(t-1).
 \end{array}
\tag{10}
\]

Indeed, `v_2(9^u-1)=3+v_2(u)`, by the same factorization argument.
For even `t`, use `Z_t+1=(9^t-1)/4`; for odd `t>1`, use
`Z_t-1=9(9^(t-1)-1)/4`.

Thus even parameters switch to center `-1` with an exactly known odd-run
length, while odd parameters switch to center `1` with an exactly known
alternating-tail length. This is an arithmetic transition rule, not an
orbit sample. The other two exponent residues have the exits

\[
 T^{3t+1}(2^{3t+1}-5)=3\cdot9^t-7,
 \qquad
 T^{3t+2}(2^{3t+2}-5)=9^{t+1}-10.
\]

The retained original target is a genuine further condition. In (9),
`Z_t<2^(3t)-5` holds exactly for `1<=t<=11`; it fails for every `t>=12`.
Equivalently, `(9^t+15)/8^t<4`. The difference between successive left
sides is `(9^t-105)/8^(t+1)`, positive from `t=3` onward, and the exact
comparisons at `t=11,12` locate the threshold. A local contracting tail
after this exit therefore does not automatically close the original input.

### 5.3 Defect seventeen: a near-unit expanding cycle

For `n=2^(11t)-17`, the exit is `2187^t-17`. Its initial even-run length is

\[
 v_2(2187^t-17)=
 \begin{cases}
 1,&t\text{ odd},\\
 3,&t=2\pmod4,\\
 4,&t=0\pmod8,\\
 \text{at least }5,&t=4\pmod8.
 \end{cases}
\tag{11}
\]

This follows directly from powers of `2187=11 (mod 32)`. When `t` is
odd, the odd endpoint `(2187^t-17)/2` is one modulo four, so it switches
to center `1` and has a two-step local descent. The longer even runs in
the last row require finer parameter residues; (11) deliberately makes
no unsupported uniform exact-valuation claim there.

## 6. The reset family has a rational preperiodic center

The reset family and its related odd cores are

\[
 n_{j,a}=\frac{a2^{6j+2}-13}{9},
\]

where the parameters make this a positive integer and `a` is odd. Its
stable rational center is `x=-13/9`, whose orbit is

\[
 -\frac{13}{9}\longrightarrow-\frac53\longrightarrow-2
 \longrightarrow-1\longrightarrow-1\longrightarrow\cdots.
\]

The preperiod word is `110`. Its cumulative multipliers `3/2,9/4,9/8`
are all above one, and the subsequent all-odd cycle only increases them.
Theorem 4 proves `kappa(-13/9)=infinity`.

The exact shadow length is `6j+2`, and the transfer identities are

\[
 T^3(n_{j,a})=a2^{6j-1}-1,
 \qquad
 T^{6j+2}(n_{j,a})=a3^{6j-1}-1.
\tag{12}
\]

For `a=1`, this recovers the patterned reset-to-Mersenne reduction and
explains its long expanding prefix through one rational center.

There is a useful warning inside this example. The intermediate center
`-5/3` has a contracting prefix `10`, so its large positive lifts descend
locally in two steps. But composing that prefix with the first step from
the original reset input gives `110`, whose total slope is `9/8>1`.
The Mersenne checkpoint in (12) is consequently still above the original
target. This is precisely why the earlier report retains the original
target through all certificate and center transitions.

## 7. What is proved, and what remains

The note proves exact rational shadowing, a general uniform first-descent
transfer theorem, an eventual-constant-versus-unbounded dichotomy for
families approaching a center, a finite decision procedure when an
eventual-cycle witness is supplied, and explicit exit transitions for the
three exceptional defects and the reset center.

The missing global argument is still a control on the succession of exits:
one would need to show that the ensuing center changes and their integer
cofactors eventually close the retained original target, or exhibit a
well-founded quantity that decreases across those complete transitions.
The finite center graph alone does not supply that control. Neither
eventual periodicity of every rational center nor termination of every
positive integer is assumed or proved here.

## 8. Small independent exact checks

Run from the repository root:

```sh
python collatz_ordinal/rational_bridge/centers/check_centers.py
```

The checker uses `Fraction` and integer arithmetic only. It checks 272
exact-shadow cases, 55 integer lifts of contracting prefixes, all 510
binary period words of lengths one through eight, 441 defect-exit and
valuation cases, four eventual-cycle decisions, and 90 reset lifts. The period-word checks include
positive, zero, and negative cycles and the blocking-rotation rule. Counts
are cases, not distinct primitive cycles. Results are in `checks.json`.
These finite checks support the algebra and guard against implementation
mistakes; the general statements rest on the proofs above.

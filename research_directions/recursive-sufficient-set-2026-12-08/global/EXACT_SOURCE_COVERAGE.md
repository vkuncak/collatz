# Exact source depths and the global scope of the recursive constructor

Date: 8 December 2026. This note proves a source-complete reduction for
the **EE-seeded constructor with all of its eligible run lengths**.
It does not classify every possible inverse word or prove coverage of S.

Use the shortcut map T and the positive sufficient set
`S={x>0:x=20 mod27}`. The constructor and its ordinary proof are in
`../arithmetic/RECURSIVE_PREFIX_FAMILIES.md`. Write

\[
k_N=N-3,\quad P_N(20)=Z_N=27U_N-1,\quad D_N=|P_N|,
\quad r_0(N)=\max(3,2D_N-3k_N).
\tag{1}
\]

Here `N>=3`, `U_N>=1`, and the prefix begins with EE. At each
recursive step it appends `OE^v`, where `v=0,6,12` according as
`U_N=0,2,1 mod3`. For a source `x=20+3^N s`, `s>=0`,

\[
P_N(x)=27H_N(x)-1,\qquad H_N(x)=U_N+2^{D_N}s.
\tag{2}
\]

The proved family at depth N uses an integer `r>=r_0(N)` satisfying

\[
H_N(x)=3^{r-2}w,\qquad w>0,\qquad 2^r w\equiv7\pmod9.
\tag{3}
\]

It gives the actual smaller ancestor `y=3*2^r w-1 in S` by the
inverse word `P_N O^r`. The bound on r is a sufficient size budget.
This note does not exclude extra source-dependent certificates with
shorter runs outside that stated budget.

## 1. Each prefix selects one exact source depth

Put

\[
e_N=v_3(U_N),\qquad M_N=N+e_N.
\tag{4}
\]

### Lemma 1. The base valuation is below every eligible run

For every N,

\[
\boxed{e_N\le r_0(N)-3.}
\tag{5}
\]

**Proof.** Let `r=r_0(N)`. The arithmetic theorem's full affine
expression for `P_N O^r` has slope below one and strictly negative
offset. These properties do not require the final membership test
in S. Its value at 20 is therefore strictly below 20.

If instead `e_N>=r-2`, write `U_N=3^(r-2)w` with a positive
integer w. Then `P_N(20)=3^(r+1)w-1`, so all r odd inversions are
actual and their final value is `3*2^r w-1>=23`, because `r>=3`.
This contradicts the affine size bound. Thus `e_N<r-2`. QED.

### Corollary 1.1. Exact source annulus

Every accepted source from the N-th family satisfies

\[
\boxed{v_3(x-20)=M_N=N+v_3(U_N).}
\tag{6}
\]

**Proof.** Condition (3) makes `v_3(H_N)=r-2>e_N`, since its
unit condition forces `3` not to divide w. Consequently
`v_3(H_N-U_N)=e_N`. But that difference is `2^D_N s`, so
`v_3(s)=e_N`. In particular s is nonzero; multiplying it by `3^N`
proves (6). QED.

This is stronger than saying that the sources lie in a neighborhood
of 20. At a fixed prefix depth N, allowing all eligible r still
selects only this one exact source valuation.

## 2. All admissible depths collapse to the deepest prefix

The recursion gives the following exact update of U:

\[
U_{N+1}=\begin{cases}
2U_N/3,&U_N\equiv0\pmod3,\\
(128U_N-7)/3,&U_N\equiv2\pmod3,\\
(8192U_N-455)/3,&U_N\equiv1\pmod3.
\end{cases}
\tag{7}
\]

The corresponding length increments are 1, 7 and 13. If `e_N>0`,
the first branch applies: `e_(N+1)=e_N-1`, and `M_(N+1)=M_N`.
If `e_N=0`, then `M_N=N` whereas `M_(N+1)>=N+1`.
Thus M_N is nondecreasing. Every nonempty set of indices with
`M_N=M` is an interval ending at `N=M`; along it the prefix only
appends O, with no even correction steps.

### Theorem 2. A single exact test for each fixed nonbase source

Let `x in S`, `x>20`, and put `M=v_3(x-20)`. The admissible
prefix depths for that source are exactly the finite set `3<=N<=M`.
The source is certified by at least one of the families (3) if and
only if it passes the test at the single deepest depth `N=M`:

\[
\begin{gathered}
s=(x-20)/3^M,\qquad H=U_M+2^{D_M}s,\qquad
b=v_3(H),\quad r=b+2,\\
\boxed{r\ge r_0(M)\quad\text{and}\quad
2^r\frac{H}{3^b}\equiv7\pmod9.}
\end{gathered}
\tag{8}
\]

Every passing depth gives the **same full inverse word and target**
as this deepest test. In particular, `3|U_M` implies immediate
failure of the entire all-N constructor at x.

**Proof.** The finite range for N follows from divisibility of `x-20`.
If a depth N passes, (6) gives `M=N+e_N`. Put `d=M-N=e_N`.
The next d prefix steps are all O by (7), so

\[
P_M=P_N O^d,\quad D_M=D_N+d,\quad k_M=k_N+d,
\quad H_M(x)=\frac{2^d}{3^d}H_N(x).
\tag{9}
\]

If the N-th run is r, the forced deepest run is `r'=r-d`; its
unit is `w'=2^d w`. Equation (5) gives `r>=r_0(N)>=d+3`,
so `r'>=3`. Also

\[
2D_M-3k_M=(2D_N-3k_N)-d,
\]

whence `r'>=r_0(M)`. The unit condition is unchanged because
`2^(r-d)2^d w=2^r w`. Finally,
`P_N O^r=P_M O^(r-d)` as actual inverse words. Their targets
are identical. This proves that every success is detected at M;
the converse is immediate because M itself is an admissible depth.

If `3|U_M`, then s is a unit modulo three, and hence H is a unit.
Its forced run is only `r=2<r_0(M)`, proving the last claim. QED.

The depth range is also automatic for any actual same-S word of this
form with `r>=3`, even if one tries a prefix outside its prescribed
source class. Indeed, suppose `N>M=v_3(x-20)`. The affine prefix
identity gives

\[
P_N(x)+1=
\frac{3^N U_N+2^{D_N}(x-20)}{3^{N-3}}.
\tag{9a}
\]

The numerator has valuation M, since `N+v_3(U_N)>M`. Thus any
actual integer prefix value has `v_3(P_N(x)+1)=M-N+3<3`.
But if its appended run ends at `y in S`, then
`y+1=(2/3)^r(P_N(x)+1)` and `v_3(y+1)=1`, forcing
`v_3(P_N(x)+1)=r+1>=4`. This is impossible. Trying larger N
therefore cannot supply a missed eligible certificate.

Thus the all-N constructor does not offer infinitely many independent
attempts for a fixed source. Increasing a prefix depth along a
constant-M interval merely moves odd inversions from the appended
run into the prefix.

For example, `x=1154` has M=4. The depth-3 word with r=4 and the
depth-4 word with r=3 are both `EEOOOO` and give y=911. This is
the overlap already observed in the arithmetic note. The theorem
concerns **all eligible r**, not only the convenient choice
`r*=4+23(N-3)`: at the deepest depth in this example r*=27, whereas
the actual forced run is 3. Substituting that canonical r* for the
forced run would lose a valid certificate.

## 3. An entire exact annulus is left out

For reproducibility, iteration of (7) from `U_3=3,D_3=2` gives:

| N | D_N | U_N |
|---:|---:|---:|
| 3 | 2 | 3 |
| 4 | 3 | 2 |
| 5 | 10 | 83 |
| 6 | 17 | 3539 |
| 7 | 24 | 150995 |
| 8 | 31 | 6442451 |
| 9 | 38 | 274877907 |
| 10 | 39 | 183251938 |
| 11 | 52 | 500399958547 |
| 12 | 65 | 1366425486805523 |
| 13 | 72 | 58300820770368979 |
| 14 | 85 | 159200107916954225171 |
| 15 | 92 | 6792537937790046940627 |
| 16 | 105 | 18548156928792021512538643 |
| 17 | 118 | 50648833853554746743572187667 |

In particular `U_17=3 mod9`, so `e_17=1`.

### Corollary 3.1. Uniform exclusion for this constructor

Every positive source with

\[
\boxed{v_3(x-20)=17}
\tag{10}
\]

fails all eligible EE-seeded families, over **every** N and r.

**Proof.** The deepest prefix for such a source is N=17, where
`3|U_17`. Apply Theorem 2. Equivalently the nondecreasing sequence
M_N jumps from `M_16=16` to `M_17=18`, skipping 17. QED.

### Corollary 3.2. Arbitrary finite binary intersections remain

For any prescribed finite shortcut parity word Q of length l,
there are exactly two nonempty source progressions modulo
`3^18*2^l` satisfying (10) and that actual initial word.

**Proof.** Condition (10) is the union of the two residue classes
`x=20+3^17 mod3^18` and `x=20+2*3^17 mod3^18`. Each binary
parity word has exactly one source residue modulo `2^l`. The moduli
are coprime, so CRT gives one positive infinite progression for
each of the two ternary classes. This chooses actual sources on
the exact cylinders; it does not choose free parity bits for an
already fixed integer. QED.

In particular, take `Q=(111100)^h0000011`. These sources still
belong to the preceding joint remainder `x=20 mod3^13` with the
same binary prefix. They fail the previous fixed-prefix inverse
rule and the imposed even-run rules. For `h>=15`, the earlier
finite-prefix theorem proves that all their positive-time values
through `6h+7` exceed the original source. Its dependency is
`research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md`.
No eventual nonconvergence or failure of all possible mergers is
asserted for these inputs.

## 4. A finite-base induction cannot use only direct ancestors

The following separate strategic observation was supplied by the lead
and independently checked here. Let B be a finite set of individually
convergent base inputs in S. Suppose every `x in S` outside B had
a smaller `y in S` with `T^d(y)=x` for some `d>=0`. Strong induction
on x would place every S-member in the union of the forward orbits
of B: each smaller y lies in one such orbit, and then so does x.
Each base orbit is finite because it reaches the cycle `{1,2}`.
Their finite union cannot contain the infinite set S. Thus such a
pure direct-ancestor scheme cannot cover S, even with unbounded
or adaptively chosen inverse words.

With the single base 20, the obstruction is already visible at 47:
the only smaller member of S is 20, and its orbit
`20,10,5,8,4,2,1,2,...` misses 47. This is not an obstruction to
the intended general merger induction. General two-arm mergers,
forward descents, or an infinite separately proved base family are
outside the finite-base/direct-ancestor hypothesis.

## 5. The next obligation

The original constructor supplies genuine decreasing certificates
where (8) passes and intersects arbitrarily deep neighborhoods of
20. It does not give a decreasing transition for inputs where (8)
fails. The exact annulus (10), including every prescribed finite
binary refinement, makes that gap explicit.

A next result must handle a whole specified remaining class by an
actual smaller-S merger or a proved decreasing transition. Merely
increasing N or trying more eligible runs within the same EE-seeded
constructor cannot handle (10). The finite-base observation further
requires forward or genuinely two-arm structure somewhere in a
complete reduction, unless infinitely many base inputs are proved
separately. No density optimization, universal coverage, new external
primary-source inspection, or Collatz proof is claimed here.

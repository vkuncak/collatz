# Targeted one-odd-run inversion and an infinite coverage obstruction

The rational generator's exact image characterization leaves an inverse
problem: given a positive integer target, can one construct a finite
certificate that links it to a smaller integer already available to strong
induction? This note gives a complete targeted algorithm for one substantial
inverse template, and proves that unbounded parameters within that template
cannot make it universally complete.

The starting context is
[`../../rational_bridge/conjugacy/NOTE.md`](../../rational_bridge/conjugacy/NOTE.md)
and [`../../coverage_continuation/generator/NOTE.md`](../../coverage_continuation/generator/NOTE.md).
All results here are elementary mathematical proofs with exact finite
checks. No Collatz conjecture, parity independence, literature-priority
claim, or new Lean formalization is assumed.

## 1. The precise inverse template

Use the shortcut map `C(n)=n/2` for even `n`, and `(3n+1)/2` for odd `n`.
A **smaller ancestor** of a target `N` is a positive integer `m<N` with
`C^k(m)=N` for some finite `k`. Such a certificate excludes `N` from being
a least nonterminating integer. It does not prove convergence of `N`
without also discharging the smaller input.

We consider odd targets `N>1` and connecting words

\[
1^a0^b,\qquad a\ge1,\quad b\ge0.
\tag{1}
\]

For `b>=1`, this is a **complete maximal odd/even phase**: an odd target
forces the final even run to have ended, and the first zero follows the
end of the odd run. For `b=0`, the path ends while its initial maximal
odd run is still continuing. The latter is a one-odd-run **prefix**, not
a complete maximal phase.

Allowing extra initial even steps adds no smaller-ancestor witnesses:
the odd part of a smaller even ancestor is still smaller and follows
(1). A word with no odd step has ancestor `2^k N`, which is never smaller.
Thus the template covers exactly smaller ancestors whose connecting
path has one nonempty odd run and no further odd run.

Every multiple of three has **no smaller ancestor of any kind**. An odd
Collatz step produces a value not divisible by three; subsequent even or
odd steps preserve that nondivisibility. Hence a trajectory ending at a
multiple of three contains no odd step, and its ancestors are precisely
its nonnegative powers-of-two multiples. This does not exclude a smaller
ancestor of a *later checkpoint* on its forward orbit.

## 2. Exact inversion and a complete finite decision

For (1), put `A=3^a` and `D=2^(a+b)`. The forward affine map and inverse
candidate are

\[
N=\frac{A m+A-2^a}{D},\qquad
m=2^a\frac{2^bN+1}{3^a}-1.
\tag{2}
\]

### Lemma 1: strict growth between integer endpoints forces an expanding slope

For an actual word (1) with positive integer endpoints, `m<N` if and only
if `A>D`.

**Proof.** If `A>D`, both terms in `(A-D)m+(A-2^a)` are positive, so
`N-m>0`. If `A<D`, its offset satisfies `A-2^a<D`, and

\[
N-m=\frac{(A-D)m+(A-2^a)}D<1.
\]

The difference is an integer, so `N<=m`. Equality `A=D` is impossible
for `a>=1`. QED.

This implication uses the special offset of one odd run. It is false for
general parity words: a contracting slope can still increase an integer
when the accumulated offset is larger.

### Theorem 2: complete arithmetic criterion and parameter cutoff

A smaller ancestor in the template exists exactly when some `b>=0` and
`a>=1` satisfy

\[
3^a\mid2^bN+1,\qquad 3^a>2^{a+b}.
\tag{3}
\]

Every such witness has

\[
\boxed{a\le\lfloor\log_2 N\rfloor,\qquad b<a.}
\tag{4}
\]

**Proof.** Necessity follows from (2) and Lemma 1. Conversely, set
`t=(2^bN+1)/3^a`, a positive integer, and `m=2^a t-1`. If `b>=1`, `t`
is odd, so the initial odd run has exactly `a` steps; it ends at
`3^a t-1=2^bN`, with exactly `b` following even steps. If `b=0`, `t`
is even, so the first `a` odd steps are valid and end at the odd target,
before the maximal odd run has finished. Lemma 1 gives `m<N`.

Since `m+1=2^a t<=N`, the first bound in (4) follows. Also
`2^(a+b)<3^a<4^a`, which gives `b<a`. QED.

For a fixed `b`, write

\[
v_b=v_3(2^bN+1).
\]

The smallest candidate for that `b` uses `a=v_b`: the value
`m+1=(2/3)^a(2^bN+1)` strictly decreases with `a`. Consequently the
following finite algorithm returns the **exact smallest** ancestor in
the entire template, or correctly reports that none exists:

1. Examine `b=0,...,floor(log_2 N)-1`.
2. Compute `a=v_3(2^bN+1)`.
3. Retain the candidate in (2) exactly when `a>=1` and `3^a>2^(a+b)`.
4. Return the least retained `m`.

This uses `O(log N)` integer candidate tests. It is not a claim of unit-cost
bit complexity, and it is not a decision algorithm for general Collatz
convergence or for unrestricted multi-phase ancestors.

There are useful immediate residue distinctions. If `N=0 (mod 3)`, no
candidate exists. If `N=2 (mod 3)`, `a=1,b=0` gives the smaller odd ancestor
`(2N-1)/3`. If `N=1 (mod 3)`, every witness has **odd** `b>=1` and is
therefore a complete maximal phase.

## 3. All one-phase rules on odd targets congruent to one modulo three

Let

\[
\sigma=\log_2(3/2),\qquad
A_b=\min\{a\ge1:3^a>2^{a+b}\}
=\left\lfloor\frac b\sigma\right\rfloor+1.
\tag{5}
\]

The floor formula is only explanatory; all computations use exact
integer-power comparisons. No equality at the threshold is possible.
For a fixed `b`, any witness with `a>=A_b` exists if and only if

\[
\boxed{N\equiv-2^{-b}\pmod{3^{A_b}}.}
\tag{6}
\]

Thus using larger `a` can improve the predecessor's size, but cannot add
targets beyond the minimum-exponent rule. This identifies the entire
infinite family of rules with one cylinder for each `b`, not with a
two-dimensional enumeration.

For odd targets `N=1 (mod 3)`, only odd `b` occur. The intersection of (6)
with odd integers has natural density `1/(2*3^A_b)`. The first exponents
are `A_1=2`, `A_3=6`, and

\[
\boxed{A_{b+2}\ge A_b+3.}
\tag{7}
\]

Indeed, minimality gives `(3/2)^(A_b-1)<2^b`; multiplying by
`(3/2)^3=27/8<4` shows that `A_b+2` cannot work for `b+2`.

### Theorem 3: a computable natural density, with a positive-density gap

Let `C_1` be the odd targets `N>1`, `N=1 (mod 3)`, possessing a smaller
ancestor in (1). Its natural density exists and can be approximated with
certified rational error bounds. In particular,

\[
\boxed{d(C_1)\le\frac1{18}+
\frac1{2\cdot3^6}\sum_{j\ge0}27^{-j}
=\frac{79}{1404}.}
\tag{8}
\]

The odd targets congruent to one modulo three **without** a smaller
ancestor in this entire template consequently have natural density at
least

\[
\boxed{\frac16-\frac{79}{1404}=\frac{155}{1404}.}
\tag{9}
\]

**Proof, including control of the infinite union.** Finite unions of (6)
are periodic and have rational densities. Their ternary cylinders are
either disjoint or nested; nested cylinders can be removed to compute
the finite-union density exactly.

For a target `N<=X`, (3)--(4) give

\[
b<\sigma a\le\sigma\log_2 X.
\tag{10}
\]

Only `O(log X)` rules can therefore have positive targets at most `X`.
For any cutoff `B`, count the remaining cylinders separately. Each
odd-integer cylinder contributes at most `X/(2*3^A_b)+1` targets. After
division by `X`, the total counting error is `O(log X/X)`, and the
remaining density contribution is at most

\[
\sum_{\substack{b>B\\b\text{ odd}}}\frac1{2\cdot3^{A_b}},
\]

which tends to zero geometrically by (7). This proves existence of the
union's density and the validity of its finite-prefix/tail bounds.
Summing the first rule and the tail from `b=3` gives (8). Subtract from
the density `1/6` of odd targets congruent to one modulo three to get (9).
QED.

This argument does not infer an infinite union's density merely by adding
individual densities. The uniform positivity cutoff (10) is the needed
extra ingredient.

The checker records all rules through odd `b=31`, removes every contained
cylinder, and gives a much narrower rational interval for the actual
density in `class_certificate.json`. For a last odd parameter `B`, the
uncomputed tail is at most

\[
\frac{27}{52\cdot3^{A_{B+2}}}.
\tag{11}
\]

## 4. A separate obstruction for Mersenne exponents

Now let `N_L=2^L-1>1`. If `L` is even, `N_L` is divisible by three and
has no smaller ancestor at all. If `L` is odd, it lies in the class
treated above, and every one-odd-run smaller ancestor is a complete
maximal phase. In particular, the `b=0` prefix exception cannot occur:
`N_L+1=2^L` has no factor of three.

For each odd `b`, condition (6) becomes

\[
2^L\equiv1-2^{-b}\pmod{3^{A_b}}.
\tag{12}
\]

The right side is a unit congruent to minus one modulo three. The number
two generates the units modulo `3^a`, with order `2*3^(a-1)`. Hence (12)
specifies exactly one **odd** exponent class modulo

\[
q_b=2\cdot3^{A_b-1}.
\tag{13}
\]

For completeness, the order assertion follows from
`v_3(4^t-1)=1+v_3(t)`: successive cubing proves the identity for powers
of three, and the remaining coprime factor contributes no additional
valuation. An exponent giving one must be even; the identity then forces
its half to be a multiple of `3^(a-1)`. That is the full size of the unit
group. No conjectural discrete-log distribution is involved.

One example is `b=9`, `A_b=16`, with

\[
L\equiv20\,795\,329\pmod{28\,697\,814}.
\]

This agrees with the constructive class in the companion
[`../centers/NOTE.md`](../centers/NOTE.md).

### Theorem 4: positive lower density of odd uncovered exponents

Let `U_odd` be the odd exponents `L>=3` for which `N_L` has no smaller
ancestor with a connecting word (1). Then

\[
\boxed{\underline d(U_{\rm odd})
\ge\frac{155}{468}-\frac12\log_2(3/2)
>\frac{73}{2340}>0.}
\tag{14}
\]

The density is measured among **all positive exponent positions**, not
only among odd exponents. Relative to the odd positions, double the bound.
No existence of a natural density for this Mersenne exponent union is
asserted.

**Proof.** The sum of the individual exponent-class densities is bounded
by

\[
\sum_{b\text{ odd}}\frac1{q_b}
\le\frac16+\frac1{2\cdot3^5}\sum_{j\ge0}27^{-j}
=\frac{79}{468}.
\tag{15}
\]

This sum alone is insufficient to bound the infinite union. For `L<=X`,
positivity of a smaller ancestor gives the stronger finite cutoff

\[
A_b\le L-1\le X-1,\qquad b<\sigma(X-1).
\tag{16}
\]

There are at most `sigma X/2+O(1)` positive odd `b` in this range. Counting
each active residue class by `X/q_b+1` therefore bounds the number of
covered odd exponents through `X` by

\[
\left(\frac{79}{468}+\frac\sigma2\right)X+O(1).
\]

There are `X/2+O(1)` odd exponents in total. Subtraction proves the first
bound in (14). The exact inequality `3^5<2^8` gives `sigma<3/5`, and

\[
\frac12-\frac{79}{468}-\frac3{10}=\frac{73}{2340},
\]

proving its positivity. QED.

A convenient fully explicit finite version is

\[
\boxed{\#(U_{\rm odd}\cap[1,X])\ge\frac{73X}{2340}-2
\qquad(X\in\mathbb Z_{>0}).}
\tag{17}
\]

Indeed, (16) and `sigma<3/5` give at most `3X/10+1/5` active odd
parameters. There are at least `X/2-1` relevant odd exponents. Combine
these with (15); the displayed constant two is a harmless rounding
allowance.

The companion center note gives an explicit infinite subfamily,
`L=2*3^r+1`, `r>=1`, with no such predecessor. Its valuation proof was
independently reviewed here. The density argument above is separate and
does not depend on that subfamily, which itself has zero exponent density.

## 5. What the barrier changes in the proof route

The inverse template is useful: it admits an exact targeted search with
only logarithmically many candidate tests, and it supplies infinite
strong-induction certificates without following the target's own
potentially long orbit. The finite density certificates quantify its
entire arithmetic closure, rather than only an initial rule catalog.

Nevertheless, allowing arbitrarily long odd and even runs inside a
single phase does not close the coverage obligation. Equations (9) and
(14) leave substantial infinite sets without a witness of this kind.
Every even-exponent Mersenne target presents the stronger divisibility
obstruction to *any* smaller ancestor of the target itself.

Further coverage therefore needs a different kind of certificate on the
residuals: multiple odd runs, a forward pass before merging with a smaller
trajectory, or an original-target descent certificate. These results
do not prove that those extensions suffice, and absence of an inverse
witness is not evidence of nontermination.

## 6. Exact verification

Run from the repository root:

```sh
python collatz_ordinal/retained_target_progress/generator/check_inverse_barrier.py
```

The checker uses elementary forward phase enumeration from every smaller
odd start to verify the complete targeted minimum for all odd targets
through 4095. It separately constructs ternary residue classes and their
exact disjoint-density/tail certificates, checks Mersenne classes with
integer modular arithmetic, and compares the finite decision with the
minimal-exponent congruences for exponents through 501. The explicit
family is checked only as a small control; its universal claim uses the
companion proof.

`receipt.json` records the finite scope and hashes; `class_certificate.json`
contains the exact density interval and rule data. Decimal strings are
display only. No floating-point comparisons enter a proof or checker,
and no general Collatz trajectory search is used.

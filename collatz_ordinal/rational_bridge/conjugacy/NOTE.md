# A total rational generator and the exact remaining Collatz coverage problem

Date: 6 December 2026.  This note is a new component of the rational bridge;
it changes no previously completed research artifact.  It supplies ordinary
proofs and exact finite checks, not new Lean declarations or a universal
Collatz proof.  The underlying conjugacy and denominator-three reformulation
are classical; no novelty claim is made.

## 1. An ordinary-rational formulation that does not require 2-adic notation

Let

\[
\mathcal B=\{b\in\mathbb N_{>0}:3\nmid b\}.
\]

Define a rational-valued function `G` by

\[
\boxed{
\begin{aligned}
G(1)&=1,\\
G(b)&=2G(b/2), &&b\text{ even},\\
G(b)&=\frac{2G((b+3)/2)-1}{3},
&&b>1\text{ odd}.
\end{aligned}}
\tag{1}
\]

This is an independently total recursion.  An even argument is halved.  An
odd argument in the domain other than one is at least five, so
`(b+3)/2<b`.  Both child arguments remain positive and are not divisible by
three.  Every computation therefore reaches the base case after finitely
many strictly decreasing integer arguments.  Its values have denominators
that are powers of three, because its only operations are multiplication
by two, subtraction of one, and division by three.

Some exact values are:

| `b` | `G(b)` |
|---:|---:|
| 1 | 1 |
| 2 | 2 |
| 5 | 7/3 |
| 7 | 11/9 |
| 11 | 13/27 |
| 13 | 5 |
| 19 | −1/81 |
| 23 | 3 |
| 1595 | 7 |

The outputs are not all integers and are not all positive.  The theorem
below concerns the positive integers that occur among these rational values.

### Theorem 1: every generated value has a certified route to one

Extend the shortcut Collatz map to rationals with odd denominator.  For
`x=u/v` with `v` odd, its parity is the parity of `u`; reduction by an odd
common factor leaves this unchanged.  Define

\[
C(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.
\end{cases}
\]

For `b>1` in `B`, put

\[
H(b)=\begin{cases}b/2,&b\text{ even},\\(b+3)/2,&b\text{ odd}.
\end{cases}
\]

Then

\[
\operatorname{parity}(G(b))=b\bmod2,
\qquad C(G(b))=G(H(b)).
\tag{2}
\]

**Proof.** Every previously constructed value has odd denominator.  If
`y=u/v`, then `2y` has even numerator and odd denominator; hence
`C(2y)=y`.  The value `(2y-1)/3=(2u-v)/(3v)` has odd numerator and odd
denominator, even after reduction; hence its odd Collatz branch also
returns `y`.  These are exactly the two constructors in (1).  At `b=1`,
`G(1)=1`.  Following the decreasing `H`-arguments therefore supplies an
actual finite rational Collatz trajectory ending at one.

The parity guards are consequences of the rational constructors.  They
are not additional unverified assumptions.

### Theorem 2: the positive integer Collatz conjecture is exactly image coverage

\[
\boxed{
\text{Every positive integer reaches one}
\quad\Longleftrightarrow\quad
\mathbb N_{>0}\subseteq G(\mathcal B).
}
\tag{3}
\]

**Proof of the reverse implication.** If `n=G(b)` is a positive integer,
Theorem 1 supplies an actual finite Collatz route to one.  Because the
initial value is a positive integer, every subsequent value remains a
positive integer.

**Proof of the forward implication, point by point.** Suppose a particular
positive integer has a finite trajectory ending at its first visit to one.
Assign the last state index `b=1`.  Reconstruct indices backward along the
already given trajectory.  At an even predecessor set `b_parent=2b_child`.
At an odd predecessor set `b_parent=2b_child-3`.  In the odd case the
predecessor is an integer greater than one, so its child is greater than
two.  By the inductive identity `G(b_child)=child`, the child index cannot
be one or two; being positive and not divisible by three, it is at least
four.  The new odd index is consequently at least five.  Both backward
rules preserve nondivisibility by three, and (1) verifies the required
identity at the parent.  This constructs an index for the original start.

Thus `G` is a complete generator of the positive integer terminating basin,
with explicit finite certificates.  What has not been proved is that its
positive integer outputs cover *every* positive integer.  Enumerating the
indices is a semidecision procedure for membership, not an independently
total way to find an index for an arbitrary requested integer.

This is the classical denominator-three conjugacy formulation packaged as
an ordinary-rational recursion.  Section 4 identifies the exact classical
formula and attribution.

## 2. A positive-rational enlargement with an independent natural rank

The domain

\[
\mathbb Z[1/3]_{>0}=\{a/3^m:a\in\mathbb N_{>0},\ m\ge0\}
\]

is a useful exact rational enlargement of the original positive integers.

### Theorem 3: denominator clearing terminates independently

Represent a positive rational as `(a,m)` with value `a/3^m` and stop this
stage when `m=0`.  No reduction to lowest terms is required.  While `m>0`,
the actual Collatz transitions have the forms

\[
(a,m)\mapsto\begin{cases}
(a/2,m),&a\text{ even},\\
((a+3^{m-1})/2,m-1),&a\text{ odd}.
\end{cases}
\]

The quantity

\[
\boxed{R(a,m)=a+3^m}
\]

is a positive integer that strictly decreases on every such transition.
An even step lowers it by `a/2`.  An odd step satisfies the sharper identity

\[
R\left((a+3^{m-1})/2,m-1\right)=\frac{a+3^m}{2}.
\]

This proves that the denominator-clearing stage reaches a positive integer
in finitely many actual steps, independently of the Collatz conjecture.
The rank is asserted only while `m>0`; after `m=0`, the original integer
termination obligation remains.

Consequently,

\[
\text{Collatz on positive integers}
\quad\Longleftrightarrow\quad
\text{every positive element of }\mathbb Z[1/3]\text{ reaches one}.
\tag{4}
\]

The analogous assertion for *all* positive odd-denominator rationals is
false.  For example,

\[
\frac57\to\frac{11}7\to\frac{20}7\to\frac{10}7\to\frac57
\]

is a positive rational cycle.  The additional rational denominator factors
must therefore be tracked explicitly.

## 3. The parity encoding and its inverse

Write `Z_2` for the 2-adic integers and

\[
\mathcal R=\mathbb Q\cap\mathbb Z_2
=\{a/b:a\in\mathbb Z,\ b>0\text{ odd}\}.
\]

This notation distinguishes ordinary odd-denominator rationals from the
whole 2-adic field.  A 2-adic integer can be viewed as a compatible choice
of residues modulo `2,4,8,...`.  Knowing its first `L` binary digits means
knowing its residue modulo `2^L`.

For the unrestricted shortcut map, define

\[
Q(x)=\sum_{j\ge0}\bigl(C^j(x)\bmod2\bigr)2^j.
\tag{5}
\]

This sum is 2-adic.  Each finite prefix requires only finitely many actual
steps; defining the infinite compatible residue sequence assumes no
convergence of the ordinary Collatz trajectory.

Let the binary shift be

\[
S(q)=\frac{q-(q\bmod2)}2.
\]

Removing the first parity bit gives

\[
\boxed{Q(C(x))=S(Q(x)).}
\tag{6}
\]

The parity-cylinder lemma proves that `Q` is a bijection of `Z_2`.  At
each finite precision, every binary word of length `L` corresponds to
exactly one input residue modulo `2^L`, and these finite bijections are
compatible under truncation.  Their inverse limit is the inverse map
`Phi=Q^{-1}`.

If the one-bits of `q` occur at positions
`d_0<d_1<...`, then

\[
\boxed{\Phi(q)=-\sum_{i\ge0}\frac{2^{d_i}}{3^{i+1}}.}
\tag{7}
\]

For a finite list of one-bits the sum is finite.  For an infinite list it
converges 2-adically because the valuations `d_i` tend to infinity.

**Derivation.** If a finite parity prefix has length `k`, `s` one-bits
and one-positions `d_0,...,d_{s-1}`, its affine identity rearranges to

\[
x=\frac{2^k}{3^s}C^k(x)
-\sum_{i=0}^{s-1}\frac{2^{d_i}}{3^{i+1}}.
\]

The first term has 2-adic valuation at least `k`, because `C^k(x)` is a
2-adic integer and three is a unit.  Letting `k` grow gives (7).

For clarity, (7) is not an ordinarily convergent real series in general.
For `q=Q(1)=-1/3`, its one-bits have positions `0,2,4,...`, so it becomes

\[
-\frac13\sum_{i\ge0}(4/3)^i=1
\quad\text{in the 2-adic sense}.
\]

The same displayed terms diverge to negative infinity over the reals.
An argument about their real signs or real convergence cannot replace the
2-adic meaning of the formula.

The conjugacy is also an exact isometry:

\[
v_2(Q(x)-Q(y))=v_2(x-y).
\tag{8}
\]

Indeed, when two inputs have the same parity, their difference is multiplied
by `1/2` or `3/2`; its 2-adic valuation drops by exactly one.  If their
initial difference has valuation `L`, the first `L` parities agree and the
next ones differ.  The companion [center note](../centers/NOTE.md) develops
the finite rational shadowing and first-descent consequences in detail.

## 4. The denominator-three criterion and its natural rank

### Theorem 4: exact pointwise rational target

For every positive integer `n`, the following statements are equivalent:

1. `n` reaches one under Collatz iteration.
2. `3Q(n)` is an **ordinary integer**.
3. `Q(n)` is an ordinary rational with reduced denominator exactly three.
4. `n=G(b)` for some positive integer `b` not divisible by three.

In that case `Q(n)<0` and the unique such generator index is

\[
\boxed{b=-3Q(n).}
\tag{9}
\]

The phrase *ordinary integer* is essential: `3Q(n)` is automatically a
2-adic integer, whether or not the ordinary trajectory converges.

**Convergence implies the criterion.** If `t` is a time at which the orbit
reaches one, let `P` encode its first `t` parity bits.  Since the continuing
orbit of one has alternating parity `10`,

\[
Q(1)=1+4+16+\cdots=-\frac13,
\qquad
Q(n)=P-\frac{2^t}{3}.
\tag{10}
\]

Its reduced denominator is exactly three because the numerator
`3P-2^t` is not divisible by three.  For the *first* hit, if `t>=2`, the
two preceding integer states are four and two: the alternative predecessor
one would have been an earlier hit.  The last two prefix bits are therefore
zero, so `P<2^(t-2)` and `Q(n)<0`.  The cases `t=0,1` are `n=1,2`, with
codes `-1/3,-2/3`.

**The criterion implies convergence.** Suppose `Q(n)=a/3` for an ordinary
integer `a`.  The shift updates this numerator by

\[
a\mapsto\begin{cases}a/2,&a\text{ even},\\(a-3)/2,&a\text{ odd}.
\end{cases}
\]

Every integer numerator enters the finite invariant set `{-3,-2,-1,0}`.
Above zero it strictly decreases until it enters the interval `[-3,0]`;
below minus three it strictly increases toward that interval.  The four
corresponding parity-code states are

\[
-1,\ -2/3,\ -1/3,\ 0,
\]

whose `Phi`-images are respectively `-1,2,1,0`.  By conjugacy, the positive
integer orbit must enter these images.  Positivity rules out zero and
minus one, so it reaches one or reaches two and then one.  If `3|a`, its
numerator trajectory remains divisible by three and could only enter the
forbidden states `-3,0`; thus the reduced denominator must be three.

Finally, (1) and (2) imply, by induction along the decreasing generator
arguments,

\[
Q(G(b))=-b/3,
\qquad G(b)=\Phi(-b/3).
\tag{11}
\]

This identifies the ordinary-rational recursion with the classical
conjugacy, proves its injectivity, and gives the unique index (9).

### Corollary: a natural rank on the specified terminating basin

For a positive integer already known to have this representation, put
`R(n)=-3Q(n)`.  It is positive and not divisible by three.  For `n>1`,

\[
R(C(n))=
\begin{cases}
R(n)/2,&n\text{ even},\\
(R(n)+3)/2,&n\text{ odd}.
\end{cases}
\]

This strictly decreases.  In the odd case `R(n)` cannot be one, because
`Phi(-1/3)=1`, and cannot be three, so it is at least five.  At an even
input the halving is strict.  This rank is not asserted to be the intrinsic
hitting-time rank, and proving its ordinary-integer value for every positive
input is exactly the missing coverage theorem.

The classical formulation appears explicitly on page 2 of Bernstein and
Lagarias's 1996 paper as

\[
\mathbb Z_{>0}\subseteq\Phi\left(\tfrac13\mathbb Z\right).
\]

The present contribution is its explicit proof, independently total rational
generator, and connection to the repository's certificate and rank framework.

## 5. Rationality alone and the Periodicity Conjecture

An ordinary odd-denominator rational has an eventually periodic 2-adic
binary expansion.  A short constructive proof is available.  Write a code
`q=a/b` with fixed positive odd denominator `b`.  Under the shift its
numerator follows

\[
a\mapsto(a-b(a\bmod2))/2.
\]

Its integer distance to `[-b,0]` strictly decreases outside that interval.
Inside, only `b+1` numerator states occur, so repetition is inevitable.
Conversely, a binary prefix with integer value `P` and length `t`, followed
by a repeated length-`k` word of value `W`, has rational value

\[
q=P+2^t\frac{W}{1-2^k}.
\]

Combining this fact with conjugacy gives the exact equivalence

\[
Q(x)\in\mathcal R
\quad\Longleftrightarrow\quad
C^j(x)\text{ is eventually periodic}.
\tag{12}
\]

For a positive integer this rules out an unbounded trajectory but still
allows a nontrivial integer cycle.  The denominator-three criterion removes
that additional possibility.

The unconditional rational-preservation direction is

\[
\Phi(\mathcal R)\subseteq\mathcal R.
\]

An explicit finite computation proves it.  For a rational code, find its
binary prefix `v` and period `w` by the terminating shift computation.
If `w` has affine coefficients `(A,D,B)`, its rational cycle point is
`xi=B/(D-A)`.  If `v` has coefficients `(A_v,D_v,B_v)`, then

\[
\Phi(q)=\frac{D_v\xi-B_v}{A_v}\in\mathcal R.
\]

The reverse inclusion is the classical **Periodicity Conjecture**:

\[
\Phi(\mathcal R)=\mathcal R,
\quad\text{equivalently }Q(\mathcal R)\subseteq\mathcal R.
\tag{13}
\]

The proof in this note does not establish it.  It asks for eventual
periodicity on every odd-denominator rational, a larger family than the
original positive integers.  Even that periodicity statement by itself
does not identify the unique positive integer terminal cycle.

The example `Q(5/7)=-1/5` displays the difference concretely: this code is
rational, but its four-state positive rational cycle does not contain one.

## 6. Every finite parity cylinder contains arbitrarily large convergent integers

This elementary extension theorem gives a precise limitation of finite
prefix information and a constructive family of positive certificates.

### Theorem 5: every prescribed finite parity word has a power-of-two tail

Let `w` be any nonempty length-`k` word, with `s` one-bits and affine data
`A=3^s`, `D=2^k`, `B>=0`.  There are arbitrarily large positive integers
`n` and integers `h>=2` for which the complete stopped trajectory has
parity word

\[
w0^h
\]

and first reaches one after exactly `k+h` steps.

**Construction.** If `s=0`, take `n=2^(k+h)` directly.  Otherwise
`B` is not divisible by three: at the last odd position `j`, the offset
update is `B=3B_previous+2^j`, and subsequent zeroes leave it unchanged.
Choose `h` satisfying

\[
2^{k+h}\equiv B\pmod{3^s},
\qquad
n=\frac{2^{k+h}-B}{3^s}>2^k.
\tag{14}
\]

Such `h` exist because two generates the units modulo `3^s`.  Its order is
`2*3^(s-1)`, so once one admissible exponent is found, adding arbitrary
multiples of that order makes `h` and `n` arbitrarily large.

For completeness, the order statement follows by induction from

\[
v_3\bigl(2^{2\cdot3^j}-1\bigr)=j+1.
\]

The base is `2^2-1=3`; cubing `1+3^(j+1)u` with `3∤u` raises the valuation
by exactly one.  Reduction modulo three forces the order to be even, and
the displayed valuations force its three-part to be `3^(s-1)`.  This is
the full number `2*3^(s-1)` of units, proving generation of all of them.

Equation (14) makes `n` an integer and gives

\[
An+B=2^{k+h},\qquad C^k(n)=2^h.
\]

Endpoint integrality imposes the unique valid residue for the word, so the
parity-cylinder lemma supplies the actual prefix `w`.  The inequality
`n>2^k` prevents an earlier visit to one within the prefix: after `j<=k`
steps a positive trajectory is at least `n/2^j>1`.  The subsequent `h`
halvings first reach one at their final step.

For the all-odd word `w=1^k`, the formula becomes especially compact:

\[
h\equiv3^{k-1}\pmod{2\cdot3^{k-1}},
\qquad
n=\frac{2^k(2^h+1)}{3^k}-1.
\]

Choosing `h` sufficiently large gives the asserted nonterminal prefix
and power-of-two tail.  Examples from the exact generator include `227`
with prefix `11` and nine following even steps, and `151` with prefix
`1110` and eight following even steps.

The theorem says that no complete finite parity cylinder can consist only
of nonconvergent positive starts.  It does not identify a given start with
one of the convergent lifts, and it does not prohibit proofs that use more
information than a finite parity residue.  The quantifiers are
`for every prefix, there are convergent members`, not `every member of every
prefix class converges`.

## 7. Relation to the existing research and the outstanding step

The report's affine parity certificates are finite-precision pieces of
`Q`: they fix a finite parity prefix and its unique dyadic residue.  Their
strict endpoint inequalities add ordinary size information.  The rational
cycle formula is the same equation used by the compressed-period search.
The exact `v2` shadow length explains why large positive lifts follow
negative rational centers for a long but prescribed time.

The useful new organization for this project is:

- `G` constructs rational terminating trajectories with independent
  recursion totality and automatic parity guards.
- Its integer outputs are exactly the ordinary terminating basin.
- Positive ternary-rational denominator clearing has its own natural rank.
- Universal Collatz remains the exact image-coverage assertion (3), or
  equivalently the denominator-three target in Theorem 4.
- General rationality of the parity code is a separate eventual-periodicity
  target, and finite prefixes cannot certify it merely by fitting rational
  approximants.

No bounded inverse search for the generator index of an arbitrary positive
integer has been justified.  None of the finite checks below supplies that
missing universal statement.

## 8. Exact checks and primary sources

Run from the repository root:

```sh
python collatz_ordinal/rational_bridge/conjugacy/check_conjugacy.py
```

The saved `checks.json` records:

- 1,703 distinct rational parity codes, checked by an independently
  terminating shift-lasso inversion, direct rational Collatz replay and
  the inverse series modulo `2^64`.
- 6,667 generator indices through 10,000, checked against the rational
  conjugacy inversion and direct rational trajectories.
- 1,024 positive integer controls for the denominator-three formula.
- 4,088 positive ternary-rational denominator-clearing traces, checking
  strict natural-rank decrease and exact halving on odd transitions.
- Every one of the 2,046 nonempty binary words through length ten, extended
  constructively to an integer with a power-of-two tail.  The actual prefix
  is replayed; the tail is certified as exact halvings of a power of two.
  The largest constructed tail has 19,683 even steps.

All calculations use exact integers and rational fractions.  These are
finite implementation checks of the supplied proofs, not a new exhaustive
numerical verification record.

Primary attribution:

1. D. J. Bernstein and J. C. Lagarias, **The 3x+1 Conjugacy Map**, Canadian
   Journal of Mathematics 48(6) (1996), 1154–1169.
   [Author-hosted full text](https://websites.umich.edu/lagarias/doc/bernstein.pdf);
   [publisher DOI](https://doi.org/10.4153/CJM-1996-060-x).
   Page 2 gives the parity map, inverse series and denominator-three
   formulation; page 3 states the Periodicity Conjecture.  Appendix A
   identifies the relevant finite-residue bijections with 2-adic isometries.
2. D. J. Bernstein, **A Non-Iterative 2-adic Statement of the 3N+1
   Conjecture**, Proceedings of the American Mathematical Society 121(2)
   (1994), 405–408.
   [Publisher DOI](https://doi.org/10.1090/S0002-9939-1994-1186982-9);
   [author's PDF](https://cr.yp.to/papers/231.pdf).
   The 1996 primary source explicitly attributes its inverse formula and
   rational-preservation result to this paper.  The 1994 full PDF was not
   retrievable through the browser in this session; the relevant formulas
   were read in the 1996 full text and proved independently above.

These references establish classical attribution.  The independent
elementary proofs, finite recursive presentation and exact replay are the
work recorded here; they do not establish literature priority.

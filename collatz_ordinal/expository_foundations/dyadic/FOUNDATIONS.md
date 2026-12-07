# Rational parity and dyadic conjugacy: supporting foundations

This component supplies exposition and small exact controls for the classical
theory used in `research_report/sections/background_dyadic.tex`. It proves no
new Collatz coverage or irrationality theorem. In particular, rationality of a
starting value, rationality of its parity code, and arrival at the cycle
`1,2` are separate statements.

The shortcut convention throughout is

\[
C(x)=\begin{cases}x/2&x\equiv0\pmod2,\\(3x+1)/2&x\equiv1\pmod2.\end{cases}
\]

Binary streams are written with the coefficient of \(2^0\) on the left.
Thus `11000...` denotes the ordinary integer three. A parity stream also runs
from time zero on the left. The matching reading direction does **not** make
a state's binary expansion the same as its parity itinerary.

## 1. Rational parity and exact denominator dynamics

Let \(\mathcal R=\{a/b:a\in\mathbb Z,\ b>0\text{ odd}\}\). Parity of \(a/b\)
means parity of \(a\); it is independent of the odd-denominator representation.
The map preserves \(\mathcal R\).

For a reduced fraction \(a/b\), an even step gives \((a/2)/b\), still reduced.
For an odd step, write \(c=(3a+b)/2\). Since \(b\) is odd,

\[
\gcd(c,b)=\gcd(3a+b,b)=\gcd(3a,b)=\gcd(3,b).
\]

Its next reduced denominator is therefore \(b/\gcd(b,3)\). This includes
negative numerators. The factor of the denominator coprime to six is an
invariant; every odd step removes exactly one factor of three while one is
present. A denominator decrease alone does not bound how long one waits for
the next odd step.

The existing denominator-clearing theorem in the report addresses that wait
for positive \(\mathbb Z[1/3]\): on a representation \(a/3^m\), the integer
rank \(a+3^m\) decreases until \(m=0\). Its scope is that preliminary stage;
it does not settle the later integer orbit. Examples are

\[
1/9\to2/3\to1/3\to1,
\qquad
1/5\to4/5\to2/5\to1/5.
\]

The second cycle shows directly why replacing positive integers by all
positive odd-denominator rationals changes the convergence claim.

## 2. The completion from compatible residues

For nonzero rational \(x\), \(v_2(x)\) is the exponent of two in its numerator
minus that in its denominator. Set \(v_2(0)=+\infty\) and
\(d_2(x,y)=2^{-v_2(x-y)}\). The valuation inequality for sums gives the
ultrametric triangle inequality.

An element of \(\mathbb Z_2\) is a compatible sequence
\(r_k\in\mathbb Z/2^k\mathbb Z\): the residue at precision \(k+1\) reduces to
the residue at precision \(k\). The successive choices produce unique digits
\(b_j\in\{0,1\}\), giving \(x=\sum b_j2^j\). Arithmetic is performed modulo
each \(2^k\). A Cauchy sequence stabilizes at each precision, which proves
completeness; ordinary integer truncations approximate every element.

An odd integer denominator has compatible inverses modulo all \(2^k\), so
\(a/b\mapsto(ab^{-1}\bmod2^k)_k\) embeds \(\mathcal R\) in \(\mathbb Z_2\).
A reduced fraction with even denominator has negative valuation and is
excluded. Thus \(\mathcal R=\mathbb Q\cap\mathbb Z_2\).

Examples: \(-1=(111\ldots)_2\) and
\(-1/3=(1010\ldots)_2=\sum_{j\ge0}4^j\). These are convergent dyadic sums,
although they do not converge as real series. Ordinary inequalities in the
report apply only to ordinary rational or real quantities, not to a presumed
ordering of \(\mathbb Z_2\).

## 3. Finite cylinders and the isometry

For a chronological word \(w\) of length \(k\) with \(s\) ones, write

\[
F_w(x)=\frac{3^s x+\beta(w)}{2^k}.
\]

The offset is determined by \(\beta(\varnothing)=0\),
\(\beta(w0)=\beta(w)\), and
\(\beta(w1)=3\beta(w)+2^{|w|}\). The backwards constructors
\(I_0(y)=2y\), \(I_1(y)=(2y-1)/3\) always have the prescribed parity in
\(\mathbb Z_2\). They show that exactly one residue class follows \(w\):

\[
x\equiv-3^{-s}\beta(w)\pmod{2^k}.
\]

Indeed the entire cylinder consists of
\((2^k y-\beta)/3^s\) as \(y\) ranges over \(\mathbb Z_2\). Extending a word
gives a compatible refinement, so every infinite binary word has exactly one
dyadic starting state.

Define

\[
Q(x)=\sum_{j\ge0}(C^j(x)\bmod2)2^j,
\qquad
S(q)=\frac{q-(q\bmod2)}2,
\qquad
\Phi=Q^{-1}.
\]

It follows at each precision that

\[
Q\circ C=S\circ Q,
\qquad
v_2(Q(x)-Q(y))=v_2(x-y).
\]

Hence the length of the common parity prefix of distinct states is exactly
the valuation of their difference. This is the precision principle used in
the later rational-approximation arguments. It says nothing by itself about
the ordinary size of an integer representative of a long cylinder.

## 4. The inverse series and the two rationality directions

If the ones of a code occur at \(d_0<d_1<\cdots\), finite affine inversion
gives

\[
x=-\sum_{d_i<k}\frac{2^{d_i}}{3^{i+1}}
  +\frac{2^k}{3^s}C^k(x).
\]

The remainder has valuation at least \(k\), independently of the ordinary
growth of the orbit. Thus

\[
\Phi\left(\sum_i2^{d_i}\right)=-\sum_i\frac{2^{d_i}}{3^{i+1}}.
\]

These are the classical parity map and inverse formulas in
Bernstein–Lagarias, equations (1.5)–(1.6), published p. 1155. The present proof
starts from finite inverse branches to make admissibility and the limiting
step explicit. See `SOURCES.md` for the primary publication and its notation.

A binary expansion with a prefix encoding \(P\), length \(d\), followed by a
periodic block encoding \(B\), length \(p\ge1\), has value

\[
q=P+\frac{2^dB}{1-2^p}\in\mathbb Q\cap\mathbb Z_2.
\]

Conversely, for \(q=a/b\) with \(b>0\) odd, repeated binary shifting uses
integer numerators

\[
a_{j+1}=\frac{a_j-b(a_j\bmod2)}2,
\qquad |a_{j+1}|\le\frac{|a_j|+b}2.
\]

All remain in the finite interval with endpoints
\(\pm\max(|a|,b)\). The deterministic recurrence eventually repeats,
proving eventual periodicity of the digits. This is an elementary proof of
the characterization recorded in Conrad, Theorem 3.1. The recurrence here
is the binary shift; replacing it with Collatz is not justified.

Combining this characterization with conjugacy proves:

- \(Q(x)\) is rational **if and only if** the actual orbit of \(x\) is
  eventually periodic.
- A rational code \(q\) has rational initial state \(\Phi(q)\). To see this
  directly, a periodic tail with word length \(p\), odd count \(s\), and
  offset \(\beta\) has state \(y=\beta/(2^p-3^s)\); the finite preceding
  inverse branches preserve rationality.
- The converse inclusion
  \(\Phi(\mathbb Q\cap\mathbb Z_2)\supseteq\mathbb Q\cap\mathbb Z_2\),
  equivalently preservation of rationality by \(Q\), is the classical
  Periodicity Conjecture, not an implication of the binary expansion
  theorem.

The denominator \(2^p-3^s\) is nonzero. For \(s=0\), the periodic point is
zero; for \(s>0\), its denominator before reduction is odd and coprime to
three. Thus rational periodic cycles agree with the denominator dynamics.

Two explicit examples keep the objects separate:

| State | State's binary expansion | Actual parity stream | Parity code |
|---|---|---|---|
| \(1\) | \(1000\cdots\) | \((10)^\infty\) | \(-1/3\) |
| \(1/5\) | \(1(0110)^\infty\) | \((100)^\infty\) | \(-1/7\) |
| \(-1\) | \(1111\cdots\) | \(1111\cdots\) | \(-1\) |

The expression for \(1/5\) is
\(1+2(0+2+4+0)/(1-16)=1/5\). All streams in the table are least-significant
digit first.

Eventual periodicity does not select a particular cycle. For positive
integer inputs, the existing denominator-three criterion in the report
does select the basin of one: \(n\) reaches one if and only if
\(3Q(n)\) is an **ordinary integer**. This is stronger than merely saying
\(Q(n)\) is rational. Membership of \(3Q(n)\) in \(\mathbb Z_2\) is automatic
and is not the condition.

## 5. Exact finite controls and reproducibility

Run from the repository root:

```sh
python collatz_ordinal/expository_foundations/dyadic/verify_dyadic.py
```

The stored `receipt.json` records the exact output and checker hash. The
checker uses only Python's standard library and verifies:

- the denominator formula on every reduced fraction with numerator in
  `[-128,128]` and positive odd denominator at most 63;
- every finite parity cylinder of lengths 1 through 10, comparing actual
  forward iteration with an independently computed affine inverse residue,
  including positive and negative lifts of each class;
- the finite inverse-series identity for those words;
- all pairs of distinct 8-bit residues for the exact isometry;
- selected binary shift expansions, rational periodic cycles, and the
  worked generator and rational-score examples used in the exposition.

These finite checks catch transcription and convention errors. The proofs
above, not these tables, establish the infinite statements. No finite
control is presented as evidence for universal Collatz convergence.

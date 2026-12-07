# Approximation foundations and the existing arithmetic proofs

This component is an expository dependency for the report. It adds no
claim of universal Collatz coverage, no new external logarithmic theorem,
and no claimed historical novelty. The new material supplies elementary
proofs and examples needed to read the existing arithmetic results.

The report chapter is
`research_report/sections/background_approximation.tex`. Its stable labels
have the prefix `bgapprox:`. The accompanying revisions concern only
`arithmetic_reductions.tex`, `arithmetic_approximation.tex`,
`arithmetic_supplement.tex`, and `approximation_audit.tex`.

## 1. The common elementary mechanism

For a reduced rational `a/b`, the height is `max(|a|,b)` and its
logarithmic height is the natural logarithm of that quantity. An
unreduced numerator and denominator still give an upper bound.

If `p` is prime and a nonzero integer `I` is divisible by `p^e`, then
`p^e <= |I|`. Clearing a denominator coprime to `p` consequently gives

\[
M=a/b\quad\hbox{or}\quad
p^{v_p(M-a/b)}\le |bM-a|\le |b|\,|M|+|a|.
\]

The zero alternative must be retained. This single elementary argument
explains the relation between rational height and excessive congruence
precision; it does not provide the much stronger dependence on variable
exponents supplied by logarithmic-form theorems.

The chapter also proves directly, by prime-powering and geometric sums,

\[
v_3(4^n-1)=1+v_3(n),\qquad v_2(9^n-1)=3+v_2(n),
\]

and derives the order `2*3^(a-1)` of two modulo `3^a`. The convergent
ternary logarithm is defined by its series; its first term gives
`v_3(log_3(1+u))=v_3(u)` for nonzero `u in 3 Z_3`.

## 2. Continued fractions and one-sided finite budgets

The convergent recurrences and determinant identity are proved by
induction. Substituting the continued-fraction tail gives the exact
error and the bound `|alpha-p_n/q_n| < 1/(q_n*q_(n+1))`.

The adjacent-fraction identity is particularly useful in the report.
If `a/b < c/d`, `bc-ad=1`, and `a/b < u/v < c/d`, then

\[
v=b(cv-du)+d(bu-av)\ge b+d.
\]

Thus an interval between Stern--Brocot neighbors with denominator sum
larger than a supplied budget contains no rational of that budget.
The existing proof of the exact first-crossing threshold envelope is
expanded to spell out the integer coordinates in this unimodular basis,
the signs forced by the denominator budget, and the exponential
inequality that compares the thresholds.

These real approximants constrain the ratio of powers of two and
three. They do not specify a chronological word, its offset, or its
integer parity guards.

## 3. Simple-root lifting retains the full inverse precision

For `F in Z_p[X]` with `F(a)=0 mod p` and `F'(a)!=0 mod p`, the
chapter constructs the unique next digit of a root by

\[
F(a_n+t p^n)\equiv F(a_n)+t p^nF'(a_n)\pmod{p^{n+1}}.
\]

Compatibility gives a unique root `xi` in the same residue class.
The polynomial difference quotient is a unit in that class, proving
the exact identity

\[
v_p(F(x))=v_p(x-\xi).
\]

The example `6X^4-X+1` has root residues `1,7,16,43,205` modulo
`3,9,27,81,243`, respectively. It is the `r=1` member of the existing
maximal-deficit inverse polynomial after multiplication by a ternary
unit. It illustrates why a full algebraic target retains precision
that can be lost by truncating an associated logarithm.

## 4. A height bound adapted to the inverse polynomial

For integers `D>u>=1` and `c>2B>0`, every root of

\[
P(X)=cX^D-BX^u+B
\]

has complex modulus less than one. Otherwise
`c|z|^D <= 2B|z|^u` contradicts `c>2B`. The primitive minimal
polynomial has leading coefficient `c_f<=c` by Gauss's lemma.
Its nonzero integer constant coefficient bounds each conjugate below
by `1/c_f`, since all the other conjugates have modulus less than one.
The standard absolute logarithmic-height definition therefore gives

\[
\mathrm h(\xi)\le\log c,
\qquad |\operatorname{Log}\xi_i|\le\log c+\pi.
\]

Both the height and the principal-complex-logarithm condition needed
by Yu are thus controlled at every embedding. The report's inverse
polynomial has `c=4*3^K`, `B=2^K`, and
`D=u+3^(r-K+1)`. Its height bound is linear in `K`, while its degree
bound grows with `r-K`. The degree is at most four at `K=r`.
The global algebraic degree is distinguished from the local degree:
an algebraic root lying in `Q_3` has completion `Q_3` at that embedding,
but need not lie in `Q`.

## 5. The deep estimates remain external dependencies

Rhin's universal coefficient-height bound, as explicitly stated in
Siefken Proposition 31, improves an exponentially small elementary
real separation to a polynomial in the exponent size. The chapter
shows how this cancels the exponential scale in the first-crossing
offset. The exponent `13.3`, threshold `H>=2`, and original-source
access limitation are unchanged.

Yu's introductory theorem is described with its algebraic and
nonvanishing hypotheses, global degree, local normalization, ordered
heights, principal complex logarithms, and final-exponent refinement.
The full formula and all existing numerical constants remain in the
audit appendix and existing applications. Neither theorem is claimed
to be proved by the small checker.

The existing main proofs are also expanded at their application points:
the resonant two-phase source comparison now includes its integer-spacing
argument; the ternary center is derived from the inverse congruence;
the algebraic application explains its unit difference quotient and
height cost; the cofactor converse displays the exact offset comparison;
and the first coefficient-crossing proof explains each summand of its
offset. Existing theorem statements, domains, labels, and constants
are preserved.

## 6. Exact controls and scope

`verify_examples.py` uses only Python's standard library and exact integer
or `Fraction` arithmetic. It checks the displayed root residues against
an independent brute-force residue search at small precision, compares
polynomial valuations with distances to lifted roots, checks the
power valuations and multiplicative orders, and certifies the displayed
continued fractions using rational bounds for real logarithms.

The logarithm bounds used only to certify the continued-fraction examples
follow from

\[
\log z=2\sum_{j=0}^{m-1}\frac{y^{2j+1}}{2j+1}+R_m,
\qquad y=\frac{z-1}{z+1},\qquad
0<R_m<\frac{2y^{2m+1}}{(2m+1)(1-y^2)}
\]

for `z>1`; integrating the geometric series for `2/(1-y^2)`
proves the formula. No floating-point logarithm is used.

The checker additionally compares the one-sided-neighbor envelope with
an exhaustive exact scan of the existing threshold for small supplied
budgets. It verifies preservation of every preexisting theorem,
proposition, lemma, corollary, and definition statement and label in the
four edited report sections, relative to the recorded Git base.
The receipt records these finite controls and file hashes. They support
the exposition and examples; the general statements rely on their
displayed mathematical proofs and cited external theorems.

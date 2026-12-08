# Bernstein 1994 and Bernstein–Lagarias 1996: notation, scope, and project bridges

Date: 8 December 2026.

Status: primary-paper audit and independent explanatory derivations. This
note supplies attribution, checks conventions, and relates classical dyadic
coding to existing project formulas. It proves no new uniform descent,
parity-balance, rationality-preservation, or terminal-carry theorem. The
unrecovered late claims in the
[continuation checkpoint](../../CONTINUATION.md) remain unrecovered.

## 1. Primary sources and precise locations

### Bernstein 1994

Daniel J. Bernstein, *A non-iterative 2-adic statement of the 3N+1 conjecture*,
Proceedings of the American Mathematical Society **121** (1994), no. 2,
405–408.

- [DOI](https://doi.org/10.1090/S0002-9939-1994-1186982-9).
- [Publisher PDF][B94].
- [Author PDF](https://cr.yp.to/papers/231.pdf); the
  [author-site cache](https://cr-yp-to.viacache.net/papers/231.pdf) was accessible
  during this audit.

The inverse series is on pp. 405–406, equations (1)–(3). Theorem 1,
p. 406, uses the **ordinary** map, with odd step \(3N+1\), and a code map
\(H\) whose odd step subtracts one. Theorems 2–3, p. 406, give the
denominator-three equivalence. Corollary 1, p. 407, proves
\(\Phi(\mathbb Q\cap\mathbb Z_2)\subseteq\mathbb Q\cap\mathbb Z_2\); equality
is stated separately as a conjecture. Corollary 2, p. 407, concerns
2-adic nondifferentiability. The odd-\(A,B\) extension is on p. 408.
The author copy has its own page numbers 1–4; printed article pages are
used here.

### Bernstein–Lagarias 1996

Daniel J. Bernstein and Jeffrey C. Lagarias, *The 3x+1 Conjugacy Map*,
Canadian Journal of Mathematics **48** (1996), no. 6, 1154–1169.

- [DOI](https://doi.org/10.4153/CJM-1996-060-x).
- [Published PDF][BL96].
- [Author copy](https://websites.umich.edu/lagarias/doc/bernstein.pdf).

Equations (1.1)–(1.6), pp. 1154–1155, use the shortcut map, binary shift,
parity code, and inverse series. Page 1155 distinguishes the proved rational
image inclusion from the Periodicity Conjecture. The main investigation
iterates \(\Phi\), not \(T\) (p. 1156). Theorem 3.1, p. 1160, propagates
inertness from \(\sigma_n(x),\sigma_{n+1}(x)\) to \(\sigma_{n+2}(x)\)
when \(|\sigma_n(x)|\ge4\); subsequent lifts keep doubling. Corollary 3.1A
gives \(\operatorname{order}(\Phi_n)=2^{n-4}\) for \(n\ge6\).
The odd-fixed-point and finiteness statements on pp. 1157–1158 are
conjectures. General parameters occur in (4.1)–(4.2), p. 1160.
Appendix A, especially Corollary A.3, pp. 1166–1167, treats isometry;
Theorems B.1–B.2, pp. 1168–1169, treat a broader shift-conjugate class.
The normalization caution in Section 7 below concerns p. 1156.

[B94]: https://www.ams.org/proc/1994-121-02/S0002-9939-1994-1186982-9/S0002-9939-1994-1186982-9.pdf
[BL96]: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6975BB4A8C46CF6842217043AAF9EC13/S0008414X0004606Xa.pdf/3x_1_conjugacy_map.pdf

## 2. Fix the direction of the map and the clock

The notation used below agrees with the project's
[dyadic foundations](../../collatz_ordinal/expository_foundations/dyadic/FOUNDATIONS.md)
and [report background](../../research_report/sections/background_dyadic.tex).
Write

\[
T(x)=
\begin{cases}
x/2,&x\equiv0\pmod2,\\
(3x+1)/2,&x\equiv1\pmod2,
\end{cases}
\qquad
S(q)=\frac{q-(q\bmod2)}2,
\]

\[
Q(x)=\sum_{j\ge0}\epsilon_j(x)2^j,\qquad
\epsilon_j(x)=T^j(x)\bmod2,\qquad
\Phi=Q^{-1}.
\]

Thus \(Q\) sends a **state to its chronological parity code**, while
\(\Phi\) sends a **code to its state**. In the project, the same shortcut
state map is usually written \(C\).

| Object | Meaning | Identity |
|---|---|---|
| \(Q=\Phi^{-1}\) | State to parity code | \(Q\circ T=S\circ Q\) |
| \(\Phi\) | Parity code to state | \(T\circ\Phi=\Phi\circ S\) |
| \(\Phi_n\) | Permutation induced by \(\Phi\bmod2^n\) | Iterates the coding transformation |
| \(T^k\) | \(k\) shortcut steps | \(T^k=\Phi\circ S^k\circ Q\) |

In particular, \(\Phi^k\) and \(T^k\) are different iterates. A theorem about
the permutation cycles of \(\Phi_n\) does not by itself bound a Collatz
orbit's ordinary size or give a descent time.

For the 1994 convention define instead

\[
C_{\mathrm{ord}}(x)=
\begin{cases}x/2&x\text{ even},\\3x+1&x\text{ odd},\end{cases}
\qquad
H(q)=
\begin{cases}q/2&q\text{ even},\\q-1&q\text{ odd}.\end{cases}
\]

The same \(\Phi\) satisfies \(C_{\mathrm{ord}}\Phi=\Phi H\).
For odd \(q\), its first \(H\)-step clears the lowest one without moving
the higher bits; the next step divides by two. Therefore

\[
H^2(q)=\frac{q-1}{2}=S(q),\qquad
C_{\mathrm{ord}}^2(\Phi(q))
=\frac{3\Phi(q)+1}{2}=T(\Phi(q)).
\]

For even \(q\), only one ordinary step is required. A length-\(k\)
shortcut prefix containing \(s\) odd inputs therefore takes \(k+s\)
ordinary steps. For example, the shortcut prefix
\(3\to5\to8\to4\) has parity word \(110\), but its ordinary expansion is
\(3\to10\to5\to16\to8\to4\).
The digits of \(Q\) are not the parity stream of this expanded ordinary
trajectory. This distinction is essential when importing a theorem with
a step count or a specified horizon.

## 3. Independent derivation of the finite and infinite coding identities

These calculations restate classical coding in the project's conventions;
they are not novelty claims.

### 3.1 One actual word is one residue class

Let \(w=\epsilon_0\cdots\epsilon_{k-1}\), with
\(s=\sum_{j<k}\epsilon_j\). Its formal branch composition is

\[
T_w(x)=\frac{3^s x+\beta(w)}{2^k}.
\]

The inverse branch constructors

\[
I_0(y)=2y,\qquad I_1(y)=\frac{2y-1}{3}
\]

have the required parities for every \(y\in\mathbb Z_2\).
Applying the constructors backwards through \(w\) gives exactly

\[
x=\frac{2^k y-\beta(w)}{3^s},\qquad y\in\mathbb Z_2.
\]

Consequently the actual cylinder is

\[
x\equiv-3^{-s}\beta(w)\pmod{2^k}.                 \tag{3.1}
\]

This is a statement about actual parities, not just a formal affine
formula. It also shows that every finite word has infinitely many
positive integer representatives. A word determines one residue class;
it does not determine one positive integer or its infinite future.

Compatible cylinders for all prefixes give \(Q\) and \(\Phi\) as
bijections of \(\mathbb Z_2\). Two states have the same first \(k\) parities
exactly when they are congruent modulo \(2^k\), so

\[
v_2(Q(x)-Q(y))=v_2(x-y).
\]

This direct argument is enough for the project's use of the isometry; no
theorem about iteration of \(\Phi\) is needed.

### 3.2 The inverse series and its precise remainder

Let the ones of the code occur at
\(0\le d_0<d_1<\cdots\). Inverting a finite actual prefix yields

\[
x=-\sum_{d_i<k}\frac{2^{d_i}}{3^{i+1}}
  +\frac{2^k}{3^s}T^k(x).                       \tag{3.2}
\]

Because \(T^k(x)\in\mathbb Z_2\), the remainder has valuation at least
\(k\). Thus

\[
\Phi\!\left(\sum_i2^{d_i}\right)
   =-\sum_i\frac{2^{d_i}}{3^{i+1}}.              \tag{3.3}
\]

The sequence may be finite or empty. No ordinary boundedness or Collatz
convergence assumption enters the limit. The indices here start at zero;
the 1996 inverse-series display starts its index at one.

Splitting off the first digit also gives useful independent checks:

\[
\Phi(2q)=2\Phi(q),\qquad
\Phi(1+2q)=\frac{2\Phi(q)-1}{3}.
\]

In particular,
\(\Phi(0)=0\), \(\Phi(1)=-1/3\),
\(\Phi(-1)=-1\), and \(\Phi(-1/3)=1\).
Confusing a code with its state reverses the last pair.

## 4. Rationality, periodicity, and the denominator-three condition

Put \(\mathcal R=\mathbb Q\cap\mathbb Z_2\).
The following implications are proved here to make their directions
unambiguous.

### 4.1 Rational code is equivalent to eventual periodicity of the orbit

A binary sequence with a prefix of length \(h\), value \(P\), followed by
a repeating block of length \(p\ge1\), value \(B\), has dyadic value

\[
q=P+\frac{2^hB}{1-2^p}\in\mathcal R.
\]

Conversely, for \(q=a/b\), \(b>0\) odd, repeated application of \(S\)
keeps denominator \(b\) and changes the integer numerator by

\[
a_{j+1}=\frac{a_j-b(a_j\bmod2)}2,\qquad
|a_{j+1}|\le\frac{|a_j|+b}{2}.
\]

The integer numerators stay bounded, so one repeats. Their subsequent
digits are periodic. Hence rationality of a dyadic number is equivalent
to eventual periodicity of its binary digits.

Apply this to \(Q(x)\). If its digits repeat after time \(h\), then
\(S^{h+p}Q(x)=S^hQ(x)\). Conjugacy and injectivity give
\(T^{h+p}(x)=T^h(x)\). The converse follows by coding an eventually
periodic orbit. A periodic state \(y\), with period word of length \(p\)
and odd count \(a\), satisfies

\[
y=\frac{3^a y+\beta}{2^p},\qquad
y=\frac{\beta}{2^p-3^a}.
\]

The denominator is nonzero and odd. Inverting any preceding finite prefix
then shows that the original state \(x\) is rational as well.
We have proved

\[
Q(x)\in\mathcal R
\quad\Longleftrightarrow\quad
\text{the \(T\)-orbit of \(x\) is eventually periodic},
\]

\[
\Phi(\mathcal R)\subseteq\mathcal R.             \tag{4.1}
\]

The reverse inclusion
\(\mathcal R\subseteq\Phi(\mathcal R)\), equivalently
\(Q(\mathcal R)\subseteq\mathcal R\), is the missing direction in the
Periodicity Conjecture. It must not be inferred from (4.1).
Even eventual periodicity of every positive integer would still require
identifying which positive integer cycles occur before concluding that
every orbit reaches \(1\).

### 4.2 Why denominator three selects the desired positive integer basin

For every positive integer \(n\),

\[
n\text{ reaches }1
\quad\Longleftrightarrow\quad
Q(n)\in\tfrac13\mathbb Z
\quad\Longleftrightarrow\quad
3Q(n)\in\mathbb Z.                              \tag{4.2}
\]

Here the final \(\mathbb Z\) means **ordinary integers**. Membership in
\(\mathbb Z_2\) would be automatic and provide no information.

For the forward implication, if \(T^k(n)=1\), then
\(Q(n)=P+2^kQ(1)=P-2^k/3\) for an integer prefix \(P\).

For the converse, write \(q=Q(n)=m/3\), with \(m\in\mathbb Z\).
Under \(S\), its numerator follows

\[
m\longmapsto
\begin{cases}
m/2,&m\text{ even},\\
(m-3)/2,&m\text{ odd}.
\end{cases}
\]

If \(m>0\), it strictly decreases until reaching
\(\{-2,-1,0\}\). If \(m<-3\), it increases until entering
\(\{-3,-2,-1,0\}\). This finite set has the fixed points \(0,-3\)
and the two-cycle \(-1,-2\). The corresponding code cycles are
\(0\), \(-1\), and \(-1/3,-2/3\); applying \(\Phi\) gives state
cycles \(0\), \(-1\), and \(1,2\).
A positive integer trajectory remains positive, so only the last is
possible. This proves (4.2).

The broader statement \(Q(n)\in\mathcal R\) does not perform that
cycle selection. For example, direct calculation gives

\[
Q(1/5)=-1/7,\qquad
1/5\longmapsto4/5\longmapsto2/5\longmapsto1/5.
\]

This example concerns positive rational states, not an additional
positive integer cycle.

### 4.3 Quantifiers and topology

At a fixed precision, (3.1) gives uniform counts over a complete residue
system. It gives no exceptional-set exclusion for a specified integer.
The set of eventual periodicity codes is \(\mathcal R\), which is
countable; its state image is countable too. Both are therefore null
for dyadic Haar measure, although the positive integers themselves are
also a countable null set. A full-measure statement in \(\mathbb Z_2\)
cannot decide a statement about every positive integer.

Nor should this be confused with natural density among positive
integers: a statement about a fixed finite union of residue classes
translates to that density, but an infinite orbit property requires
additional work. None of these measure observations proves or refutes
integer Collatz convergence.

## 5. Three precise bridges to the existing project

### 5.1 The extra terminal bit is part of actualness

Let \(z\) be an odd positive source and let
\(a_1,\ldots,a_n\ge1\) be proposed Syracuse valuations. Define

\[
S_0=0,\qquad S_j=\sum_{i=1}^j a_i,\qquad
B_n=\sum_{i=0}^{n-1}3^{n-1-i}2^{S_i}.
\]

The associated shortcut word is

\[
w=1\,0^{a_1-1}\,1\,0^{a_2-1}\cdots1\,0^{a_n-1},
\]

of length \(S_n\), with formal endpoint
\((3^n z+B_n)/2^{S_n}\).
All \(n\) proposed valuations are exact if and only if

\[
3^nz+B_n\equiv2^{S_n}\pmod{2^{S_n+1}}.          \tag{5.1}
\]

**Proof.** An actual valuation segment follows \(w\) and has an odd
terminal state. Conversely, append a terminal parity bit \(1\) to \(w\).
The cylinder calculation for this length-\(S_n+1\) word gives precisely
(5.1). Within that cylinder every intermediate division is valid, each
successive prescribed odd input occurs, and the last endpoint is odd.
Equivalently, the source is the single class

\[
z\equiv3^{-n}(2^{S_n}-B_n)\pmod{2^{S_n+1}}.
\]

The weaker divisibility by \(2^{S_n}\) permits an even last endpoint.
For example, \(z=5\), \(n=1\), \(a_1=2\) satisfies
\(4\mid3z+1=16\), but its actual valuation is \(4\), not \(2\).

This reformulates existing actualness arithmetic. It supplies no
original-target barrier, no bound on the horizon, and no terminal carry
exclusion for the prescribed residual source. Those requirements still
have to be imposed together with (5.1); allowing an arbitrary source
would change the problem.

### 5.2 The chronological completion is the same inverse identity

To avoid overloading the parity-map symbol \(Q\), denote the project's
chronological sum here by

\[
A_n=\sum_{i=1}^n\frac{2^{S_{i-1}}}{3^i}
    =\frac{B_n}{3^n}.
\]

For an actual odd orbit \(z=y_0,y_1,\ldots\), direct iteration gives

\[
A_n+z=\frac{2^{S_n}}{3^n}y_n.                   \tag{5.2}
\]

The odd-input positions in its shortcut parity code are \(S_0,S_1,\ldots\).
Equation (3.3) therefore gives \(A_n\to-z\) in \(\mathbb Z_2\);
indeed the error in (5.2) has valuation exactly \(S_n\).
This matches the statement already present in
[affine completions background](../../research_report/sections/affine_completions_background.tex).

There is no corresponding unconditional real limit. At \(z=1\), every
Syracuse valuation is \(2\), and

\[
A_n=\sum_{i=1}^n\frac{4^{i-1}}{3^i}
    =\left(\frac43\right)^n-1.
\]

It tends dyadically to \(-1\) and tends in the real sense to \(+\infty\).
The project's real convergence argument has separate hypotheses,
including its stated nonrepetition condition. Changing the completion
does not remove those hypotheses.

### 5.3 What the residual checkpoint specialization adds

The [actual-parity section](../../research_report/sections/actual_parity.tex)
already proves, for \(r=2u+\epsilon\),

\[
\mathcal H_0(u)=\frac{3\,9^{9^u+1}+13}{64},\qquad
\mathcal H_1(u)=\frac{3\,9^{3\cdot9^u+1}+29}{64}.
\]

For distinct nonnegative integers \(u,v\), the elementary identity
\(v_2(9^a-9^b)=3+v_2(a-b)\) gives

\[
\begin{aligned}
v_2\!\left(3\bigl(
9^{3^\epsilon9^u+1}-9^{3^\epsilon9^v+1}
\bigr)\right)
&=3+v_2(3^\epsilon(9^u-9^v))\\
&=6+v_2(u-v).
\end{aligned}
\]

Dividing by \(64\) yields

\[
v_2(\mathcal H_\epsilon(u)-\mathcal H_\epsilon(v))
=v_2(u-v).                                    \tag{5.3}
\]

The checkpoint values are integral: \(9^u\equiv1\bmod8\),
the order of \(9\bmod64\) is \(8\), and the two numerators reduce
respectively to \(3\cdot17+13\) and \(3\cdot33+29\) modulo \(64\).
Equation (5.3) induces a permutation at every finite precision and hence
a bijective isometry on the dyadic completion.

Composition with the classical \(Q\) is again an isometry.
Thus every length-\(q\) tail word corresponds to one \(u\bmod2^q\),
or one \(r\bmod2^{q+1}\) in a fixed parity branch. This particular
nested-power application is the project's specialization; the general
parity-cylinder machinery is classical.

The limits of that specialization are already correctly stated in the
report. At fixed \(q\), exactly \(\binom qa\) parameter classes have
\(a\) odd bits. This does not bound every prescribed integer parameter
at the moving horizon \(q=4L_r\), where \(L_r=2\cdot3^r+1\).
The all-odd infinite word corresponds to state \(-1\), and the
unique dyadic parameter producing it is not a nonnegative integer,
since each such integer has a positive checkpoint. Solving every finite
prefix therefore does not construct an integer counterexample or prove
the proposed all-parameter balance bound.

To retain the original descent scale, write \(N_r=2^{L_r}-1\).
The checkpoint follows \(L_r+6\) shortcut steps with \(L_r+2\) odd
inputs. If \(A_r(q)\) counts odd inputs in its next \(q\) actual steps,
the coefficient accumulated from \(N_r\) is

\[
\frac{3^{L_r+2+A_r(q)}}{2^{L_r+6+q}}.
\]

The report's proved conditional criterion is

\[
A_r(4L_r)\le\left\lfloor\frac{17L_r}{8}\right\rfloor
\quad\Longrightarrow\quad
\text{descent below \(N_r\) by shortcut time \(5L_r+6\)},
\qquad r\ge1.
\]

The all-\(r\) premise remains a proposed target. A bound showing
contraction relative only to the checkpoint would discard the initial
growth and would not establish this conclusion.

## 6. Exact relationship to the cosine interpolation

For the entire function

\[
F(z)=z+\frac14-\left(\frac z2+\frac14\right)\cos(\pi z),
\]

one has \(F(n)=T(n)\) for every integer \(n\), so \(F^j(n)=T^j(n)\).
Writing \([q]_j=S^j(q)\bmod2\) for digit \(j\) of a dyadic code gives
the exact identity

\[
\cos(\pi F^j(n))=1-2[Q(n)]_j.
\]

Thus the cosine observable along an integer orbit is already encoded by
the parity code. This identity does not extend \(Q\) to a holomorphic
conjugacy or identify the complex and dyadic topologies.

Differentiation gives

\[
F'(n)=
\begin{cases}1/2&n\text{ even},\\3/2&n\text{ odd},\end{cases}
\qquad
(F^k)'(n)=\frac{3^{\sum_{j<k}[Q(n)]_j}}{2^k}.
\]

The multiplier is exactly the linear coefficient of the actual affine
word. This connects the interpolation to the existing parity-count
target; it supplies no bound on that count. Moreover, replacing \(F\)
by \(F+\sin(\pi z)G(z)\), with entire \(G\), preserves all integer
orbits but changes its derivative at \(n\) by \(\pi(-1)^nG(n)\).
The displayed derivative formula is a property of this chosen
interpolation, not an invariant of every complex extension.

The separate [holomorphic extension note](HOLOMORPHIC_EXTENSIONS.md)
records the analytic discussion. The 2-adic nondifferentiability result
located in Section 1 concerns \(\Phi\) and its inverse on \(\mathbb Z_2\);
it is not a nondifferentiability assertion about the entire function \(F\).

## 7. Normalization warning for the parameter-scaling sentence

This is a narrowly scoped check of a sentence on published p. 1156 of
[Bernstein–Lagarias][BL96]. It does not affect the parity formulas or
the \(3x+1\) results used above.

Let \(T_{3,k}\) have even branch \(x/2\) and odd branch \((3x+k)/2\).
For odd \(k\), multiplication \(M_k(x)=kx\) really does give

\[
T_{3,k}=M_k\circ T_{3,1}\circ M_k^{-1}.
\]

However, retaining the **same binary shift \(S\)** and the canonical
series normalization gives

\[
\Phi_{3,k}(q)
=-k\sum_{i\ge0}\frac{2^{d_i}}{3^{i+1}}
=M_k\circ\Phi_{3,1}(q).                        \tag{7.1}
\]

This is left composition, not conjugation of \(\Phi_{3,1}\).
Indeed, from the explicit finite series,

| \(q\bmod4\) | \(\Phi_{3,1}(q)\bmod4\) | \(\Phi_{3,3}(q)\bmod4\) |
|---|---|---|
| \(0\) | \(0\) | \(0\) |
| \(1\) | \(1\) | \(3\) |
| \(2\) | \(2\) | \(2\) |
| \(3\) | \(3\) | \(1\) |

The first permutation is the identity; the second swaps \(1\) and \(3\).
Their permutation-cycle structures differ. This follows directly from
(7.1), which agrees with equation (4.2) on published p. 1160.

The scaling sentence on p. 1156 should therefore not be imported as an
identical-cycle-structure theorem for all these canonically normalized
\(\Phi_{3,k}\). Conjugating both source and target coordinates would
also change the source shift to \(M_kSM_k^{-1}\); that is a different
normalization. The two published pages were checked visually, so this
warning is not based solely on an OCR discrepancy.

## 8. Integration recommendation and remaining obligations

The existing dyadic exposition already has the correct \(Q/\Phi\)
orientation, inverse series, rationality directions, and finite-cylinder
scope. Its use of Bernstein–Lagarias is appropriate. Add Bernstein 1994
as the direct attribution for the explicit inverse formula and
denominator-three reformulation when next updating the bibliography;
retain the ordinary/shortcut conversion in any explanation of that paper.

The useful project connections are (5.1), the exact source condition;
(5.2), the chronological completion identity; and (5.3), the already
proved residual checkpoint isometry. These identify common arithmetic
and remove duplication. They do not add the source-specific restriction
needed at the objective horizon.

For the residual problem, a substantive new theorem must still control
the prescribed parameter together with the original target, actual
valuations, horizon, and guards. It could take the form of the stated
uniform parity-count bound, or an independently proved exclusion of the
remaining terminal carry configuration. Merely re-encoding that
configuration in \(Q\), \(\Phi\), or a cosine observable is equivalent
bookkeeping. An eventual-periodicity theorem would also need cycle
selection before establishing positive-integer convergence.

### Checks made in this audit

The full primary texts were read; the published 1996 normalization and
threshold displays and the author 1994 displays were also inspected as
rendered pages. The publisher-indexed 1994 text supplied printed-page
locations. The project files linked above, the dyadic source ledger,
AGENTS.md, and CONTINUATION.md were reviewed. The identities and small
examples in this note are justified by the displayed algebra. No
historical computation was rerun, no Lean validation was performed, and
no unrecovered late result was used as a premise.

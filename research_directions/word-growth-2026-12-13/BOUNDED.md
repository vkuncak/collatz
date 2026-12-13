# A fixed number of landings has the same growth exponent as one

Throughout, logarithms are to base two. Put $\kappa=\log 3$,
$\Delta=1-\kappa/2>0$ and $S=27\mathbb N_0+20$. An arrival is a
visit to $S$ at a shortcut date in $1,\ldots,t$. Count repeats.
Write $L$ for the first positive return, stopping at 1, and $F$
for the induced map on indices.

## Statements

**Theorem.** Fix $J\ge0$. Uniformly for positive starts $x\to\infty$
and all times $t$ with at most $J$ arrivals,
$$
 T^t(x)\le x^{\kappa+o(1)}.
$$
Consequently, for each fixed $j\ge1$,
$$
 \limsup_{x\to\infty,\ x\in S}\frac{\log L^j(x)}{\log x}
 =\limsup_{k\to\infty}\frac{\log(1+F^j(k))}{\log k}=\kappa .
$$

In particular a sequence with $T^t x>x^{\kappa+\epsilon}$ for a
fixed $\epsilon>0$ and $x\to\infty$ must have **a number of arrivals
tending to infinity**. This covers every shortcut time, including
stops between landings. At $t=k+3n$, a winner meeting the [fixed-time
threshold](README.md) with $n/k$ bounded below by a positive constant
would have to pass this test.

**More information.** Let $A$ count steps with both residues equal to
26 modulo 27. These steps are odd. Set $P=t-A$. If the endpoint
$y=T^t(x)$ is at least $x^\delta$ for fixed $\delta>0$ and the arrival
count is bounded, then
$$
\begin{aligned}
 A&\le \log(x+1)-\kappa v_3(x+1)+o(\log x),\\
 \log(y+1)&\le \kappa\log(x+1)-\kappa(\kappa-1)v_3(x+1)
                   -\Delta P+o(\log x).
\end{aligned}
$$
In particular, reaching $x^{\kappa-o(1)}$ under a bounded arrival
count requires $P=o(\log x)$, $v_3(x+1)=o(\log x)$ and
$t\sim A\sim\log x$. The estimates are ineffective. They allow
unbounded factors of subpower size, such as the earlier
[two-climb logarithmic gain](../landing-weights-2026-12-13/PEAKS.md).

## 1. Pieces separated by the visits

Use the residue table from the [one-return proof](../landing-dynamics-2026-12-12/GROWTH.md).
Here it is shifted up by one level and extended to nonunits.

| Level $f$ | Residues modulo 27 | $W$ |
|---|---|---:|
| 3 | multiples of 3, and 1, 7, 10, 16, 19, 25 | 64 |
| 2 | 2, 5, 11, 14, 20, 23 | 112 |
| 1 | 4, 8, 13, 17, 22 | 196 |
| 0 | 26 | 343 |

For a step $z\mapsto z'=Tz$ with parity $b$, provided it is neither
an arrival nor a $26\to26$ step, the table gives
$$
 2b+f(z')\le 1+f(z),\qquad
 3^b W(z)+(1-b)\le 2W(z').
$$
This can be checked on residues modulo 54. In particular, an odd input
divisible by three goes to 5 modulo 9. A step leaving 26 goes to 13,
whose next step necessarily arrives in $S$.

Split the walk at arrivals and into maximal stretches of the two
types, keeping arrivals as singleton pieces. Keep an exit from 26
as a singleton too. There are at most $4J+4$ pieces. Indeed between
successive arrivals there is at most one stretch of $26\to26$,
and after leaving 26 only the arrival can follow. The last stretch
can end with the walk itself. No condition is imposed on the first
residue of the walk.

For each piece of length $p$ with $h$ rises use the shifted affine form
$$
 2^p(z_{\rm out}+1)=3^h(z_{\rm in}+1)+C,\qquad C\ge0.
$$
For a $26\to26$ stretch, $h=p$, $C=0$ and $2^p\mid z_{\rm in}+1$.
For every other piece
$$
   2h\le p+3,\qquad C\le343\cdot2^p.
$$
Indeed the first table inequality telescopes. For the second, apply
the affine map to $W(z_{\rm in})$ in the shifted coordinate. The
second table inequality bounds the output by $W(z_{\rm out})$.
The two bounds also hold directly for a singleton.

Every such ordinary piece therefore takes shifted value $u$ to at most
$3^{3/2}(\sqrt3/2)^p u+343$. A stretch of $p$ self steps takes it to
at most $u^\kappa$. Applying these inequalities to prefixes and
suffixes of the bounded list of pieces shows that, when $y\ge x^\delta$,
all the shifted values at piece boundaries lie between $x^c$ and $x^D$
for constants $c>0,D<\infty$ depending only on $J,\delta$ and large
enough $x$. Each ordinary piece then has $p=O(\log x)$ by its exponential
decay bound. Each self stretch has $p\le\log u$. Thus $t=O(\log x)$.

### A sharper test before using number theory

Let $j$ be the actual arrival count, $h$ the odd count, $e=t-h$
and $q(z)$ the indicator of residues $4,13,22$. Put $f$ as in the
table. With no assumption on $j$,
$
 2h+f(y)\le t+A+2j+f(x),\qquad
 j+q(y)\le e+q(x),\qquad f(x)+2q(x)\le3 .
$
The first inequality telescopes the grade, paying one for each
self step and at most two per arrival. For the second, only a point
with $q=1$ can enter the section and only a fall can reach such a
point. Thus an arrival spends one stored bit. At most one is stored
at the start. All three inequalities follow stepwise by reduction
modulo 54.

Consequently a nonnegative score at $t=k+3n$, which means $e\le n$,
requires
$
 A\ge \max(k+n-2j-3,k-n-3).
$
[VisitPieces.lean](../../lean/Collatz/VisitPieces.lean) proves this
test, the $4j+4$ decomposition and the piece inequalities in the
fast project. [Eight checks](../../lean/visit_pieces_verification.txt)
include the link to the landing clock. The table uses kernel reduction.

## 2. The arithmetic step

Here is the special case of the rational $S$-adic Subspace Theorem
we need. The places in this paragraph are $\infty,2,3$, unrelated
to our landing section. For fixed linearly independent rational
linear forms at each place, integral vectors of sufficiently large
sup norm $X$ for which the product of all local absolute values of
the forms is less than $X^{-\eta}$ lie in finitely many proper
rational subspaces, for any fixed $\eta>0$. See [the version used
in the report](../../research_report/sections/paper173_algebra.tex)
and [Bilu's exposition](https://arxiv.org/abs/0907.2098).
One may use the formulation for primitive vectors. Dividing by the
gcd only reduces the product, since $d|d|_2|d|_3\ge1$ for an integer
$d>0$, and bounded primitive vectors give finitely many lines.

**Lemma.** Take a bounded number of positive integers $Y_i$ beside
an integer $X=3^a u>0$ tending to infinity, with every $Y_i=o(X)$.
Suppose $Y_i=2^{a_i}3^{b_i}c_i$ with all exponents nonnegative and
$2^t\mid l_0 X+\sum l_iY_i$ for fixed integer coefficients with
$l_0\ne0$. Then
$$
 t\le \log u+\sum_i\log c_i+o(\log X).
$$

**Proof.** Fix the dimension on a subsequence. For no further
coordinates this follows directly by taking the binary valuation.
Otherwise choose the coordinate forms at infinity and at 3. At 2
replace the first form by the displayed linear combination.
Independence follows from $l_0\ne0$. The product is at most
$u\,2^{-t}\prod c_i$. A fixed fractional violation gives a finite
list of rational hyperplanes containing the exceptional vectors.
Pass to one such hyperplane and clear denominators in its equation.
Its coefficient on $X$ must vanish by $Y_i=o(X)$. Pick a nonzero
coefficient $d_j$ on one of the other coordinates. Multiply the
divisible form by $d_j$ and subtract $l_j$ times the relation.
The resulting fixed form still has a nonzero first coefficient and
the same divisibility, with one fewer coordinate. Removing a factor
$c_j\ge1$ preserves the violation. Induction gives the contradiction.

This is a simpler instance of the [earlier dictionary argument](../shifted-runs-2026-12-12/DICTIONARY.md).
Here each occurrence is charged separately. We need neither the
Laurent box construction nor an assumption that the auxiliary
coordinates are independent. [Forms.lean](../../lean-mathlib/CollatzAnalysis/Forms.lean)
takes the stated special case `SubspaceAtTwo` as an explicit hypothesis.
`separated_budget` and `list_budget` prove the finite version including
the exceptional-set elimination. They use integer upper bounds on the
logarithms, costing at most a constant for each of the fixed number
of coordinates.

## 3. Only the self steps are left to pay for

Let $h$ be the total rise count. Clear denominators in the composed
affine maps of part 1. Each nonzero piece correction contributes a
single coordinate,
$$
 2^t(y+1)=X+\sum_i Y_i,\qquad X=3^h(x+1),\qquad
 Y_i=2^{p_{\rm before}}3^{h_{\rm after}} C_i .
$$

All coordinates are nonnegative. If $w$ is the shifted output of
piece $i$, then
$$
 \frac{Y_i}{2^t(y+1)}
 \le\frac{C_i}{2^{p_i} w}\le\frac{343}{w}.
$$
Indeed the later pieces add only nonnegative corrections. The
bounded number of terms and the lower bound on $w$ show that
$\sum Y_i=o(X)$. Take $u=(x+1)/3^{v_3(x+1)}$ in the lemma.
We have $\log X=O(\log x)$ and $\sum\log C_i\le P+O_J(1)$
over the nonzero terms. Hence
$$
 A+P=t\le\log u+P+o(\log x).
$$

This cancellation is the point of keeping the time spent outside
the self steps. The ordinary pieces may have arbitrary internal
parities. Only a bounded number of their affine offsets occurs.
Finally $h\le A+P/2+O_J(1)$, so the same identity gives
$$
 \log(y+1)=\log(x+1)+\kappa h-t+o(1)
 \le\log(x+1)+(\kappa-1)A-\Delta P+O_J(1).
$$
Substitution proves both refined estimates. The upper exponent
for arbitrary endpoints follows by ignoring values below $x$.

### Finite version checked with Mathlib

[Columns.lean](../../lean-mathlib/CollatzAnalysis/Columns.lean) imports
the piece proof. It constructs the $Y_i$, proves the composition
identity, and supplies the dominance estimate for any fixed factor
when the **endpoint alone** exceeds a cutoff. In particular the
proof of dominance avoids assuming a lower bound on the trajectory.
It uses $z_{\rm out}+1\le400(z_{\rm in}+1)^2$ per piece. Backwards
through a bounded number of pieces this is enough for every boundary
value to exceed any prescribed constant.

Let $d$ bound the number of pieces and $r$ be a positive integer.
Given `SubspaceAtTwo`, `chain_budget` proves that there is a cutoff
depending only on $d,r$ beyond which each factorization $x+1=u3^v$
gives
$
 rA\le r(\lfloor\log u\rfloor+1+9d)+
           \lfloor\log(x+1)\rfloor+1+2h,\qquad
 2^t(y+1)\le 2(x+1)3^h.
$
This is enough for the exponent argument. The imprecision $2h/r$
can be absorbed in the same estimate as the decrease from ordinary
steps, since $r$ can be arbitrarily large.

### Formal real estimates

[Visits.lean](../../lean-mathlib/CollatzAnalysis/Visits.lean) proves
the full upper bound given only `SubspaceAtTwo`. It obtains a slightly
stronger uniformity statement. Given $J$ and $\epsilon>0$, put
$D=1+9(4J+4)$. Once $y+1$ exceeds a cutoff depending only on those
parameters, all three inequalities hold, with $X_0=\log(x+1)$ and
$v=v_3(x+1)$,
$
\begin{aligned}
 t &\le 32(X_0+D),\\
 A+\kappa v &\le (1+\epsilon)X_0+5D,\\
 \log(y+1)+\kappa(\kappa-1)v+\Delta P
   &\le(\kappa+\epsilon)X_0+6D.
\end{aligned}
$
One can therefore take the refined asymptotics along **any**
sequence with $y\to\infty$. Indeed, take $r\ge20$ and
$\epsilon r\ge65$ in the finite version. Use $h\le t$ and
$\kappa\le5/3$ to get the coarse time bound, then substitute it
back to make $2h/r$ affordable. This avoids a rate assumption on
the intermediate values. See the [checked theorem types](../../lean-mathlib/verification.txt).

## 4. Attainment at any fixed depth

The elementary argument here attains the exponent. A subsequent
[stronger construction](SHORTEST.md) adds an unbounded logarithmic
factor at every depth from two onwards and shows this matters for
the greedy comparison from depth three onwards.

Fix $j\ge1$, write $i=j-1$, and let $m\ge6$ tend to infinity
through multiples of six. Choose a positive odd $w\le9\cdot2^{2+3i}$
satisfying
$$
 w\equiv7\pmod9,\qquad 3^{m+1}w\equiv-27\pmod{2^{2+3i}}.
$$
The Chinese remainder theorem supplies it. Set $x=3w2^m-1\in S$.
By the [initial-run formula](../../lean/Collatz/Branches.lean) the
first return has word $1^m00$ and reaches
$z=(3^{m+1}w-1)/4$. Since $8^i\mid z+7$, the next $i$ returns
all have word `101` and multiply the value shifted by seven by
$(9/8)^i$. Thus $L^j(x)\asymp_j x^\kappa$. The index conclusion
follows by the affine coordinate change $x=27k+20$ and absorption at
zero. The upper estimate uses the theorem with $J=j$.

## 5. Application to inverse optimization

Use $m(y)=\min\{x\in S:Lx=y\}$ and $m_j(y)$ for the exact $j$-return
minimum. For every fixed $j\ge2$,
$$
 \limsup_{y\in S,\ y\to\infty}
 \frac{\log(m^j(y)/m_j(y))}{\log y}=1-1/\kappa .
$$

Put $u=m(y)$, $p=m_j(y)$. Then $u\le L^{j-1}(p)$, and $u,p\to\infty$
because a finite set has finite image. We have $m^j(y)\le 2^{18(j-1)}u$
by the power-of-two predecessor. The fixed-visit estimate gives
$p\ge u^{1/\kappa-o(1)}$. Since $u\le2^{18}y$ this proves the
upper bound on the exponent. The [two-path family](GREEDY.md) gives
the reverse bound even when every greedy jump has one fall. For a
fixed appended depth the final target is within a constant factor
of the one at depth two. At depth two the earlier single-landing
inequality gives a constant-factor upper bound as well.

## Comparison and limits

The one-landing proof gives a sharp constant and equality case.
Iterating that inequality alone would allow the exponent $\kappa^j$.
A single application of the Subspace Theorem argument to **all**
pieces removes this loss at the exponent level. The
[parity-complexity work](../../research_report/sections/paper173_descent.tex)
attributed to Weaver and [the odd-run estimate](../../research_report/sections/paper173_sparse_runs.tex)
motivate tracking a finite list of forms. Here a bounded number of
section visits allows unboundedly many short odd runs. We use
neither a fixed-period assumption nor a low factor-complexity
hypothesis on the parity word. This is a worst-case statement,
complementary to the [typical landing law](../landing-dynamics-2026-12-12/TYPICAL.md).
The constants depend on $J$. This proof gives no uniform bound
when $J$ grows and no bound on the all-time excursion exponent.

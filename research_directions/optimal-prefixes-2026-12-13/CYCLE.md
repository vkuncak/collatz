# Shorter rivals after many laps

A shortcut cycle may be traversed arbitrarily often. The
[correction bound](../inverse-competition-2026-12-13/CORRECTION.md)
controls one simple arc. Here is a way to handle the accumulated
correction without applying that estimate to repeated laps.

## A finite test at a specified input

The shortcut map $T$ halves an even input and sends an odd input
$x$ to $(3x+1)/2$. A section source is $X=9n-1$, $n\ge1$.
For a path of $t$ shortcut steps put $H=\#$ odd inputs and
$B=2H-t$. Include the empty path with $H=B=0$. The endpoint
is excluded when counting inputs.

A **rival** to a prefix from $X$ is any path from a positive
section source $Y$ ending at the same integer with the same
balance $B$. All intermediate balances are allowed. Compare the
pairs $(H,X)$ lexicographically, first minimizing the odd count
and then the source. A prefix passes if no rival has a smaller
pair. In particular, a rival with fewer odd steps defeats the
prefix regardless of the rival's source.

This is decidable for each finite prefix. A rival with $H'\le H$
has length $2H'-B\le t$. Enumerate the reverse words of these
nonnegative lengths from the given endpoint, checking positivity,
integrality, parity and the initial section condition. Only a
finite list of source candidates occurs.

Write $\ell(n)=1+\lfloor\log_2 n\rfloor$ and take

$$
 N=2^{71},\qquad C=9\cdot2^{70}>10^{22}.
$$

**Sufficient criterion for Collatz.** Suppose that for every
positive $n$ the shortcut orbit from $9n-1$ reaches 1 or fails
the prefix test within $C\ell(n)$ steps. Then Collatz holds.

The bound per input is explicit. The quantifier over inputs
remains unbounded. No converse or verification of the criterion
is asserted. We use [Barina's published verification below
$2^{71}$](https://doi.org/10.1007/s11227-025-07337-0) to discharge
the lower bound $N$ for every nonconverging orbit. This external
computation is not repeated here.

## What simplicity gives

Write $S$ for the sum of $\log(1+1/(3x))$ over odd inputs of a
path, with natural logarithms. For endpoint $W$ the exact relation
is

$$
 W=X\,2^B(3/4)^H\exp S.
$$

For a path with distinct inputs at least $N$ the correction bound
gives $S<1/10$. Hence at a common endpoint and balance the path
with **more** odd inputs must start over $6/5$ as high if its
own inputs are distinct and at least $N$. This comparison needs
no estimate for the other path.

If a divergent trajectory exists, one starts in the section.
Indeed two consecutive odd steps produce residue 8 modulo 9.
Avoiding them bounds balance by one. Since the shifted value
$x+1$ grows by $3/2$ at odd steps and is multiplied by at most
$3/5$ at even steps away from 1, this would force it to zero. The same argument applies on a nontrivial cycle.

Take the least divergent section source $X$. All its prefixes
are simple and every rival must diverge. Fewer odd inputs on
a rival would therefore imply a smaller divergent source. A tie
cannot beat $X$ either. This one source passes at every time.

## A cycle and the minimum odd count

Fix a nontrivial shortcut cycle of least period $p$. Choose any
section point $Z$ on it. Denote the number of odd inputs in one
lap by $q$ and its balance by $r=2q-p$. Put

$$
 L=\log(4/3),\qquad
 \delta=p\log2-q\log3=qL-r\log2.
$$

The correction identity over one lap gives

$$
 0<\delta<1/10,\qquad \delta\le q/(3N).
$$

The second bound uses $\log(1+u)\le u$. In particular $r>0$,
also immediate from the shifted multiplier bound on one lap.

For $j\ge0$ let $a_j$ be the least odd count of a path from
any positive section source to $Z$ of balance $jr$. Set

$$
 d_j=jq-a_j.
$$

The $j$-lap path from $Z$ makes the minimum finite and $d_j\ge0$.
The empty path gives $d_0=0$. Appending one lap to a minimizer
shows $d_{j+1}\ge d_j$. This monotonicity separates two cases.

### Bounded savings

If $d_j$ is bounded, it attains its maximum $d$. Choose the
smallest source $Y$ among all paths attaining this saving, over
all depths. Follow one such path and then continue around the
cycle forever.

Every prefix of this single trajectory passes the test. If a
prefix had a better rival, append the same continuation to a
subsequent visit to $Z$ after the chosen path and any required
number of complete laps. Both resulting paths have balance $jr$
for that visit. The original path saves $d$ odd steps. Fewer
odd steps would increase the saving, and a tied path from a
smaller source would contradict the choice of $Y$.

This argument chooses $Y$ once. It guarantees minimum odd count
and minimum source among ties even after many laps. A smaller
source using **more** odd steps might itself traverse repeated
laps. The simple-arc comparison cannot rule that out.

### Unbounded savings

Now take any $j$ with $d_j>d_{j-1}$, and choose the smallest
source $Y_j$ among paths realizing $a_j$. Every prefix of this
path passes, since an improved prefix would improve the whole
path by retaining its suffix.

No point repeats on the path, even counting its endpoint. A
repeat would be on the final cycle. Removing one full lap would
give a path to $Z$ of balance $(j-1)r$ with the same saving $d_j$, impossible.
In particular after its first cycle entry the path has at most
$p$ steps left. There are arbitrarily large such $j$ and the
chosen sources grow without bound along them. Indeed each such
path stops at its first visit to $Z$, so a fixed source can occur
for only one $j$.

Write $e_j$ for the first cycle entry time. Through every time
$t<e_j$, the source $Y_j$ is smallest even among **all** rivals,
including those taking more odd steps. Any path ending before
cycle entry must be simple, since a repeated point would make
its endpoint periodic. A rival with more odd steps must start
over $6/5$ as high. This additional conclusion is restricted to
the transient portion.

## The correction averaged around a cycle

There is a useful improvement on the pointwise estimate for
$\delta$. If $M$ is the smallest entry of the cycle then

$$
 \delta<\frac{73q}{300M}.
$$

This uses only the lower bound $M\ge N$ and the multiplicative
action of odd steps. Consider 53 consecutive odd inputs
$x_0,\ldots,x_{52}$ in the cyclic order, with repetition allowed
in this averaging argument. Let $v(s)=s/2^{\lfloor\log_2s\rfloor}$
for $s>0$, so $1\le v(s)<2$. Passing from one odd input to the
next multiplies the value by $(3+1/x_i)/2$ and an integral power
of two. Hence

$$
 v(x_i/M)=v\left((x_0/M)\,2^{31i/53}\varepsilon_i\right),
 \qquad
 \varepsilon_i=\prod_{j<i}\frac{(3+1/x_j)/2}{2^{31/53}}.
$$

We have $1\le\varepsilon_i\le301/300$ because

$$
 2^{31}<(3/2)^{53}
 \le\left((3+1/N)/2\right)^{53}<(301/300)\,2^{31}.
$$

Replace $\varepsilon_i$ by $301/300$ in the argument of $v$
and call the result $w_i$. Increasing a positive argument by a
factor $c\ge1$ increases its mantissa by at most that factor,
even across a power of two, since the denominator defining $v$
cannot decrease. Thus

$$
 M/x_i\le 1/v(x_i/M)\le(301/300)/w_i.
$$

Since 31 and 53 are coprime, the sorted $w_i$ are
$w_{\min}2^{j/53}$ for $0\le j<53$. This follows by reducing
their base-two logarithms modulo one. Using $w_{\min}\ge1$
and summing a geometric progression gives

$$
 \frac1{53}\sum_{i=0}^{52}\frac{M}{x_i}
 \le \frac{301/300}{106(1-2^{-1/53})}
 < \frac{301}{300}\frac{77}{106}<\frac{73}{100}.
$$

The strict bound uses $77^{53}<2\cdot76^{53}$. Sum these
inequalities over the $q$ choices of starting position. Each odd
position occurs exactly 53 times with multiplicity. The estimate
for $\delta$ follows by $\log(1+u)\le u$. This step averages
the contributions to **one** lap and places no bound on the sum
over arbitrarily many laps.

## Why the transient is so long

For each selected path the exact multiplicative identity gives

$$
 \log(Y_j/Z)=j\delta-Ld_j-S_j.
$$

Its length is $2a_j-jr=jp-2d_j$. Eliminating $j$ gives

$$
 e_j\ge\frac{p}{\delta}\log(Y_j/Z)
       +\left(\frac{pL}{\delta}-2\right)d_j
       +\frac{pS_j}{\delta}-p.
$$

The coefficient of $d_j$ is positive since
$L=\log(4/3)>1/4$ and $\delta<1/10$. In particular,
$e_j-(p/\delta)\log Y_j$ tends to positive infinity along
the strict increases. With $n_j=(Y_j+1)/9$, we have
$\ell(n_j)\le1+\log Y_j/\log2$, so

$$
 \liminf_j\frac{e_j}{\ell(n_j)}
 \ge\frac{p\log2}{\delta}
 =\frac{q\log3}{\delta}+1
 >\frac{300}{73}M\log3+1>C.
$$

For the strict inequalities use $M\ge N$ and
$\log3=2\sum_{i\ge0}2^{-(2i+1)}/(2i+1)>13/12+1/80$.
The [exact arithmetic check](check_cycle.py) verifies the powers
and rational comparisons. Thus arbitrarily large distinct sources
pass the full finite test strictly before cycle entry, even with the stronger comparison
against all smaller sources throughout that interval.

The divergent case and the two cycle cases exhaust the possible
counterexamples. This proves the sufficient criterion. The
cycle argument uses unrestricted equal-balance paths at every
stage. Requiring a first hit of the specified balance at the
meeting could invalidate the prefix substitutions.

## A second test allowing longer paths from smaller sources

One can shorten the horizon and allow more ways to defeat a
candidate. In addition to the earlier test, let **any** rival
from a smaller source disqualify a prefix, even if the rival
uses more odd inputs. Put

$$
 D=\left\lfloor 2^{71}/71\right\rfloor>3.3\cdot10^{19}.
$$

**Second sufficient criterion.** If every positive $n$ reaches
1 or has a disqualified prefix within $D\ell(n)$ steps, Collatz
holds. The same implication holds with any prescribed finite
length limit on the extra rivals, for example $D\ell(n)$ steps
on those paths as well. With this limit the test is finite at
each specified input. Without a limit, the statement below
protects the qualifying prefixes against rivals of arbitrary
length from smaller sources.

As before, to apply the result to Collatz we use Barina's
verification. The following argument holds conditionally on
the minimum $M$ of the cycle and all the nonconverging inputs
under discussion being at least $N=2^{71}$. The bounds on
such paths are proved here. The verification supplies the
height hypothesis.

A least divergent section source passes both tests forever.
Now fix a nontrivial cycle. Among all section sources eventually
entering that cycle choose the smallest $X_0=9n_0-1$. The cycle
minimum $M$ is odd and so is $T(M)$, since otherwise one or two
steps give a smaller value. Therefore

$$
 X_0\le T^2(M)=(9M+5)/4,\qquad n_0\le(M+1)/4.
$$

Let $W$ be the first point where this orbit enters the cycle,
at time $t_0$. The point $W$ need not lie in the section. Consider
the paths from $X_0$ to $W$ at times $t_0+jp$ for integers
$j\ge0$. If no such path has a rival with fewer odd inputs,
no prefix anywhere on this trajectory has such a rival, by
continuation to a later visit to $W$. Also no smaller section
source can meet it, by minimality in the whole basin. This
gives a fixed source passing both tests indefinitely.

Otherwise take the **first** $j$ at which a rival saves odd
steps. The path at $j=0$ is simple and cannot lose, by the
correction bound and the choice of $X_0$. Hence $j\ge1$.
At that $j$ minimize the pair of odd count and source among
rivals. Call the chosen source $X=9n-1$ and the saving $d\ge1$.

The path from $X$ has no repetition even including its endpoint.
Deleting a complete lap would preserve the improvement at
$j-1$. As in the unbounded-savings case, this path minimizes the
pair on every prefix. Before its first cycle entry at time $e$,
even rivals with more odd steps cannot start lower. Their paths
would have to be simple, since their common endpoint is still
transient. Thus the new, stronger test passes at all $t<e$.

To quantify this, put $u=\log(X/X_0)\ge0$. Let $S_0$ be the
correction up to the first visit to $W$ from $X_0$ and $S_X$
that of the chosen path from $X$. The preperiod and **one**
complete subsequent lap from $X_0$ together have distinct inputs,
so $S_0+\delta<1/10$. The exact comparison gives

$$
 u=(j-1)\delta+(S_0+\delta)-S_X-dL.
$$

The path length from $X$ is $t_0+jp-2d$ and at most one lap
remains after entry. Consequently

$$
 e\ge t_0+(j-1)p-2d
 >\frac{p}{\delta}(u+L-1/10)-2
 >M(1+6u).
$$

For the middle inequality use $d\ge1$ and $pL/\delta>2$.
For the last, the cycle average gives
$p/\delta>(300/73)M\log_2 3>6M$ since $3^2>2^3$. Also
$L>1/3-1/18=5/18$, so the constant term exceeds
$16M/15-2>M$.

Since $X\ge X_0$, one has $n/n_0\le X/X_0$. Hence

$$
 \ell(n)\le1+\log_2((M+1)/4)+u/\log2
 \le\log_2 M+2u.
$$

It follows that $e>(M/\log_2 M)\ell(n)\ge D\ell(n)$ by
monotonicity of $s/\log_2s$ above $N$. The chosen input thus
survives beyond the entire proposed horizon. This proves the
second implication. Neither finite test has been established
for all positive inputs.

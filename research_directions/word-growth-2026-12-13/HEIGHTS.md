# Two sharp envelopes for one landing

Put $\kappa=\log_2 3$ and $S=27\mathbb N_0+20$. Write $L$ for the
first positive return to $S$ or 1. We obtain two sharp, unconditional
bounds, together with all equality cases.

| Inputs $x\in S$ | Upper bound on $4L(x)+1$ | All equality cases, $n\ge0$ |
|---|---|---|
| All | $3^{2-\kappa}(x+1)^\kappa$ | $x=3\cdot2^{6n+4}-1$ |
| After removing the first equality family | $(x+2)^\kappa$ | $x=2^{18n+14}-2$ |

The first bound and its equality cases were
[previously proved in writing](../landing-dynamics-2026-12-12/GROWTH.md).
The second gives a strict gap on the scale of the entire first.
For instance the first two equality cases on the second line are
$$
 16382\longmapsto1195742,\qquad
 4294967294\longmapsto463255047212960 .
$$

## Proving the second line

Write $f$ for the [grade](BOUNDED.md#1-pieces-separated-by-the-visits)
and give grades 0 through 3 weights $8,12,18,27$ respectively.
Until the first stop or visit to residue 26 modulo 27, the product of
the shifted value and the weight never increases. For a rise the
value $x+1$ is multiplied by $3/2$ and the weight drops by a factor
at least $3/2$. For a fall the factor on $x+1$ is at most $2/3$
and the weight can increase by at most $3/2$. At an arrival in $S$
use the terminal weight eight. The check uses the 54 possible
residues and parities.

**Case 1. A fall among the first two inputs.** Let $z$ be the
first stop or first visit to 26. If the first step is a fall,
its output has residue 10 and weight 27. Thus
$$
 8(z+1)\le27(x/2+1).
$$
If the steps start with a rise and a fall the new state has
residue 22, weight 12 and value $(3x+1)/4$. This gives the
stronger $8(z+1)\le3(3x+5)$. In both cases
$$
 16(z+1)\le27(x+2).
$$

When $z=L(x)$ this suffices. For $x\ge47$, use
$(x+2)^{\kappa-1}\ge32^{\kappa-1}=243/32>27/4$.
The remaining $x=20$ has $L(x)=1$.

Otherwise $z\equiv26\bmod27$. Write $z+1=2^r q$ with $q$ odd,
so $27\mid q$. After $r$ rises, one fall takes the walk to residue
13, and the following step is the first return. Hence
$$
 4L(x)+1\le3^{r+1}q=3(z+1)^\kappa q^{1-\kappa}
 \le3(27/16)^\kappa 27^{1-\kappa}(x+2)^\kappa
 =(x+2)^\kappa .
$$
Equality requires $q=27$ and $16(z+1)=27(x+2)$. Therefore
$x+2=2^{r+4}$.

**Case 2. Two initial rises.** Write $x+1=2^a u$ with $u$ odd.
Then $a\ge2$ and $3\mid u$. For $u=3$ membership in $S$ implies
$a=6n+4$, giving the excluded family. Otherwise $u\ge9$. The
initial rises go directly through 17 to 26. Two steps after
the last initial rise the walk lands, so
$$
 4L(x)+1\le3^{a+1}u < (2^a u)^\kappa < (x+2)^\kappa .
$$
Indeed $u^{\kappa-1}\ge8^{\kappa-1}=27/8>3$.

**Attainment.** The necessary power $x+2=2^m$ is in the section
precisely for $m=18n+14$ by reduction modulo 27. The word is
$0\,1^{m-1}01$ and $4L(x)+1=3^m$. This proves the second line,
including sufficiency.

## Recovering the first line

For all $x\in S$, $8(x+2)<9(x+1)$. Since $3\kappa<5$, we have
$\log_2(9/8)=2\kappa-3<2-\kappa$.
Consequently $(x+2)^\kappa<3^{2-\kappa}(x+1)^\kappa$.
For the excluded family the [exact formula](../../lean/Collatz/Peaks.lean)
gives $4L(x)+1=3^{6n+6}$, attaining the first bound.

## A threshold in the inverse problem

Let $m_j(y)$ minimize the start among members of $S$ that land at
$y\in S$ after exactly $j$ jumps. Let $m=m_1$ and $\beta=1-1/\kappa$.
Then
$$
 \left(\exists C_j>0,\ \forall y\in S,\quad
 m^j(y)\le C_j m_j(y)y^\beta\right)\quad\Longleftrightarrow\quad j\le2.
$$
Depths zero and one are immediate. For two jumps put $p=m_2(y)$
and $u=m(y)$. We have $u\le L(p)\ll p^\kappa$ by the first line.
Also $m^2(y)\le 2^{18}u$ and $u\le 2^{18}y$ by the all-even
incoming path. Thus $m^2(y)/p\ll u^\beta\ll y^\beta$. The
[additional logarithm](SHORTEST.md) rules out every fixed
constant at each greater depth.

## Formal status and comparison

[FirstHeights.lean](../../lean/Collatz/FirstHeights.lean) proves the
discrete case analysis. [Heights.lean](../../lean-mathlib/CollatzAnalysis/Heights.lean)
proves both real-power inequalities with equality classifications
(`top_power` and `next_power`) and the inverse equivalence
(`pure_power_iff`). See [the elementary checks](../../lean/first_heights_verification.txt)
and [the Mathlib statements and checks](../../lean-mathlib/verification.txt).
No external Diophantine hypothesis occurs in these theorems. The
[upper exponent at all fixed depths](BOUNDED.md) is a separate result.

The section comes from [Monks, Monks, Monks and Monks, Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22).
Their cycle-hitting property selects a useful place to stop.
These estimates concern heights at that particular stop. They give
no upper bound on the [all-time maximum](LITERATURE.md).

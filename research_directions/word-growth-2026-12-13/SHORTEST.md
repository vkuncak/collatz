# Prescribing a second landing and measuring the cost of greed

Write $L$ for first return to $S=27\mathbb N_0+20$ or 1, and
$m_j(y)$ for the smallest start in $S$ reaching $y\in S$ in exactly
$j$ returns. Let $m=m_1$, $\kappa=\log_2 3$ and $\beta=1-1/\kappa$.
All logarithms below have base two.

## Two consequences of the same construction

**Forward.** At every fixed depth $j\ge2$, for arbitrarily large
$p\in S$,
$$
 L^j(p) \ \ge\ c_j p^\kappa(\log p)^{\kappa-1}
$$
with $c_j>0$. The same lower estimate holds for the induced map on
indices. Thus the [one-return bound](../landing-dynamics-2026-12-12/GROWTH.md)
with a constant times $p^\kappa$ fails already at the second landing.
The [upper exponent](BOUNDED.md) remains $\kappa$.

**Inverse.** For each fixed $j\ge2$ the worst upper exponent of
$m^j(y)/m_j(y)$ is $\beta$. The distinction below is invisible in
that exponent.

| Depth | Infinitely often, up to a positive constant | Upper bound |
|---|---|---|
| 2 | $y^\beta$ | $O(y^\beta)$ |
| Each fixed $j\ge3$ | $y^\beta(\log y)^\beta$ | $y^{\beta+o(1)}$ |

In both lower bounds, **every** greedy choice is a shortest return,
with word `101`. So even in this restricted family the $O(y^\beta)$
bound fails from depth three onwards. The upper bounds come from
[the fixed-visit theorem and the one-return comparison](BOUNDED.md#5-application-to-inverse-optimization).
There is no matching upper bound here for the extra factor when
$j\ge3$.

## 1. Separate the climb length from the low digits of the landing

Take $p=p_n=48\cdot64^n-1$. The [first peak](../../lean/Collatz/Peaks.lean)
satisfies
$$
 4L(p)+1=729^{n+1},\qquad u=L(p)/2,\qquad 8u+1=729^{n+1}.
$$
The [earlier two-climb construction](../landing-weights-2026-12-13/PEAKS.md)
gave a large value during the second jump. We need control of its
landing as well.

**Prescription lemma.** For $r\ge3$, $D\ge0$, any desired class
modulo $2^D$, and any $2^{r+D+2}$ consecutive nonnegative choices
of $n$, one choice gives that class for $q=L^2(p_n)$ and gives
the second first-return word $0\,1^r00$.

**Proof.** Write the target class as $-b-1$. Solve
$$
 3^r w+4b+3\equiv0\pmod{2^{D+2}} .
$$
There is a unique odd solution modulo this power of two, by
[binary lifting](../../lean/Collatz/BinaryRoot.lean). Require
$u+1\equiv2^r w\bmod 2^{r+D+2}$. The
[exponent lifting lemma](../../lean/Collatz/PeakTail.lean) supplies
such an $n$ in the indicated interval. Replace $w$ by the actual
quotient $(u+1)/2^r$. Its prescribed digits are unchanged. The
residues after the first halving and the first three rises are
$10,2,17,26$. The next rises stay at 26. Since $3^r w=1\bmod4$,
two falls go through 13 to 20. No earlier stop intervenes. Hence
$$
 4q+1=3^r w,\qquad
 8\cdot 2^r(4q+1)=3^r(729^{n+1}+7).
$$
The first equality gives the required class. The second gives
$2^r q\ge 3^{6n+r}$.

For any fixed $D$ take $2^{r+D+2}\le n<2^{r+D+3}$. Then
$\log p\asymp_D 2^r$ and
$$
 q\asymp_D p^\kappa(3/2)^r
    \asymp_D p^\kappa(\log p)^{\kappa-1}.
$$
This is why the logarithmic factor persists at the landing.
To keep it for $j=2+h$ jumps, take $D=3h$ and require $8^h\mid q+7$.
The [shortest-return formula](../../lean/Collatz/Compression.lean)
gives $8^h(L^h(q)+7)=9^h(q+7)$.
Translate with $p=27k+20$ to obtain the index version. The
paths stay in the section at each of their landing dates.

## 2. A single return that can replace three

For each positive integer $v$, take
$$
 a+11968=2^{17}3^5v,\qquad z+7=3^9 v.
$$
Then $L(a)=z$ via the 17-step word `00000010001001100`.
At $v=1$ the return is $31838528\to19676$. Increasing $v$ adds
a multiple of $2^{17}\cdot27$ to $a$. This preserves all input
parities and section tests by [lifting](../../lean/Collatz/Lift.lean).
The four rises multiply the remaining displacement by $3^4$.
In particular
$$
 2^{17}z=81a+51904,\qquad 2^{17}(z+7)=81(a+11968).
$$

Three shortest returns from $x+7=8^3\cdot27v$ give exactly the same
$z$, because $9^3\cdot27=3^9$. Two shortest returns from
$x'+7=8^2\cdot243v$ also reach $z$. In the base example the two
starts are 13817 and 15545. On these paths every jump is the
unique greedy choice backwards by [the one-fall gap](GREEDY.md).
Explicitly
$$
 a+11968=2304(x+7)=2048(x'+7).
$$

**How the constants were found.** Work modulo $3^9$ and start at
$-1/4$. Follow either shortcut branch, where division by two means
its inverse in that modulus. Stop at the first arrival in $S$ and
ask for target $-7$. A breadth-first search finds the displayed word.
This targets the residues forced by a long last rise run on one side
and three shortest jumps on the other. The proof needs only the
displayed word. [The small search](shortest.py) reproduces it.

## 3. Matching all digits on both paths

For $j=3+h$, use part 1 with $r\ge5$,
$D=17+3h$ and $a=q\equiv-11968\bmod 2^D$.
We already have $3^5\mid4a+1$. Since $4\cdot11968-1=197\cdot3^5$,
this gives $3^5\mid a+11968$. Thus part 2 applies with $8^h\mid v$.
Append $h$ shortest returns to both paths from $z$. Write $y$ for
the final target. The $j$ jumps from $x$ are all greedily minimal
and $x\asymp_j y\asymp_j a$. The alternative has $j$ jumps from
$p$. So $m^j(y)=x$, $m_j(y)\le p$ and
$$
 y\asymp_j p^\kappa(\log p)^{\kappa-1},\qquad
 \frac{x}{p}\asymp_j y^{1-1/\kappa}(\log y)^{(\kappa-1)/\kappa}.
$$

For $j=2$ take $a=L(p)$ and prescribe $u=-5984\bmod 2^{16}$
instead. The ternary condition is automatic once again, and
$a=2u$. Now $m^2(y)=x'$ for $y=z$, $m_2(y)\le p$ and
$y\asymp p^\kappa$. This gives the claimed pure-power lower bound.

## Scope and prior comparisons

The [fixed-visit upper bound](BOUNDED.md) is consistent with the
unbounded logarithmic gain. The older [two-path construction](GREEDY.md)
had two four-step greedy jumps. Here all greedy jumps have minimal
duration and the loss has a larger order for $j\ge3$. The question
concerns paths returning to a specified section a specified number
of times. It differs from [maximum excursion](LITERATURE.md) and
from counting all inverse images at a fixed shortcut time. These
comparisons describe what the argument adds to this project.
We make no claim of priority over work outside the sources surveyed.

[PeakReturns.lean](../../lean/Collatz/PeakReturns.lean) proves the
prescription, integer size bound and persistence through $h$ more
returns. [ShortestFork.lean](../../lean/Collatz/ShortestFork.lean)
proves the two lengths of competing shortest paths, their greedy
minimality and the explicit growing families. See the
[forward](../../lean/peak_returns_verification.txt) and
[inverse](../../lean/shortest_fork_verification.txt) axiom checks.

### Logarithmic comparisons checked separately

[Scale.lean](../../lean-mathlib/CollatzAnalysis/Scale.lean) proves
`gain_landings` in the equivalent additive form
$$
 \kappa\log p+(\kappa-1)\log\log p\le \log L^{h+2}(p)+C_h
$$
at arbitrarily large section points.
[Greedy.lean](../../lean-mathlib/CollatzAnalysis/Greedy.lean)
defines the two minima (`best` and `greedy`), identifies the latter
on the exhibited paths, and proves `pair_lower` and `greedy_log_gain`
as inequalities on the difference of their logarithms.
Changing $\log\log p$ to $\log\log y$ in this proof only needs a
crude unconditional power bound from the quadratic growth of a
single piece. Both lower bounds are independent of the Subspace
Theorem. The corresponding upper exponent `greedy_upper` takes
`SubspaceAtTwo` as an explicit parameter. See [the types and
axioms](../../lean-mathlib/verification.txt).

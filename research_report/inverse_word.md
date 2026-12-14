# Longer inverse words, suffixes and cycle counts

[Guide](../guide/inverse_word.md) · [Word proof](../research_directions/word-growth-2026-12-13/INVERSE.md)
· [Period proof](../research_directions/landing-period-2026-12-13/COUNTS.md)

## Extension to the comparison for cofactor inverse words

The [earlier result](sections/arithmetic_approximation.tex) compares
an integral inverse of $3^h2^L-1$ with $2^L-1$ for $1\le t\le L$.
Take $A\ge2$, $2^L\le A$ and $y+1=3^hA$. For a word $w$ of
length $t>0$, $q$ ones and shifted correction $C(w)$, our
extension is
$$
\begin{aligned}
 &\exists x>0,\ x+1<A,\quad w\text{ realized at }x,\quad T^t x=y\\
 &\quad\Longleftrightarrow\quad
 C(w)\equiv2^t(y+1)\pmod{3^q}\quad\text{and}\quad3^q>2^t3^h,
\end{aligned}
$$
provided $t\le L+h$ or $37t+1000\le100(L+h)$.
The exact word is retained. A separate estimate covers $t\le173$
for $A\ge2^{71}$. This includes the old range at all sizes.
With $B=2^t3^h$ and $Q=3^q<B$, a source at most $A-1$ requires
$A(B-Q)\le C(w)<2^{t-q}Q$. Use $3^{41}<2^{65}$ and
$B/(B-Q)\le2^{10+\lfloor t/1300\rfloor}$ to contradict the
second range. The first range uses the earlier power gap,
now unconditional. At very large exponents the estimate is
[Marshall’s](../lean-mathlib/CollatzAnalysis/Gelfond/README.md).
No full polynomial lower bound for two logarithms is inferred.

## A different quantifier for the longer horizon

For $A\ge2^{71}$ any path with $x+1\le A$ and $1\le t<114208327604$
reaching $y$ has a nonempty suffix with gain $3^r>2^s3^h$,
where $s$ counts suffix steps and $r$ counts suffix rises.
Likewise for $A\ge2^{2u}$, $u\ge341$ and $1\le t\le u2^{79}$.
This criterion preserves the existence of a smaller positive
source within the horizon. A prescribed parity prefix or return
count can be lost. [Rozier and Terracol](https://arxiv.org/abs/2502.00948)
study discrepancies between multipliers and changes of value.
The [example starting at 884](../lean/Collatz/LastSource.lean)
shows the difference between the two tests.

## Closed paths

A closed path of $P$ steps based at its minimum $x$, with $O$
odd inputs and $x+1\ge2^{71}$, has no suffix of gain greater
than one. Set $h=0$ and $A=x+1$. The bound on the correction
gives $2A(2^P-3^O)\le(P-O)2^P$. The [two rational bounds](../research_directions/landing-period-2026-12-13/COUNTS.md)
leave only
$$
 (P,O)\in\{(114208327604,72057431991),
 (217976794617,137528045312),(228416655208,144114863982)\}
$$
or $P\ge332185122221$ and $O\ge209585477303$.
For the first and third pairs the argument gives $x+1<3825193776921900895613$.
The [balanced-word estimate](short_values.md) improves this to
$x<3143983945393218516874$ and gives simultaneous lower bounds
on the sizes of sets of small witnesses across the three pairs.
The project gains a formal implication from any odd-count bound
above 72,057,431,991 to the second pair of lower thresholds.
[Hercher’s Corollary 29](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=20)
supplies more under its verification hypothesis. See the
[corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
There is no improved unrestricted numerical record here for
the period or the least counterexample. The [landing calculation](cycle_bound.md)
uses another count and remains partly computational.

## Formal scope

| Source | Main results |
|---|---|
| [LastSource](../lean/Collatz/LastSource.lean) | Suffix bound, extraction, necessity of trimming in two examples |
| [WholePath](../lean/Collatz/WholePath.lean) | Integer correction bound and the two margins |
| [IntegralWord](../lean/Collatz/IntegralWord.lean) | Signed inverse, positivity, all parity guards and the congruence |
| [Suffix](../lean-mathlib/CollatzAnalysis/Suffix.lean) | Two numerical horizons and lower period at a large minimum |
| [Cofactor](../lean-mathlib/CollatzAnalysis/Cofactor.lean) | All-length distance bound and the exact word test |
| [CyclePair](../lean-mathlib/CollatzAnalysis/CyclePair.lean) | Slope interval, lattice reduction, upper cap and transfer |

The [elementary](../lean/whole_path_verification.txt),
[comparison](../lean-mathlib/cofactor_verification.txt) and
[cycle](../lean-mathlib/cycle_pair_verification.txt) checks use
only standard Lean axioms. All six modules passed kernel replay.
The theorem about individual large minima does not use either
external verification.

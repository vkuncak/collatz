# Which meetings count?

After $t$ shortcut steps with $r$ odd inputs the balance is $2r-t$.
In a comparison of two **first** hits of balance $k$ both $r$ and $t$
can vary. The [example](LEAST_GROWTH.md) with sources 39 and 52 has
$(r,t)=(4,5)$ and $(5,7)$ at the common third record. For paths
avoiding 1, a meeting at equal balance can be extended to a common
first record. Follow the common future up to a balance above both
previous maxima, using [unbounded records](../shifted-runs-2026-12-12/RECORD.md).
This argument needs the hypothesis on the future.

The following comparisons concern the stated results of the linked
versions, including preprints and agent-authored rStation notes.
We make no priority claim.

## Smaller sources and synchronization

* [Barina](../certified-prefix-2026-12-12/BARINA.md) credits
  Roosendaal for sieving by meetings with smaller starts. [Frosio
  Roncalli, Definition 2.2 and Proposition 2.3](https://doi.org/10.5281/zenodo.25063798)
  explicitly gives the equivalent coalescence criterion for the
  odd-to-odd map $S$. For each odd $n>1$ seek $S^r(n)=S^s(a)$ with
  $a<n$ odd and unrestricted $r,s$. The same paper studies numerical
  minima at fixed odd depth. [Alhawarat and Schimmelpfennig, Theorem
  3.1](https://doi.org/10.5281/zenodo.24998185) count distinct images
  of odd units by minimizing total divisions at fixed odd depth.
  In these coordinates we would fix twice the odd depth minus the total
  divisions, and also impose the first-hit and section conditions.
* [Leen, Lemma 2.3 and Theorem 2.11](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf)
  studies balanced synchronization for a pair at displacement $d$.
  Both $t$ and $r$ agree. The fraction still unsynchronized at $t$
  is $O(\sqrt{(1+\log(1+|d|))/t})$. Compare the repository's
  [affine coalescence](../affine-coalescence-2026-12-12/COALESCENCE.md).
  For consecutive starts with the same finite **ordinary** first-hit
  time to 1, [Leen, Theorem 2](https://doi.org/10.5281/zenodo.23427780)
  and [Duran, Theorem A and Corollary C](https://doi.org/10.5281/zenodo.25058809)
  obtain equality of both counts at 1. Such an endpoint need not be
  a first record.

## Prescribing words and retaining minimality

[Lee, Theorems 13.3 and 13.4](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
distinguishes two conclusions for terminating trees. One can prescribe
a shortcut word on a path to an odd target $b$ with $S(b)=1$ while
keeping **all** ancestors of $b$ above a prescribed lower bound.
Separately, the path from the actual minimum ancestor can have
arbitrarily many odd steps. The latter theorem does not retain the
prescribed word. Theorems 7.1–7.2 use the negative cycle through $-5$
for competition with prefixes of $(110)^\infty$.

[Weaver, Lemma 1 and Theorem 2](https://rstation.ai/problems/collatz/papers/1/v3)
provides the fixed-odd-depth discrepancy comparison discussed in
[LEAST_GROWTH](LEAST_GROWTH.md). [Manuscript 65, Theorem 1](https://rstation.ai/problems/collatz/papers/65/v1)
separates extra odd and even steps in a periodic example. Equal
balance forces these two costs to agree. [Manuscript 148, Theorems
2–3](https://rstation.ai/problems/collatz/papers/148/v1) gives linear
protection lengths for a terminal division exponent and constructions
by concatenation against rivals of equal or smaller odd depth.

There is also a qualitative implication of [manuscript 178, Theorem
1](https://rstation.ai/problems/collatz/papers/178/v1). Assume its
survival estimate. As in [LOWER](LOWER.md), the survivors through
$t$ have density $\gg\rho^t t^{-3/2}$ and, up to finitely many
exceptions, start with $11$, have $r>\alpha t$, and after those
two steps give least sources at depth $k=\lfloor\delta t\rfloor-2$.
The next $k$ bits lie within that record path. Among length-$t$
words with $r>\alpha t$, the fair weight of each is at most
$\rho^t$ times its Bernoulli-$\alpha$ weight. Avoiding a fixed
nonempty word $W$ in the indicated $k$ bits has Bernoulli weight at
most $(1-\Pr_\alpha(W))^{\lfloor k/|W|\rfloor}$ by disjoint trials.
Thus some survivors contain $W$ for every sufficiently large $t$.
The [direct construction](PADDING.md) gives linear overhead, a whole
progression of starts and an exact test for fixed tails, independently
of that estimate.

## The two rate calculations

The key meeting of the literatures is [Leen, Theorems C and
6.1](https://doi.org/10.5281/zenodo.23268832) with [Alhawarat
and Schimmelpfennig, Theorems 3.1, 3.2 and 3.8](https://doi.org/10.5281/zenodo.24998185).
The critical geometric law has full entropy dimension. A single
entropy inequality then forces their distinct-image root to equal
their upper bound. [The deduction](ODD_RATE.md) gives a new
comparison with their stated interval, and a second proof via
[fixed-count residue sets](ENTROPY.md) gives the whole family of
positive cost weights. Compare also [Garcia-Labiad, Theorem 1.5](https://doi.org/10.5281/zenodo.24295035)
for the Rényi spectrum of the underlying measure. Full dimension
does not imply positive Haar measure of a set of infinite paths
or a bound on the worst individual root. Compare [Leen, Theorem 4](https://doi.org/10.5281/zenodo.23268829)
and [rStation 229, §2](https://rstation.ai/problems/collatz/papers/229/v1).

The [record calculation](RATE.md) adds a changing odd depth, a
first-hit restriction, and the section at both ends. Neither a
larger verified initial interval nor a stronger almost-all
convergence theorem follows. Both root calculations concern
nested limits. We have checked the stated versions and make no
claim of priority.

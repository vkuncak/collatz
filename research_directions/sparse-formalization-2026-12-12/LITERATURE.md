# How the ternary landing theorem fits the literature

The starting point is a published theorem of Monks, Monks, Monks and
Monks. Every divergent shortcut orbit and every nontrivial positive
cycle meets $S=20+27\mathbb Z_{\ge0}$. The
[Lean theorem](../../lean/Collatz/Sparse.lean) gives explicit
**nested restrictions on the visits themselves**. At depth $d$ the
test reads the low $d$ ternary digits of the landing index $k$ in
$x=27k+20$. The first test keeps $6,9,15,18,24,26\bmod 27$.
The proportion kept tends to zero. Even when depth depends on $k$,
every orbit avoiding 1 visits the selected values infinitely often,
and every interval of $H$ indices contains $O(H^{19/20})$ candidates.

The sources reviewed here give substantial precedents for individual
ingredients. I found no statement combining them in this form. This is
a targeted comparison, with theorem numbers from the linked versions.

## Three meanings of sufficiency

Keenan Monks, Kenneth G. Monks, Kenneth M. Monks and Maria Monks,
[*Strongly sufficient sets and the distribution of arithmetic sequences
in the 3x+1 graph*](https://arxiv.org/pdf/1204.3904v2)
([Discrete Mathematics 313 (2013), 468–489](https://doi.org/10.1016/j.disc.2012.11.019)),
distinguish the following properties in Sections 2 and 6.

| Property | Requirement for a set $B$ of positive integers |
|---|---|
| Sufficient | Every positive orbit meets the orbit of some $b\in B$. |
| Forward and cycle sufficient | Every divergent orbit and every nontrivial cycle visits $B$. |
| Strongly sufficient | Additionally, every back-tracing sequence through units modulo 3 with irrational back-tracing parity vector visits $B$. |

The second row applies to the ternary tests after translating accepted
indices back to $27k+20$. Applying it to every tail yields recurrence.
The last row fails even for $S$ itself, as shown below.

* For the earlier progression reductions, see
  [Lagarias's bibliography, entry 104 on Korec and Znám](https://arxiv.org/pdf/math/0309224v13),
  [Andaloro, Theorem 2](https://www.fq.math.ca/Scanned/38-1/andaloro.pdf)
  (verification on $1\bmod16$ for the odd-only map), and
  [Kenneth M. Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)
  (every nonconstant arithmetic progression is sufficient).
* The four authors' Theorem 2.1 and Corollary 2.2 already give sufficient
  sets of density zero. The sets $\{2^{f(n)}(a+dn)\}$ work for any
  positive $a,d$ and any natural-valued $f$. For example, $a=20,d=27$
  and $f(n)=18n$ give a very sparse subset of $S$, since
  $2^{18}\equiv1\bmod27$. Halving from a chosen point reaches the
  progression. The direction matters. With $a=d=3$ the same construction
  gives a sufficient set consisting of multiples of 3, while a trajectory
  starting coprime to 3 can never visit such a point.

## Residue graphs and histories

Theorem 6.4 of the four authors (pp. 22–23) gives the result for $S$.
Deleting 20 from the unit graph modulo 27 forces the remaining infinite
paths to have upper odd frequency at most $1/2$. Proposition 6.5(a)
tests the odd fractions of surviving simple cycles against $\log_3 2$.
Part (c) gives a separate cycle test. Their Proposition 6.1(d,e) already
describes the two branch graphs modulo powers of 3. Their Theorem 7.3
uses folding over powers of **two** under a cycle-length condition.

The [six-class proof](../index-restrictions-2026-12-12/GRAPH.md) also uses
a finite residue graph, now modulo 729. For [higher depths](../index-restrictions-2026-12-12/SPARSE.md)
one can reuse this fixed graph. At record visits for the score
$317o-200t$ ($o$ odd inputs in $t$ steps), the graph bounds the score
deficit of every incoming suffix. A finite search for such a history
with $d-3$ odd inversions gives the level-$d$ test. Truncation proves
nesting. The same records eventually have enough past for the adaptive
depth. On a positive cycle one position works at every depth. On an
escaping orbit the positions may depend on depth.

The underlying arithmetic of parity words is classical.
[Stérin, Theorem 8 and Appendix B](https://arxiv.org/pdf/1907.00775v4)
reformulates Wirsching's Lemma 3.1. A length-$t$ word with $o$ ones
occurs on one progression of starts of step $2^t$ and gives a progression
of endpoints of step $3^o$. Equivalently, the endpoint modulo $3^m$
depends on the start only modulo $3^{\max(m-o,0)}$ for this word.
[Pratiher, Lemma 3.1 and Theorems 3.2, 4.1](https://arxiv.org/pdf/1608.03600v8)
uses this automaton to study distributions over starting values. The six
forms there are all six units modulo 9. Here all six selected shortcut
residues are $2\bmod9$.

## Sparsity and the exponent

Even the existence of a density-zero target for forward orbits and
cycles follows from the classical [Terras stopping-time theorem](https://doi.org/10.4064/aa-30-3-241-252).
Every tail avoiding 1 attains a minimum $n\ge2$. Such a value satisfies
$T^j(n)\ge n$ for **all** $j$, so it belongs to the density-zero set of
starts without a strict drop. See also
[Tutaj and Tutaj-Gasinska, Section 4, Definition 5 and Theorem 5](https://doi.org/10.3390/axioms14040297)
for the odd-only formulation. The universal condition on $j$ gives no
finite membership test by itself. Binary tests of finite prefixes also
give computable sparse targets, as in the [appendix](VASILYEV.md).

Two comparisons with other Lean projects are useful. These links refer
to source statements at specific commits. We have not independently
rebuilt those projects.

* [`IsFutureMin`](https://github.com/BuraChuhadar/collatz-natural-density/blob/fd0ff340b54d5cddfce79ce3ed072b11d92e288f/CollatzMoonshot/StatementCheck.lean#L80-L81)
  in `BuraChuhadar/collatz-natural-density` uses ordinary Collatz steps.
  Extra intermediate values $3n+1$ preserve the same future minima.
  [`short_interval_future_minima_ballot_three_halves`](https://github.com/BuraChuhadar/collatz-natural-density/blob/fd0ff340b54d5cddfce79ce3ed072b11d92e288f/CollatzMoonshot/StatementCheck.lean#L399-L410)
  gives a uniform $O(H^\theta/(\log H)^{3/2})$ count for these minima.
* [`aarnav9/lean-collatz-checkpoints`, `adaptive_frequency`](https://github.com/aarnav9/lean-collatz-checkpoints/blob/b6fd38083225b70c15892fb9eeefd48c8f42a965/lean/MainResults.lean#L167-L173)
  assumes escape and $o(n)$ visits to $20\bmod27$ in the first $n$
  inputs. It yields a growing depth $d_n$ with at least $n/8$ hits of
  $6^{d_n}\mid x+1$ in that prefix for all sufficiently large $n$.
  This is a conditional frequency estimate for a different target.

The same entropy occurs in the [graph exponent calculation](../index-restrictions-2026-12-12/EXPONENT.md).
Writing $H_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$ and $\kappa=\log_2 3$ gives

$$
\theta=\log_3\!\left(\frac{\kappa^\kappa}{(\kappa-1)^{\kappa-1}}\right)
      =H_2(1/\kappa)=0.949955527\ldots .
$$

The graph result concerns the minimum number of marks in $S$ needed
to hit all expanding mixed closed walks of a ternary residue graph.
Its lower bound uses negative rational periodic points. It gives no
lower bound on the number of actual counterexamples. That exponent
calculation is a separate mathematical argument. The Lean theorem uses
$19/20$ for the decidable candidates. [A separate ballot argument](BALLOT.md)
sharpens the upper bounds for the ternary tests.

[Vasilyev, Remark 6.5 and Remark 6.6](https://arxiv.org/pdf/2611.20344v2)
also uses negative rational cycles and studies actual forward visits to
deleted classes, including 22 classes modulo 512. His method verifies
convergence of a map with changed steps. Recurrence for the original
map alone gives no control after a change. The [appendix](VASILYEV.md)
addresses his Question 7.12 separately using binary stopping-time tests.

## Why backward sufficiency fails

Here is a direct counterexample to backward sufficiency for $S$ and hence
for **every** subset of it. This argument is independent of the Lean proof.

Start at 19. At the start of each block let $x\bmod27\in\{1,14,19\}$.
Double until the residue reaches 2, following a suffix of

$$
19\to11\to22\to17\to7\to14\to1\to2 \pmod{27}.
$$

Call the result $y$. If $y\bmod81$ is 2 or 29, take the odd predecessor
$(2y-1)/3$, giving 1 or 19 modulo 27 respectively. If it is 56, double
twice more, through 4 and 8 modulo 27, then take the odd predecessor
$(8y-1)/3$, giving 14 modulo 27. This starts the next block.
All values are units modulo 3 and avoid $20\bmod27$.
The next block starts at least at $(4x-1)/3>x$, so the sequence stays
away from the trivial cycle and tends to infinity.

The backward parity vector contains infinitely many ones. If it were
eventually periodic with period $p$ containing $q>0$ ones, consider two
terms a period apart in that tail. Their difference after each further
period is multiplied by $2^p/3^q$. Integrality through arbitrarily many
periods forces their original difference to be zero. This contradicts
escape. Hence the vector is irrational as a 2-adic integer, precisely
the condition in the definition on p. 16 of Monks et al.

The following Python check covers all nine lifts at the block boundary.

```python
for r in (1, 14, 19):
    for x in range(r, 81, 27):
        y = x
        for _ in range({1: 1, 14: 2, 19: 7}[r]):
            y *= 2
            assert y % 3 and y % 27 != 20
        assert y % 27 == 2
        if y % 81 == 56:
            assert (2*y % 27, 4*y % 27) == (4, 8)
            y *= 4
        assert y % 3 == 2
        assert ((2*y - 1)//3) % 27 in (1, 14, 19)
```

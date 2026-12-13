# Shorter paths to the same state in the literature

After $h$ odd inputs and $A$ shortcut steps, the balance is $2h-A$.
A path shorter by $2d$ at equal balance therefore uses $d$ fewer
odd inputs. These restrictions differ from fixing $h$, fixing $A$
or allowing any pair of arrival times. We compare statements of the
linked versions, including unrefereed preprints and agent-authored
manuscripts. We make no priority claim.

## Results for individual starts

[Frosio Roncalli, Theorem 6.1 and Corollary 6.4](https://doi.org/10.5281/zenodo.25063798)
works with the odd-to-odd map $S$. Let $x_j=S^j(x)$, let $A_j$ be
the total divisions to $x_j$, and let $B_j(x_j)$ be the minimum
among paths with the same $j$ odd inputs ending there. The deficit
$A_j-B_j(x_j)$ is a nondecreasing nonnegative integer. At a numerical
component minimum $m$, the paper proves
$$
 2^{A_j-B_j(x_j)} < P_j,\qquad
 P_j=\prod_{0\le i<j}\left(1+\frac1{3x_i}\right),\quad j>0.
$$
The [uniform correction estimate](../inverse-competition-2026-12-13/CORRECTION.md)
forces zero deficit throughout a simple arc above the stated threshold,
with a separate first factor if $m$ is divisible by 3. For any
nonrepeating odd start, $2^{A_j-B_j(x_j)}<xP_j$ by positivity of
the minimizing ancestor and its correction. Hence the deficit
eventually stabilizes, since $P_\infty$ is finite.

[Alhawarat and Schimmelpfennig, §4 and Proposition 6.8](https://doi.org/10.5281/zenodo.24998185)
already compare all arrival times by the charge $\Xi(x)=xP_\infty$
in an acyclic component. At a charge-minimizing head each prefix
minimizes $2^A/3^h$ over legal arrivals with the corresponding
source restriction. A shorter equal-balance rival would multiply
that cost by $(3/4)^d$. The paper distinguishes charge order from
numerical order, and Theorem 4.2 bounds the number of first entries
of bounded charge. See the [fixed-charge localization](ENTRIES.md)
for a refinement using the correction along a specified interval.
On a cycle the product diverges with repeated traversals.

## What finite-word theorems transfer?

* [Manuscript 139/v2, Definition 1 and Theorems 1, 2, 4, 5](https://rstation.ai/problems/collatz/papers/139/v2)
  treats minimum total divisions at fixed odd depth for families of
  words closed under taking factors. Its slope is divisions per odd
  step. A shorter rival at equal balance changes the odd depth.
* [Manuscript 167/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/167/v1)
  gives the exponential mass of words excluding smaller odd ancestors
  at **every** prefix and every odd depth up to that prefix's depth.
  Its strict condition applies to all starts realizing the word.
  For section sources $9n-1$, prepend the two odd steps from $4n-1$
  on both sides and follow any meeting through intervening halvings
  to the next odd state. A shorter equal-balance rival on a simple
  high arc is smaller by the correction estimate. It produces an
  excluded odd-to-odd meeting if that odd depth is covered.
* [Manuscript 178/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1)
  allows arbitrary visitor clocks and studies the density of starts
  surviving to a given shortcut date. In [207/v1, Theorems 1–2](https://rstation.ai/problems/collatz/papers/207/v1)
  the original starts are copies $b+2^t$ of a specified itinerary,
  varying with the deadline.

## A fixed-pair formulation

For a proposed saving $d>0$ from a shortcut start $x$, initialize
$X=T^{2d}x$, $Z=z$ and $s=o_{2d}(x)-d$, where $o_j$ counts odd
inputs. At common time $j$ put
$$
 s_j=s+o_j(X)-o_j(Z),\qquad D_j=T^j X-3^{s_j}T^j Z.
$$
The two equations $s_j=D_j=0$ say exactly that $z$ reaches the
state at time $j+2d$ from $x$ at equal balance. This is the
signed form of the synchronization state of [Leen, Lemma 2.3
and Theorems 7.2–7.3](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf).
His probabilistic estimates use random fresh bits. They cannot be
applied as a guarantee for the prescribed pair.

Likewise the [tilted geometric law](https://doi.org/10.5281/zenodo.23268832)
in Leen's Theorem C gives an [exact population rate](../inverse-competition-2026-12-13/ODD_RATE.md).
[Manuscript 135/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/135/v1)
states that the critical law is singular despite its full entropy
dimension. Neither property identifies the orbit of a specified
positive integer.

# Which maximum is being measured?

Our time is the shortcut time throughout, including after a visit to 1.
Let $I_k=[2^{k-1},2^k)\cap\mathbb N$ for $k\ge1$.

| Statistic | What is fixed? | What can vary? |
|---|---|---|
| $M(k,t)=\max_{x\in I_k} T^t(x)$ | Size and exact time | Start |
| $\max_{0\le j\le t}M(k,j)$ | Size and deadline | Start and time up to that deadline |
| $H(x)=\sup_{j\ge0}T^j(x)$ | Start | All times |
| $B_k=\sup_{j\ge0}M(k,j)$ | Size | Start and all times |

## Maximum excursion in the literature

[Kontorovich and Lagarias, *Stochastic Models for the 3x+1 and 5x+1 Problems*,
arXiv:0910.1944v1](https://arxiv.org/pdf/0910.1944v1), Definitions 2.6–2.7,
pp. 11–12, use $t(x)$ for our $H(x)$. They allow infinity. Their Table 2
lists record heights including $H(27)=4616$. Compare [Oliveira e Silva,
*Maximum excursion and stopping time record-holders for the 3x+1
problem*](https://doi.org/10.1090/S0025-5718-99-01031-5) for the
record-holder problem. When using an orbit table one must first check
whether the odd step includes the division by two.

There is an exact translation to the maximal excursion constant $\rho$.
First $B_k=\max_{x\in I_k}H(x)$, since a threshold can be tested in
either order. [FixedTime.lean](../../lean/Collatz/FixedTime.lean)
proves this threshold formulation as `excursion_iff`. For $k\ge2$,

$$
 \frac{\log_2 B_k}{k}
 \le \max_{x\in I_k}\frac{\log H(x)}{\log x}
 \le \frac{\log_2 B_k}{k-1}.
$$

Taking upper limits over the disjoint consecutive bands gives
$\rho=\limsup_k (\log_2 B_k)/k$, also in the extended sense.
This last step is a written argument. A lower bound at one chosen
time per band therefore gives a lower bound on $\rho$ along any
unbounded sequence of successful bands. An upper bound for those same
times alone does not bound $\rho$ from above.

Theorem 4.3 of Kontorovich and Lagarias (crediting Lagarias and Weiss)
gives exponent 2 almost surely for a repeated random walk model. The
corresponding assertion for the shortcut on integers is their
**Conjecture 4.2**. Even the elementary Mersenne orbit implies
$\rho\ge\log_2 3$. Our fixed-time goal concerns a much smaller
improvement than the prediction of 2.

[Inselmann, arXiv:2402.03276v3, Theorem 1.1](https://arxiv.org/pdf/2402.03276v3)
controls all integer times through $2\log x/\log(4/3)$ at once on a set
of starts of natural density one. Values lie between
$x^{1\pm\epsilon}(\sqrt3/2)^t$ with the two respective signs.
One exceptional start per band already matters for $M$. The quantifiers
also differ from a density-one statement about *bit lengths* at which
there exists a good start.

## What we use and what we add

* The parity-residue bijection and affine iteration are classical
  (Terras and Everett, linked in the [research log](README.md)).
  The formula for an uninterrupted rise follows immediately by shifting
  by one. For a recent direct comparison see [Helmdach, §3](https://doi.org/10.5281/zenodo.20006877).
  There a pure step has odd output under the odd-to-odd rule, giving
  $k-1$ pure steps from $2^k-1$. Here the $k$th odd **input** still
  produces a rise to $3^k-1$, now even. The elementary sharp maximum
  for $t\le k$ belongs with these facts.
* We use $M$ as notation for a finite deterministic question. The
  particular result here is an exact equivalence between an endpoint
  threshold and an even-step budget, including the converse with the
  additive terms present. We use this equivalence to connect recursive
  word selection, the previous coordinated constructions and explicit
  integer power comparisons. See [the proof](README.md#an-exact-threshold).
  Neither the definition nor a new priority claim about the usual
  affine bounds is needed for this comparison.
* The [previous analysis](../coordinated-climbs-2026-12-13/README.md#literature-and-scope)
  treats restricted words, including joint motion of the falls. The
  equivalence here allows every parity word of the prescribed length.
  A proof of enough such words at proportional extra time is still missing.

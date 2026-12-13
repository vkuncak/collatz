# A short start for many coordinated climbs

13 December 2026. [PR #61](https://github.com/vkuncak/collatz/pull/61).
[Density](DENSITY.md) · [Windows](WINDOW.md) · [Fixed initial length](PHASES.md) · [Lean](../../lean/Collatz/Coordinated.lean)
· [Exact counts](check.txt) · [Examples](examples.json).

## Target and score

For some fixed $\epsilon>0$, do arbitrarily large positive $x$ have a
shortcut iterate greater than $x^{1.585+\epsilon}$? **Open.** The
distinction between 1.585 and $\kappa=\log_2 3=1.5849625\ldots$ matters.

Consider $t$ shortcut steps with $e$ even inputs. The endpoint is
at least $x\,3^{t-e}/2^t$. If $x<2^k$, the gain in bits certified by
this product over $x^\kappa$ is at least

$$
 (\kappa-1)(t-k)-\kappa e .
$$

Breaking even in this estimate costs $\kappa/(\kappa-1)\approx2.71$
saved starting bits per even input. To obtain a fixed power gain, one
needs a positive margin proportional to $k$ in this test. These are
sufficient conditions from the product. The true trajectory also
benefits from the added ones.

## The experiment and the reduction

Use $n$ blocks of 20 steps. In block $j$ the unique even input has
offset $i_j$ in 2 through 17. All other inputs are odd. For each word
the [shifted residue](DENSITY.md#1-a-family-of-actual-parity-words) is

$$
 R=\sum_{j=0}^{n-1} -2^{20j+i_j}3^{-(19j+i_j)}\pmod {2^{20n}}.
$$

A hit means $2^{17n-1}<z<2^{17n}$ for the least representative of
$3^{-m}R$. Set $x=2^m z-1$. After $m$ odd inputs the shifted value
is $3^m z$. The blocks now follow exactly. Thus, for $y=T^{m+20n}(x)$,

| Condition | Consequence | Status |
| --- | --- | --- |
| $m=0$ | $y^{32}>x^{51}$ | Lean, with examples at $n=1,\ldots,14$ checked separately |
| $0\le m\le100n$ | $y^{29}>x^{46}$ | Lean conditional bound, $46/29>1.585$ |
| Arbitrary $m$ | $y>x^\kappa (9/8)^n$ | Integer product in Lean, real-power comparison in writing |

For the middle row, $84/53<\kappa$ suffices. The margin in
$84\cdot29(m+19n)-53[29(m+20n)+17(m+17n)]$ is $227n-2m$
at these parameters, hence at least $27n$. A hit with $m\le100n$
for unbounded $n$ would solve this excursion question. One can use
any one of the $16^n$ words. The density argument fixes $i_0=2$
to simplify the counting.

## Why the count is tractable

Fixing exactly one even step per block makes each summand depend on
only its own offset. All earlier blocks contribute exactly 19 odd
steps, regardless of their choice. [The program](blocks.py) splits the
positions into two groups, sorts the sums from one side, then counts
complements in a circular interval by two binary searches per sum on
the other side. If $N$ words are examined, this costs
$O(\sqrt{N}\log N)$ operations on $O(n)$-bit integers and
$O(\sqrt{N})$ stored integers, up to an absolute factor for the split.
The congruence is injective on the words. There is no independence
assumption in the count.

At $n=10,m=0$ there are 526 hits among $16^{10}=2^{40}$ words,
including 30 with first offset 2. The uniform heuristic predicts 512
and 32 respectively. With the first offset fixed there are **zero**
hits at $m=0$ for $n=3,4$. Allowing $m=5,3$ respectively repairs them.
For $n=14$ the stored start has 238 bits. Its endpoint after 280 steps
has 380 bits. [Lean](../../lean/Collatz/Coordinated.lean) checks the
positions, both bit lengths and the strict power comparison using
kernel reduction. No assertion about the global maximum is needed.

Run from this directory.

```sh
python3 -B check.py
python3 -B blocks.py --count 8 9 10
python3 -B blocks.py --count --fixed --lead 5 3
python3 -B blocks.py 13
```

The checker replays all stored witnesses, uses a distinct backwards
calculation of their residues, compares independent direct counts
for small instances, tests the collision bound on small inputs and
recomputes [the count table](check.txt). Search without `--count`
prunes choices to save space. Failure in that mode is inconclusive.
Only the stored witnesses are claimed beyond the exact table.

## What is unconditional

[The counting argument](DENSITY.md) gives a gain of $(9/8)^n$ for at
least $2^{n-7}$ starts in almost every bit length $k$, with
$n=\lfloor(\log_2 k)/20\rfloor$. Only $O(X^{49/50})$ bit lengths up
to $X$ can fail. The proof bounds the number of solutions to a modular
product equation using the low digits of both factors, then applies
Fourier orthogonality over all dilations. The exceptional set could
still include all $m$ up to $100n$.

[The window theorem](WINDOW.md) holds for every prescribed word with
$i_0=2$. Any $2^{13n+5}$ consecutive exponents contain at least
$2^{10n+1}$ successes for that word. This uses a stride whose action
is linear on the upper half of the bits. Conversely, hitting every word
needs at least $16^{\lfloor3n/20\rfloor}$ exponents, even if they can be
chosen arbitrarily. It is necessary to exploit the choice of word in
a linear window.

[The elementary existence theorem](../../lean/Collatz/Realize.lean)
now combines the count and the exact bit length without a Fourier
estimate. For every $n>0$ choose $x=2^m(2^{17n-1}+20)-1$. Every
interval of $2^{20n-4}$ consecutive initial lengths contains an $m$
realizing the prescribed word when it begins with two rises, a fall
and two rises. See [the proof and scope](../../research_report/coordinated_climbs.md#existence-with-the-count-and-the-size-simultaneously)
and [six axiom checks](../../lean/realize_verification.txt).

[The eighteen Lean checks](../../lean/coordinated_verification.txt) cover the
integer inequalities, block validation, preliminary odd run, 14-block
witness, conditional implication, wide blocks, linear stride and
common prefix counting principle. The equivalence between an arbitrary
parity word and a single divisibility test, the correction for joining
words and a second certificate of the example are also verified. The Fourier arguments, the application to all
completions of a fixed prefix and the complexity analysis are written
mathematics.

## A test directly at zero

[The phase test](PHASES.md) allows 512 offsets in 516 steps per block.
It guarantees coverage of **every** translate of the target interval.
At $m=0$ this is checked for one through six blocks. For $n=6$,
1,048,575 positive frequencies suffice to test a set of $512^6=2^{54}$
patterns. The four largest cases use an integer upper bound for
trigonometric sums. Run `python3 -B phases.py` with a C++17 compiler
to reproduce [the certificate](phases.txt).

The fraction of exponents failing the sufficient fourth moment test
over a full period is at most $2^{21-5n}$. A missed interval forces
one frequency below $2^{3n+2}$ to produce simultaneous bias across
more than $n/4-1$ rows. For unbounded $n$, finding even one hit at
$m\le100n$ in this version would give exponent $149/94>1.585$.

## Literature and scope

* The residue correspondence is classical. See [Terras (1976)](https://doi.org/10.4064/aa-30-3-241-252)
  and [Everett (1977)](https://doi.org/10.1016/0001-8708(77)90087-1).
  Here the shifted coordinate makes a rare even input contribute one
  summand, so specifying the number of odd inputs in every block
  makes the free choices additive.
* Lagarias and Weiss (1992) analyze stochastic models for the
  maximum excursion. See [Lagarias's annotated bibliography, entry 112](https://arxiv.org/abs/math/0309224)
  and entry 136 on Oliveira e Silva's record computations. A model or
  the observed record scale cannot supply the missing short exponent.
* [Kramer, arXiv:2607.10041](https://arxiv.org/abs/2607.10041), studies
  exponent codes, start representatives and drift. The comparison
  here uses the abstract. Our search fixes high upward drift and counts
  a restricted set of representatives exactly. The Fourier estimate
  addresses a different, averaged question.
* The [earlier two-climb construction](../landing-weights-2026-12-13/PEAKS.md)
  achieves a larger logarithmic multiplier along specially chosen starts.
  The new guarantee concerns almost every size and many coordinated
  peaks. No priority claim is made.

The next test is whether the simultaneous bias forced by a missed
interval can persist for short initial lengths. The exact relation
$3^{515}D_{j+1,i}=2^{516}D_{j,i}$ ties neighboring rows together,
whereas the full-period bounds average over all the bits of a multiplier.

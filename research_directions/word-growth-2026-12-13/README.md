# Large excursions as a question about words

Start with the shortcut $T(x)=x/2$ on even inputs and $(3x+1)/2$
on odd inputs. All times count these steps, even after reaching 1.
Let $M(k,t)$ be the largest $T^t(x)$ over $2^{k-1}\le x<2^k$.
We seek arbitrarily large such $x$ with an iterate greater than
$x^{1.585+\epsilon}$ for a fixed $\epsilon>0$. **Open.**

[The first three sources at equal balance](SECOND.md) ·
[Large iterates on the index map](INDEX.md) ·
[Record walks at almost every bit length](DENSITY.md) ·
[Many starts from an arbitrary family of suffixes](HASH.md) ·
[A necessary cost at all times](WORD_COST.md) ·
[Sparse positive sums and the exponent one](SPARSE.md) ·
[Why perfect landings cannot repeat](PAIR.md) ·
[Every fall and the forbidden interval](COST.md) ·
[Two sharp height bounds and the inverse threshold](HEIGHTS.md) ·
[A prescribed second landing and all-shortest greedy paths](SHORTEST.md) ·
[Fixed visits and the exponent of greedy loss](BOUNDED.md) ·
[Separate Mathlib project](../../lean-mathlib/README.md) ·
[Locally optimal returns and the cost of greed](GREEDY.md) ·
[Near-sharp maximum and restricted Poisson law](NEAR.md) ·
[The first compulsory fall](FIRST.md) ·
[Comparison with maximum excursion](LITERATURE.md) ·
[Early lesson and definition](../../lean/Collatz/FixedTime.lean) ·
[Lean statements and proofs](../../lean/Collatz/WordGrowth.lean) ·
[Axiom checks](../../lean/word_growth_verification.txt)

## An exact threshold

Let $e(t,x)$ count even inputs up to, but excluding, time $t$,
and put $h=t-e(t,x)$. Define two quantities

$$
 W(t,x)=t-3e(t,x),\qquad S(k,t,x)=W(t,x)-k.
$$

$W$ gains one on a rise and loses two on a fall. $S$ charges the
starting bit length once. The recursion is exact for every split.

$$
 S(k,s+t,x)=S(k,s,x)+W(t,T^s x).
$$

At $s=k$ the carried score is $-3e(k,x)$. The remaining word must
earn back this loss on the actual endpoint of the prefix.

**Theorem (Lean).** For $0\le t\le k$ and $k>0$ we have
$M(k,t)+1=3^t 2^{k-t}$. For $n+2\le k$ the following are equivalent.

1. $2\cdot 8^n M(k,k+3n)\ge3^k9^n$.
2. Some $k$-bit start has $S(k,k+3n,x)\ge0$.
3. Some $k$-bit start has at most $n$ even inputs in these $k+3n$ steps.

In fact the test is exact for **each start**. The original blocks
with one fall in twenty are one sufficient construction. We can
search without any restrictions on the positions of the falls.

**Proof.** The early maximum is attained by $2^k-1$. For later times
the key is a count-sensitive upper bound complementing the product
lower bound. Writing $e=e(t,x)$,

$$
 3^h x\le2^t T^t(x),\qquad 2^t(T^t(x)+1)\le3^h(x+2^e).
$$

The upper bound follows by moving halvings to the beginning in the
affine calculation. Interchanging a rise then a fall with a fall
then a rise adds $1/4$ at that pair's exit. The reordered maps are
only used as real affine functions. Lean proves the inequality by
induction without reordering. The bound is sharp for $e$ halvings
followed by $h$ rises.

For any budget $b+2\le k$, $e\le b$ gives
$2^t T^t(x)\ge3^{t-b}2^{k-1}$ (use exponent zero if $t<b$).
If $e=b+1+d$, then $2^e\le3^d2^{k-1}$ and
$x<2\cdot3^d2^{k-1}$. The upper bound now gives the strict reverse
inequality. Set $t=k+3n$ and $b=n$ and cancel $2^{k-1}$.

## How short must the start be?

A successful word gives
$T^{k+3n}(x)\ge x 3^{k+2n}/2^{k+3n}>x^{\log_2 3}(9/8)^n$.
Any fixed positive lower bound on $n/k$ beats $\log_2 3$ by a fixed
amount. Beating the **decimal** $1.585$ requires a little more. This
product suffices if the ratio $k/n$ stays strictly below
$(2\log_2 3-3)/(1.585-\log_2 3)=4531.42\ldots$ by a fixed margin.

The following exact implications are checked by Lean.

| Additional condition | Power beaten |
|---|---:|
| $2k<261n$ | $46/29$ |
| $k\le4500n$ | $47466/29947=1.585+1/5989400$ |

The second uses $2^{1054}<3^{665}$. The
[earlier existence proof](../../lean/Collatz/Realize.lean) supplies
a successful $k$ in every interval of length $2^{20n-4}$ starting
at or above $17n$ for $n>0$. This alone gives no linear upper bound.

## Context and checks

Affine iteration on parity words and the correspondence with binary
residues are classical. See [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [Everett](https://doi.org/10.1016/0001-8708(77)90087-1).
[The preceding comparison](../coordinated-climbs-2026-12-13/README.md#literature-and-scope)
distinguishes the Lagarias–Weiss stochastic models from deterministic
results. Here the endpoint threshold uses all words at a fixed time.
It makes no randomness assumption or priority claim.

From `lean/` run `lake build Collatz.WordGrowth` followed by
`lake env lean CheckWordGrowth.lean`. The real-log interpretation
is written mathematics. The two power implications use integers.

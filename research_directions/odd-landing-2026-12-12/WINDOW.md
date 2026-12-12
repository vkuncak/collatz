# How many retained starts suffice below a cutoff?

Let $H$ be the [111 progressions](TIGHTER.md), of density
$\rho=131231/47775744$. There is a computable list of distinct
indices in $H$ whose convergence under the original $F$ implies
convergence of **every** $k\le K$. The list consists of $H$ through
$K$, together with some indices in $(K,192K+147]$. Its size is

$$
 \rho(K+1)+O\left(\frac{(K+1)^\theta}{\log^{3/2}(K+2)}\right),
 \qquad \theta=H_2(1/\log_2 3)=0.949955527\ldots ,
$$

where $H_2$ denotes binary entropy. This concerns the number of
convergence obligations. It does not bound the time to generate
the list or settle each one.

## Proof

Set $n=\lfloor\log_2(K+1)\rfloor$ and $M=\max(2^{20},64n)$.
For each positive $k\le K$ outside $H$, put $x=27k+20$.
Discard descents. For $x\ge M$, also discard $k$ if for some
$i\le n$ the actual value $v=T^i x$ satisfies
$C(v\bmod3^7)v<x$, with $C$ the capped inverse cost table
called $D$ in [the earlier proof](../three-halvings-2026-12-12/JOINT.md).
For each remaining $k$ take the unique representative of $F(k)$ in
$H$. Add it if it exceeds $K$, counting each distinct index just once.

If a failure existed through $K$, the numerically least one could
neither descend nor pass any of the tests for a smaller convergent
source. Its representative would have to be on the list. The two
sources have identical futures from their first landing onward,
a contradiction.

The [ballot argument](../three-halvings-2026-12-12/JOINT.md#a-finite-criterion-with-a-sublinear-number-of-additional-starts)
uses only $x\in S$ and the indicated size condition. In detail,
the remaining large inputs have $T^i x\ge x/43$ for every $i\le n$.
Writing $o_i$ for the odd count through step $i$, the correction
from the additive term gives $3^{o_i}/2^i\ge(1-15i/M)/43>2^{-6}$.
The [every-prefix estimate](../sparse-formalization-2026-12-12/BALLOT.md#counting-every-prefix)
permits $O(2^{\theta n}/n^{3/2})$ parity words for $n\ge1$. Each
word fixes $k$ modulo $2^n$ and hence has at most two lifts through
$K$. Small inputs contribute $O(1+\log(K+1))$. This bounds the
number of extra starts. The main term follows from periodicity.

## First million indices

The [finite checker](check_window.py) uses the same implication with
a longer horizon. The inverse cost test is valid for $x\ge1204$
regardless of the clock. The higher threshold above is needed only
for the counting argument. Smaller inputs requiring an additional
start are checked directly. For shared representatives keep the last
elimination time over their original inputs.

For $0\le k<10^6$ there are **2,747** indices in $H$. Here are the
additional distinct indices above the cutoff.

| Shortcut steps tested from $x$ | 0 | 16 | 19 | 32 | 64 | 128 | 252 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Additional starts | 271398 | 119114 | 91685 | 32062 | 4684 | 201 | 0 |

Thus in this finite window the 2,747 retained checks suffice after
the indicated filtering. The experiment does not replay convergence
of those retained inputs or improve the published verification limit.
Run `python3 -B check_window.py` to reproduce it.

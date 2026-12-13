# The first compulsory fall

For $k>0$ fix the integer band $I_k=[2^{k-1},2^k)$ and write
$M(k,t)=\max_{x\in I_k}T^t(x)$. The statements in this note are
proved in [OneFall](../../lean/Collatz/OneFall.lean) and
[BinaryRoot](../../lean/Collatz/BinaryRoot.lean), with
[22 axiom checks](../../lean/one_fall_verification.txt).

## A short interval containing all winners

Let $e=e(t,x)$ count the even inputs among the $t$ steps. For $b\le e$,

$$
 3^{t-e}(x+1)+e
 \le 2^t(T^t(x)+1)
 \le 3^{t-b}(x+2^b).
$$

**Proof.** Each rise gives $2(T(x)+1)=3(x+1)$. Each fall gives
$2(T(x)+1)=x+1+1$. Each added unit contributes at least one after
clearing denominators. For the upper bound apply the [envelope](README.md)
with $e$ and use $2^{e-b}\le3^{e-b}$.

Let $b$ be the minimum even count among the starts in the band.
Suppose $0<b\le k-2$ and take the largest start $z$ with this count.
Then every winner $x$ has exactly $b$ falls and

$$
 z+2-2^b\le x\le z.
$$

The exact budget test forces the count. A start with $x+2^b\le z+1$
loses strictly by the two displayed bounds. Thus even if comparisons
of the additive corrections matter, the final interval has at most
$2^b-1$ starts. Finding $b$ and $z$ remains part of the search.
For $b=1$ the winner is unique.

## Where can one fall occur?

If $t>k$, all starts must fall at least once. Write $x+1=2^a d$ with
$d$ odd and $a\le k$. The first $a$ inputs are odd. The next step is
a fall leaving shifted value $(3^a d+1)/2$. There is just one fall by
time $t$ exactly when

$$
 2^{t-a}\mid 3^a d+1.
$$

Since $d\le2^{k-a}<2^{t-a}$, this gives a single candidate per
position. Start with $d=0$ modulo 1. After $j$ correct bits add
$2^j$ if $(3^a d+1)/2^j$ is odd. This toggles the next bit since
$3^a$ is odd. The general proof in `binaryRoot_eq` works for any
odd multiplier and any nonnegative additive term.
`singleStarts_iff` proves that filtering the $k+1$ candidates by size
gives exactly the desired starts. `single_search` turns a successful
search into a certificate for $M$ when $k\ge3$. For example
`singleStarts 8 1` returns $[239,159]$ at time $8+1+1=10$, giving
$M(8,10)=4616$.

For $x=2^k-1$, $a=k$ and $d=1$. At $t=k+1+u$ the divisibility
test is $2^{u+1}\mid 3^k+1$. It implies a unique top winner even for
$k=1,2$, by comparing any smaller start directly with the top one.
After the first fall, every further rise multiplies the shifted value
by $3/2$. This gives

$$
 2M(k,k+1)+1=3^k,\qquad
 4M(k,k+2)+1=3^{k+1}\quad(k\text{ odd}).
$$

For every $u\ge0$ the shifted envelope after $k+1$ gives
$2^{u+1}(M(k,k+1+u)+1)\le 3^u(3^k+1)$. In particular the leading
constant for the early maximum changes as soon as $t$ crosses $k$.

## Comparison

The [literature note](LITERATURE.md) distinguishes maximum excursion
from this fixed-time problem. Computing the residue of a word and
optimizing its real drift are familiar strategies. See
[Kramer, §§3.1–3.4](https://arxiv.org/abs/2607.10041) for exponent
codes. [Coppi, Theorem 5.1](https://doi.org/10.5281/zenodo.22159709)
maximizes the additive coefficient for an accelerated word with fixed
number of odd inputs and total shift. The first input there is odd.
Moving all the extra halvings immediately after that input gives
the largest constant. Our unrestricted upper envelope also permits
initial halvings. We use both inequalities across *different* starts
to prove a short winning interval and certify an exact maximum from
a single list of fall positions. No cycle hypothesis is involved.

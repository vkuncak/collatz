# Two high points on the same trajectory

[Guide](README.md) · [Proof](../research_report/wide_peaks.md) ·
[Chapter 15](../lean/book/Chapter15.html) · [Lean construction](../lean/Collatz/WidePeaks.lean)

The previous [count of isolated heights](isolated_peaks.md)
kept a fixed number of neighbors. Can a start dominate a window
whose width grows with time, while still coming close to the maximum?

## Start with 239

It first appeared in our [search with one fall](../lean/Collatz/BinaryRoot.lean).
Try the five consecutive eight-bit starts centered there.

| Start | Step 7 | Step 8 |
| ---: | ---: | ---: |
| 237 | 152 | 76 |
| 238 | 152 | 76 |
| **239** | **1,367** | **2,051** |
| 240 | 53 | 80 |
| 241 | 17 | 26 |

At both times 239 beats each other row by more than a factor of
three. Lean checks the whole table (`Neighbors.near_239`).
Here 239 makes four rises, falls once, then makes at least two
more rises. That fall will be essential to the general argument.

## How large can the comparison be?

**Theorem.** For every nonnegative integer $m$ and every
$k\ge15m+122$ we can compute a $k$-bit start $x$ such that
all $2^m$ neighbors on **each** side have $k$ bits. At both
times $k-1$ and $k$ it beats every one of them by a factor
greater than three. At these same times
$$
 T^{k-1}(x)\ge\frac{M(k,k-1)+1}{6},\qquad
 T^k(x)\ge\frac{M(k,k)+1}{18}.
$$
Here $M(k,t)$ is the maximum at exactly $t$ shortcut steps over
all $k$-bit starts. In particular, the radius can grow exponentially
with $k$.

We can also make **both** the radius and the factor grow.
For $k\ge64\cdot4^g$ the construction gives a radius of $2^{2^g}$
and a factor of $3^g$, with the same two height guarantees.
The uniform conditions leave plenty of slack, as 239 illustrates.

## Why put a fall between the climbs?

A single run of rises gives the exact maximum at time $k$.
But look at the two largest starts. At step $k$ their heights
plus one are $3^k$ and $3^{k-1}$. Their ratio in these shifted
coordinates is always three, even for very long runs.

Instead compare any two close starts $x,y$ when $x$ makes two
long climbs separated by a fall. A neighbor that has very few
falls cannot hide its initial offset indefinitely. The
[near-multiple lemma](../lean/Collatz/FewFalls.lean) says that
at the end of the first climb the shifted heights differ by
an exact power of three $Q>1$. Scale the smaller one up by
$Q$. They now agree.

On the very next step the shifted rule for a fall sends $z$ to
$(z+1)/2$. After scaling, the neighbor has gained an extra
$(Q-1)/2$. This is **positive**. At the start of the second
climb the shifted center is divisible by a large power of two.
The same lemma rules out even a small positive error if the
neighbor still has so few falls. More falls cost a factor of
three apiece in the [height envelope](../lean/Collatz/WordGrowth.lean).

## Finding the center

For a target factor $3^g$ and radius $2^m$, put $F=g+2$.
Choose $a=(2^{F+1}-1)(m+1)$ and $b=k-a-2$. Require
$b\ge(2^{F+1}-1)(2F+1)$. The center can be found with one
modular inverse. Here is the calculation in Python.

```python
def center(k, m, g):
    F = g + 2
    a = (2**(F+1) - 1) * (m+1)
    b = k - a - 2
    assert b >= (2**(F+1) - 1) * (2*F+1)
    modulus = 2**(b+1)
    v = -pow(pow(3, a, modulus), -1, modulus) % modulus
    return 2**a * (v + modulus) - 1
```

The same calculation with $a=4,b=2$ gives 239 if the sufficient
size test is omitted. Adding the modulus shifts the source up
by $2^{k-1}$. This preserves the first $k-1$ parities and
places the window in the correct band. The last step can add
at most one more fall.

See the [full argument and comparison with earlier work](../research_report/wide_peaks.md)
and the [two-climb theorem](../lean/Collatz/TwoLongRuns.lean).
It controls any continuation within a fall budget. It also
shows when a height and its fall count identify the initial
number among **all** natural numbers.

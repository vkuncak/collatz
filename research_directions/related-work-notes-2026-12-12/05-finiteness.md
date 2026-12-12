# 5b. Local finiteness of paradoxical segments between visits to the section

This extends the [discussion of paradoxical sequences](05-paradoxes.md).
Rozier and Terracol [Theorem 3.2 and Corollary 3.3](https://arxiv.org/pdf/2502.00948v5)
use initial halvings to produce infinitely many paradoxical sequences
from a failure of descent. Here we require **both endpoints** to lie
in $S=20+27\mathbb Z_{\ge0}$. The extra ingredient is an inverse
construction with prescribed numbers of steps and odd inputs.

Write $T$ for the shortcut map and $q_j(x)$ for the number of odd
inputs in its first $j$ steps. A pair $(x,j)$ with $j>0$ is a
**paradoxical segment between visits** if

$$
 x\in S,\qquad T^j x\in S,\qquad
 3^{q_j(x)}<2^j,\qquad T^j x\ge x.
$$

These are segments of the [index map](../landing-dynamics-2026-12-12/README.md)
$F$ measured in shortcut time. We count different lengths separately,
allowing repeated laps of a hypothetical nontrivial cycle. Neither
endpoint can lie on the trivial cycle, which misses $S$.

**Theorem.** Collatz is equivalent to the following local finiteness
property. For each fixed $n\in S$, only finitely many such pairs
$(x,j)$ have $T^i x=n$ for some $0\le i\le j$.

In particular, finiteness of the entire collection would suffice for
Collatz. The theorem gives no uniform bound over $n$. On a divergent
trajectory starting at $n\in S$, **every sufficiently late visit to
$S$** ends such a segment through $n$.

## A prefix with prescribed length and odd count

**Lemma.** Given $n\in S$, $s\ge1$ and $L\ge18s$, there is an $x\in S$
with $T^L x=n$ and $q_L(x)=3s$. In particular

$$
 x\le \frac{2^L}{27^s}n.
$$

**Proof.** First take $s=1$. Reverse an even step by doubling and
an odd step at $u\equiv2\pmod3$ by replacing $u$ with $(2u-1)/3$.
We keep only units modulo three, so the odd reversal is available
at residues 2 and 8 modulo 9. All values stay positive. The powers
of 2 have order 18 modulo 27 and run through all units, so we can
finish at $S$ by $0$ through $17$ doublings.

The check below certifies that every $L$ from 18 through 35 occurs.
Only $n\bmod729$ matters. At each of the three odd reversals the
modulus loses one factor of 3, leaving the final residue modulo 27.
The 27 test inputs exhaust all lifts of 20 modulo 27.

```python
def lengths(n, remaining):
    if remaining == 0:
        return {d for d in range(18) if (n << d) % 27 == 20}
    result = set()
    for d in range(18):
        u = n << d
        if u % 9 in (2, 8):
            for tail in lengths((2*u - 1) // 3, remaining - 1):
                result.add(d + 1 + tail)
    return result

for n in range(20, 729, 27):
    assert set(range(18, 36)) <= lengths(n, 3)
```

A further 18 doublings preserve $S$, giving all $L\ge18$.
Concatenate $s$ constructions backwards, using length 18 for
$s-1$ of them and the balance for the last. The upper bound for
$x$ follows from the nonnegative remainder in the shortcut affine
formula. Intermediate visits to $S$ are allowed throughout. $\square$

## Proof of the theorem

If $n$ reaches 1, the endpoint of any segment through $n$ is at
most the maximum of its forward orbit. The start is at most the
endpoint. There are only finitely many candidate starts and each
one that reaches $n$ also reaches 1, after which it never visits
$S$. This proves local finiteness at $n$.

Conversely, suppose Collatz fails. By the
[return equivalence](../../lean/Collatz/Index.lean), some orbit
visits $S$ infinitely often without reaching 1. If it repeats a
value, choose $n\in S$ on the resulting cycle. On a complete lap
starting at $n$ the affine remainder is strictly positive because
the lap has an odd input. Thus the coefficient is less than one.
Every positive number of laps gives a paradoxical segment through
$n$.

In the remaining case no value repeats, so the trajectory tends
to infinity. Start at a visit $n\in S$. For a later visit write

$$
 y=T^j n\in S,\qquad c=3^{q_j(n)}/2^j.
$$

Once the first odd input has occurred we have

$$
 y\ge c(n+1/3).
$$

Indeed, if the first $a$ steps are even, the following odd step
takes $n/2^a$ to $(3/2^{a+1})(n+2^a/3)$. All later remainders
are nonnegative.

We want to prepend a path from $x\in S$ to $n$ whose coefficient
$27^s/2^L$ makes the full coefficient slightly smaller than one.
Set

$$
 \alpha=\log_2 27,\qquad \epsilon=\log_2(1+1/(3n)).
$$

There is an integer $B$ such that for every real $u$, some
$1\le s\le B$ has $\{u+s\alpha\}\in(1-\epsilon,1)$, where braces
denote fractional part. Indeed $\alpha$ is irrational by unique
factorization. The translates of this open arc by $-s\alpha$,
$s\ge1$, cover the circle by density of irrational rotation, and
compactness gives a finite subcover.

If $c\ge2^{18B}$, take this $s$ for $u=\log_2 c$ and let
$L=\lceil u+s\alpha\rceil$. Then $L\ge18s$ and

$$
 \frac{n}{n+1/3}<\frac{c\,27^s}{2^L}<1.
$$

The lemma supplies $x\in S$ with the required path to $n$, and

$$
 x\le \frac{2^L}{27^s}n<c(n+1/3)\le y.
$$

If $c<2^{18B}$, simply take $x=2^{18B}n\in S$. The initial
$18B$ halvings bring the full coefficient below one. Once $j$
is sufficiently large, $y>2^{18B}n$ since the orbit tends to
infinity. In both cases we have the required segment, with $n$
strictly between its endpoints in time. The endpoints $y$ are
all distinct, proving failure of local finiteness. $\square$

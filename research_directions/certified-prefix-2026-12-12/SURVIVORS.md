# Counting the starts that need more shortcut steps

Take $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd ones. The
first drop from $x\ge2$ is the least positive $j$ with $T^j(x)<x$,
or infinity if there is none. First drops suffice for verification
by strong induction. The number of steps to reach one can be larger.

**Exactly 27,542,195,013,871,668 inputs in $[2,2^{64}]$ have no
drop in the first 64 steps.** This is about 0.1493% of the interval.
The count concerns the prefix test alone. Other smaller-source
comparisons can settle some of these inputs immediately.

## Counting prefixes

If the first $j$ steps contain $o_j$ odd inputs, their multiplier
is $3^{o_j}/2^j$. The [binary sieve](../sparse-formalization-2026-12-12/VASILYEV.md)
tests it at every prefix. Put $W_0=1$. To count the surviving
length-$j$ words by their odd count, start at $D(0,0)=1$, take
out-of-range entries as zero and compute

$$
 D(j,o)=
 \begin{cases}
 D(j-1,o-1)+D(j-1,o)&317o\ge200j,\\
 0&317o<200j,
 \end{cases}
 \qquad W_j=\sum_o D(j,o).
$$

Each length-$j$ parity word occupies exactly one residue class
modulo $2^j$. Indeed the two lifts of a class with $o$ odd inputs
give values differing by the odd number $3^o$ after $j$ steps.
Testing only the **last** score at 64 instead would retain
$\sum_{317o\ge12800}\binom{64}{o}=302,210,786,238,405,829$ classes.

Here the prefix count is exact for actual drops. For $1\le j\le64$
and $0\le o\le j$, direct integer comparisons give

$$
 317o\ge200j\implies 3^o>2^j,\qquad
 317o<200j\implies 49153^o<2^j\,16384^o.
$$

The first inequality forces strict growth at that endpoint because
the affine offset is nonnegative. Before the first drop from
$x\ge16384$, every input is at least $16384$. Each odd step has
ratio at most $(49153/16384)/2$, so the second inequality forces
a drop. For the remaining inputs $2\le x<16384$ the
[checker](check_survivors.py) compares the first drop with the first
failed score directly through step 64. They agree. Input 1 is
excluded and its class fails the score at step two. Thus $W_j$
counts actual survivors through $2^j$ for $2\le j\le64$.
The extra representative $2^j+1$ also drops at step two for $j\ge2$.

## Work in the binary tree

Use representatives $2,\ldots,2^j+1$ at depth $j$. A node represents
starts $x+2^j m$ and current values $y+3^{o_j}m$. Cut it when
$y<x$ and $3^{o_j}\le2^j$. The first failed score cuts exactly
there by the argument above. Thus the full split tree of depth $k$
visits $1+2\sum_{j<k} W_j$ nodes, including the depth-$k$ leaves.
This counts recursive calls before any work on the individual tails.

| Depth $k$ | $W_k$ | Nodes |
|---:|---:|---:|
| 14 | 734 | 1,751 |
| 20 | 27,328 | 63,463 |
| 32 | 41,347,483 | 100,701,369 |
| 48 | 995,657,382,851 | 2,278,993,381,347 |
| 64 | 27,542,195,013,871,668 | 61,870,109,686,701,001 |

At depth 64 this particular tree has almost a trillion times as
many nodes as at depth 20. Even a hypothetical billion node visits
per second would require about 716 days before tail work. This
illustrates the scaling of the chosen tree. It is no lower bound on
other verification methods or a measured Lean throughput.

## Independent small checks

For $2\le x\le 2^k$ the checker follows every start until its first
drop. It verifies every first-drop count through step $k$ against
$(2W_{j-1}-W_j)2^{k-j}-[j=2]$, subtracting the excluded input 1.
It also replays the split tree through depth 20.

| $k$ | No drop by $k$ | Of these, left after omitting $2\bmod3$ and $4\bmod9$ | No drop by 64 | No drop by 128 | Latest first drop and witness |
|---:|---:|---:|---:|---:|---|
| 14 | 734 | 405 | 23 | 0 | 105 at 10,087 |
| 20 | 27,328 | 15,171 | 1,483 | 50 | 183 at 1,027,431 |

Indeed $3m+2$ has smaller source $2m+1$ and $9m+4$ has smaller
source $8m+3$, reaching them in one and three steps respectively.
The two larger horizons in the table count all inputs again.
Run the standalone calculation with Python 3.

~~~sh
python3 -B check_survivors.py
~~~

The depth-64 result uses the recurrence and the small-input checks.
The Python calculation is separate from any Lean kernel proof.

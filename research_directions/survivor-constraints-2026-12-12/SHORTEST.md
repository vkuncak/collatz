# A necessary shortest-word property of a least counterexample

The [report's sparsity argument](../../research_report/sections/orbit_sparsity_proof.tex)
controls the cumulative effect of the additive ones. Here we sharpen it
at a concrete height by reusing the same orbit bound on the endpoint
intervals, and charging at most $k$ collisions **in total**. This yields
a simultaneous restriction on every prefix with distinct inputs, however
long. The product estimate is unconditional. Applying it to every possible
least counterexample uses the published verification range described below.

## Theorem 6. The entire correction is less than a quarter

For any set $\mathcal O$ of distinct values on one positive shortcut
orbit, all coprime to 3,
$$
\sum_{\substack{v\in\mathcal O,\ v\ {\rm odd}\\ v\ge3\cdot2^{69}}}
 \log(1+1/(3v))<21/100<\log(5/4).
$$
In particular the product of the corresponding correction factors is
less than $5/4$. Natural logarithms are used here.

### Recursive interval estimate

Let $F_k,G_k$ bound the number of members, respectively all and odd,
in any $3\cdot2^k$ consecutive integers. Put $F_0=2$. For $k\ge1$,
split the inputs by the odd count $j$ of the next $k$ steps. Each
length-$k$ word occurs in a single class modulo $2^k$, giving at most
two representatives coprime to 3 in this interval. There are
$\binom{k}{j}$ words, or $\binom{k-1}{j-1}$ if the input has to be odd.

Remove at most $k$ inputs to make $T^k$ injective on the orbit set.
Indeed, for a nonrepeating orbit nothing is removed. Otherwise remove
the last at most $k$ preperiodic states before entry into the cycle.
The remaining preperiodic inputs map injectively into the preperiod,
and the cyclic inputs map injectively into the cycle.

Every endpoint at fixed $j$ has the form
$3^j v/2^k+\delta$ with $0\le\delta\le(3/2)^j-1$.
The upper bound follows by putting all even divisions first to
maximize the contributions of the odd letters. Thus the endpoints fit
in a block of
$$
M_j=3\cdot3^j+\lceil(3/2)^j\rceil
$$
consecutive integers. They are units modulo 3 on the same orbit.
Let $i$ be the least nonnegative integer with $3\cdot2^i\ge M_j$.
Use the cap $C_{k,j}=\lceil2M_j/3\rceil$, decreased to
$\min(C_{k,j},F_i)$ if $i<k$. Both bounds apply because the
induction concerns arbitrary subsets of the distinct units on one orbit,
including the new set of endpoints. Therefore we can take
$$
\begin{aligned}
F_k &= k+\sum_{j=0}^k\min\{2\tbinom{k}{j},C_{k,j}\},\\
G_k &= k+\sum_{j=1}^k\min\{2\tbinom{k-1}{j-1},C_{k,j}\}.
\end{aligned}
$$

### The sum and its tail

On the shell $[3\cdot2^k,3\cdot2^{k+1})$ the contribution is at
most $G_k/(9\cdot2^k)$ by $\log(1+u)\le u$.
The [integer recurrence](check_product.py) gives
$$
\sum_{k=69}^{559}G_k/(9\cdot2^k)<0.204.
$$
For $k\ge560$, the caps for $j\le3k/5$ sum to at most
$\sum_{j\le3k/5}5\cdot3^j\le(15/2)3^{3k/5}$.
For larger $j$, weighting each word by $(3/2)^j$ bounds the
contribution to $G_k$ by $2[(5/2)(2/3)^{3/5}]^k$.
Both bases are less than $2^{39/40}$ by
$3^{24}<2^{39}$ and $3125^8<108^8 2^{39}$.
Absorbing $k\le2^{39k/40}$ gives $G_k\le11\cdot2^{39k/40}$.
Grouping the remaining indices in forties from $560=14\cdot40$,
their contribution is at most $440/(9\cdot2^{13})$.
This gives the stated bound, since $\log(5/4)\ge1/4-1/32$.
$\square$

## Theorem 7. A canonical ternary representation at every prefix

Suppose $x$ is the least nonconvergent member of $S=20+27\mathbb Z_{\ge0}$.
Consider **any** actual prefix $U$ from $x$ of length $t$ and odd count
$k$, ending at $z$, whose $t$ inputs are distinct. Assume its odd inputs
are at least $3\cdot2^{69}$. This last premise follows for a hypothetical
counterexample from [Barina's published verification below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0),
as cited in the [guide](../../guide/parts/03_literature.md). We did not
repeat that external computation. The height premise can instead be
retained explicitly.

For a word $V$ of length $d$ with $l$ odd letters write
$T_V(v)=(3^l v+B_V)/2^d$ as a formal affine map. The following properties hold.

1. If $T_V(20)\equiv z\bmod 3^{l+3}$, interpreting powers of two
   by modular inversion, one necessarily has
   $$
   \frac{3^l}{2^d}<\frac54\,\frac{3^k}{2^t}.
   $$
2. Among **all words with $k$ odd letters** and terminal address
   $T_V(20)\equiv T_U(20)\bmod3^{k+3}$, the actual $U$ has
   **minimum length**. Among the shortest it has **maximum offset**
   $B_U$, attained by a unique word.
3. The test in part 2 depends only on the input word and the residue
   $20\bmod27$. It therefore excludes an entire parity cylinder from
   being a least counterexample with these hypotheses whenever a shorter
   or better tied word exists. It can be applied at every prefix.

**Proof.** All iterates are coprime to 3. The exact multiplier product
and Theorem 6 give
$$
z=x\,\frac{3^k}{2^t}\prod_{i<t:\ T^i x\ {\rm odd}}
\left(1+\frac1{3T^i x}\right)
<\frac54\,x\,\frac{3^k}{2^t}.
$$
The address congruence is equivalent to
$y=(2^d z-B_V)/3^l$ being integral and $20\bmod27$.
Every inverse step is then actual and positive by the terminal
integrality argument in [Theorem 1](EARLY.md). Minimality gives
$x\le y\le2^d z/3^l$. This proves part 1.

For $l=k$, $T_U(20)\equiv z\bmod3^{k+3}$ by $x\equiv20\bmod27$,
and any $d<t$ would give a gain of at least 2. With $d=t$ a strictly
larger offset gives $y<x$. Equality of offsets would give $y=x$,
whose parity word of length $t$ is unique. This proves parts 2 and 3.
$\square$

The test needs no estimate of the number of unknown high source bits.
For a fixed $k$ it can be implemented on residues modulo $3^{k+3}$,
with formal letters $r\mapsto r/2,(3r+1)/2$ and a counter of the
odd letters used. At a given residue and counter keep the shortest
word and, among ties, the largest offset. A common continuation
preserves the shorter length or the better tied offset. The actual
forward evaluation at the integer 20 is never assumed to follow
the competing words.

## Example that led to the aligned ascents

The words `111111111110010000101` and `00111111110111011100` have
14 odd letters and lengths 21 and 20. For $i\ge0$ the exact paths are
$$
T^{21}(1800191+27\cdot2^{21}i)=
T^{20}(900092+27\cdot2^{20}i)=4105694+27\cdot3^{14}i.
$$
Direct iteration verifies the base words and the binary shifts
preserve every parity. Both inputs are in $S$. The shorter source is
$(x-7)/2$. More generally let $x=2^L a-1\in S$ with $L\ge11$,
$a>0$, $3^{L-11}a\equiv879\bmod1024$. At time $L-11$ the source
equals $2^{11}(3^{L-11}a)-1$. The target $y=(x-7)/2$ first halves
twice to $2^{L-3}a-1$. After a further $L-11$ odd steps it equals
$2^8(3^{L-11}a)-1$. Write $b=3^{L-11}a=879+1024i$.
The synchronized pair is
$1800191+2^{21}i$ and $225023+2^{18}i$, with
$225023=900092/4$. The first follows the 21 letters above, the second
the last 18 letters of the shorter word. Each follows 14 odd steps
and the two endpoint shifts both equal $3^{14}i$. Thus
$T^{L+10}x=T^{L+9}y$, $y\in S$ and $0<y<x$.
The [aligned gap construction](GAPS.md) uses two other shifts on the
designated Mersenne branch.

## Scope

A divergent orbit has distinct inputs for every prefix. In the
eventually periodic case this proof applies through the first repeated
endpoint, with distinct inputs, and separately to a single traversal
starting at a least member on a cycle when the minimality premise holds.
It does not count infinitely many laps only once. No contradiction has
yet been derived from the simultaneous optimality conditions. In
particular, a shortest word for each address need not correspond to
one positive integer realizing the resulting infinite sequence.

# Explicit window length for rational starts

The [integer window argument](WINDOW.md) extends to the rational
setting of [Weaver's finite descent theorem, Paper 173/v1](../../research_report/sections/paper173_descent.tex).
A bound on the **number** of dictionary entries controls the cost
of the denominator. We obtain an explicit sufficient multiplier for
the window. The threshold for the size of the input remains ineffective.

**Theorem.** Fix $A>0$, $b\ge0$, $0<\eta\le1$ and a real $K$ with

$$
 K>1+\kappa A+(3\lfloor A\rfloor+3)b,\qquad \kappa=\log_2 3 .
$$

Take a reduced signed rational $x=a/d$ with $d>0$ odd and
$d\le |x|^b$. Put $L=\lfloor\log_2|x|\rfloor$ and $N=\lfloor KL\rfloor$.
Let $p_L$ be the number of distinct length-$L$ factors in the first
$N$ shortcut parity bits. For all sufficiently large $|x|$, if
$p_L\le AL$ then $|T^i x|<|x|^\eta$ for some $1\le i\le N$.
The multiplier $K>1+\kappa A$ also suffices along any sequence with
$\log d=o(L)$.

## A graph with few arcs and few total letters

Suppose there is a sequence of counterexamples with $|x|\to\infty$.
Write the parity word as $w[0:N)$ with indexing from zero.
For large $L$, $N-L+1>AL$, so some length-$L$ factor is repeated.
Let $q$ be the **last** start of such a factor having an earlier copy
at $i<q$, and put $u=N-L-q$. The $u$ later starts all give new
factors. We will use the path of length $R=q+L=N-u$.

For $1\le j\le L$, count distinct length-$j$ factors at exactly the
starts $0,\ldots,q-1$, writing this count as $P(j)$. Then

$$
 P(1)\le\cdots\le P(L)=p_L-u.
$$

This common set of starts avoids any loss at the right endpoint.
Let $m=\lfloor A\rfloor$ and $c=(1-A/(m+1))/2>0$. Some
$\lceil cL\rceil\le r<L$ has $\Delta=P(r+1)-P(r)\le m$.
Otherwise the sum of the increments on this interval would be at
least $(m+1)(L-\lceil cL\rceil)> AL$ eventually.

Form the directed graph with the $P(r)$ factors as vertices. Each of
the $P(r+1)$ distinct longer factors gives one edge from its length-$r$
prefix to its length-$r$ suffix. The final suffix at position $q$
is already the vertex at $i$. **Each edge outputs the first bit of
its longer factor.** The path from position zero to position $q$
therefore outputs $w[0:q)$.

The walk on $[i,q)$ is closed. Append the first $L$ edges of its
infinite repetition, obtaining output $w[0:R)$. Indeed
$w[q+j]=w[i+j]$ for $0\le j<L$, so in the overlap case one can
repeatedly subtract $q-i$ until the source index lies in $[i,q)$.
This also explains why the appended walk is valid even if its final
vertex would read past the supplied word. Only the emitted bits enter
the arithmetic.

Mark the vertices at the start and end of the extended walk, and
every vertex of indegree or outdegree two. The join at $q$ needs
no separate mark. All vertices
have positive outdegree, and only the original start can have
indegree zero. Thus exactly $\Delta$ vertices have outdegree two
and at most $\Delta+1$ have indegree two. There are at most
$2\Delta+3$ marked vertices. Collapse paths between successive
marked vertices into arcs, stopping at the next mark even on a loop.
Every unmarked vertex has indegree and outdegree one, and the
extended walk traverses every edge and starts and ends at marks.
Thus these arcs partition the edges. The number of arcs is the sum
of outdegrees at marked vertices, at most $3\Delta+3$.

Denote by $W_e$ the output word of arc $e$. The resulting path is a
concatenation of whole arcs, and

$$
 \#\{e\}\le 3m+3,\qquad \sum_e |W_e|=P(r+1)\le p_L-u . \tag{1}
$$

## A bounded number of pieces

Pass to a subsequence fixing the finite directed graph of marked
vertices and arcs, with limits for all $|W_e|/L$. Call arcs with
zero limit short. The others occur only a bounded number of times
in the path of length $R\le KL$. The short arcs together have
$o(L)$ edges before collapse.

Every strongly connected component of the short-arc graph containing
a cycle is a simple directed cycle. Indeed, two outgoing arcs from
one vertex within such a component would give two simple cycles
through it with different first edges, by taking shortest walks back.
The two infinite repetitions give periodic bit strings with periods
$s,t=o(L)$ in bits. They start with the same $r$ bits because any
infinite walk in the original graph starts by emitting its initial
vertex. Since $r\ge s+t$ eventually, these strings coincide. To see
this directly, the first string agrees at positions $j$ and $j+t$
for $0\le j<s$ by comparison with the second. Its $s$-periodicity
makes it $t$-periodic everywhere. Hence even the first $r+1$ bits
agree, which gives the same first edge, a contradiction.

Between successive long arcs, and at both ends, a walk through
short arcs visits each component at most once. Inside a cyclic
component it makes a power of a complete lap from its entry vertex
followed by less than one lap. Treat residual arcs individually.
The whole path is now a bounded list of individual arcs and powers
of short cycles. After extraction the list of arc indices and
cycle rotations is fixed. The bound on this list may depend on the
subsequence. The number of coordinates charged below uses only (1).

## A single denominator cost per arc

All logarithms below are base two. For a raw word $W$ of length $t$
with $h$ ones, write its affine map as $(3^h z+C_W)/2^t$ and set

$$
 M_W=2^t/3^h,\qquad D_W=C_W/3^h .
$$

The empty word has $M=1$ and $D=0$. For concatenation,
$D_{UV}=D_U+M_U D_V$. Induction gives
$0\le C_W\le3^t-2^t$. Put $x_j=T^j x$ and $M_j=M_{w[0:j)}$.
With $w_j$ the bit at position $j$,

$$
 M_j x_j=x\prod_{k<j}\left(1+\frac{w_k}{3x_k}\right),
 \qquad
 M_j\le |x|^{1-\eta}\exp(N/(3|x|^\eta))\le2|x|^{1-\eta}
$$

for all $j\le R$, since the path has no descent below the threshold.
A word $W$ occurring at $j$ therefore satisfies

$$
 M_j D_W=\frac13\sum_{k<|W|,\ W_k=1} M_{j+k}
 \le \frac23 |W|\, |x|^{1-\eta}. \tag{2}
$$

For each cyclic component $H$ of short arcs let $M_H=2^{t_H}/3^{h_H}$
be the multiplier of one lap, independent of its starting vertex.
Use the positive odd integer

$$
 Q=\prod_H |3^{h_H}-2^{t_H}|=2^{o(L)}.
$$

Each factor is nonzero since $t_H>0$. Use the anchor $Y_0=Qa$ and
one coordinate for each arc with nonzero $D_{W_e}$,

$$
 Y_e=
 \begin{cases}
 QdD_{W_e}/(1-M_H) & e\text{ lies on the short cycle }H,\\
 QdD_{W_e} & \text{otherwise}.
 \end{cases}
$$

These are rational $S$-integers for $S=\{\infty,2,3\}$, since
$Q/(1-M_H)$ is a signed integer of absolute value $2^{o(L)}$.
Their ordinary heights are at most $2^{O(L)}$.

Expand the affine identity

$$
 Z=QdM_R x_R=Y_0+QdD_{w[0:R)} . \tag{3}
$$

Every $dx_j$ is an integer by the odd-denominator parity convention,
so $v_2(Z)\ge R$. For an individual arc at position $j$ the term in
(3) is $M_jY_e$, except that an arc belonging to a short cycle $H$
contributes $M_jY_e-M_j M_H Y_e$. For $v$ complete laps of $H$
starting at $j$, let $U_e$ be the prefix of the first lap before
arc $e$. The geometric sum gives the whole contribution

$$
 (M_j-M_{j+vt_H})\sum_{e\in H} M_{U_e}Y_e.
$$

This formula allows different entry vertices using the same
coordinates. Omit the zero terms throughout. After expansion, the
coefficient of each term is a fixed sign times a positive
$\{2,3\}$-unit of height $2^{O(L)}$. Every term besides the anchor
has absolute value at most $d\,2^{o(L)}|x|^{1-\eta}$, by (2) for
ordinary arcs and the prefix bounds at both endpoints for the short
cycles. All multipliers and offsets internal to a single short lap
have size at most $2^{o(L)}$. Since $|Y_0|=Qd|x|$, the required
exponential gap holds, for instance with exponent $\eta/(2K)$ at
scale $R$ for large $L$.

Apply the [finite-dimensional estimate (3) of DICTIONARY.md](DICTIONARY.md)
at that scale, using $L\le R\le KL$. The anchor's contribution is

$$
 v_2(Y_0)+\log\prod_{v\in S}|Y_0|_v
 \le \log|x|+\log d-\kappa v_3(a)+o(L).
$$

Each other coordinate costs at most $\log d+\kappa |W_e|+o(L)$
because the denominator power of three is an $S$-unit and
$C_{W_e}\le3^{|W_e|}$. Consequently (1) gives

$$
 N-u\le \log |x|+(3m+4)\log d-\kappa v_3(a)
        +\kappa(p_L-u)+o(L).
$$

## Saving one denominator

We can reduce the coefficient of $\log d$ by one if we drop the
saving from $v_3(a)$. When the initial vertex has positive indegree,
at most $\Delta$ vertices have indegree two. The number of arcs in
(1) falls to $3m+2$, which suffices.

Otherwise the initial vertex is visited only once. Its first arc
therefore occurs once and lies on no directed cycle. Write $W$ for
its word, with length $t$ and odd count $h$. Incorporate its term
into the anchor, using

$$
 Y'_0=Q(a+dD_W)=Q(3^h a+d C_W)/3^h .
$$

Equation (2) at the initial position gives $|Y'_0|=(1+o(1))Qd|x|$,
so every remaining term still has the required real gap. The binary
valuation plus the log norm product of this new anchor is at most

$$
 \log (Q|3^h a+d C_W|)
 \le \log d+\log (|x|+1)+\kappa t+o(L).
$$

This follows by multiplying by the power of three, which changes
neither part of that cost, and using $C_W\le3^t$. There are at
most $3m+2$ other arc coordinates. The arc $W$ has already been
paid for in the last display, also when its offset is zero. Applying
the same estimate to (3), in both cases we obtain

$$
 N\le\log |x|+(3m+3)\log d+\kappa p_L-(\kappa-1)u+o(L).
$$

Since $\kappa>1$, $p_L\le AL$ and $\log |x|=L+O(1)$, this forces
$K\le1+\kappa A+(3m+3)b$, a contradiction. When $\log d=o(L)$
the denominator term disappears in the limit.

[Finite checks](check_rational.py) replay the graph construction,
including overlaps, short cycles and partial laps, and check the
expanded identity using signed rationals of denominator five.
Run `python3 -B check_rational.py`. The existence of the threshold
uses the Subspace Theorem and the unit-equation theorem.

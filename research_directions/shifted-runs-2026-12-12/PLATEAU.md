# An elementary bound when the factor count stops increasing

Use the raw shortcut parity word of length $N$ from a signed rational
$x$ of reduced odd denominator $d$. A parity is read modulo two, and
$T(y)=y/2$ on even inputs, $(3y+1)/2$ on odd ones. Let $p_j$ count
distinct length-$j$ factors in this finite word, with $p_0=1$. Put
$\kappa=\log_2 3$.

**Proposition.** Suppose $1\le L\le N$, $p_L<N-L+1$ and
$p_{j+1}\le p_j$ for some $0\le j<L$. Then either the orbit enters
a cycle of period at most $p_L$ during the segment or

$$
 2^N\le d(|x|+1)\,3^{p_L}. \tag{1}
$$

In particular the second factor-count hypothesis is automatic when
$p_L\le L$, by summing the increments from $p_0=1$. The proposition
uses neither a size guard nor a Diophantine approximation theorem.

## The word has a periodic middle

Take the directed graph of observed $j$-factors, with an edge for
each distinct $(j+1)$-factor from its prefix to its suffix. The word
is a walk of $N-j$ edges using the entire graph. For $j=0$ use a
single vertex and the letters as loop edges.

The graph is connected after forgetting orientation. A repeated
$L$-factor forces a repeated vertex and hence a directed cycle.
Since the edge count is at most the vertex count, there is just one
simple cycle, of some length $r$, with all other edges bridges. Here
one keeps loops and parallel edges when forgetting orientation.
A bridge can only be crossed once by the directed walk. Consequently
the walk enters the cycle after $a$ edges, follows it, then has $b$
edges left after its last cycle vertex.

Every repeated $L$-factor traces $L-j$ edges on the cycle, since all
its $j$-vertices repeat. Two equal occurrences have starting positions
separated by at least $r$. The cyclic part therefore spans at least
$L-j+r$ edges. The $L$-factors entirely on this part realize exactly
$r$ phases, distinguished by their initial vertices. All other starts
give unique factors, $a$ before and $b$ after. Hence

$$
 p_L=a+b+r.
$$

Removing $a$ initial and $b$ terminal letters leaves a periodic word
of length $N-a-b$ and period $r$. Indeed vertices $r$ apart on the
cycle give equal length-$j$ windows and the traversed edges give
equal appended letters. A partial last lap is allowed.

## The arithmetic

Let $W$ be the first period and write its affine map as
$y\mapsto(3^h y+C)/2^r$, where $0\le C\le3^r-2^r$ by induction.
The rational fixed point $z=C/(2^r-3^h)$ has odd denominator and
actually follows $W$. A wrong parity would introduce a factor two
in the reduced denominator that no later prescribed step could remove.
The point therefore repeats $W$ indefinitely.

Put $y=T^a x$. If $y=z$, the first alternative holds. Otherwise
$y,z$ have the same parity word for $N-a-b$ steps. Their difference
loses one binary order at each such step, and the final denominators
are odd. Thus

$$
 2^{N-a-b}\mid d\big((3^h-2^r)y+C\big)\ne0 .
$$

This integer has magnitude at most $d\,3^r(|y|+1)$, while
$|y|+1\le(3/2)^a(|x|+1)$. Multiplication by $2^{a+b}$ proves (1).

## Consequence for finite descent

Fix $A,\eta>0$, $\beta\ge0$, $K>1+\beta+\kappa A$. For sufficiently
large $|x|$, take $d\le |x|^\beta$, $L=\lfloor\log_2|x|\rfloor$
and $N=\lfloor KL\rfloor$. If $p_L\le AL$ and the factor count stops
increasing somewhere before $L$, the repeated-factor hypothesis holds
and (1) is impossible. The cycle alternative contradicts a guard
$|T^i x|\ge |x|^\eta$ throughout the segment. In fact, a full lap
is present and multiplication of the step ratios gives

$$
 |r\ln 2-h\ln 3|\ll r|x|^{-\eta},\qquad r\le AL .
$$

For $A<\eta$, integer spacing alone suffices, since
$|1-3^h/2^r|\ge2^{-r}$. For general $A$ use
[Rhin's logarithm estimate with the earlier source qualification](../landing-dynamics-2026-12-12/CYCLES.md),
which gives a polynomial lower bound in $r$ for $0<h\le r$, $r\ge2$.
The cases $h=0$ or $r=1$ have a fixed positive lower bound.
Thus the full descent implication in this case avoids the Subspace
Theorem. In particular this applies for all $A\le1$.

The [finite check](check_plateau.py) exhausts binary words through
length 14 and tests the periodic decomposition and arithmetic on
their least positive integer representatives.

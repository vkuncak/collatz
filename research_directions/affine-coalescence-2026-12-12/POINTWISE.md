# Pointwise limits on repetition after a Mersenne ascent

The [relative descent argument](DESCENT.md) has a variable integer
parameter. Here we take a **single** input at each exponent. We use
the same published Subspace Theorem, now in three dimensions to
compare two arbitrary positions. This gives a restriction on actual
parity words even at the exceptional parameters of Theorem B.

Put $N_L=2^L-1$, $v_t=T^t(3^L-1)=T^{L+t}N_L$. Count only the
post-ascent word and set
$$
 j_t=o_t(v_0),\quad D_t=\kappa j_t-t,\quad
 W_t=D_t-\min_{0\le a\le t}D_a,\qquad\kappa=\log_2 3.
$$
Thus $W_t$ is the largest base-two logarithm of a multiplier on a
suffix ending at time $t$, allowing the empty suffix.

## Theorem J. Separation of the actual binary words

Fix $C,\epsilon>0$. For all sufficiently large $L$, **simultaneously**
at every $0\le i<j\le CL$ with $v_i\ne v_j$,
$$
 v_2(v_j-v_i)\le\max(W_i,W_j)+\epsilon L. \tag{1}
$$
The left side is exactly the length of the common prefix of the
parity words starting at $v_i,v_j$. In particular the compared words
may overlap. There is no assumption that the orbit is typical.

For a whole interval $0\le t\le CL$ on which $v_t\ge N_L$, the
distinctness condition is automatic for sufficiently large $L$.
In this case, if throughout the interval $W_t\le\gamma L$, every
factor of length $\lfloor(\gamma+\epsilon)L\rfloor+1$ starting
there is distinct. In a finite observed word of length $m\le CL$,
when this length $s$ is at most $m$, the factor count is the
maximum $m-s+1$ under the same hypotheses.

**Proof.** Expanding the affine word gives
$$
 v_t=3^{L+j_t}/2^t+E_t,\qquad
 |E_t|\le(t+1)2^{W_t}.
$$
Here the initial $-1$ contributes $-2^{D_t}$ and each odd input
contributes one half times its following suffix multiplier.
The common-prefix assertion follows from binary parity coding.

Suppose (1) fails for unbounded $L$. Write $s=v_2(v_j-v_i)$ and
take the integer vector
$$
 X=2^i3^{L+j_j},\qquad Y=2^j3^{L+j_i},\qquad
 Z=2^{i+j}(v_j-v_i)\ne0.
$$
Use $X,Y,X-Y-Z$ at infinity and the three coordinate forms at each
of 2 and 3. They are fixed and independent at each place. The
coordinates have magnitude at most $2^{C'L}$ for a fixed $C'$,
by the affine bound or the all-odd majorant. The factors $X,Y$
cancel exactly in the product of norms because they are units
outside these places. The remaining product is at most
$$
 |X-Y-Z|\,2^{-i-j-s}
 \le (2CL+2)\,2^{\max(W_i,W_j)-s}
 \le 2^{-\epsilon L/2}
$$
eventually. Apply the [rational Subspace Theorem](../../research_report/sections/paper173_algebra.tex)
with a fixed exponent less than $\epsilon/(2C')$. After passing to
a subsequence there is one fixed nontrivial integral relation
$aX+bY+cZ=0$.

We give the exceptional-subspace argument explicitly. Since
$v_2(X)=i$, $v_2(Y)=j$ and $v_2(Z)\ge i+j+\epsilon L$, neither
$a$ nor $b$ can vanish. The first two valuations after multiplication
by $a,b$ must be equal. Hence $j-i=v_2(a)-v_2(b)$ is fixed.
The count difference $j_j-j_i$ lies between 0 and $j-i$, so we
can pass to a further subsequence on which $X/Y$ is fixed. If
$c\ne0$, the relation makes $Z/Y$ a fixed nonzero rational, which
contradicts its unbounded 2-adic valuation. Thus $c=0$.

It remains to treat a fixed ratio $X/Y=r$. It cannot be 1 since
$i<j$. As $Z$ is a nonzero multiple of $2^{i+j+s}$, the original
small real error gives
$$
 |1-(X-Y)/Z|\le 2^{-\epsilon L/2}.
$$
Apply the same theorem in dimension two to $(Y,Z)$ with forms
$Y,(r-1)Y-Z$ at infinity and coordinates at 2 and 3. The product
is at most $|(r-1)Y-Z|\,2^{-i-j-s}\le2^{-\epsilon L/2}$ as before.
The resulting finite set of projective ratios forces
$Z/Y=r-1$ eventually on a subsequence by the displayed relative
error. This contradicts $v_2(Z/Y)\to\infty$. This second application
is necessary because proportionality of $X$ and $Y$ alone is
compatible with a fixed separation of positions.

Finally, if some $v_i=v_j$ while the intervening inputs stay above
or at $N_L$, write $p=j-i$ and $k=j_j-j_i$. The exact product gives
$$
 1=\frac{3^k}{2^p}\prod_{\substack{i\le t<j\\ v_t\text{ odd}}}
 (1+1/(3v_t)),\qquad
 0<1-3^k/2^p\le p/(3N_L).
$$
There is at least one odd input in a positive cycle. Apply the
dimension-two theorem to $(3^k,2^p)$ with forms $X,X-Y$ at infinity
and coordinates at 2 and 3. Its product is at most
$|1-3^k/2^p|$, exponentially small in $L$, and the height is at
most exponential in $L$. Finitely many ratios cannot approach 1
strictly from below. This proves the distinctness assertion and
finishes the proof. $\square$

## A second pointwise restriction

For fixed $C,\epsilon>0$, sufficiently large $L$, $1\le t\le CL$
and integers $a,b$ with $b$ odd and positive,
$\max(|a|,b)=H\le2^{CL}$ and $bv_t\ne a$,
$$
 v_2(bv_t-a)\le W_t+2\log_2 H+\epsilon L. \tag{2}
$$
Indeed put $X=b3^{L+j_t}$, $Y=2^t(bv_t-a)$ and $s=v_2(bv_t-a)$.
The product for $X,X-Y$ at infinity and coordinates at 2 and 3 is
at most
$$
 b\, |X-Y|\,2^{-t-s}
 \le (t+2)H^2 2^{W_t-s}.
$$
A violation again gives exponentially small product and at most
exponential height, forcing finitely many ratios. But $X$ is odd
and $v_2(Y)\ge s\to\infty$. This proves (2).

For example at a new minimum of $D_t$ the following constant run
is $o(L)$ uniformly for $1\le t\le CL$, using $a=0,-1$ and $b=1$.
The same holds for repetitions of any fixed parity block except at
its exact rational fixed point. For a length-$l$ block with affine
map $(3^k x+B)/2^l$, a repetition of total length $s$ forces
$2^s\mid(2^l-3^k)v_t-B$ by iteration and oddness of $2^l-3^k$.
Take the sign making the denominator positive. This even gives
$o(L)$ at such minima for periods of length $o(L)$ away from the
fixed point, since the coefficient heights are $2^{O(l)}$.

## Theorem K. Unequal tail clocks require a low visit

Fix $C,\eta>0$. For all sufficiently large $L$, take $1\le g<L$
and consider any actual meeting
$$
 T^i(3^L-1)=T^j(3^{L-g}-1),\qquad 0\le i,j\le CL .
$$
Suppose both paths, starting **after** their ascents and through
the meeting, stay at least $2^{\eta L}$. Then $i=j$, the shorter
ascent's tail has exactly $g$ more odd inputs, and the equality
is an affine identity on the full binary class of $X=3^{L-g}-1$
modulo $2^i$ in the comparison $X,3^gX+(3^g-1)$.

**Proof.** Let $a,b$ count the odd inputs of the two tails
respectively. By the exact product formula each endpoint equals
its leading term $3^{L+a}/2^i$ or $3^{L-g+b}/2^j$ times
$1+O_C((L+1)2^{-\eta L})$. Indeed the initial minus one has
relative size at most $2^{-\eta L}$ and the logarithms of the
correction factors sum to at most $CL/(3\cdot2^{\eta L})$.
Consequently for $X'=2^j3^{L+a}$, $Y'=2^i3^{L-g+b}$ the ratio
$Y'/X'$ is exponentially close to 1. The coordinate forms at
2 and 3 and $X',X'-Y'$ at infinity give product
$|1-Y'/X'|$. The height is at most exponential in $L$. As above
the Subspace Theorem forces equality for all sufficiently large
$L$. Uniqueness of prime factorization gives $i=j$, $b=a+g$.
On the indicated cylinder the two endpoint slopes are then equal,
and agreement at one input forces equal intercepts. $\square$

For example, for fixed $g$ and $0<\eta<\kappa/2$ the height
condition holds automatically through tail time
$\lfloor(\kappa-2\eta)L\rfloor$ for all large $L$, since no step
decreases a value by more than a factor two. Thus testing the
identities in Theorem A is **complete for these two Mersenne
sources within that window**, even if both clocks were originally
free to vary. The actual total clocks still differ by $g$.
A failure of the test does not exclude other comparison sources.

## Consequence and limitation

The bounds apply to every sufficiently large residual exponent
$L=2\cdot3^r+1$, including prescribed thin subsequences. They treat
long repetitions and arbitrary repeated factors, complementing the
[report's effective run estimate](../../research_report/sections/paper173_effective_runs.tex).
Here the thresholds are ineffective. These restrictions do not bound
$W_t$ itself. Even when it is small, maximal factor complexity is
consistent with many odd inputs. The [finite complexity criterion](../../research_report/sections/paper173_descent.tex)
requires an upper bound on complexity in its stated regime. A lower
bound cannot be substituted. The missing implication is still a
forced reduction for a particular trajectory.

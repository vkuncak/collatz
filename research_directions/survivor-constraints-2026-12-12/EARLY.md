# A lower bound for every meeting through the specified exit

This is a computer-assisted proof of the obstruction proposed in the strategy
review. All times count shortcut steps. The only computations required are
[the center table](check_centers.py) and [the two anchor intervals](check_anchors.cpp).
A [replay record](CHECKS.md) gives the checks and bounds. This argument
does not assume convergence beyond the explicit finite calculation.

## Theorem 1

Let $S=20+27\mathbb Z_{\ge0}$, $h\ge15$, $W=111100$, $V=0000011$.
Suppose $v_3(x-20)=17$ and $x$ has actual prefix $W^hV$. Put
$X=20+u3^{17}$ for the unique $u\in\{1,2\}$ with $x\equiv X\pmod{3^{18}}$,
and $M=v_3(x-X)$. Here $x>64^h>X$ by [the source formula](README.md), so
$18\le M<\infty$.

If $y\in S$, $0<y<x$, and $T^b y=T^a x$ with $0\le a\le 6h+7$,
then the odd input counts satisfy
$$
q=o_b(y)-o_a(x)\ \ge\ M-2.
$$

In particular $q\ge16$. At every fixed $h$, CRT allows arbitrarily
large $M$ on both units, even with any fixed additional binary word.
Thus no bounded excess of odd steps covers the whole class through
this exit. This rules out even a finite menu of word pairs with arbitrary
residue splits. It also rules out such a cover at any fixed earlier block
clock $c$ for the annulus with prefix $W^c$, by choosing $h\ge\max(c,15)$.
Source-dependent unbounded excess and later meetings remain possible.

## Padding and the center

Append the common remaining trajectory to both arms. The odd excess
is unchanged. Set $A=6h+7$, $B=4h+2$, $\lambda=3^B/2^A$ and
$\alpha=2135/2176$. The [affine exit identity](../sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md) is
$$
z=T^A x=\lambda(x+65/17)+\alpha,\qquad v_3(x+65/17)=4.
$$
The valuation follows from $17\cdot20+65=405$. The padded target
arm has length $d=b+A-a$ and $B+q$ odd inputs. In reverse order
let $J_j$ be its first $j$ inverse letters, $E(v)=2v$, $O(v)=(2v-1)/3$,
of which $k_j$ are $O$. Define
$$
s_j=17J_j(\alpha),\quad m_j=2(j-7)-3(k_j-2)=2(j-A)+3(B-k_j),
\quad \rho_j=2^{j-A}3^{B-k_j}.
$$
Consequently
$$
J_j(z)=\rho_j(x+65/17)+s_j/17,\qquad
\rho_j=2^{m_j/2}(3/\sqrt8)^{B-k_j}.
$$
All actual path values are units modulo 3 since $T$ preserves such
units and $y\in S$. So long as $k_j\le B+3$, the center $s_j$ is also
a 3-adic unit by subtraction. For $j\ge7$ it is then an ordinary integer:
the powers of two in $17\alpha=2135/128$ have cleared, and no factor of
three remains in the reduced denominator.

## Lemma 1. Control independent of length

Along any word retaining unit centers up to the index in question, for
every $j\ge14$,
$$
m_j\ge-2,\qquad |s_j|\le268\,2^{m_j/2}.
$$

**Proof.** The 86 pairs at depth 14 pass both inequalities.
The updates for $(s,m)$ are $(2s,m+2)$ and $((2s-17)/3,m-1)$.
The former leaves $|s|2^{-m/2}$ invariant. The latter bounds the new
normalized value by $268\sqrt8/3+34/3<268$ provided the new $m\ge-2$.
A first violation must have $m=-3$ and $|s|\le(2\cdot134+17)/3=95$.

Here are the two finite statements checked by `check_centers.py`.

1. No unit $|s|\le95$ can occur with $m=-3$ at depth $j\ge15$.
2. At $j\ge14$, for units $|s|\le268$, $s\equiv340\bmod27$ and
   $-2\le m\le0$, the only possibilities are
   $(s,j,m)=(-173,16,0)$ and $(-65,7+6l,0)$ for integers $l\ge0$
   subject to the depth restriction.

To see why these checks exhaust arbitrary depths, the depth-seven roots
$(s_7,k_7)$ are obtained by branching on both inverse letters with the
unit test. After depth seven every integral center path reverses uniquely
by $R(s)=s/2$ for even $s$, $(3s+17)/2$ for odd $s$.
For each possible terminal $s$, follow $R$ to its first repeat. A root
hit after $t$ steps of which $r$ are odd gives $j=7+t$, $k_j=k_7+r$.
A root on the eventual cycle also admits further circuits, adding
$2p-3w$ to $m$ per circuit of length $p$ and odd count $w$.
The only cyclic roots are $-65,1,71$ with $(p,w)=(6,4),(7,2),(31,18)$.
Positive increments need checking only through $m=0$. The zero increment
is checked once with all future depths allowed. Thus the first finite
statement excludes the violation and proves the lemma. $\square$

For the actual inverse path the unit hypothesis holds at least through
the first occurrence of $k_j=B+1$ if present. Such an occurrence at
$j\le A$ would have $j\ge14$ and $m_j\le-3$, impossible. Hence
$k_j\le B$ throughout $j\le\min(A,d)$. The lemma also applies **past**
$A$ whenever the unit hypothesis continues, in particular up to the
$B$th odd inversion.

## The arm cannot be shorter than A

If $d<A$, the first term in $J_d(z)$ has valuation at least four, so
$s_d/17\equiv20\bmod27$. For $d<14$ all 16 candidate pairs pass the
following exclusion at $h=15$: slope $>3/2$ and target at $x=100$
at least 100. The slope increases with $h$ and the center is fixed.
For $d\ge14$ and $m_d\ge1$, Lemma 1 gives
$J_d(z)\ge \rho_d(x-12)\ge\sqrt2(x-12)>x$.
For $m_d\le0$ the second table statement applies. At $d=16$ the
slope exceeds 24 even at $h=15$ and the displacement is harmless.
The $-65$ case gives $(81/64)^{h-l}(x+65/17)-65/17$ with $l<h$.
All cases contradict $y<x$.

## Integer reference point

Suppose $q\le M-3$. Write $D=B-k_A\ge0$ and evaluate the same affine
expressions replacing $x$ by $X$:
$$
Q=J_A(z)-3^D(x-X),\qquad Y=y-\rho_d(x-X).
$$
These are integers, and $Y\equiv20\bmod27$ since $d\ge A$ and
$v_3(\rho_d(x-X))=M-q\ge3$. No claim is made that $X$ itself follows
the prescribed forward word. By Lemma 1 at $m_A=3D$,
$|s_A|/3^D\le268$. Every inverse word has nonpositive constant term, hence
$J_A(\alpha)\le 3^D\alpha/\lambda$. This yields
$$
3^D(X-12)\le Q <3^D(X+5).
$$
In particular $Q>0$. The remaining $d-A$ inverse letters send $Q$
to $Y$. Terminal integrality forces every intermediate division to be
integral since a reduced denominator divisible by 3 persists under both
operations. Every integral step from a positive integer is positive.
Thus $Y\in S$ and $T^{d-A}Y=Q$.

If $\rho_d\ge1$, $Y<X$ follows from $y<x$. Otherwise
$Y\le\rho_d(X+65/17+\alpha/\lambda)<X+5$, so $Y\le X$ by membership.
The anchor scan checks every $Y\in S$ up to $X$, including input time zero,
until first reaching 1. The subsequent cycle misses all the intervals.
For either $X$, the only intersection for any $D\ge0$ is $Y=X$, time
zero, $D=0$. Then $d=A$, $\rho_d=1$ and $y=x$, a contradiction.
This proves Theorem 1. $\square$

# Sharpness in one landing gap with no new arrivals

Use the [marked map and the arrival sets](../optimal-prefixes-2026-12-13/RANKING.md)
on $x_i=T^i n$. Fix $D(v)=\lfloor\log_2 v\rfloor$, $B=2n$,
and slack $L=0$. Thus $A_i$ consists of all $1\le m\le 2n$ that
reach $x_i$ in at most $i$ shortcut steps.

**Claim.** For every $r\ge2$ there are positive starts with
consecutive visits to $20\bmod27$ at dates $a=8$ and $b=r+11$.
Write $x_b=27k+20$ and $d=v_3(4k+3)$. They have $d=r-2$ and
$A_{a-1}=A_b$. The number of missed strict decreases of the
floor pair, or the triple including the arrival count, is exactly

* $d+2=r$ at departures in $[a,b)$,
* $d+1=r-1$ at departures in $[a-1,b-1)$.

Every such departure is a mark and a growing $J$ jump. These
examples have no repetition through date $b+a-1$ and can be
chosen with $\log_2 n<4r+35$. Thus there can be at least
$(\log_2 n-35)/4$ misses in a single unshifted gap on a constant
arrival interval.

## The word

Prescribe the shortcut parities

$$
 1^6\,01\quad 0\,1^r\,01
$$

and let the final state $y=x_b$ start with $M=3h$ further ones,
where $h=r+8$ is the prescribed odd count through date $b$.
Put $x=x_a$, $c=x/2$, $c_i=T^i c$ for $0\le i\le r$ and $z=c_r$.
The odd-step identity gives

$$
 4x+1=3(3/2)^6(n+1),\qquad
 z+1=(3/2)^r(c+1),\qquad 4y+1=3(z+1).
$$

In particular $x\equiv20\bmod27$, $c\equiv10\bmod27$ and
$v_3(4y+1)=r+1$, giving $y\equiv20\bmod27$ and $d=r-2$.
The successive $c_i$ have residues $10,2,17$ and then 26.
The final $z/2$ has residue 22 or 13. Hence no intervening
landing occurs.

For existence write $2^b y=3^h n+C$ with the affine offset
of the word. Choose $y=2^M u-1$ with $1\le u\le3^h$ by solving
$2^b y\equiv C\bmod3^h$. This ensures the prescribed parities,
since a first wrong step would leave an even denominator that
the later affine steps cannot remove. The input is large.
Indeed $C\le3^b-2^b$ by induction for a word of length $b$,
so $2^b y>C$. More directly, $y+1\le(3/2)^h(n+1)$ gives
$n+1\ge(16/3)^h$ once positivity is known. Also
$y\ge 3^h n/2^b$ gives $n<2^{M+b}=2^{4r+35}$.
Increasing $M$ gives arbitrarily large examples at each $r$,
with the stated size bound for the initial choice.

## Marks and actual rank misses

The endpoint $y$ is hard. Its $M$ initial odd steps multiply
the value by at least $(3/2)^M>3^h\ge u$, and the remaining
$\lfloor\log_2 y\rfloor-M$ steps can divide it by at most $u$.
The marks from $a-1$ through $b$ are exactly

$$
 c_0,c_1,\ldots,c_{r-2},\quad z/2,\quad y.
$$

Indeed each listed state is hard. From each one the path never
drops below that state before $y$, since it consists of growing
pieces $1$ and $110$, each growing at every nonempty prefix.
The hard test at $y$ covers the remaining time. The other states
are even or begin with 10, so fail the mark test. Thus each jump
between consecutive listed states goes to a strictly larger hard
state, with no intervening hard state. The floor pair misses at
each departure by the [rank criterion](../optimal-prefixes-2026-12-13/CYCLE_RANKS.md).
The departures have the stated counts. A repetition by date $b+7$
would give period at most $b+7$ from then on, impossible because
$M\ge b+14$ supplies that many strictly increasing steps from $b+7$.

## The arrival set stays fixed

It suffices to prove that any $m\le2n$ visiting $y$ by time $b$
visits $x_{a-1}$ by time $a-1$. All indicated preimages are
positive. Write $q=3/2$. We have

$$
 c+1\ge q^9(n+1)/9,\qquad c>2n .
$$

The two possible immediate predecessors of $y$ are $z/2$ and
$2y$. Both exceed $2n$ and are $1\bmod3$, so the visitor
must have reached $z$ or $4y$ by time $r+9$.

On any such path an odd step multiplies the shifted value $v+1$
by $q$. At an even step $v\ge6$, since 2 and 4 cannot reach $y$.
Its shifted multiplier is at most $4/7=q(8/21)$. Therefore

* a path to $z$ can have at most two even steps, since
  $z+1\ge q^{r+9}(n+1)/9$ and $(21/8)^3>18$,
* a path to $4y$ can have at most one, since
  $4y+1=3(z+1)$ and $(21/8)^2>6$.

**The branch through $4y$.** Up to $r+1$ consecutive inverse odd
steps are possible, ending at $2(c+1)-1=x+1$. All these values
exceed $2n$. Before the last of the steps the current value is
$2\bmod3$. Reversing an even step there would give a value
$1\bmod3$ above the source limit, forcing a second inverse even
step. At $x+1$ the value is divisible by 3, so only doublings
are possible. This branch fails.

**The branch through $z$.** Trace the $r$ odd steps back toward
$c$. A first divergence at $c_i$, $i\ge1$, forces two inverse
even steps for the same residue reason. From $4c_i$ only inverse
odd steps remain available. There are at most two, since
$4c_1+1=3(x+1)$ has ternary valuation 2, and $c_i\equiv8\bmod9$
for $i\ge2$ gives valuation 1. Even after two steps the shifted
value is at least $(2/3)^2(4c_i+1)>c_i+1$, above the source
limit. Thus the visitor reaches $c$ by time 9, hence its unique
predecessor $x$ by time 8.

The visitor could enter $x$ from $x_{a-1}$ or $2x$. The latter
would require a visit to $4x$ by time 6, impossible because
$4x+1=3q^6(n+1)>q^6(2n+1)$. This proves $A_{a-1}=A_b$ by
persistence. Consequently the arrival component cannot repair
any of these misses.

[Exact checks](check_single.py) reconstruct the word, compare the
two sets by inverse search, and test all marks and hard states.
The examples vary the original source. They leave open a primitive
recursive bound for one fixed source.

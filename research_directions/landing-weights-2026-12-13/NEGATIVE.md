# A long interval with exactly 30 incoming sources

Use the shortcut $T$, the marked return $J$ and the floor rank
$R_D$ of [RANKING](../optimal-prefixes-2026-12-13/RANKING.md). On $x_i=T^i x$ monitor
$$
 A_t(B)=\{1\le m\le B:\exists u\le t,\ T^u m=x_t\}.
$$
The arrival slack is zero. A meeting persists by following the
common suffix. Put
$$
 W=11110111000,\qquad N=11k,\qquad g=2187/2048.
$$

**Theorem.** For every $k\ge1$ and every positive
$x\equiv-17\pmod{2^N}$ the first $N$ bits are $W^k$, and
$A_t(x)=\{x\}$ for $0\le t\le N$. For $k\ge11$,
$$
 A_{110}(2x)=A_N(2x),\qquad |A_N(2x)|=30.
$$
If the path is simple through date 220, date 110 is the earliest
start of this final constant interval.

For each $k\ge11$ infinitely many such $x$ have a simple path
through $2N$ and all $k$ blocks are **consecutive missed decreases**
of $R_D$ on actual $J$ jumps for $D(v)=\lfloor\log_2 v\rfloor$.
Thus the final constant interval contains $k-10$ such jumps. Each
crosses the mod-27 section twice. The same examples give
alternating decreases and misses on the landing clock.

The signed orbit is a tool for controlling competitors of positive
starts. For prior work using the negative cycle through $-5$ see
[Lee, Theorems 7.1–7.2](https://zenodo.org/records/24912676/files/CSFS_P1_v1.0.pdf)
and the [comparison](../inverse-competition-2026-12-13/LITERATURE.md).
The argument below uses the cycle through $-17$ and compares all
visitor lengths up to the date, with no balance constraint.

## The inverse estimate

On negative inputs write $T(-n)=-U(n)$, so $U$ halves even
magnitudes and takes odd ones to $(3n-1)/2$. The orbit of 17 is
$$
 17,25,37,55,82,41,61,91,136,68,34,17.
$$
Its parity word is $W$. For every positive $n$ reaching 17 under
$U$ in $u$ steps with $h$ odd inputs,
$$
 d=7u-11h\ge0,\qquad d=0\ \Longleftrightarrow\ n=17.
$$

Indeed after the first hit every full lap contributes zero.
For $n\ge36$, an odd step multiplies the magnitude by at least
$2^{4/7}$ since $107^7>16\cdot72^7$. Thus each step from that
range contributes at least $7\log_2(n/U(n))$ to $d$, with
equality for an even step. Stop at the first $b<36$. The first
hits of 17 from below 36 have triples $(b,u,h)$
$$
 (17,0,0),(21,5,3),(23,2,1),(25,10,6),
 (31,4,2),(33,12,7),(34,1,0).
$$
The finite check follows each path until 17 or a repeated
non-target. Each nonzero length in this list gives positive $d$.
For a start above the cutoff we obtain the additional bound
$d\ge7\log_2(n/35)$.

## Lifting every visitor

Inputs agreeing modulo $2^N$ have the same first $N$ parity bits,
since each step loses just one power of two in their difference.
Thus $x$ follows $W^k$ and
$$
 y=x_N,\qquad y+17=g^k(x+17),\qquad 3^{7k}\mid y+17.
$$
Consider any $m>0$ reaching $y$ in $u\le N$ steps. Take any
suffix with at most $7k$ odd steps and read it backwards, starting
simultaneously at $y$ and $-17$. The even inverse doubles. The odd
inverse $z\mapsto(2z-1)/3$ is integral on both sides because
the current difference is divisible by 3 whenever an odd inverse
remains. The signed path stays negative.

If the visitor had more than $7k$ odd steps, its suffix containing
the last $7k$ odd steps would start strictly after time zero. Its
signed lift would require at least $11k$ steps by the inverse
estimate. This is impossible. Hence the **entire** visitor lifts
to a path from some $-n$ to $-17$, with $h\le7k$ odds. We get
$$
 C=\frac{m+n}{x+17}=\frac{2^u}{3^h}g^k
   =3^{d/11}g^{(N-u)/11}.
$$
A reverse even step doubles the magnitude, while a reverse odd
step $(2n+1)/3$ never increases it. Therefore
$$
 \frac{n}{m+n}\le\frac{17(3/2)^h}{y+17}
 \le\frac{17(3/2)^h}{3^{7k}}\le\frac{17}{2^{7k}}.
$$

If $d=0$, then $n=17$ and $C\ge1$, giving $m\ge x$, with
equality only at $u=N$. Otherwise $h\le7k-1$, so the last ratio
is at most $17/192$. Now
$m\ge(175/192)3^{1/11}(x+17)>x$.
This proves the claim for the source bound $x$ at every date by
persistence.

## Doubling the source bound

Assume $k\ge11$ and $m\le2x$. We have
$$
 C<\frac{2}{1-17/2^{21}}<2.001<3^{7/11}.
$$
Thus $d\le6$, and the inverse estimate gives $n<64$ since
$35\cdot2^{6/7}<64$. Let $s$ be its first hitting time of 17
with $h_0$ odds. Then $u=s+11(k-\ell)$ for an integer
$\lceil s/11\rceil\le\ell\le k$. The complete finite list with
$d\le6$ is below. The final column imposes $C<2.001$ using
$C=(2^s/3^{h_0})g^\ell$.

| $n$ | $s$ | $h_0$ | $d$ | $\ell$ |
|---:|---:|---:|---:|---:|
| 17 | 0 | 0 | 0 | 0–10 |
| 21 | 5 | 3 | 2 | 1–7 |
| 23 | 2 | 1 | 3 | 1–6 |
| 25 | 10 | 6 | 4 | 1–5 |
| 31 | 4 | 2 | 6 | 1 |

Each entry gives precisely the source
$$
 m=\frac{2^s}{3^{h_0}}(x_{11\ell}+17)-n=C(x+17)-n.
$$
Indeed $x_{11\ell}+17=g^\ell(x+17)$ is divisible by
$3^{7\ell}$, and $7\ell\ge h_0$. Thus $m\equiv-n\bmod 2^s$
and $T^s m=x_{11\ell}$. In particular every source has joined
by date 110. On this table $1\le C<1.98$, giving $0<m\le2x$.
The 30 coefficients are distinct since the exponents $s-11\ell$
of 2 are distinct. Their denominators divide $2^{110}$, and
$x+17\ge2^{121}$ separates the values even after subtracting $n$.

Finally $x_{110}$ itself occurs in the first row. An earlier
meeting of this source would give
$x_{110+u}=x_t$ with $u\le t<110$, impossible on a simple path
through 220. This proves sharpness.

## Realizing the words as actual missed jumps

More generally, **any finite nonempty list of the 27 growth words**
in [RANKING](../optimal-prefixes-2026-12-13/RANKING.md) can occur as consecutive misses for the
minimal deadline $D$. Here let $N$ denote their total length and
$h$ their total odd count. For the joint word the possible final
values lie on one progression of step $3^h$. Indeed the affine
formula $(3^h x+b)/2^N$ on the unique input class modulo $2^N$
gives exactly this progression for integer inputs. Choose the last
value $y=2^M v-1$ there with $1\le v\le3^h$ and $M\ge4N$,
using the inverse of $2^M$ modulo $3^h$. As $M$ grows the positive
starts are unbounded. Take $M$ large enough that every input through
$N$ exceeds $2^{11}$.

The first $M$ bits from $y$ are ones. Its remaining test length
is at most $2N$, absorbed even by consecutive halvings since
$(3/2)^M>2^{2N}$. Thus $y$ is hard. Each
nonempty prefix of each growth word has $3^{h_i}>2^i$, as the
finite list verifies. Consequently every boundary is hard by
working backwards, since it stays below every subsequent value up
to $y$ and its deadline is no larger than $D(y)$. At an interior
position the suffix to the next boundary has nonpositive score
$5h'-3t'$ by the prefix order test. It fits the mark test, so the
interior is unmarked. Hard points are marked. The next boundary
is therefore both the next mark and the next hard point, strictly
higher, proving the misses by the floor criterion.

The entire path through $2N$ is simple. If two dates coincide
in value and a zero remains at or after the earlier date, compare
their parity strings at the offset of the last such zero. The
later string then has a one, since $M\ge2N$. If no zero remains,
the values are strictly increasing. For any fixed source bound
one can also choose $x$ so large that $2^N B<x$, making every
arrival set empty on the interval. The 30-source conclusion for
$W^k$ allows the bound to grow as $2x$.

For $W^k$ alone take $M=2N$. Here $v\le3^{7k}<2^{12k}$ and
$(3/2)^{22k}>2^{12k}$, so the same proof gives hardness and
simplicity through $2N$. Moreover
$$
 2^{21k}<x+17=2^N(2^{2N}v+16)/3^{7k}<2^{3N}+16.
$$
The $k-10$ misses on the final constant interval therefore exceed
$(\log_2 x)/33-10$. A uniform bound on their number for these
choices of $B,D$ and slack cannot be $o(\log x)$.

## On the landing clock

Return to $W^k$ with $N=11k$. Starting at date 3 the residues
agree with the signed cycle modulo 27 since three odd steps have
occurred. Its only visits to $20\bmod27$ through $N$ are
$$
 y_j=x_{11j+6},\qquad z_j=x_{11j+10},\qquad 0\le j<k.
$$
The two first landings, when their endpoints are displayed, are
$$
 y_j\longmapsto z_j=\frac{9y_j+5}{16},\qquad
 z_j\longmapsto y_{j+1}=\frac{243z_j+454}{128}.
$$
They use four and seven shortcut steps. At a section value
$v=27a+20$, track $v_3(4a+3)=v_3(4v+1)-3$ as in
[CYCLE_RANKS](../optimal-prefixes-2026-12-13/CYCLE_RANKS.md). From the second block the
exponents are exactly 2 at $y_j$ and 0 at $z_j$. Indeed the
values agree with $-61,-34$ respectively modulo $3^7$, and
$4(-61)+1=-243$, $4(-34)+1=-135$.

The first hard target from both $y_j$ and $z_j$ is $x_{11j+11}$.
The four-step landing decreases its distance, and the seven-step
landing increases the target, giving a miss. On the constant
interval the arrival coordinate cannot repair these misses.
This gives arbitrarily many protected misses on both clocks as
the start varies. It supplies no unbounded sequence for any one
fixed start and does not rule out a primitive recursive bound.

Run `python3 check_negative.py` for the complete small inverse
tables, coefficient bounds, growth words and sample positive paths.
The estimates for arbitrary $k$ are written proofs.

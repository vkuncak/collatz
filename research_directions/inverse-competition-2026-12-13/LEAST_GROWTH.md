# Every finite growth word gives a least source

Use the [record clock](../shifted-runs-2026-12-12/RECORD.md) on
$x=9n-1$. It reads the input parities of the shortcut map $T$ up to
the first time that ones outnumber zeros by one, or until hitting 1.
The first event gives the next section value $9P(n)-1$. Hitting 1
gives $P(n)=0$, and $P(0)=0$. Write $K_k$ for the least positive
sources of the positive outputs of $P^k$.

**Theorem.** If the first $k$ records of $n$ are any string of the
two growing branches $A=1$ and $B=011$, then $n\in K_k$. In fact,
if $n'\ne n$ and $P^k(n')=P^k(n)$, the path from $n'$ uses strictly
more odd steps and

$$
 3n'\ge4n.
$$

This applies simultaneously to **every nonempty consecutive
subinterval of the records**, with its own starting index and
length. In particular, the [finite high-complexity growth family](../shifted-runs-2026-12-12/SPREAD.md)
passes every one of these minimum tests.

The constant is attained. For $k=3$, the paths $01111$ and
$1100111$ give
$$
 P^3(39+96t)=P^3(52+128t)=99+243t\qquad(t\ge0).
$$
Direct computation gives the base pair. The affine progression
steps are $3\cdot2^5,2^7$ on the inputs and $3^5$ at the output.

**Comparison with earlier work.** [Weaver, Lemma 1 and Theorem 2](https://rstation.ai/problems/collatz/papers/1/v3)
already compare odd-only inverse paths at fixed odd depth using
the discrepancy recurrence below. The condition on the two growth
branches corresponds to division exponents 1 and 2 without consecutive
twos. Here the comparison fixes the number of first balance records.
The odd counts may differ, the endpoint can be even, and the final
inverse halvings have to reach the section. We give a self-contained
proof including a test that also admits some consecutive twos.
We make no priority claim.

## Compare two paths in reverse

Read both paths backwards from the common endpoint. A block undoes
$j$ even steps followed by one odd step. After all blocks there can
be some remaining inverse halvings. At a block boundary let $b$ be
the number of reversed odd steps minus the number of reversed even
steps, let $x$ denote the current physical value and put $Y=2^b x$.
Initially $b=0$. All later balances are positive since the forward
word first reaches $k$ at the end. As in the
[bounded strip proof](../shifted-runs-2026-12-12/STRIP.md), a block gives

$$
 b_+=b+1-j,\qquad x_+=\frac{2^{1+j}x-1}{3},\qquad
 Y_+=\frac{4Y-2^{b_+}}3 .
$$

The quantity $Y$ is unchanged by the remaining inverse halvings
and its final value is $2^k(9n-1)$. It strictly increases with each
block. Indeed $x>2$ because 1 and 2 cannot reach the section, and
$2^{b_+}\le2^{b+1}<Y$.

Use primed variables for the competitor and synchronize by block
number. On the original path the gaps $j$ are 0 or 1 with no two
consecutive ones. We will use only this weaker numerical test for
most of the proof. Start $R=7$ and at each original block apply

$$
 R_+=F_j(R),\qquad F_j(R)=\frac{2^{1+j}R+1}{3}.
$$

Require $j\in\{0,1\}$ throughout and $R\le5$ **just before** each
$j=1$. For a growth word the first gap is zero, $F_0(7)=5$ and
$F_1(5)=7$, so this test holds.

**Comparison.** After the first different block and through all
remaining shared block numbers,

$$
 b'<b,\qquad Y'>Y. \tag{1}
$$

At equal states the two legal values of $j,j'$ have the same parity,
by divisibility by 3 in the formula for $x_+$. Thus at the first
different block $j'\ge j+2$. Write

$$
 \delta=b-b',\qquad d=x'-2^\delta x,\qquad
 Q=\frac{d+1}{2^\delta}.
$$

Initially $\delta=d=0$ and $Q=1<R$. At a step with
$\delta,\delta_+\ge0$,

$$
 \delta_+=\delta+j'-j,\qquad
 3d_+=2^{1+j'}d+2^{\delta_+}-1,\qquad Q_+\le F_j(Q).
$$

The last inequality follows by adding 3 to the middle identity
and using $2\le2^{1+j'}$. Hence $Q<R$ persists. After divergence,
as long as $\delta$ stays positive, $d$ is a positive odd integer
by the middle identity and the oddness of the two new states.

A first return of $\delta$ to zero must have
$\delta=1,j=1,j'=0$. Then $3d_+=2d$ forces $3\mid d$ and
$(d+1)/2=Q<R\le5$ forces $d=3$. Look back one block, writing
$d_0,\delta_0$ for the values before it and $i,i'$ for its gaps.
The identity giving $d=3$ with $\delta=1$ reads

$$
 2^{1+i'}d_0=8.
$$

In particular $d_0>0$, so divergence has already occurred,
$\delta_0\ge1$ and $d_0$ is odd. Thus $i'=2$, contradicting
$1=\delta_0+2-i$ with $i\le1$. Since $\delta$ decreases by at most
one, it stays positive. Finally $Y'-Y=2^{b'}d>0$, proving (1).

## Finishing and the gap between sources

More generally consider a string of canonical records
$W_s=(01)^s1$ passing the numerical test. Let $h$ be its number of
odd steps.
At all block boundaries $b\le k+1$, since forward balance is at
least $-1$. We first exclude a competitor finishing in $h'<h$ blocks.
At its last boundary $b'\ge k$ is necessary, since only inverse
halvings remain.

* Without divergence, undoing those halvings would find a section
  point on the original path after a nonempty prefix of balance zero.
  Indeed if $b=k+1$, the preceding forward step must be even,
  since the balance never falls below $-1$. Such a prefix either consists of $(01)^a$ for $a\ge1$ in the
  first record, or ends after a zero in the second record. Starting
  from $8\bmod9$, each nonempty $(01)^a$ ends at $2\bmod9$, by
  the formula $v\mapsto(3v+2)/4$. The zero in the second case
  therefore gives residue 4 or 1. None gives a section point.
* After divergence, (1) forces $b=k+1,b'=k,\delta=1$. The
  corresponding forward position is just after $(01)^a0$ in the
  first record with $a\ge1$, since at least one original odd step
  remains to be reversed. Thus $x\equiv1\bmod9$. But the other
  value $x'=2x+d$ is already a section point. This requires
  $d\equiv6\bmod9$, impossible for positive odd $d$ with
  $d+1=2Q<14$. Here $R\le7$ throughout by the numerical test.

At equal depth a different competitor is larger by (1). At greater
depth it is larger by strict increase of $Y'$ on additional blocks.
This proves leastness for every canonical string passing the test.

For growth words even equality of depths is impossible for a
different source. At the last boundary we would again need
$b=k+1,b'=k$, hence an initial $B$. Its first two odd inputs are
adjacent, making the last reverse gap zero. Therefore $Q<5$ and
$d<9$. Yet $d=x'-2x=9(n'-n)>0$, a contradiction.

After $h$ blocks the competitor thus has $Y'\ge2^k(9n-1)$ and
$b'\le k+1$. Its next block gives

$$
 2^k(9n'-1)\ge\frac{4\cdot2^k(9n-1)-2^{k+2}}3 .
$$

This implies $27n'\ge36n-5$ and hence $3n'\ge4n$ by integrality.

## A larger family and an exponential lower bound

For any canonical string $W_{s_1}\cdots W_{s_k}$, prepend a dummy
$A$. The reverse gaps then read

$$
 0,\quad 0\,1^{s_k},\quad 0\,1^{s_{k-1}},\quad\ldots,\quad 0\,1^{s_1}.
$$

The last gap belongs to the dummy odd step and can be discarded.
Each group $0\,1^s$ acts on $R$ by $G_s=F_1^s\circ F_0$.
If its output is at most 7, then each input to $F_1$ in that group
is at most 5, since $F_1$ increases positive arguments and
$F_1(5)=7$. The following blocks therefore concatenate freely.
Each entry bounds the output from any input at most 7 by monotonicity,
reading the records in reverse.

| Forward block | Reverse action on 7 | Number of records | Number of bits |
|---|---:|---:|---:|
| $A$ | $5$ | 1 | 1 |
| $B$ | $7$ | 1 | 3 |
| $W_2AA$ | $463/81$ | 3 | 7 |
| $W_3AAA$ | $4775/729$ | 4 | 10 |
| $W_4A^5$ | $137501/19683$ | 6 | 14 |

A prescribed canonical string of length $t$ in bits occupies one
class modulo $2^t$ in the source, by [binary lifting](../shifted-runs-2026-12-12/DOUBLE.md).
Different strings of the same number of records give disjoint
classes. The displayed blocks also parse uniquely, since the first
record determines the block. Let $a_k$ be the sum of these source
densities for concatenations with $k$ records. With $a_0=1$ and
$a_j=0$ for $j<0$,

$$
 d(K_k)\ge a_k=\frac58a_{k-1}+\frac{a_{k-3}}{128}
             +\frac{a_{k-4}}{1024}+\frac{a_{k-6}}{16384}.
$$

In particular $d(K_k)\ge c\theta^k$ for a fixed $c>0$, where
$\theta\in(0.647,0.648)$ is the unique positive solution of

$$
 \frac5{8\theta}+\frac1{128\theta^3}
 +\frac1{1024\theta^4}+\frac1{16384\theta^6}=1.
$$

Take $c=\min_{0\le i<6}a_i/\theta^i$ and induct. Existence of the
density is proved [here](../shifted-runs-2026-12-12/STRIP.md).

The restriction on canonical strings has content. For
$(s_1,\ldots,s_8)=(1,1,1,0,7,1,0,0)$ the canonical string from
$199\,513\,599$ ends at $215\,961\,570$. The smaller source
$149\,635\,200$ has the same eighth record. Their words have
30 and 28 bits with 19 and 18 ones respectively. Increasing the
sources by $2^{30}t$ and $3\cdot2^{28}t$ increases their common
output by $3^{19}t$ for every $t\ge0$.

## Complexity at a prescribed depth

Every path of $k$ increasing records is now known to survive
all the least-predecessor comparisons through depth $k$. There
are $2^k$ possible words in record letters. At the level of physical
bits successive zero positions differ by at least three, so one
cannot prescribe arbitrary raw binary words. Nevertheless the
factor count can be maximal even for logarithmic factor length.

For example, in the [distributed growth construction](../shifted-runs-2026-12-12/SPREAD.md)
let $M=(8+11r)2^r$ and $Z=(2r+1)2^r$, the length and zero count
of its word $V$. Delete the initial 1 and append 11. The resulting
word has length $M+1$, parses entirely into $A,B$, and has
$k=M+1-2Z$ records. Every factor of length $2(8+11r)+2$ is
distinct, since its prefix of length $2(8+11r)$ lies in $V$
and is unique there. All $k$ records are increasing, and every
nonempty consecutive record segment has the least-source property.

Binary lifting permits a starting index between $2^{M+1}$ and
$2^{M+2}-1$. Thus the prescribed length is $\log_2 n+O(1)$.
This does not meet the longer window required for the
[finite descent theorem](../shifted-runs-2026-12-12/WINDOW.md).
The examples vary the source. They do not supply one integer
belonging to all $K_k$ or show perpetual growth.

[Finite checks](check_least_growth.py) verify the examples and the
bounds on the first 16,384 sources through ten records.

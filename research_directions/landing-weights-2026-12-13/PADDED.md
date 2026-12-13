# Arbitrary growing jumps with no new arrivals

Use the shortcut $T$, the marks and the rank from
[RANKING](../optimal-prefixes-2026-12-13/RANKING.md).
Take the deadline $D(x)=\lfloor\log_2 x\rfloor$. On a trajectory
$x_i=T^i x$ monitor the sets
$$
 A_i=\{1\le b\le B:\ T^u b=x_i\text{ for some }0\le u\le i+L\}.
$$
They grow by inclusion. A mark-to-mark jump misses if the ordered
pair of first target and distance fails to decrease. With the
additional leading coordinate $B-|A_i|$, a miss also requires no
new arrival during the jump.

**Theorem.** Prescribe any nonempty list of the 27 growth words
of the ranking note. Write $U$ for their concatenation and
$m=|U|$. Fix integers $c,L\ge0$. There is a positive starting
integer $x$ and a date $J$ with
$$
 J=27m+12(c+L)+50,\qquad 2^{2J-1}<x<2^{4J}
$$
such that the last $m$ steps through date $J$ are exactly the
prescribed jumps, all of them misses, and
$$
 A_{J-m}=A_J\qquad\text{for every }B\le 2^c x .
$$
In fact the sets have already stabilized for this interval well
before $U$. The trajectory is injective through date $2J+L$.
The starting point is itself a mark. Every state after time zero
through $J$ exceeds $x$. All prescribed jumps start above $2B+2$.

This prevents a rule forcing a new arrival or a decreasing jump
solely from a finite string of growth words, even on high intervals.
The input changes with the string. The construction gives runs
linear in the input bit length, leaving open the primitive recursive
bound for a specified start.

## Two long runs of ones

Use the shifted value $X=x+1$. An odd input (letter 1) sends
$X$ to $3X/2$, an even one (letter 0) to $(X+1)/2$. Write
$h(V),e(V)$ for the one and zero counts in $V$. As in
[the padding argument](../inverse-competition-2026-12-13/PADDING.md),
the shifted map of a word is
$$
 X\longmapsto\frac{3^{h(V)}X+D_V}{2^{|V|}},\qquad
 D_V=\sum_{i:V_i=0}2^i3^{\#\text{ones after }i}.
$$
The positions start at zero. Thus $0\le D_V/3^{h(V)}\le 2^{e(V)}-1$
by summing over the zeros in order. Also
$D_{VZ}=3^{h(Z)}D_V+2^{|V|}D_Z$.

Set
$$
 H=c+L+2m+4,\qquad a=7H,\qquad p=5H,
$$
$$
 P=0\,1^p,\qquad S=0\,1^{2m}U,\qquad W=PS,\qquad
 \text{whole word}=1^a W.
$$
Its length is $J$ as stated. We first prove the arrival assertion
for **any** positive $x$ following the whole word. This part allows
an arbitrary binary $U$.

Take any $b\le 2^c x$ with $b>0$ and any $u\le J+L$ such that
$T^u b=x_J$. Let $d=e(W)\le m+2$ and let $d'$ be the number of
even inputs on this competing path. On positive integers an even
step multiplies the shifted value by a factor between $1/2$ and
$3/4$, and $b+1\le 2^c X$. Comparing the two endpoints gives
$$
 X(3/2)^J 3^{-d}\le x_J+1
 \le 2^c X(3/2)^u2^{-d'}.
$$
Hence
$$
 d'\le H,\qquad u\ge J-2H. \tag{1}
$$
Here $(3/2)^2>2$ and $3^d\le2^{2d}$.

## A comparison at two different cuts

Use first the tail $W$, then the tail $S$. Write $F$ for either
tail and $G$ for the last $|F|$ letters on the competing path.
These letters exist by (1). Let $Z$ be the actual shifted value
before $F$ and $Z'$ the one before $G$. At the first cut $3^a$
divides $Z$, and at the second $3^p$ divides $Z$, by the preceding
ones in each case. Put $s=e(G)\le H$. The endpoint identity gives
$$
 v=\frac{D_F-D_G}{3^{h(G)}}
  = Z'-3^{h(F)-h(G)}Z .
$$
Since $h(F)-h(G)=s-e(F)\ge-H$, this $v$ is integral and
$3^{4H}\mid Z'-v$. In addition
$$
 \frac{D_F}{3^{h(G)}}\le 2^{e(F)}3^{s-e(F)}
 \le3^s,\qquad
 \frac{D_G}{3^{h(G)}}\le2^s,\qquad |v|\le 2^{2s}. \tag{2}
$$

Reverse the path before $G$ up to and including its $4H$-th
inverse odd step. There are enough odd steps since the head
length is at least $a-2H$ and it has at most $H$ zeros.
Apply the same inverse operations to $v$ as to $Z'$. In shifted
coordinates these are $w\mapsto2w/3$ and $w\mapsto 2w-1$.
All intermediate values from $v$ are integers. Indeed the
difference from the actual reverse path doubles on an inverse
even step and is multiplied by $2/3$ on an inverse odd step,
with $4H$ factors of three initially available.

We use the signed integer lemma
[Shadow.sharp](../../lean/Collatz/Shadow.lean), with a written
proof in [PADDING](../inverse-competition-2026-12-13/PADDING.md).
For nonzero integral $v$ with $|v|\le2^r$, a sequence of these
integral inverse operations with $i>0$ odd and $j$ even steps
requires $i<2(r+j)$. Here $r=2s$ by (2) and $j\le H-s$, so it
would require $4H<2(2s+j)\le4H$. Therefore $v=0$ at both cuts.

## The competing paths have already joined

Write the competing tail of length $|W|$ as $QZ_1$ with
$|Q|=|P|$, $|Z_1|=|S|$. The last argument gives
$$
 D_{QZ_1}=D_{PS},\qquad D_{Z_1}=D_S.
$$
The second numerator is odd and satisfies
$$
 \frac{D_S}{3^{h(S)}}=1+2(2/3)^{2m}\frac{D_U}{3^{h(U)}}
 \le1+2(2/3)^{2m}(2^m-1)<3 .
$$
Hence $Z_1$ starts with zero, whose term in its numerator is
$3^{h(Z_1)}$. It follows that $h(Z_1)\le h(S)$.
The first equality now implies
$$
 D_Q=3^{p+h(S)-h(Z_1)}\ge3^p.
$$
But $3^p$ is the maximum numerator in length $p+1$. Indeed in a
formal evaluation starting at shifted zero the value stays zero
until the first 0, which makes it $1/2$. Thereafter the value is
at least $1/2$, so each step multiplies it by at most $3/2$.
The maximum requires the first 0 at the start. The next bit may
be either letter, and after that only 1 gives equality.
Consequently $Q=01^p$ or $Q=001^{p-1}$ and $h(Z_1)=h(S)$.

Thus the two paths coincide just before $S$ and $Z_1$, since the
two shifted affine maps to the endpoint are identical and injective.
Moreover the last $p-1$ letters of $Q$ are identical to those of
$P$. Undoing them shows that the two paths have already met at
the original date $a+2$ and competing date $u-J+a+2$, which
lies between zero and $a+2+L$ by (1). This proves
$$
 A_{a+2}=A_J. \tag{3}
$$
The argument respects the actual time budget of each individual
competitor. It still works if either bound is reduced.

For $B=2x,L=0$, whenever $a$ is chosen as above with $c\ge1$,
the endpoint set is exactly $\{x,Tx\}$. Indeed, before $Q$ the
competing shifted value is either the original one
$X_a=(3/2)^a X$ or $3X_a$, according as $h(Q)=p$ or $p-1$.
The latter is impossible from shifted start at most $2X-1$ in
at most $a$ steps. In the former case even one zero would cost
a factor of at least two relative to the all-ones multiplier,
again impossible. At least $a-1$ steps are needed since
$(3/2)^2>2$. The two possible starts are as claimed. Both have
joined at date one.

## Realizing the growth jumps and the misses

Now take $U$ to be the prescribed concatenation. Let $V=1^a W$
and $h=h(V)$. Choose $M=3J$ and $1\le q\le3^h$ with
$$
 2^{J+M}q\equiv D_V\pmod {3^h},\qquad
 X=(2^{J+M}q-D_V)/3^h,\qquad x=X-1 .
$$
The numerator bound gives $2^{2J-1}<x<2^{4J}$ since
$3^h<2^{2J}$ and $D_V/3^h<2^J$. Both endpoints are integral,
so the word is legal. A first wrong parity would introduce
a denominator two which all later steps would double. The
terminal value is $y=2^M q-1$. All states through the segment
are above $2^{11}$, since one step decreases by at most a
factor of two. There are at least $M$ odd steps after $y$.
Every value at positive distance through $D(y)$ is above $y$,
since beyond those $M$ steps we need at most $\log_2 q$
further steps and $(3/2)^M>3^J\ge q$.

Each growth word has every nonempty prefix of length $i$ and
odd count $h_i$ satisfying $3^{h_i}>2^i$. This follows by the
finite list, or by using the order test $5h_i-3i\ge2$ for
lengths 6 and 11 and checking $1\le i\le11$. The other words
are 1 and 110. The full word $V$ is a concatenation of growth
words because the two inserted zeros each complete a 110
using the preceding two ones. Thus all values from each word
boundary to the end strictly exceed that boundary, apart from
the boundary itself. Since $D$ is nondecreasing, the same
strict inequality continues through its deadline by the property
of $y$. Each boundary is in $H_D$, hence marked. Each interior
fails the mark test because the suffix up to the next boundary
has nonpositive score $5h-3t$ and length at most 11, within
the tested range. The next boundary is therefore both the next
mark and the next $H_D$ target. Its larger value certifies a miss
of the pair. By (3) the prescribed jumps are misses with the
arrival coordinate too. At the start of $U$ the shifted value is
at least
$$
 (3/2)^{12H+2m+2} X/9 > 2^{c+2}X
$$
because only two zeros have occurred and $(3/2)^2>2$.
All the prescribed jumps therefore take place above $2B+2$.

A repetition with first date at most $J$ and second date at most
$2J+L$ would give $y$ a period at most $2J+L\le M$, impossible
during the next $M$ odd steps. Later dates in that range lie on
the same strict ascent. This proves the injectivity assertion.

**Growing budgets.** The result also allows
$B\le x^{1+\alpha}$ and $L\le\beta\log_2 x$ for any fixed
$\alpha,\beta\ge0$ with $\alpha+\beta<1/48$. Indeed take an integer
$N\ge(27m+74)/(1-48(\alpha+\beta))$ and use the construction with
$c=\lceil4\alpha N\rceil$ and slack $\lceil4\beta N\rceil$. Then
$J\le N$ and $\log_2 x<4N$. Apply (3) with the reduced bounds.
The effect is an obstruction to forcing an arrival from the word
alone, even with these larger budgets. For fixed $c,L$ take
$U=1^m$. Any uniform bound on misses per constant interval must
then be at least of order $\log x$ along a sequence of starts.

Run [check_padded.py](check_padded.py) with Python 3 for finite
examples and exact inverse searches. The general proof uses the
signed lemma and does not rely on finite coverage.

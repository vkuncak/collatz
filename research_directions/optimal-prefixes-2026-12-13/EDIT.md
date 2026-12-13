# What can a short competitor keep?

Use $T(x)=x/2$ for an even input and $T(x)=(3x+1)/2$ for an odd
one. Record the input parities as 0 and 1. Write $h(W)$ and $e(W)$
for the numbers of ones and zeros in a word, $b(W)=h(W)-e(W)$
and $\kappa=\log_2 3$. A section source of index $n>0$ is $9n-1$.

Consider two words leading to the same positive integer at the
same balance. For a path that never hits 1, a smaller section
source doing this at **any** two times is a loss at some record
depth by [synchronization](../inverse-competition-2026-12-13/COMPETITION.md).
A loss at a specified finite depth still requires the two first-hit
conditions.

Delete any common final letters. Each branch is injective, so
the remaining endpoints and balances still agree. Stop when a
word is empty or the final letters differ. In the latter case
we call the endpoint a merger. Right-align the two words. We
will classify the entire common block immediately before the
last difference. We will also bound how long one can search with
a bounded number of changed bits or a bounded number of zeros
in the rival's earlier part.

## The signed integer behind the final difference

Just before the final steps, if the inputs are $u$ on the 0 side
and $v$ on the 1 side then $u=3v+1$. If there is a common preceding
letter it must be 0. Two odd steps into these inputs would give
$u\equiv v\equiv2\bmod3$, which is impossible.

**Classification.** Let $U$ be any word of length $L$ with $h$
ones, possibly empty. Positive integers $A,B$ follow $U00,U01$
to the same $z$ exactly in the following family. Take the ordinary
shortcut on signed integers and require
$$
 T_U(-a)=-1,\qquad a\in\mathbb Z_{>0}.
$$
There is at most one such $a$ for the specified word. Then take
any $d>0$ integral with $3^h d\equiv3\bmod4$ and put
$$
 A=3\cdot 2^L d-a,\qquad B=2^L d-a,\qquad
 z=(3^{h+1}d-1)/4. \tag{1}
$$
For a given actual $A\xrightarrow{U00}z$ there is such a $B$
if and only if
$$
 3^{h+1}\mid4z+1. \tag{2}
$$
This last condition concerns the two tails alone. Earlier section
and balance conditions still have to be imposed.

**Proof.** The common first letter of $U0$ makes $(3B-A)/2$ an
integer. The affine map $T_U$ commutes with this combination,
since its coefficients sum to one. As $T_U(A)=4z$ and
$T_U(B)=(4z-2)/3$, we get
$$
 T_U((3B-A)/2)=-1.
$$
A formal branch word mapping an integer to an integer is legal.
The first wrong parity introduces a denominator two, and every
later step doubles that denominator in lowest terms. The starting
integer here must be negative. Reversing the steps from $-1$
gives magnitudes $s\mapsto2s$ or $s\mapsto(2s+1)/3$ when integral,
so $1\le a\le2^{L-h}$. The inputs $B,-a$ of the same word differ
by a multiple of $2^L$ by the affine slope $3^h/2^L$. This gives
(1) and the congruence on $d$.

Conversely, both starts in (1) are positive since $a\le2^{L-h}$
and $d\ge3$ when $h=0$. Shifting $-a$ by the two multiples of
$2^L$ gives legal evaluations $3^{h+1}d-1$ and $3^h d-1$ after
$U$, respectively 0 and 2 modulo 4. The last steps give $z$.
For sufficiency in (2), put $d=(4z+1)/3^{h+1}$, so that
$3^h d\equiv3\bmod4$. Starting at $A-3\cdot2^L d$ and applying
$U$ gives $-1$, supplying the required $-a$.

[Premerge.lean](../../lean/Collatz/Premerge.lean) proves the
parametrization in (1) for the two starting values, in both
directions (`Collatz.Premerge.classification` with $q=-a,r=d$).
`Merger.signed` and `Merger.last` track the common bits and the
last common zero. The endpoint formula, the remaining deductions
and the enumerations below are separate written arguments.

**How many common blocks?** For section paths every state stays
coprime to 3, so $3\nmid a$ by (1). Across all such pairs there
are at most
$$
 (67/25)(141/100)^L
$$
possibilities for $U$ of length $L$. Start the reverse magnitude
tree at 1. Give a vertex of residue $0,1,\ldots,8$ modulo 9 the
respective weight
$$
 (0,67,25,0,35,48,0,69,49).
$$
The sum of its children's weights is at most $141/100$ times its
own, by checking the 27 residues modulo 27. Each depth-$L$ path
ending at a unit has final weight at least 25. This counts words
with multiplicity even when vertices repeat. Compare the signed
inverse tree in [rStation 100, Lemma 5.2](https://rstation.ai/problems/collatz/papers/100/v1)
and the negative-cycle comparisons cited in
[the literature notes](../inverse-competition-2026-12-13/LITERATURE.md).

## Recovering the actual sources

Suppose the original word is $RU00$, starting at $9n-1$ and
reaching $A$ just after $R$. Given (2), use (1) to compute $B$.
For any proposed rival $VU01$ we need $b(V)=b(R)-2$. Write
$q=h(V)$, $l=|V|$ and use the [shifted numerator](../inverse-competition-2026-12-13/PADDING.md)
$$
 D_V=\sum_{p:\,V_p=0}2^p3^{\#\text{ones after }p},
$$
numbering from zero. The exact test for the required section index is
$$
 m=\frac{2^l(B+1)-D_V}{3^{q+2}}\in\mathbb Z,\qquad m<n. \tag{3}
$$
The affine equation gives a legal word whenever $m$ is integral,
and $B>0$ forces $9m-1>0$ by sign preservation. This test allows
any earlier word, including one with an earlier overshoot.

For example, consider deleting $11$ at the start and changing the
last 0 to 1. For an actual $11U00$ we have $4\mid n$ and
$A=81n/4-1$. A rival $U01$ from the section exists exactly when
$$
 3^{h+3}\mid4z+1.
$$
Indeed (2) first gives $a$, then $m=(B+1)/9=3n/4-2(a-1)/27$
is integral exactly when $a\equiv1\bmod27$. By $A+a=3\cdot2^L d$
this means $9\mid d$. Such $m$ is automatically smaller. The
empty $U$ gives $52$ versus $39$ at $z=263$. With
$U=0000010000$, $a=352$ and $d=9$, the sources $1348$ and $985$
meet at $z=20$. These are equal-balance examples. The second
endpoint need not supply a positive common record.

## How many zeros are needed before the common block?

Write the two words $RWc,VW(1-c)$, with $c$ the final letter on
the original side. We allow $W$ empty. Suppose the original path
from $9n-1$ never hits 1, and the rival starts at $9m-1$. Set
$E=e(R)$ and $F=e(V)$. Then
$$
 1\le m\le C n(9/11)^E(4/3)^F,\qquad C=20/9. \tag{4}
$$
For $W=U0$ and $c=0$ one can take $C=3/4$.

To prove it, let $A_0,B_0$ denote the inputs just after $R,V$,
respectively. The [shifted estimates](../inverse-competition-2026-12-13/ONE.md)
give
$$
 A_0+1\le9n(3/2)^{b(R)}(9/11)^E,\qquad
 B_0+1\ge9m(3/2)^{b(V)}(3/4)^F.
$$
Every even input on the original path is at least 10, hence
multiplies the shifted value by at most $6/11$. All even inputs
multiply it by at least $1/2$. For $W=U0$, (1) gives
$$
 3(B+1)\le A+1=3(B+1)+2(a-1)\le5(B+1)
$$
since $2^Ld\ge2a$. When $c=0$ use $(A_0,B_0)=(A,B)$ and
$b(R)-b(V)=2$. When $c=1$ reverse them and use the difference
$-2$. For $W$ empty the final inputs satisfy $u=3v+1$, giving
$2\le(u+1)/(v+1)\le3$ and the same uniform bound.

This proves a **finite horizon** for any family with bounded $F$
on a specified nonterminating source, even when the length of $W$
is free. Indeed, if $F\le F_0$, the integer $E$ must satisfy
$$
 (11/9)^E\le (20/9)n(4/3)^{F_0}.
$$
Simulate to the first even count exceeding this bound. This takes
finite time since any run of ones from $x>0$ has length at most
$v_2(x+1)$. This bounds $|R|$. The common block is bounded as
well. In (1), $A+1>2^L$ and $B+1>2^{L-1}$, while
$A_0+1\le9n(3/2)^{|R|}$. Hence
$$
 |W|<2+\log_2(9n)+(\kappa-1)|R|.
$$
More generally (4) requires $F\ge E\log_{4/3}(11/9)-\log_{4/3}(20n/9)$.
With no requirement on the final bits, the same multiplier comparison
for the two *whole* words gives (4) for their total even counts with
$C=1$. In particular the zero- and one-even alternatives of
[the valuation tests](../inverse-competition-2026-12-13/ONE.md) eventually
become impossible on a fixed path.

These bounds concern newly obtained mergers. A meeting already found
can be carried forward through arbitrarily many common final letters.

## How many changed bits are needed?

Here is a different restriction allowing **unbounded** even counts.
Take positive starts $X>Y$. Let the two paths to a merger use $t$
and $s$ steps. Put $M=\max(t,s)$, $g=|t-s|$ and $J=\log_2(X+1)$.
Let $D$ count mismatches in the right-aligned overlap of the words,
charging nothing for the leading $g$ extra bits. If one word is
empty take $D=0$. Then
$$
 M\le \kappa^D g+(J+1)\frac{\kappa^D-1}{\kappa-1}. \tag{5}
$$
No balance or height hypothesis is needed for (5). Partition
the overlap into $D$ matching runs, possibly empty, each followed
by one mismatch. When the larger of the current two clocks is $p$,
both inputs are below $(X+1)(3/2)^p$. They are distinct, since
equality would force the final bits to agree. Their difference is
divisible by $2^r$ for a matching run of length $r$. Thus
$r\le J+(\kappa-1)p$ and the next clock is at most
$\kappa p+J+1$. Iterate starting from $p=g$.

Now assume equal balance, $s\le t$ and that the inputs of the
original prefix are distinct. Then
$$
 g \le 2\log_{4/3}(\exp(50) X). \tag{6}
$$
Consequently a bounded number of mismatches allows only
$O_D(\log(X+1))$ steps to a new merger. When both arms are simple
this conclusion allows either clock order. This counts edits at fixed
right alignment, leaving the leading excess free.

For (6), write $S_X$ for the sum of $\log(1+1/(3x))$ over odd
inputs of that prefix. The logarithm here is natural. The
[correction identity](../inverse-competition-2026-12-13/CORRECTION.md)
gives
$$
 X/Y=(4/3)^{(t-s)/2}\exp(S_Y-S_X).
$$
The cited estimate gives $S_X<1/10$ if all inputs are at least
$2^{71}$ and coprime to 3. For completeness, **without any height
hypothesis** one has $S_X<50$ on every simple positive prefix.
For $k\ge1$, among inputs below $2^k$ discard the final $k$
positions of the prefix. Those followed by at most $61k/100$ odd
steps among their next $k$ steps land below $2\cdot3^{61k/100}$
by the shifted multiplier bound. The landing positions are
distinct. The other inputs number at most
$(5/2)^k(2/3)^{61k/100}$ by weighting each word by $(3/2)^{h}$
and using the unique binary class of its inputs. Both exponential
bases are below $2\rho$ for $\rho=49/50$. Thus the cumulative
count below $2^k$ is at most $k+3(2\rho)^k$. Using
$1/x=\int_x^\infty y^{-2}\,dy$ on the dyadic intervals gives
$$
 S_X\le\frac13\sum_{k\ge1}(k+3(2\rho)^k)2^{-k}
 =\frac{2+3\cdot49}{3}<50 .
$$
This proves (6) using $Y\ge1$ and $S_Y\ge0$. For the opposite
clock order one can apply the bound to $S_Y$ when that prefix
is simple as well. Repeated laps need separate care.

## Arbitrary insertions and deletions on divergent paths

If the merger $z$ is **nonperiodic**, let $D_*$ be ordinary edit
distance, charging one per substitution, insertion or deletion
anywhere, including any leading excess. Then
$$
 M\le (J+1)\frac{\kappa^{D_*}-1}{\kappa-1}. \tag{7}
$$
This needs no balance condition. In particular it applies when
the original trajectory diverges.

Indeed any equality of states at clocks $i<t$, $j<s$ would put
$z$ on their common future at times $t-i$ and $s-j$. Distinct
times would make $z$ periodic. Equal times contradict the different
final letters. Thus in any alignment the matched blocks start at
distinct states on the two paths. There is no trailing match since
the final letters differ. Partition an optimal alignment into
$D_*$ matching runs, possibly empty, each followed by one edit.
The clock recursion from (5) applies starting from $p=0$, since
a single edit advances the maximum clock by at most one. This
proves (7). For a periodic endpoint the argument about unequal
times can fail.

## One changed bit under the physical floor

For a least positive shortcut failure, [Deficit.lean](../../lean/Collatz/Deficit.lean)
gives the form $p=4n-1\ge16384$, followed by two odd steps to
$X=9n-1$. Every subsequent state is at least $p$. The next result
is about **finite prefixes** satisfying this floor, through the
endpoint inclusive. It uses no nontermination assumption. Write
$t$ for an elapsed time from $X$ and $h_t$ for its odd count.
Then
$$
 200(t+2)\le317(h_t+2). \tag{8}
$$
Indeed even inputs halve and odd inputs multiply by at most
$49153/32768<2^{317/200}/2$. Apply the product bound from $p$
through the two initial steps and use the floor.

Consider a shorter section path reaching the same state at equal
balance, after deleting common final letters. If the extra leading
word $R$ of the original has length $2r>0$, and there are $D$
right-aligned mismatches, then $b(R)\le2D$, so $h(R)\le r+D$.
Applying (8) at the end of $R$ gives
$$
 83r\le317D+234. \tag{9}
$$
This holds even when the rival has become empty.

**Theorem.** For exactly one mismatch, all mergers under the floor
$p=4n-1\ge16384$
are given by the following four rows. The original and rival words
must have the form
$$
 R\,0^j1^u00,\qquad 0^j1^u01,\qquad u\ge0.
$$

| $R$ | $j$ | Example $n$ | Rival $m$ |
|---|---:|---:|---:|
| 11 | 0 | 4160 | 3120 |
| 0111 | 0 | 4295 | 2416 |
| 110011 | 0 | 7092 | 2992 |
| 11101010 | 1 | 15496 | 4903 |

Conversely, whenever the original actually follows such a word
under the floor, the displayed alternative is legal from a smaller
positive section source. All four examples take $u=4$. The third
row already admits an earlier merger on 1100 via the first row.
Thus **three checks** suffice to detect the existence of any such
merger anywhere on the prefix. For each applicable row read the
single full run of ones after $R0^j$ and test for two zeros.
A finite endpoint detected in this way need not be a first record.

### Reduction to a bounded signed calculation

Write the two words as $RWc$ and $W(1-c)$. From (9), $1\le r\le6$.
Balance gives $b(R)=\pm2$ and (8) excludes $-2$. Thus $c=0$,
$h(R)=r+1$. Let $A=T_R(X)$. The case $W$ empty needs
$A+2\equiv0\bmod27$ because $A=3(9m-1)+1$. It is included in the
finite check below.

Otherwise $W=U0$. By (1), $3\nmid a$ and $T_U(-a)=-1$. Strip
from $U$ all steps after the first signed arrival at $-1$. They
are all ones. Let the remaining word have length $l$ and $q$ ones.
Write $y_i$ for the magnitudes on this signed path, $y_0=a$,
$y_l=1$. They evolve by halving or by $(3y-1)/2$. Their inputs
are distinct units modulo 3, all greater than 1. Put
$$
 S=-\sum_{\substack{i<l\\y_i\text{ odd}}}\log(1-1/(3y_i)).
$$
The signed correction estimate below gives $S<6$. Multiplying
step ratios and taking the difference of the two affine paths gives
$$
 \frac{3^q}{2^l}=\frac{\exp S}{a},\qquad
 4n\le T^l(A)+1=\frac{3^q}{2^l}(A+a).
$$
Since $b(R)=2$, the shifted bound gives $A+1\le81n/4$.
Consequently $4na<729(81n/4+a)$, and $n\ge4096$ forces $a<4096$.

For every unit $1\le a<4096$ follow the magnitude path to its
first 1 or first repetition. Of the 2,730 starts, 891 reach 1.
All finish the test within 118 steps. Apply (8) just after the
first signed arrival, at original time $2r+l$. It requires
$$
 83r+200l-317q\le551,\qquad 200l-317q\le468 .
$$
Exactly $a=1,2,4$ pass the latter test. Thus the first signed
arrival is by $0^j$ where $a=2^j$, $0\le j\le2$.

### Finishing the classification

Enumerate words $R$ of length $2r$ with $r+1$ ones satisfying (8)
at every prefix. Compute $A$ modulo 27 by starting at $-1$ and
applying the affine branches modulo 27. The answer is independent
of the initial $9n$ shift since at least one odd multiplier occurs.
For $W$ empty also impose (8) after the last 0 and require
$A+2\equiv0\bmod27$. No word passes. For $W$ nonempty impose
$83r+200j\le551$ and
$$
 A+3-2^{j+1}\equiv0\bmod27 .
$$
The latter is the section condition $m=(A+3-2a)/27$ from (1).
This leaves precisely the four rows of the table.

Conversely, on any listed word the signed input $-2^j$ reaches
$-1$ by $U=0^j1^u$. The congruence makes $m$ integral, with
$0<m\le3n/4$ by the floor and shifted upper bound on $A+1$.
Moreover $A+a$ is a multiple of $2^{|U|}$ by common parities
and divisible by 3 by the congruence. Put
$d=(A+a)/(3\cdot2^{|U|})$. The two final zeros give
$3^{u+1}d-1\equiv0\bmod4$. Now (1) constructs the stated rival
and balance agrees since $b(R)=2$.

### Signed correction estimate

Use $-\log(1-1/(3y))\le1/(3y-1)$. Odd unit inputs below $2^{30}$
are of the form $6i+5$ or $6i+7$ for $i\ge0$ since 1 is excluded.
Summing the $i=0$ terms separately and using a harmonic sum for
the rest gives at most
$$
 \frac1{14}+\frac1{20}+\frac{1+30\log2}{9}<\frac83.
$$
Let $B(2^k)$ count all odd inputs below $2^k$. For any integer
$0\le j<k$, the same distinctness argument as in (6) gives
$$
 B(2^k)\le k+3^j+\sum_{i=j}^{k-1}\binom{k-1}i .
$$
Discard the final $k$ positions. Inputs with at most $j$ odds in
the next $k$ steps land below $3^j$ since the signed additive term
is nonpositive. The rest have first bit 1 and at least $j$ ones
among the other $k-1$ bits. For $31\le k\le400$ take
$j=\lfloor61k/100\rfloor-2$. The exact sum of the right side
times $2^{-k}$ is less than $15/2$. For $k>400$ take
$j=\lfloor61k/100\rfloor$ and bound this weighted expression
by $3(49/50)^k$ as in (6), with tail less than $1/20$.
The large odd inputs contribute at most
$$
 \frac5{14}\sum_{k>30} B(2^k)2^{-k}
 <\frac5{14}\left(\frac{15}2+\frac1{20}\right),
$$
by $1/(3y-1)\le5/(14y)$ and the dyadic integral. Together
these estimates prove $S<6$.

Run [check_edit.py](check_edit.py) with Python 3 for the finite
proofs and examples, including both enumerations and the signed
correction bound. The result leaves open the existence of any
shorter rival for one fixed path.

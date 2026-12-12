# Comparing the first landing with the neighboring values

Use [the three-halving split](../adjacent-runs-2026-12-12/THREE.md).
Suppose $x=8u$ is the least nonconverging member of $20+27\mathbb N_0$,
with minimality over the **whole section**. Write

$$
 Z=z_0,\qquad z_k=(3^{r+1-2k}w-1)/4,\qquad
 4Z+1=9^k(4z_k+1).
$$

Here $T$ is the shortcut map and $Z$ the first landing from $x$.
In both rows every positive lower companion $z_k$,
$1\le k\le\lfloor(r+1)/2\rfloor$, converges. In A the upper
companion $z_{-1}=9Z+2$ converges too. Any merger of $Z$ with one
of them excludes the start.

We count on the arithmetic progressions in the split before assuming
nonconvergence. Fix the row and admissible $r$. The conditions
$3^rw\equiv3\bmod4$ and the ternary class of $w$ fix a progression
of odd step in $Z$, apart from an initial cutoff. Each additional
parity bit splits the current class in half. The same holds for the
companions since their strides differ by powers of 9. Omit the last
companion if zero, which is possible only at $w=1$.

## Six short entries into a comparison of arbitrary length

For each available companion use the indicated prefix.

| $k$ | Prefix of $Z$ | Forced prefix of $z_k$ |
|---:|---|---|
| 1 | $0^4$ | 0111 |
| 2 | $0^{10}$ | 0011010011 |
| 3 | $0^{14}$ | 01001010111001 |
| 4 | $11\,0^{15}$ | 11011110110110100 |
| 5 | $0^7\,1\,0^{14}$ | 0110010111101001011001 |
| $-1$ in A | 0111 | 0000 |

At the end of each prefix the two states are $P,Q$ with $Q=3P+2$.
For $k>0$ the $Z$ arm gives $P$. For $k=-1$ it gives $Q$.
For instance $Z=16P$ and $Z=9z_1+2$ give
$T^4z_1=(27z_1+38)/16=3P+2$ by 0111. The
[checker](check_companions.py) proves all six affine identities.
With current states $X,Y$ it stores
$3^{\max(-d,0)}X=3^{\max(d,0)}Y+B$. The parity of $Y$
is fixed by $X-B$ modulo 2, and substituting the shortcut
steps gives the next relation. This checks the forced letters too.

Both paths now take the same number $h\ge0$ of odd steps until
the first even inputs, preserving $Q=3P+2$. Write $p,q$ for these
even values. Exactly two exits are possible.

* If $p=4j+2$, then $q=12j+8$. The words 01 and 00 respectively
  send both to $3j+2$. This excludes the start.
* If $p=4j$, then $q=12j+2$. The words 00 and 01 leave the pair
  $j,9j+2$. A putative exception must take this exit whenever
  it enters one of the rows. One can repeat the first comparison
  with $9j+2$ on the left.

For every exact $h$, half the continuations take each exit. Indeed
the starting $P$ runs over a progression of odd step and each
choice fixes $h+2$ parity bits. Thus a prefix of length $m$ in the
table removes a relative fraction $2^{-m-1}$ by summing the
geometric series. The successes are disjoint. Whenever one listed
prefix extends another it continues with 00, forcing the second
exit in the shorter row. In particular the first three rows remove

$$
2^{-5}+2^{-11}+2^{-15}
$$

for every admissible $r$. Add $2^{-18}$ for $r\ge7$, $2^{-23}$
for $r\ge9$ and $2^{-5}$ in A. Further comparisons can overlap these.

## Every prefix extends to a success with any specified companion

Fix any length-$m$ prefix on $Z$, even a long sequence of odd
inputs followed by the first even one. Choose any available $k$.
Either the trajectories already agree identically at time $m$,
or we can append at most $40|k|+24m+24$ bits to arrive at
$Q=3P+2$ in one orientation. As above, an arbitrary number of
further common odd steps and the first exit give a merger. For an
individual input the further bits are fixed.

**Bringing the exponents together.** After the prefix put the
states in the order $Q=3^D P+B$ with $D\ge0$. The initial
$D$ at this stage is at most $2|k|+m$, since the exponent
difference changes by at most one per step. We can choose the
next bits of either state by lifting the current class.

At $D>0$ put $w_D=v_2(3^D-1)$. Choose $P$ modulo $2^{w_D+1}$
so $e=v_2((3^D-1)P+B)\le w_D$. One of 0 and 1 suffices.
Keep only the first $e$ bits of this choice. The states agree in
their next $e$ input parities and disagree at the following one,
since agreement on $l$ bits of a parity word is exactly congruence
modulo $2^l$. The disagreement persists whichever next bit is
chosen for $P$. Choose $P$ odd there and $Q$ even. This lowers
$D$ by one. In the last transition an identity could result if
the relation just before it is $Q=3P+1$. In this case choose
the word 0011 on $P$ instead. The successive $(D,B)$ are
$(2,2),(2,1),(1,-1),(0,-1)$. This detour costs three extra
bits and keeps a nonzero difference.

The identities $w_j=1$ for odd $j$ and $w_j=2+v_2(j)$ for even
$j$ follow by successive squaring. Hence
$\sum_{j=1}^D(w_j+1)\le4D$. The total length from departure to
the tie is at most $l_*=m+4D+3$, using the initial $D$.

**Removing the offset.** At the tie the states differ by an integer
of absolute value $b>0$. It is at most $2(3/2)^{l_*}$. To see this,
evaluate both affine words at the formal common starting value
$Z=z_k=-1/4$, which satisfies the initial relation. Each image
is between $-1/4$ and $(3/2)^{l_*}$ by induction. The difference
at a tie is constant, so this also bounds the actual difference.

Use the elementary reductions in the [affine coalescence proof](../affine-coalescence-2026-12-12/COALESCENCE.md).
If $b$ is even choose both states even, halving the difference.
For $b\equiv3\bmod4$ choose the smaller state $2\bmod4$.
For $b\equiv1\bmod4$, $b>1$, choose the larger state $2\bmod4$.
In the odd cases two steps give respectively $(3b-1)/4$ and
$(3b+1)/4$ at another tie. Each reduction costs at most two steps
and leaves a positive difference at most $4b/5$. Since
$(5/4)^2>3/2$ and $(5/4)^4>2$, at most $2l_*+4$ reductions
suffice. At difference one choose the smaller value even. One
step leaves $P,3P+2$. Summing costs gives the stated bound.

There are also extensions that merge **all** companions at once.
For $K=\lfloor(r+1)/2\rfloor$, the first $m$ fixed bits leave
an odd-step progression on each arm. Apply [Theorem A](../affine-coalescence-2026-12-12/COALESCENCE.md)
to each resulting pair. The offset satisfies
$|B|\le(1+3^D)(3/2)^m$ by the same formal evaluation.
After $t$ more bits the fraction of extensions missing
a simultaneous identity is $O((K+1)(K+m+1)/\sqrt t)$ by a union
bound. Taking $t=C(K+1)^2(K+m+1)^2$ rounded up, for a sufficiently
large absolute constant $C$, gives a positive fraction of simultaneous
mergers.

## A second odd run forces long waits for every lower companion

Let $s=v_2(Z+1)\ge1$, $\kappa=\log_2 3$. We first bound mergers that
are **identities** on a binary class. They necessarily have equal
clocks by comparison of slopes. If an identity with $z_k$ occurs
at time $i$, then

$$
\begin{array}{ll}
 k=1 & i>s+\kappa(s+1),\\
 k\ge2 & i>\kappa s+2\kappa k,\\
 k=-1\text{ in A},\ s\ge8 & i>s+\lfloor(s+1)/3\rfloor.
\end{array}
$$

For $s\ge4096$ we prove below that **actual** meetings, even at
different clocks, are impossible through $\lfloor\kappa s+6\rfloor$
for every lower companion and through $s+\lfloor(s+1)/3\rfloor$
for the upper one.

**Proof for identities.** Evaluate the words at $Z=-1$. The
$Z$ arm stays at $-1$ through $s$ steps. For $k\ge1$ the formal
starting point on the other arm is

$$
 -\frac{1+3^{1-2k}}4\in[-1/3,-1/4).
$$

Its first letter is odd since $Z$ is odd, so it becomes nonnegative
and stays so. In A the upper arm starts at $-7$ and follows the cycle
$-7,-10,-5,-7$ through these $s$ steps, by congruence modulo
$2^s$. Thus no identity has occurred. Write $i=s+t$, and let
$\alpha,\beta$ count the two arms' odd inputs in the next $t$ steps.
Write $b$ for the companion's odd count in the first $s$ steps and
$C$ for its formal image at that time. Slope equality and equality
at the formal input give

$$
 \beta-\alpha=s+2k-b,\qquad
 -3^\alpha+A=3^\beta C+B,
$$

where $A,B$ are the tail offsets in the numerators over $2^t$.
For a word of length $t$ with $a$ ones the offset lies between
$3^a-2^a$ and $2^{t-a}(3^a-2^a)$, by placing the ones first
or last.

For a lower companion $\alpha\ge1$ since $C\ge0$. Consequently

$$
 2^{t-\alpha}>3^{\beta-\alpha}
       \big(C+1-(2/3)^\beta\big).
$$

For $k=1$ write $Z+1=3\cdot2^s v$. Then
$z_1=(2^s v-1)/3$ follows $10^{s-1}$ to $v$, so $b=1,C=0$.
As $\beta\ge3$, the parenthesis exceeds $1/2$. This gives
$t>\kappa(s+1)$. For $k\ge2$ the shifted value at each step
is multiplied by $3/2$ on an odd input and at least $1/2$ on an
even input. Therefore $C+1\ge(2/3)3^b/2^s$.
Now $\beta\ge5$ and $(2/3)(1-(2/3)^5)>1/2$. Substitution gives
$t>(\kappa-1)s+2\kappa k$, as required.

For the upper companion $C\in\{-7,-10,-5\}$ and
$\beta-\alpha=\lfloor(s+1)/3\rfloor-2\ge1$. Hence
$2^{t-\beta}>|C|-3^{\alpha-\beta}>4$ by the bound on $B$.
Thus $t\ge\beta+3\ge\lfloor(s+1)/3\rfloor+1$.

## Why unequal clocks do not help in the stated windows

This part uses Rhin's logarithm estimate via
[Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf),
with the [report's source qualification](../../research_report/sections/arithmetic_approximation.tex).
Take $s\ge4096$ and suppose $T^i Z=T^j z_k$ with
$m=\max(i,j)\le\kappa s+6$. The endpoint is at least $Z/64$.
Indeed before $s$ steps the trajectory increases, and subsequently
it is at least $3^s Z/2^i$. Since a step increases the value plus
one by at most a factor $3/2$, all visited values $v$ on either
arm satisfy

$$
 v+1\ge \frac{2^s}{64}(2/3)^m
 >2^{s/15-10}>(2s)^{15}.
$$

Here $Z+1$ is a multiple of $3\cdot2^s$, so $Z\ge2^s$.
Use $\kappa<1.585$ for the middle inequality, then check $s=4096$
and compare logarithmic derivatives.

For parity $e$ we have the exact relation
$4T(v)+1=(3^e/2)(4v+1)(1+1/(4v+1))$. If $a,b$ are now the
odd counts through the respective meeting times, summing logarithms
gives

$$
 |(a+2k-b)\ln3-(i-j)\ln2|<\frac{2s}{(2s)^{15}}.
$$

Indeed each correction sum is nonnegative and at most
$m/(2s)^{15}$. Since $m\le\kappa s+6$, both integer coefficients
have absolute value at most $2s$ by this same inequality.
At coefficient height at least two Rhin gives a lower bound
$(2s)^{-13.3}$ for a nonzero form, a contradiction. At height one
the lower bound $\ln(3/2)$ suffices. Thus both coefficients vanish,
the clocks agree, and the two affine slopes coincide. Equality at
one point gives identity on the whole binary class, as excluded
above within the respective windows.

This restriction concerns the stated companions only. Other
smaller sources can still give a descent or a merger.

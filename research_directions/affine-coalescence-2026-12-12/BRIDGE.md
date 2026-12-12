# One explicit smaller member of S at every repetition count

The same affine pair controls both the residual Mersenne comparison
and the main sufficient-set stress test. This result complements the
[unbounded delay theorem](DELAYS.md). We now choose **one** smaller
member of $S$ before knowing the post-exit word.

## Theorem G. An exact reduction to an adjacent pair

Let $h\ge1$, $A=6h+7$, $x\equiv20\pmod{27}$ positive, with actual
prefix $(111100)^h0000011$. No further ternary guard is needed. Put
$$
 p=\frac{9x-103}{16},\qquad Z=T^A x,\qquad Y=T^{A-4}p .
$$
Then
$$
 0<p<x,\qquad p\in S,\qquad Z=3Y+2. \tag{1}
$$
Thus **any** meeting of $Y$ and $3Y+2$, at equal or different
times, gives a valid smaller-$S$ merger of $x$.

**Proof.** Track $v=(x-14)/3$. This is a positive integer, since
$x\equiv20\bmod27$ and the residue of $x$ modulo 64 is 15. One
source block $111100$ sends $x$ to $(81x+65)/64$. The partner has
residue 43 modulo 64, follows $110101$, and is sent to
$$
 (81v+101)/64=\big((81x+65)/64-14\big)/3.
$$
This proves the tracking rule for every block by induction. After
four steps from $v$ one is at $(27v+23)/16=p$. Positivity and strict
size follow from the formula, and $9\cdot20-103\equiv16\cdot20\bmod27$
gives membership. Thus we start the comparison at $p$, regardless
of whether $v$ itself belongs to $S$.

At the exit the source state $r$ has residue 96 modulo 128 and the
partner $(r-14)/3$ has residue 70. The words $0000011$ and $0110000$
send them to $(9r+160)/128$ and $(9(r-14)/3+10)/128$ respectively.
These are exactly $3Y+2$ and $Y$. $\square$

## Every odd continuation and its first two subsequent steps

Let $n=v_2(Z+1)=v_2(Y+1)$, finite for positive integers. The two
paths have $n$ odd steps, during which $Z=3Y+2$ persists, because
$T(3Y+2)=3T(Y)+2$ for odd $Y$. Denote the new states by $Z_n,Y_n$.
They are even. In particular the source's extra odd run can be as
long as desired without changing the remaining comparison.

If $Z_n\equiv0\pmod4$, equivalently $Y_n=4k+2$, then
$$
 12k+8\to6k+4\to3k+2,\qquad
 4k+2\to2k+1\to3k+2.
$$
Hence the entire unbounded family with continuation $1^n00$ has
$$
 T^{A+n+2}x=T^{A+n-2}p. \tag{2}
$$
If $Y_n=4k$, the corresponding pair after two steps is $9k+2,k$.
This specifies the complementary branch $1^n01$ exactly. Neither
the original source nor the comparison needs to be recomputed.

## Theorem H. Uniform synchronization after the odd run

Fix $h\ge1$ and the exact additional run length $n\ge0$. One may
also fix **any** compatible class of $x$ modulo a power of three
refining $20\bmod27$, including either class in Theorem F.
On this progression the relative natural density of starts missing
the synchronized equality
$$
 T^{A+n+t}x=T^{A+n-4+t}p
$$
is between $c/\sqrt t$ and $C/\sqrt t$ for $t\ge1$, with absolute
positive constants independent of $h,n$ and the ternary precision.
At $t=2$ the exact success fraction is $1/2$.

**Proof.** Let $3^a$ be the ternary modulus, $a\ge3$. By parity
coding and CRT the source step is $3^a 2^{A+n+1}$, the last factor
of two fixing the first even input. Since the odd count through
$A+n$ is $4h+2+n$, the step of $Z_n$ is $2\cdot3^{a+4h+2+n}$.
Thus $P=Y_n/2$ runs in an odd-step progression. In particular
$P$ is odd exactly half the time. The first step from the even
pair gives $3P+1,P$. Apply [Theorem A](COALESCENCE.md) with
$d=1,b=1$ for the remaining $t-1$ steps. At fixed time the identity
fraction equals the actual natural density of equality. Indeed
on each unsuccessful cylinder the difference is a nonzero affine
function of the lift parameter and vanishes on at most one integer.
The first-step pair is distinct, which covers $t=1$. $\square$

On an interval of $M$ successive terms of this progression, the upper
bound for the fraction still missing equality after $t$ more steps is
$O(1/\sqrt t+2^t/M)$ by counting complete periods. In particular the
extra waiting time is bounded in probability uniformly over all initial
lengths, even over the precise progressions in Theorem F.

### A concentration statement for the actual minimum merger time

On either stress progression with $h\ge15$ and exactly $n$ more odd
inputs, let $\mu(x)$ be the first source time of **any** smaller-$S$
meeting, allowing infinite waiting. Set $\delta_1=0.009$,
$\delta_2=0.024$. For $t\ge1$ the relative density with
$$
 A+n<\mu(x)\le A+n+t
$$
is at least $1-\delta_u-C/\sqrt t$. At $t=2$ the lower bound
improves to $1/2-\delta_u$. This follows by subtracting
[Theorem F](DELAYS.md) with the next letter fixed even from the upper
clock coverage in Theorem H. The densities for the minimum clock
exist by partitioning into the finitely many remaining binary words
at a fixed deadline and using the [unrestricted incoming-arm theorem](../survivor-constraints-2026-12-12/LATE.md)
on each. No independence between the two events is needed.

## The pointwise gap

A synchronized identity cannot be the whole proof, even for this
particular pair. For $h=15$, take
$$
 x=(81\cdot64^{15}r-65)/17 .
$$

| Unit | $r$ | First time from $Z$ to 1 | First time from $Y$ to 1 |
|---:|---:|---:|---:|
| 1 | 8207558177 | 645 | 588 |
| 2 | 4738311329 | 668 | 351 |

[Direct iteration](check_pairs.py) checks the guards and first times.
The times have different parities, so after both reach the $1,2$
cycle they stay out of phase. An earlier synchronized meeting would
force equality forever and is impossible. Both examples do have
asynchronous meetings.

The remaining sufficient condition for this stress family is ordinary
orbit intersection for $k$ and $9k+2$ on the complementary branch.
This keeps the smaller start $p$ and permits unequal clocks. It is
a sufficient route only. Other smaller sources may work even when
this one does not. The stress family is only part of $S$.

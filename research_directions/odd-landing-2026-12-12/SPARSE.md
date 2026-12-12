# Odd first predecessors at prescribed sizes and times

Let $T$ be the shortcut map, $S=20+27\mathbb Z_{\ge0}$ and $L$ the
first positive-time visit to $S\cup\{1\}$. Fix $y\in S$. An odd first
predecessor is an odd $z\in S$ with $L(z)=y$. Count odd inputs on the
path from $z$ up to, and excluding, $y$.

**Theorem.** Every $y$ has an odd first predecessor for each prescribed
number $k\ge6$ of odd inputs. The threshold is sharp. For $k\ge8$ there
are at least $18^{\lfloor k/8\rfloor-1}$ such predecessors. Also, for
every real $X\ge1$,

$$
\#\{z\in S\text{ odd}: L(z)=y,\quad 63Xy\le z\le 2^{55}Xy\}
\ \ge\ \frac{X^{3/10}}{16}.
$$

The size estimate does not prescribe $k$. It improves the logarithmic
lower bound for unrestricted first predecessors in the
[earlier inverse construction](../landing-dynamics-2026-12-12/INVERSE.md).
The finite parts of the proofs are reproduced by
[check_sparse.py](check_sparse.py) using only the Python standard library.

## Counting odd starts

Use the inverse steps $E(v)=2v$ and $O(v)=(2v-1)/3$ whenever integral.
No path back from $y$ meets 1 or 2, whose forward orbits miss $S$.
A multiple of three has only doubling predecessors, so a successful
path stays among units modulo 27. Write $r_i=20\cdot2^i\bmod27$ for
$0\le i<18$. Doubling advances this index by one. The following table
from the earlier construction lists the possible indices immediately
before and after $O$.

| Before $j$ | 0 | 2 | 6 | 8 | 12 | 14 |
|---|---|---|---|---|---|---|
| After $p$ | 1,7,13 | 2,8,14 | 3,9,15 | 0,6,12 | 5,11,17 | 4,10,16 |

Starting at index $i$, one chooses a column $j\ge i$, applies $E$
$j-i$ times and then $O$. Stop if $p=0$. Passing through index 0
would violate first return, and ending by doubling would give an even
start. This completely enumerates the desired paths. Different successful
choices give distinct $z$, since $z$ determines its whole first-return
path and the reverse word records the choices.

Let $b_k(y)$ count paths ending on the $k$th inversion $O$. Each
inversion consumes one ternary digit. Thus $y\bmod 27\cdot3^k$
determines $b_k(y)$. Enumerating all $3^k$ lifts gives

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum $b_k$ | 0 | 0 | 0 | 0 | 0 | 1 | 2 |
| Witness $y$ | 20 | 47 | 155 | 209 | 1613 | 12386 | 14060 |

There is also an exact mean over these lifts,

$$
\overline b_1=1/3,\qquad
\overline b_k=(2^k+4\cdot3^{-k})/5\qquad(k\ge2).
$$

Indeed, after each prescribed path the next ternary digit is still
uniform, since the coefficient of the starting value after $l$
inversions and $t$ steps is $2^t/3^l$. Group the noninitial indices
$1$–$2$, $3$–$6$, $7$–$8$, $9$–$12$, $13$–$14$ into types
$A,B,C,D,F$, writing $A_k,\ldots,F_k$ for their respective means with
$k$ inversions left. For $k=1$ these are $(1,1,1,0,0)/3$. For $k\ge2$,
writing the previous means without subscripts and $U=B+D$, the table gives

$$
3(A_k,B_k,C_k,D_k,F_k)
=(A+C+F+4U,4U,3U,2U,U),\qquad
\overline b_k=2A_k-4U/3.
$$

Hence $B_k+D_k=2^{k-1}/3$. Substitution gives
$A_k=(28\cdot2^{k-2}+2\cdot3^{2-k})/45$ for $k\ge2$, yielding the mean.

## A restricted construction for every target

Begin with six doublings to $64y$, at index 6. At the start of each
round the index belongs to $I=\{6,9,10,11,12\}$. Choose a column
$j\ge i$ from $6,8,12,14$ and perform the corresponding doublings and
inversion. If $p=0$, finish. Discard $p>14$. Otherwise append
$d=\max(0,6-p)$ doublings. The new index $p+d$ belongs to $I$.
For a finish put $d=0$. Each round uses one odd inversion and
$\ell=j-i+1+d$ shortcut steps, with $1\le\ell\le11$.

For every value at index 6 the following hold.

* One can return to index 6 in one or two rounds.
* One can finish in exactly eight rounds and in exactly nine rounds.
* There are at least 18 paths returning to index 6 in exactly eight rounds.

For the first check use all nine lifts modulo $27\cdot3^2$.
For the others use all $3^k$ lifts modulo $27\cdot3^k$ for $k=8,9$.
Count recursively by summing over allowed choices, decreasing $k$ by one
and reducing the new value modulo $27\cdot3^{k-1}$. A finish counts only
on the last round. A return to index 6 counts whenever the specified
rounds end there, even if the same index appeared earlier.

The first two checks imply by induction that every $k\ge8$ is
possible. For the multiplicity, take $\lfloor k/8\rfloor-1$ successive
eight-round returns, then finish in the remaining 8 to 15 rounds. This
proves the odd-count claims together with the small table.

## A power lower bound in a fixed range of scales

Let $R_a$ be the product of the factors $2^\ell/3$ through $a$ rounds,
starting with $R_0=1$. Put $H_9=H_{11}=1$ and all other heights zero,
including the terminal height. Every allowed edge from $i$ to $i'$
satisfies $\ell+H_{i'}-H_i\ge2$ by the table. Thus $2^{H_i}R_a$
at the current index grows by at least $4/3$ per round. In particular
$R_a\ge(4/3)^a/2$. The update to the actual value is

$$
v_{a+1}=\frac{2^\ell}{3}\left(v_a-2^{-(j-i+1)}\right).
$$

Dividing by $R_{a+1}$, the total subtraction over all rounds is at
most $\sum_{a\ge0}1/(2R_a)\le4$. Hence

$$
(64y-4)R_a\le v_a\le64yR_a.
$$

For the branching estimate take $M=27\cdot3^8$. A state $s$ is a
residue modulo $M$ at an index in $I$, giving $5\cdot3^8=32805$
states. For each of its three lifts $u$ modulo $3M$, list all allowed
rounds $(c,\ell)$ with child $c$ reduced modulo $M$ or marked terminal.
The extra digit makes every child well defined. Whichever lift the
actual value takes, all listed choices for that lift are available.

Put $W=2^{20}$ and $w_\ell=\lfloor W(3/2^\ell)^{3/10}\rfloor$,
computed by comparing tenth powers. There are integers $Q(s)$ with

$$
0\le Q(s)<16W,\qquad Q(s)\ge W\text{ at index }6,\qquad
WQ(s)\le\sum_{(c,\ell)\text{ nonterminal at }u}w_\ell Q(c)
$$

for **each** lift $u$ of $s$. The checker starts with $W$ at index 6
and zero elsewhere. For 120 simultaneous updates replace each entry by
the maximum of its old value and the minimum over lifts of the displayed
sum divided by $W$, rounded down. The checker then tests all inequalities
directly. The maximum is $16243448$ and 31781 states have positive weight.

Every positive-weight state can finish within 14 further rounds with
product of extra factors at most $2^{39}$. To certify this, give the
terminal cost zero and initialize other costs to infinity. Repeat 14 times,
keeping the terminal fixed,

$$
D_{\rm new}(s)=\max_{u\text{ lifting }s}
\min_{(c,\ell)\text{ at }u}\big(D(c)+100\ell-158\big).
$$

Induction shows that a finite entry guarantees completion within the
given number of rounds at the stated cost or less. The maximum final
cost on positive-weight states is 3888. Since $3^{100}>2^{158}$, this
bounds the base-two logarithm of the extra product by $38.88$.

Now grow a tree from $64y$ along all nonterminal positive-weight
choices, stopping each path when $R_a\ge X$ for the first time. The
growth estimate forces a finite tree. At each split the sum of
$Q(s)/R_a^{3/10}$ over the children is at least the parent's value.
The root contributes at least $W$, and each leaf contributes at most
$16W/X^{3/10}$. Thus there are at least $X^{3/10}/16$ leaves.

Finish each leaf by the certified completion. At first crossing
$X\le R_a\le 2^{10}X$, since $2^{11}/3<2^{10}$. The final product
is still at least $X$ by growth of the height-adjusted product and
terminal height zero. It is at most $2^{49}X$. Using $y\ge20$ gives
the asserted range. Distinct leaves yield distinct finished paths
because they first differ in a choice of column. This proves the
power bound.

## Exact shortcut durations

Every duration $n\ge70$ occurs. Moreover, for every $k\ge22$ and
$5k\le n-6\le11k/2$ there is a path of duration $n$ with exactly
$k$ odd inputs.

For the finite checks, give each state an initially empty set of
durations and the terminal the set $\{0\}$. Each update takes the
intersection over lifts of the union over their edges of the child's
old set shifted by $\ell$. Every recorded duration is therefore
attainable. Keeping the terminal fixed for 17 updates gives all durations
64 through 88 at every index-6 state. A one- or two-round return there
takes 1 to 22 steps, so induction extends this to all durations at least
64, before counting the six initial doublings.

For exact round counts clear the terminal after the first update.
Updates 22 through 29 give all integers in $[5k,11k/2]$ at index 6.
For $k\ge30$, prepend an eight-round return. Checking the $3^8$ lifts
shows its possible lengths have minimum at most 34, maximum at least 45,
and consecutive gaps at most 11. The interval for $k-8$ contains at least
12 consecutive integers. Its translates by those lengths overlap and
cover the claimed interval for $k$, proving the induction.

## Arbitrarily sparse odd representatives

For every computable lower bound $g(n)$ one can computably choose odd
indices $h(n)>g(n)$ with $L(27h(n)+20)=27n+20$. Enumerate first-return
paths until the desired bound holds, also requiring $h(n)>2h(n-1)$
when $n>0$. This terminates by the theorem, and the strictly increasing
range is decidable. It gives a right inverse of the indexed landing map
$F$, using an actual return to 20 for target index zero. No odd member
of $S$ lands directly at 1.

The range has $O(\log(2+H))$ points in any $H$ consecutive indices.
For any computable nondecreasing unbounded integer function $f\ge1$,
one can even require each gap ending at $h(n)$ to exceed the least
$H\ge1$ with $f(H)\ge n$. Then an interval of length $H$ contains
at most $1+f(H)$ representatives. Any decidable forbidden set with
$o(X^{3/10})$ indices up to $X$ can also be avoided by the power bound
applied separately to each fixed target.

This is a sufficient set for testing convergence, since all targets are
reached from it. It need not be visited by every forward orbit.
[Earlier sufficient-set results](../sparse-formalization-2026-12-12/LITERATURE.md)
give sparse representatives by other constructions. Here each selected
start is odd and reaches its specified target in one first return.
The cost is unbounded return time. A uniform bound $D$ would give
$27h(n)+20\le2^D(27n+20)$ and hence positive lower density by injectivity.
Even a uniform bound on odd inputs forces bounded time, since 18 successive
doublings from a unit must meet $S$.

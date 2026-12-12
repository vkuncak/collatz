# Replacing every index congruent to 4 modulo 8

Let $S=20+27\mathbb N$ with zero included, $L$ the first positive
shortcut visit to $S$ or 1, and $F(k)=\lfloor L(27k+20)/27\rfloor$.
Call $y\in S$ retained when $8\nmid y$, equivalently when its index
is not $4\bmod8$.

**Theorem.** If $x\in S$ has exactly three initial halvings, a
retained $y$ satisfies
$$
 L(y)=L(x),\qquad y\le4x+21.
$$
For every $k\equiv4\pmod8$,
$$
 F(k)<k\quad\text{or}\quad
 \exists j\not\equiv4\pmod8,\quad j\le4k+3,\quad F(j)=F(k).
$$
The [exact fibers](FIBERS.md) show that $4x+21$ is needed on
$23/81$ of row A in the [three-halving split](../adjacent-runs-2026-12-12/THREE.md).
For large $r$ on that row the first landing exceeds $x$, so the
alternative $F(k)<k$ cannot improve either constant in the index bound.

Rank indices by $k$ on retained inputs and by $4k+4$ otherwise.
For every deleted index either its image or a representative of that
image has strictly smaller rank. Thus a least-rank failure must be
retained. In particular, convergence for the retained indices through
$4K+3$ implies convergence for **all** indices through $K$. A numerically
least failure could still have three initial halvings.

Bare sufficiency of the retained indices also follows from a simpler
observation. For every positive unit $v$ modulo 3, choose $0\le e<54$
so $2^{e+1}v\equiv61\pmod{81}$, using the order 54 of 2.
Then $y=(2^{e+1}v-1)/3$ is an odd member of $S$ reaching $v$.
The rank argument controls the size and the first landing together.

## Exactly three initial halvings

Write $x=8u$ with $u$ odd, so $u\equiv16\pmod{27}$ and $u\ge43$.
The three halvings pass through residues $10,5,16$.
We use the [adjacent-run identities](../adjacent-runs-2026-12-12/README.md).
For $b+1=2^s d$ with $d$ odd put $D=3^s d$.

* For $D\equiv3\pmod4$, the paths from $b$ and $2b+1$ with words
  $1^s01$ and $1^{s+1}00$ meet at $(3D-1)/4$.
* For $D\equiv1\pmod4$ and $s\ge1$, the paths from $b$ and
  $(b-1)/2$ with words $1^s00$ and $1^{s-1}01$ meet at $(D-1)/4$.

Here a digit denotes the parity of a shortcut input. We prove the
claim by strong induction on $x$. First use $b=u$.

**Right neighbor.** Take $y=32u+21=4x+21$, odd and in $S$.
Then $T^5 y=3u+2=T(2u+1)$. The five steps pass through
$17,22,11,19,23$ modulo 27. The remaining $s$ odd steps go to 8
and then stay at 26 once reached. The two final halvings start
at 8 or 26 and pass through 4 or 13. On the $u$ path the odd run
visits 11, then 17 if continued, then 26 thereafter. Its next
halving gives 19, 22 or 13. Neither arm stops before the meeting.

**Left neighbor, $s\ge2$.** Take $p=3u-1\in S$, smaller than $x$.
Then $T^2p=(3u-1)/4=T((u-1)/2)$. These two halvings give residues
10 and 5. The remaining $s-2$ odd steps from 5 go through 8 to 26
and stay there. The penultimate step gives 16, 4 or 13.
The $u$ arm again has no earlier stop. Hence $L(p)=L(x)$.
If $8\mid p$ then $u\equiv3\pmod8$, so $s=2$ and
$D\equiv1\pmod4$ gives $u\equiv3\pmod{16}$. Consequently
$p\equiv8\pmod{16}$, and induction gives a retained representative
of $L(p)$ through $4p+21$.

**Left neighbor, $s=1$.** Now $u\equiv5\pmod8$. Three steps from
$u$ visit residues $11,19,23$ and reach $c=(3u+1)/8$. Apply the
adjacent-run test again, this time to $b=c$.

* For the right neighbor take $y=2c+1$, an odd member of $S$ below
  $x$. This includes $c\equiv2\pmod4$ where the odd run of $c$
  is empty.
* For the left neighbor with $c$ odd, take $y=(u-3)/2$, again odd
  and in $S$ below $x$. Its first three steps reach
  $2c-2,c-1,(c-1)/2$ with residues $17,22,11$.

From $c$ an odd run goes through 8 to 26. From the right neighbor
it goes through 17 to 26, and from the left through 11 (its initial
residue), 17 and 26. The possible residues just before the final
two steps are $23,8,26,17,11$. One halving gives $25,4,13,22,19$
respectively. There is no earlier stop. In all these comparisons
the two paths meet at or before their first stop and hence share
the same first landing.

## The remaining branch

If $4\mid c$, two further halvings visit 25 and then 26. Put
$n=c/4=(3u+1)/32$. Since $3u+1\equiv49\pmod{81}$ we have
$n=80+81i+729m$, $0\le i<9$ and $m\ge0$. Apply the listed inverse word
from $n$, with $E(v)=2v$ and $O(v)=(2v-1)/3$, reading from left to right.

| $i$ | Word |
|---|---|
| 0 | `OEEEEEEO` |
| 1 | `OOO` |
| 2 | `EEEEEEOEEO` |
| 3 | `OEEEEEEO` |
| 4 | `OEEEEEEOOE` |
| 5 | `OOEEEEEEO` |
| 6 | `OOOEE` |
| 7 | `OOEEEEOE` |
| 8 | `OEEEEEEOEEO` |

Each word yields a retained member $y$ of $S$ reaching $n$ before
any stop. Starting with $80+81i+729m$, the [checker](check_rank.py) tracks
both coefficients, tests the inverse guards and excludes every
intermediate stop, including 1. Every word ends with an odd
inversion followed by at most two doublings. Since the maximal
slope is $1024/9$ and every inverse offset is nonpositive,
$$
 y\le1024n/9=(12x+32)/9<4x+21.
$$
This completes the induction.

## All deleted indices

For $16\mid x$, [the four-halving theorem](../adjacent-runs-2026-12-12/README.md)
supplies either $L(x)<x$ or an earlier source $p<x$ in $S$ with
$L(p)=L(x)$. When $L(x)\ge x$, take the least source of that
landing. It cannot be divisible by 16, since the same theorem
would supply a still smaller source. If it has exactly three
initial halvings apply the result just proved. Otherwise it is
already retained. Finally $4(27k+20)+21=27(4k+3)+20$, giving the
index statement.

## A shorter list for a finite verification

Let $X=27K+20$. To infer convergence of every member of $S$ through
$X$, it suffices to verify the following list.

1. Take every retained source through $X$.
2. For each $x\le X$ satisfying row A or B of the
   [three-halving split](../adjacent-runs-2026-12-12/THREE.md),
   compute $m(x)$, the **smallest retained** source having the same
   first landing, from [the exact table](FIBERS.md).
   Add $m(x)$ only when $m(x)>X$.

Indeed any failure through $X$ would give a numerically least failure
in $S$. It would have to belong to one of those two rows, and its
representative would also fail. The list is minimal among extensions
of step 1 that cover every such row by a retained source of the
same first landing. Distinct $x$ in the two rows have distinct first
landings, since each is the unique smallest source of its landing.
Hence there is no double counting in step 2. Other ways to prove
convergence may require fewer tests.

The extra number of sources in step 2 is
$$
 \frac{11371}{21233664}(K+1)+O(\log(K+2)).
$$
Together the two steps use about $87.554\%$ of the original count.
This is a count of starts, with no bound on individual convergence times.

To see the formula, among all members of $S$ the exact three-halving
case has density $1/16$. Conditional on that case, the two binary
classes have proportions $1/32$ and $1/256$ respectively. The
condition $3^r w\equiv3\pmod4$ halves each proportion. Thus rows
A and B have densities $1/1024$ and $1/8192$ respectively. For each
fixed $r$, the binary conditions select a single progression modulo
a power of two. The coordinate $i=(u-16)/27$ is therefore uniform
modulo 81 within that progression. For each of these counts through
$X$ the total rounding error is $O(\log(X+2))$ by summing over the
possible $r$ up to $O(\log X)$ and bounding the omitted geometric tail.

On a cell where $m(x)=\alpha x+\beta$, the fraction above $X$ among
the inputs $x\le X$ tends to $1-1/\alpha$. The additive constant
changes the count by $O(1)$. In A the pairs of slope and multiplicity
among the 81 ternary classes are
$$
 (4/3,27),\ (16/9,9),\ (64/27,3),\ (256/81,1),\
 (32/9,18),\ (4,23).
$$
The mean of $1-1/\alpha$ is $11083/20736$. In B the slope is always
$9/8$. The claimed coefficient follows from
$$
 \frac{11083}{20736\cdot1024}+\frac{1}{9\cdot8192}.
$$

Run `python3 -B check_rank.py` for the inverse table, the list count
and numerical examples of all branches.

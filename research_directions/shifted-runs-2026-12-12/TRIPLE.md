# A bounded strip for three records

Use $P,I$ and the section $9n-1$ of [Two successive canonical
records](DOUBLE.md). If a positive target $m$ has a three-step
predecessor, the shortcut trajectory from its **least** such
predecessor to $m$ stays in the balance strip $[-1,3]$. It first
attains 3 at the end. A small reverse search in this strip gives
the least predecessor whenever one exists. Five states suffice
to calculate the exact natural density

$$
 d(\operatorname{im}(P^3))=\frac{3}{19}.
$$

This lies strictly between the density $1/8$ for three canonical
words and $1/4$ for two records. The proof is elementary. The
checker independently verifies the arithmetic and the search.

## Reduce to a path of balance one

If $I^2(m)=0$ there is no predecessor. Otherwise set $z=I^2(m)$.
The last two records of any successful three-record path have a
common suffix starting at $9z-1$ at balance 1. Thus we need a path
from some $9n-1$ to $9z-1$ with total balance 1 and all prefix
balances at most 2. Conversely, append the two canonical words
from $z$ to $m$ to any such path. This first hits 3 at the end
and gives $P^3(n)=m$. A path to this section cannot have hit 1
earlier, since 1 and 2 form a closed cycle.

For example, $44\to66\to99\to63$ has $z=28$. The prefix
1101001 ends at $9\cdot28-1$ and the suffix is 11. Here
$I(28)=0$. The first record cannot be recovered by a third
application of $I$.

## Search backwards

At a current shortcut value $x$, let $b$ count odd minus even
steps already traced backwards. The forward balance there is
$1-b$, so $b\ge-1$. Start at $x=9z-1$, $b=0$. Group the reverse
steps into blocks of $j$ inverse halvings followed by one inverse
odd step. At block boundaries $b\ge0$ and we use the variable
$Y=2^b x$. Each new block has the form

$$
 0\le j\le b+1,\quad b'=b+1-j,\quad
 x'=\frac{2^{j+1}x-1}{3},\quad
 Y'=\frac{4Y-2^{b'}}{3}. \tag{1}
$$

Require integrality and discard multiples of 3, since forward
steps preserve the property of being coprime to 3. The inverse
odd step then has a positive odd output.

We can finish with $b-1$ inverse halvings precisely if $b\ge1$
and $Y\equiv7\pmod9$. The resulting start is $9n-1=Y/2$, or
$n=(Y+2)/18$. Always finish at the first such opportunity.

**Why this loses no least predecessor.** Until this first
opportunity, at all block boundaries $b\le2$, and $b=2$ implies
$Y\equiv1\pmod3$. Indeed a transition to 2 requires
$Y\equiv1\pmod3$ and a prior $b\ge1$. The value $7\bmod9$
would already finish the search, and $1\bmod9$ would give
$3\mid Y'$. Only $4\bmod9$ remains, yielding $Y'\equiv1\pmod3$.
A transition from 2 to 3 would then have a nonintegral quotient
in (1).

If a longer path continued at the first opportunity with $b=1$,
it would add a nonempty balanced prefix, strictly contracting the
shifted value and hence starting higher. At $b=2$, the longer
prefix to $x$ has one extra even step and at least one odd step.
As in [the two-record bound](DOUBLE.md), the shifted multiplier
is at most $(6/11)(9/11)<1/2$. Thus the longer start exceeds $2x$,
the start supplied by one inverse halving. These arguments show
that the least predecessor must finish immediately. The forward
prefix therefore stays in $[-1,2]$, including the interior of
each block. Appending the two canonical words stays in $[-1,3]$.

## Least predecessor and a limit of the search

Only the flag $e=[b>0]$ is needed with $Y$. At each boundary
either finish as above, or take

$$
 Y'=(4Y-a)/3,\qquad e'=[a>1],
 \qquad a\in
 \begin{cases}
 \{1,2\} & e=0,\\
 \{1,2,4\} & e=1.
 \end{cases}
$$

Keep the positive integral units. The flag works because the
only extra choice at $b=2$, namely $a=8$, was excluded above.

Search in increasing number $h$ of inverse odd steps. At the
first successful depth, choose the least successful $Y_h$.
Indeed $Y_0=9z-1\ge17$, since 1 is not canonical, and

$$
 (4/3)^h(Y_0-4)+4\le Y_h\le(4/3)^h(Y_0-1)+1.
$$

The lower bound at $h+1$ exceeds the upper bound at $h$.
This follows from $Y_0>13$. Thus a later success cannot give
a smaller start. The test also certifies nonmembership whenever
the search tree dies out. The proof below leaves a set of density
zero on which termination of the negative test is open.

## Five states give an exact count

After $h$ blocks the value $Y_h$ on a fixed path is affine in $z$
with slope $9\cdot4^h/3^h$. Hence the search through depth $h$
uses only $z\bmod3^h$. For any path in one such class, the three
refinements at the next ternary digit shift $Y_h$ by $9\cdot4^h$
per digit. Each retained child $Y'$ therefore takes all three
residues modulo 9 with its prescribed residue modulo 3, once
each. Two children on different paths shift by **the same**
amount. Their dependence is essential for the exact count.

Write S for success, meaning $Y\equiv7\pmod9$ and $e=1$.
A candidate with residue 5 at either flag, or 7 at flag zero,
has no unit child and can be discarded immediately. Write X
when no candidates survive and accept as soon as any candidate
succeeds. The following table describes the entire remaining
search. Each row gives the three refinements in some order.
Letters A through D denote a single live candidate. E denotes
two consecutive live candidates.

| State | Residue of $Y$ modulo 9 and flag | Refinements |
|---|---|---|
| A | 1 | A B X |
| B | 2, or 4 with $e=0$ | B C X |
| C | 8 | A D S |
| D | 4 with $e=1$ | D E S |
| E | consecutive values of residues 1 and 2, either flag | B C E |

For A only $a=1$ can give a unit. The child has flag zero and
runs through $1,4,7\bmod9$. For B the surviving choice is $a=2$
at residue 2 or $a=1$ at residue 4. In both cases the child runs
through $2,5,8$. For C only $a=2$ contributes, with flag one and
residues $1,4,7$.

D is the only genuine branching case. Its children in increasing
order are

$$
 (4Y-4)/3\quad(e'=1),\qquad (4Y-1)/3\quad(e'=0).
$$

Their paired residues run through $(1,2),(4,5),(7,8)$.
The first gives E, the second leaves D after discarding 5,
and the third succeeds. Finally, in E write the candidates as
$U,U+1$. The smaller has only $a=1$ available and the larger
only $a=2$, regardless of their flags. Their children

$$
 (4U-1)/3\quad(e'=0),\qquad (4U+2)/3\quad(e'=1)
$$

are again consecutive. Of the same three pairs of residues,
$(1,2)$ stays in E, $(4,5)$ leaves B, and $(7,8)$ leaves C.
This proves closure and accounts for the simultaneous paths.

At least two of the nine refinements by two more ternary digits
reach S or X from every state. Thus at depth $h$ the proportion
of undecided classes is at most $(7/9)^{\lfloor h/2\rfloor}$.
The accepted classes and the complement of the excluded classes
give lower and upper bounds converging to the same natural
density. The limiting fractions of success from the five states
satisfy

$$
 3a=a+b,\qquad 3b=b+c,\qquad 3c=a+d+1,\qquad
 3d=d+e+1,\qquad 3e=b+c+e.
$$

Here the lowercase letters denote fractions, independent of the
earlier block notation. Solving gives

$$
 (a,b,c,d,e)=(3,6,12,14,9)/19.
$$

Since $Y_0=9z-1$ always starts in C, the condition on $z$ has
density $12/19$. This counts the admissible prefix alone, before
requiring two canonical words at $z$.

## Transfer back to the output

For each fixed pair of canonical parameters $s,t$, the targets
$m$ form one class modulo $3^{s+t+2}$ and advancing one period
increases $z$ by $2^{2s+2t+2}$. This is the progression calculation
in [DOUBLE.md](DOUBLE.md). Every additional ternary class condition
on $z$ therefore has exactly the same relative density within
that progression of targets. Apply the upper and lower bounds
above, and sum over the disjoint pairs, with vanishing tails as
proved there. This yields

$$
 d(\operatorname{im}(P^3))=
 \frac{12}{19}\sum_{s,t\ge0}3^{-s-t-2}
 =\frac{12}{19}\cdot\frac14=\frac3{19}.
$$

For a small direct exclusion, the classes $z=4,13,22\bmod27$
all die by depth three. Hence $I^2(m)\equiv4\pmod9$ excludes
a third predecessor. Every record cycle lies in the three-step
image. These restrictions give no bound on its period.

Run `python3 check_triple.py` to verify the five rows, the
fractions and agreement with direct inverse search through
twelve ternary digits.

## Density of the least sources

Let $K_3$ consist of the least predecessors of all positive values
in $\operatorname{im}(P^3)$. The same state calculation gives

$$
 d(K_3)=\frac{32}{101}.
$$

Let $g_h$ be the number of classes of $z$ modulo $3^h$ reaching
S for the first time at depth $h$. Write $G(t)=\sum_h g_h t^h$.
Use generating functions $A,B,C,D,E$ starting from the respective
states. Each further ternary refinement costs one power of $t$.
Thus

$$
 A=t(A+B),\quad B=t(B+C),\quad C=t(A+D+1),\quad
 D=t(D+E+1),\quad E=t(B+C+E).
$$

Solving for the initial state gives

$$
 G(t)=C(t)=\frac{t(1-t)^2}{1-3t+3t^2-3t^3+t^4}.
$$

These series converge at $1/4$ and $1/3$, since
$\sum_h g_h3^{-h}\le1$ by disjointness.

Each first-success class fixes **one** least prefix word.
Throughout its path the choices of $a$, flags and residues modulo
9 depend only on the given digits of $z$. The two exits to S
in the table are from C and D. In each of them exactly one
candidate succeeds. The other candidate in D cannot finish at
the same depth. Recording the chosen transitions recovers
$b'=\log_2 a$ and hence $j=b+1-b'$ in (1), followed at success
by the uniquely specified inverse halvings. The depth comparison
proved above ensures minimality for every $z$ in the class with
two canonical words. The earlier immediate-finish argument
excludes any smaller witness omitted by the search.

The prefix has $h$ odd steps and $h-1$ even steps. It describes
one class of $n$ modulo $2^{2h-1}$. Indeed the first input $9n-1$
changes by $9\cdot2^i$ when $n$ is increased by $2^i$, preserving
the first $i$ parities and flipping the next after multiplication
by a power of 3. Thus each successive parity
chooses exactly one lift. Advancing by the full modulus increases
$z$ by $3^h$. This source class realizes the specified target
class of $z$ by the inverse construction, and all sufficiently
large members have positive endpoints. In this progression,
requiring two canonical words at $z$ contributes relative density
$4/9$, since the stride $3^h$ is odd and the source conditions
for the two words are binary. The same binary tail bound as in
[DOUBLE.md](DOUBLE.md) applies.

After imposing this last condition the classes are disjoint,
even at different depths. Each realization has output $m=P^3(n)$
and hence the same uniquely determined $z=I^2(m)$. This $z$
belongs to exactly one first-success class. Conversely, each
least predecessor was retained by the strip argument.

Finally, the sources at depths $h>H$ have at least $2H$ initial
steps in the prefix strip $[-1,2]$. In any complete block of four
steps both 0000 and 1111 are impossible. The parity lifting
argument therefore bounds the upper density of the tail by
$(14/16)^{\lfloor H/2\rfloor}$. Summation is justified and gives

$$
 d(K_3)=\frac49\sum_{h\ge1}g_h 2^{1-2h}
       =\frac89G(1/4)=\frac89\frac{36}{101}=\frac{32}{101}.
$$

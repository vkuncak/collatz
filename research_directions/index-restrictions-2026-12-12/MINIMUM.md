# When does a smaller index land here?

Put $S=20+27\mathbb N$, with indices starting at zero. Write $L$ for
the first **positive** shortcut visit to $S\cup\{1\}$. A return from
$27a+20$ to $27k+20$ gives the index step $a\to k$. Throughout this
note a return to index zero means a visit to 20. A stop at 1 does
not count as a return.

## 1. An exact finite test for a smaller predecessor

**Theorem.** For $x=27k+20$, the existence of a $y\in S$ with
$y<x$ and $L(y)=x$ depends only on $k\bmod 3^{16}$. Exactly
$9\,334\,988$ of the $43\,046\,721$ classes pass. Depth 16 is necessary.

Thus a least nonconvergent member of $S$, if one exists, must avoid
all these classes. In particular it satisfies $k\not\equiv8\pmod9$ and

$$
v_3(4k+3)\le7,\qquad\text{or equivalently}\qquad v_3(4x+1)\le10.
$$

Only ten classes modulo $3^{16}$ at $v_3(4k+3)=7$ survive this test.
The bound applies to the **least nonconvergent** member. A smaller
predecessor might be outside a cycle, so the minimum on a hypothetical
cycle need not satisfy it.

The test uses the following disjoint list sizes. To print the actual
residues $r$ to exclude modulo $3^j$, run
[the checker](check_minimum.py) with
<code>python3 -B check_minimum.py --single --list</code>.

| $j$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| New classes | 1 | 1 | 3 | 3 | 7 | 14 | 13 | 19 | 14 | 17 | 18 | 11 | 9 | 2 | 2 |

For example, the first five classes are $8\bmod9$, $9\bmod27$,
and $18,24,42\bmod81$. Every class except $8\bmod9$ consists of
multiples of three. These 134 classes give an ordinary relative
natural density of $9\,334\,988/3^{16}\simeq0.21685712$ in $S$.
They also give that same fraction in any prescribed finite binary
prefix of the starting $x$ by the Chinese remainder theorem.

### How the finite enumeration works

Call a shortcut word with $j$ odd letters and length $t$ **expanding**
when $3^j>2^t$. The affine map of the word has nonnegative constant
term, so a positive input following it strictly increases. Use
reverse steps from the target, keeping a class $k=c+3^j m$ with
$0\le c<3^j$. After $t$ steps the reverse value is

$$
v+27\cdot2^t m.
$$

Initially $c=0$, $v=20$, and $t=j=0$. Doubling replaces $v$ by $2v$.
An odd inversion is possible for $v=2\bmod3$. Write $m=q+3n$
for the three possible digits $q$. The new parameters are

$$
c'=c+3^j q,\qquad v'=\frac{2(v+27\cdot2^t q)-1}{3},
\qquad (t',j')=(t+1,j+1).
$$

The predecessor is positive and odd by construction. Discard
multiples of three, since from there only doubling is possible.
The path cannot hit 1 or 2, whose forward orbits miss $S$. Stop
on the first positive visit to residue 20. If the word expands,
record the entire target class. These are actual predecessors for
every $m\ge0$, including the least representative.

For a bound $j\le D$, expansion imposes $2^t<3^D$. The checker
prunes impossible continuations by the reverse graph of the 18 units
modulo 27 with the two counters $t,j$. It removes classes already
contained in a broader one. At $D=19$ it finds 4,489 expanding
first-return words and the 134 classes above. No new class occurs
at depths 17 through 19. Two facts from this finite computation
will be used below.

* Every $k$ with $3^8\mid 4k+3$ is covered. This takes only
  $3^8$ checks modulo $3^{16}$.
* $9\,015\,360$ is covered and $9\,015\,360+3^{15}$ is not.

### Why no longer word can add a class

Suppose $x$ is outside the list and $L(y)=x$ for some $y\in S$.
Thus $v_3(4k+3)\le7$. Let $j,e$ be the odd and even counts in this
return, $t=j+e$. Use the [height table](../landing-dynamics-2026-12-12/GROWTH.md)
$f$ on the units. For each edge $u\to u'$ with parity $b$,

$$
 2b-1\le f(u)-f(u')+2[u'=20]+[u=u'=26].
$$

If the path never enters residue 26 this gives $j-e\le2$. Otherwise
the part through the first visit to 26 contributes at most
$f(20)-f(26)=2$. A string of $r$ odd self-loops at 26 follows,
then one halving and a final step of parity $b$ from residue 13.
At entry write the value plus one as $2^r q$ with $27\mid q$.
The exact last steps give $4x+1=3^{r+b}q$. Since
$4x+1=27(4k+3)$, we have $r+b\le7$. Consequently

$$
 j-e\le 2+r-1+(2b-1)=r+2b\le8,\qquad t\ge2j-8.
$$

If $j\ge20$ then $3^j/2^t\le 2^8(3/4)^j<97/100$.
For $j<20$ expansion was already excluded by enumeration. When
$1\le j<20$, checking the least $t$ with $2^t>3^j$ gives the
same strict bound $97/100$. For $j=0$ the slope is at most $1/2$.

It remains to control the additive term. Any suffix of length $i$
has odd count minus even count at most
$\max f-f(20)+2+r\le10$, taking $r=0$ if 26 was absent. Its slope
is at most $3^5(\sqrt3/2)^i$. Each odd step adds $1/2$ before its
remaining suffix, so

$$
 x\le \frac{97}{100}y+\frac{3^5}{2(1-\sqrt3/2)}
 <\frac{97}{100}y+1000.
$$

Hence $x\ge0.98y$ would require $y<100\,000$. The checker directly
follows the first landing of every such $y\in S$. Every case with
$x\ge0.98y$ has expanding slope. Thus a return to a target outside
the list always satisfies **$x<0.98y$**. This proves the converse and,
by the pair differing by $3^{15}$ above, minimality of the depth.

### Recurrence and time to the next listed index

Every nonconverging orbit reaches $S$ by the
[hitting theorem](../../lean/Collatz/Hit.lean) and therefore visits
the list infinitely often. Each return outside it decreases the input
by a factor below $0.98$.
This makes the list a sufficient set for convergence. Minimality
and recurrence impose different conditions on the same orbit.

From any $S$ member $n$, reaching 1 or a listed index takes
$O(\log(n+1))$ shortcut steps, even requiring positive time. To
see this, let $y\to x$ again be a jump outside the list and put
$\lambda=\sqrt3/2$. By $j-e\le8$ its slope is at most
$81\lambda^t$. If $x\ge100\,000$, the additive estimate gives
$x/y<82\lambda^t$. Combining this with $x/y<0.98$ gives

$$
(x/y)^{256}<82(0.98)^{255}\lambda^t<\lambda^t .
$$

Multiply along the consecutive jumps with target at least
$100\,000$. This bounds their total shortcut time by $O(\log(n+1))$.
The next jump takes $O(\log(n+1))$ steps by the
[single-jump time bound](../landing-dynamics-2026-12-12/GROWTH.md).
Any remaining run outside the list is strictly decreasing in a fixed
finite set. The time for these jumps and a final jump from this set
is bounded.

## 2. Earlier visits can exclude additional indices

A two-jump example is

$$
117+512m\ \longrightarrow\ 198+864m
\longrightarrow\ 167+729m,\qquad m\ge0 .
$$

The respective shortcut words are 1101 and 01101. Their base
values and the [branch lifting law](../../lean/Collatz/Lift.lean)
give the displayed identities. The middle index exceeds the target,
but the first is smaller. The whole target class is $5\bmod9$, so
**none** of its members has a smaller one-jump predecessor.

For any number of jumps use the reverse enumeration above with one
change. At each positive visit to 20, stop and record the class if
the accumulated suffix expands. Otherwise keep searching backwards.
Stopping there loses no target, since the expanding suffix itself
already supplies a smaller ancestor. The following counts are exact
for all expanding words of total odd count at most $D$, with any
number of jumps.

| $D$ | Excluded classes of $k\bmod 3^D$ | Total classes |
|---:|---:|---:|
| 6 | 154 | 729 |
| 8 | 1,541 | 6,561 |
| 10 | 14,425 | 59,049 |
| 12 | 134,532 | 531,441 |
| 14 | 1,231,974 | 4,782,969 |
| 16 | 11,185,745 | 43,046,721 |
| 18 | 101,168,550 | 387,420,489 |

The first four rows recover the direct search in
[the guide, §4.5](../../guide/parts/04_sufficient_set.md).
Every row excludes concrete positive integers from being the least
counterexample. The finite test misses any later merger with a smaller
source unless it also happens to have one of these certificates.

### Two jumps already reach every ternary neighborhood

**Theorem.** For any $N\ge0$ and $0\le c<3^N$, the class
$k\equiv c\bmod 3^N$ contains a subprogression on which a smaller
member of $S$ reaches $27k+20$ in exactly two landings. Its depth
can be taken at most $14N+38$, with at most $21N+57$ shortcut steps.
The subprogression intersects every prescribed finite binary prefix
of $27k+20$.

**Proof.** By the [inverse construction](../landing-dynamics-2026-12-12/INVERSE.md),
choose a first return $z_0\to x_0=27c+20$ with exactly $N$ odd
steps and length $g\le18+8N$. Lifting it gives

$$
 z=z_0+27\cdot2^g m\ \longrightarrow\
 x=x_0+27\cdot3^N m,\qquad m\ge0.
$$

Choose $v=\max(4,2g-3N+3)$. Then $2(g+v)\le3(N+v-1)$ and
$2^{g+v}<3^{N+v-1}$. Impose

$$
 4z+1=3^v w,\qquad 2^{v-2}w\equiv7\pmod9.
$$

These conditions pick one class of $m$ modulo $3^{v-1}$.
Indeed $4z_0+1$ is divisible by 27, and after dividing by 27
the coefficient of $m$ is $2^{g+2}$, a unit at three. The
congruence determines $w\bmod9$ and forces $w>0$ to be a unit.
As $4z+1$ is odd, $w$ is odd as well.

Put $y=3\cdot2^{v-2}w-1$. This is a positive member of $S$. Its
first $v-2$ steps are odd, ending at $3^{v-1}w-1\equiv2\bmod4$.
The next two steps, even then odd, give $z$. The residues after
departure are 17, then 26 up to the even step, then 13, then 20.
Thus the [one-run construction of the guide, §4.4](../../guide/parts/04_sufficient_set.md)
gives an actual first return here. Since the total forward slope
$3^{N+v-1}/2^{g+v}$ exceeds one, $y<x$. Finally $v\le13N+39$,
so $N+v-1\le14N+38$ and $g+v\le21N+57$. As the target modulus
is a power of three, CRT allows every finite binary prefix. $\square$

In particular, no fixed modulus can decide the existence of a
smaller ancestor in at most two landings. Index zero has none.
For any modulus $M$, use $c=0$ and $N=v_3(M)$. The resulting
progression contains positive multiples of $M$ by CRT with the
remaining factor $M/3^N$. More precisely, near zero a
witness with at most $N$ odd steps cannot work on $k=0\bmod3^N$.
Its inverse word also takes $20$ to a positive $S$ member, so its
affine slope is at least one and its value at every $x\ge20$ is at
least $x$. This recovers the depth obstruction in §4.6 of the guide.
The new upper bound concerns a selected subprogression, leaving
many individual targets unresolved.

### A restriction on all later visits near the least counterexample

Suppose $x$ is the least nonconvergent member of $S$. Put
$\gamma=3^{12}/2^{19}\simeq1.013643$. Every later $S$ member $z$
on its orbit in $[x,\gamma x]$ avoids the entire depth-18 table.
Indeed any expanding witness with $1\le j\le18$ odd steps has slope
at least $\gamma$, by checking the largest $t$ with $2^t<3^j$ for
each $j$. The positive additive term gives $z>\gamma y$ for its
source $y$. Then $y<x$, contradicting minimality since the path
from $y$ to $z$ makes $y$ nonconvergent too.

In particular the orbit cannot have consecutive visits to this
interval in landing time. Such a jump would enter the complement of
the one-jump list, forcing $z<0.98\gamma x<x$. Thus
$L(x)>\gamma x$ and its index is listed, since a jump into the
complement would decrease.

## 3. A bound even with unlimited odd depth and jump count

Give a ternary class modulo $3^j$ mass $3^{-j}$. Let $P$ be the
3-adic Haar measure of the union for all expanding words with any
positive number of returns. Equivalently it is the increasing limit
of the fractions in the last table as the odd budget increases.
Even the subunion using exactly two jumps is open and dense, yet

$$
 0.2611<P<0.2714.
$$

**Proof.** The last row supplies the lower bound. For the tail count
the first expanding suffixes with multiplicity. Start with weight one
at $(20,0)$ and extend one reversed edge at a time in the graph of
units. A reversed edge of parity $b$ sends $(u,j)$ to $(v,j+b)$
if $14(3^b v+b)=u\bmod27$. Each odd reversal has exactly three unit
predecessors or none, corresponding to the three digits in the
enumeration. When a state $(20,j)$ is reached at time $t>0$ with
$3^j>2^t$, remove the weight and add it to $C_j$. The count through
time 450 is checked against the direct enumeration at every depth
through 18.

Each removed word of depth $j$ contributes at most $3^{-j}$. For
$t>450$ bound the count by all expanding binary words of length $t$.
Each word from residue 20 determines a unique forward residue path.
Expansion implies $j>5t/8$ since $3^5<2^8$. Its mass is less than
$2^{-t}$. Multiplying by $(5/3)^{j-5t/8}>1$ and summing over binary
words bounds the total at time $t$ by

$$
\left(\frac43(3/5)^{5/8}\right)^t < (97/100)^t.
$$

Thus the upper bound follows by the exact rational comparison

$$
\frac{101168550}{3^{18}}+
\sum_{j>18} C_j3^{-j}+\frac{(97/100)^{451}}{1-97/100}<0.2714.
$$

Run <code>python3 -B check_minimum.py</code> for the finite comparisons.

### What this says about ordinary integers

For each **fixed** jump budget $m$, the relative natural density
of points with an actual smaller ancestor in at most $m$ jumps exists
and equals the ternary mass restricted to that budget. Indeed, cut
off at a fixed shortcut time $N$. Expanding words give whole classes.
A nonexpanding word has slope strictly below one, so it can give only
finitely many increasing pairs. For target values at most $X$, every
omitted pair starts at a smaller value at most $X$ whose first $m$
landings take more than $N$ steps. Each start gives at most $m$
possible targets. By the [finite-list return law](../landing-dynamics-2026-12-12/LAW.md)
the limiting fraction of such starts tends to zero as $N$ tends to
infinity. This proves the density statement for fixed $m$.

For unbounded $m$ the factor $m$ defeats this argument. The upper
bound on $P$ concerns the ternary limit. It supplies no upper bound
on the ordinary upper density of the union over unbounded histories,
and none on general two-arm mergers or on possible counterexamples.

**Two jumps already preclude eventual periodicity.** Every class modulo
an arbitrary positive integer $M$ contains infinitely many targets
with a smaller ancestor in exactly two jumps. Use the construction
in Section 2 with $N=v_3(M)$ and the desired low ternary digits,
then apply CRT with $M/3^N$. Yet the ordinary density of targets
covered in at most two jumps is at most $P<0.2714$, by the fixed
budget result. An eventually periodic membership test would have to
accept every class in its period, giving density one. This argument
also rules out eventual periodicity for every fixed budget of at
least two jumps.

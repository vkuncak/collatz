# A different clock for arbitrary resets

Write $T(v)=v/2$ on even inputs and $T(v)=(3v+1)/2$ on odd
inputs, stopping at 1. The coordinate here is $n$
at the value $9n-1$, $n\ge1$. It is independent of the old landing
index $k$ in $27k+20$. Digits record the parities of successive
shortcut inputs. A prefix has **balance** equal to its odd count
minus its even count. Start the balance at zero.

A record step stops the first time the balance is $+1$, or on
reaching 1. In the latter case give output zero. Otherwise the
endpoint is again $9m-1$ and the output is $m$. Write $P(n)=m$
and $P(0)=0$. Contracting portions of the trajectory can be arbitrarily
long. This clock includes the entire portion up to the next record.

## Why the clock is total

Before reaching 1 the shifted value $v+1$ is multiplied by $3/2$
at an odd step and by at most $3/5$ at an even step that does not
reach 1. Any prefix of nonpositive balance with $e$ even steps
therefore multiplies it by at most $(9/10)^e$. Thus from any
positive start a record or 1 occurs in $O(1+\log v)$ steps.
The same argument works for the first return to zero balance after
an initial negative excursion.

From any start, either 1 or a value $8\bmod9$ is reached in finite
time. In fact, if 1 is never reached, repeated records exist.
Consecutive odd inputs lead to residue 8 in two steps, since
$T^2v=(9v+5)/4$ there. Avoiding consecutive odd inputs bounds
the balance of every prefix by one, contradicting two records.
This also gives logarithmic time to enter these coordinates.

## An exact decomposition

Call $n$ canonical when $v_2(3n-1)$ is even. Write $v_2(3n-1)=2s+a$
with $a\in\{0,1\}$. The first $s$ copies of 01 are forced, since
each sends $v-2$ to $3(v-2)/4$ and $v-2=3(3n-1)$ at the start.
Here are all possibilities, with any visit to 1 ending the computation.

* **$a=0$.** One more odd input completes the record. The word
  $(01)^s1$ gives the exact rule
  $$
   2m-1=3^s\frac{3n-1}{4^s}. \tag{1}
  $$
  Indeed the value before the last step is
  $2+3^{s+1}(3n-1)/4^s$, and the odd step puts it at $9m-1$.
* **$a=1$.** The two digits after $(01)^s$ are 00, because the
  current value is divisible by four. Wait until balance first
  returns to zero after this pair. The last two steps must be 11,
  since the path reaches zero from below for the first time after
  visiting $-2$. Thus it ends at some $9p-1$. This **balanced reset**
  strictly decreases the coordinate, by the bound above. Restart
  at $p$ with the same objective of reaching balance $+1$.

Every $s$ occurs in the first case by taking
$3n-1\equiv 2^{2s}\pmod{2^{2s+1}}$, so a single record step can
consume arbitrarily many shortcut steps.

This gives the claimed endpoint property and a unique factorization
of every successful record path into zero or more balanced resets
followed by one canonical word. All proper prefixes of that word
have balance at most zero. We have a total map on the positive
integers with zero absorbing. Termination on all inputs is equivalent
to Collatz. A positive cycle produces an infinite bounded shortcut
trajectory, and a nontrivial shortcut cycle gives an infinite bounded
record trajectory and hence a positive record cycle.

## The complete range and the smallest predecessor

For a proposed positive output $m$, factor $2m-1=3^s u$ with $3\nmid u$.
Then
$$
 m\in\mathrm{im}(P)\quad\Longleftrightarrow\quad u\equiv2\pmod3.
$$
If so, the unique smallest predecessor is
$$
 n_*=(1+4^s u)/3.
$$
Indeed (1) forces these formulas because $3n-1$ is coprime to 3.
Conversely $u$ is odd, so the displayed $n_*$ is canonical and
satisfies (1). Every other predecessor reaches $9n_*-1$ by one
or more balanced resets. Thus $(01)^s1$ is a common terminal suffix
of **every** record path with output $m$. The canonical inputs map
bijectively onto the whole positive range.

## Sharp contraction and two exact growth laws

The only increasing record steps are
$$
 A(n)=3n/2\quad(2\mid n),\qquad
 B(n)=(9n+1)/8\quad(n\equiv7\pmod8).
$$
Their words are 1 and 011 and their images are disjoint, respectively
$3\mathbb N_{>0}$ and $9\mathbb N_0+8$. In particular
$B(n)+1=9(n+1)/8$. These are the cases $s=0,1$ of (1).

All other record steps satisfy
$$
 32P(n)\le27n+9,\qquad 7P(n)\le6n. \tag{2}
$$
Each positive balanced reset $n\to p$ separately satisfies
$$
 16p\le9n+3,\qquad 5p\le3n. \tag{3}
$$
Here are the estimates. All inputs are units modulo 3. On a
successful record or balanced reset, every even input is at least
10. The smaller possibilities 2, 4, 8 could not be followed by an
odd input before termination. Hence even steps multiply the
shifted value by at most $6/11$. A balanced reset with at least
three even steps has ratio at most $(9/11)^3<9/16$. With two,
the only reset word is 0011 giving $p=(9n+3)/16$. A record with
at least three even steps has ratio at most
$(3/2)(9/11)^3<27/32$. With exactly two, the words 01011 and
00111 give $(27n+7)/32$ and $(27n+9)/32$. With fewer, the record
is A or B. The second inequalities in (2) and (3) follow by
integrality for the small cases $n<21$ and $n<5$, respectively,
excluding $n=1$ which terminates and even $n$ which take A.
Both constants in (2) are attained at $21\to18$ by 00111.
Both in (3) are attained at $5\to3$ by 0011. The affine equalities
persist on the corresponding progressions modulo 32 and 16.

## An induced map with no growth at reset steps

Put $C(0)=0$. Write $C(n)$ for the canonical input just before (1),
or zero if
the balanced resets encounter termination. As a function on $n$
it is obtained by repeating the second case of the decomposition.
If $n$ is noncanonical then $C(n)\le3n/5$. On canonical inputs
iterate $U(n)=C(P(n))$, again absorbing at zero. This samples
actual trajectories, so the convergence and cycle equivalences
persist. Any canonical step whose output needs even one balanced
reset has ratio at most $(3/5)(3/2)=9/10$. In fact all decreasing
steps of $U$ satisfy the two sharp bounds
$$
 32U(n)\le27n+7,\qquad 7U(n)\le6n.
$$
For a canonical record already decreasing, (1) and the two-even
calculation above give the first bound, and (2) the second. If B
precedes a reset, $B(n)/n\le8/7$, so $(3/5)(8/7)<27/32$ suffices.
If A precedes a reset, (3) gives $32U(n)\le27n+6$. Here the reset
input $3n/2$ is a positive odd multiple of 3, and hence is at least
21 if it admits a reset of length four. Indeed that word is 0011
and its input must be $5\bmod16$. In this case $n\ge14$, giving
$7U(n)\le6n$. For a longer reset the ratio is at most
$(3/2)(9/11)^3<27/32$. The affine bound is attained at $27\to23$,
the ratio bound at $14\to21\to12$.

Thus the **only** possible increases on this induced map are the
two formulas A and B with canonical successor. There is no charge
for the number of internal resets in this estimate. An arbitrarily
long stretch of A and B can still outweigh a subsequent decrease.
Also an infinite sequence of mixed growth steps has not been ruled
out. Repeating just A or just B forever is impossible by divisibility
of $n$ or $n+1$.

## The same phase step even across resets

Use base $b=4/3$ and $\alpha=\log_b 2$. Let $n_i$ be a positive
trajectory of $P$ or of $U$. Count the actual shortcut steps from
$9n_0-1$ through $9n_i-1$ and call the total $t_i$, with $J_i$
odd inputs. Both clocks have
$$
 2J_i-t_i=i.
$$
Every record has balance one and every intervening reset has balance
zero. In particular the multiplier of this entire path is
$3^{J_i}/2^{t_i}=2^i b^{-J_i}$. Let $v_t=T^t(9n_0-1)$.
The exact finite identity is
$$
 \log_b v_{t_i}=\log_b v_0+i\alpha-J_i+
 \frac1{\log b}\sum_{0\le t<t_i,\ v_t\text{ odd}}
              \log(1+1/(3v_t)). \tag{4}
$$

**Consequence for an escaping trajectory.** There is a single
$\xi>0$ such that, with $M_i=\min_{t\ge t_i}v_t$,
$$
 0\le \log_b(\xi\,2^i b^{-J_i})-\log_b v_{t_i}
   =O(M_i^{-1/40}).
$$
Indeed the states are distinct. By the
[uniform reciprocal tail estimate, §5](../orbit-code-separation/UNIFORM_ORBIT_SPARSITY.md)
the sum in (4) converges and its tail from $t_i$ has the indicated
bound. Take $\xi$ equal to $v_0$ times the infinite product.
Thus after a vanishing phase correction the trajectory is exactly
an irrational rotation modulo one. Arithmetic independence of
2 and 3 gives $\alpha\notin\mathbb Q$.

In particular the fractional parts of $\log_b n_i$ are uniformly
distributed on **every** escaping trajectory, even in arbitrary
windows of consecutive record indices whose lengths tend to infinity.
The same holds on every fixed arithmetic subsequence. For each
nonzero integer frequency the rotation gives a bounded geometric
sum uniformly in the starting index. The phase errors tend to zero
since $M_i\to\infty$, and changing $v_{t_i}$ to $n_i$ only shifts
the limiting phase by $-\log_b9$. Weyl's criterion proves the claim.
There is no assumption of independence of the resets. On a cycle
the correction cannot be summed over repeated laps. Instead one lap
of $a$ records has odd count strictly above $a\alpha$ by (4).

## Exact period under both new clocks

For a nontrivial positive shortcut cycle let $p$ be its **least**
period and $q$ its number of odd inputs in one lap. It induces
exactly one cycle for each of $P$ and $U$, in both cases of least
period
$$
 r=2q-p>0.
$$
Every positive cycle of either map occurs in this way.
This correspondence is unconditional.

Extend the shortcut cycle in both directions. Give its positions
integer heights whose consecutive differences are $+1$ on odd inputs
and $-1$ on even inputs. The height change on each lap is $r$.
Repeating the finite record search on the cycle proves unbounded
future heights, so $r>0$. Thus heights tend to $-\infty$ in the
past. The strict records relative to the entire past are exactly
the first times each integer level is reached. Translation by $p$
carries the first visit to level $i$ to the first visit to $i+r$.
There are exactly $r$ records per lap.

Start a $P$ trajectory at any point of this cycle in residue 8
modulo 9, which exists by the entrance argument above. After the
running maximum exceeds the highest earlier height, the records
from that start are exactly the strict records of the two-sided
cycle. They belong to residue 8 and form one $P$ cycle. All $r$
positions in one lap are distinct by minimality of $p$. Conversely
a positive $P$ cycle yields a shortcut cycle by concatenating its
actual segments, and the same argument identifies its record
positions. This proves the assertion for $P$.

For $U$ use $P(C(n))=P(n)$, since $C$ removes balanced prefixes.
Thus $U\circ C=C\circ P$ and $P\circ U=P\circ P$. On a $P$ cycle,
$C$ is injective because $P$ is injective there. On a $U$ cycle,
$P$ is injective because $C\circ P=U$ is injective there. The two
correspondences have compositions equal to a one-step shift around
the respective cycles, proving uniqueness and preservation of
least periods.

**Recovering the original period from $r$.** For this refinement
assume the odd shortcut inputs on the cycle are all at least
$3\cdot2^{69}$. This follows for a hypothetical nontrivial cycle
from [Barina's published verification below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0),
used here as an external computation. The cycle inputs are distinct
in one lap and are units modulo 3. Indeed any odd step enters
the units, which remain units thereafter. Applying
[the uniform correction estimate, Theorem 6](../survivor-constraints-2026-12-12/SHORTEST.md)
to (4) on one lap gives
$$
 0< q-r\alpha < \frac{21}{100\log(4/3)}<1.
$$
Consequently
$$
 q=\lceil r\log_{4/3}2\rceil,\qquad
 p=2\lceil r\log_{4/3}2\rceil-r.
$$
This gives no upper bound on $r$.

## Arbitrary finite growth words

Every finite string of A and B occurs in both clocks from
arbitrarily large inputs. In fact if the string has $a$ letters A
and $b$ letters B, its starting values form a single binary class
modulo $2^{a+3b}$ for $P$. To prepend A, write $n=2t$ so the new
value is $3t$. To prepend B, write $n=8t+7$ so the new value is
$9t+8$. Each new value ranges bijectively modulo every power of
two as $t$ runs over the residues. This proves the assertion by
backward induction. To ensure the last output is canonical as well,
append one more A before constructing the class. Then $U$ follows
the prescribed word too. Thus there is no finite bound on the
number of switches in a growth segment. The resulting starts can
depend on the entire word.

## An exact real formulation for perpetual growth

The remaining possibility of infinitely many consecutive A and B
steps admits an exact real test. Consider the real domain
$$
 \mathcal I_A=\bigcup_{q\ge1}(2q,2q+2/3),\qquad
 \mathcal I_B=\bigcup_{q\ge0}(8q+7+1/9,8q+8).
$$
Here $q$ is integral. Multiply by $3/2$ on $\mathcal I_A$ and
$9/8$ on $\mathcal I_B$, stopping outside their union.
An infinite integer path of A and B from $n$ exists **if and only
if** this real rule has an infinite path from some $z\in(n,n+1)$.
For each $n$ at most one such real seed exists.

In one direction, taking integer parts gives A and B exactly.
In the other, write the successive integer operations as
$n_{i+1}=a_i n_i+c_i$. For A one has $c_i=0$ and for B one has
$c_i=a_i-1$. Put
$$
 h_i=\sum_{j\ge i}\frac{c_j}{a_i\cdots a_j}.
$$
The analogous sum with $a_j-1$ in the numerator telescopes to one.
Each tail must contain both letters by the divisibility observation
above, so $0<h_i<1$. Since $h_{i+1}=a_i h_i-c_i$, the values
$z_i=n_i+h_i$ satisfy the real rule, including the two interval
guards. Any two seeds over the same integer must follow the same
integer path, so their distance grows by at least $9/8$ at every
step while remaining below one. This proves uniqueness.

This last test concerns uninterrupted growth. The contraction bounds
and rigid phase in (4) also handle paths with resets, but the phase
alone does not decide whether $J_i$ grows fast enough to force descent.

Run `python3 -B check_record.py` for exact finite checks and examples.

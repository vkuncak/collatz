# Which parts of a carry may we forget?

[Chapter 69](../lean/book/Chapter69.html) · [Guide](../guide/binary_transducers.md) ·
[Shared circuit](sequential_circuits.md) ·
[Experiments](../research_directions/binary-transducers-2026-12-16/abstraction.py)

[Bouajjani, Habermehl and Vojnar, Abstract Regular Model Checking,
CAV 2004](https://doi.org/10.1007/978-3-540-27813-9_29)
([HAL record](https://hal.science/hal-00159512v1)) collapse automaton
states and refine after spurious counterexamples. Their §4.1 uses
intersections with regular predicate languages. Theorem 1 explains
why including the languages of **all states** of a bad-word monitor
can preserve disjointness. Their §5 compares forward languages up to
a length $n$ ($\mathrm{FL}_n$). Here the decision problem itself lets
us calculate a stable equivalence in closed form. We do not assume
that arbitrary collapses at finite depth give exact answers.

Use the multiplication component of [Chapter 64](binary_transducers.md)
with $q=3^h$. Its inputs act on the carry $0\le c<q$. A length-$n$
word with low-first value $v$ sends it to
$$
                F_{n,v}(c)=\left\lfloor\frac{c+qv}{2^n}\right\rfloor.
$$
Observe $P$ of the **resulting carry** after an arbitrary word, possibly
empty. We have removed the original bit output. When we require that
output the conclusions can be quite different.

## A threshold and a shortest counterexample

Take $P(c)=[c\ge a]$, $0<a<q$. At length $n$ there is exactly one
nonconstant test on the old carry. Its cut (the first carry on the
upper side) and the word producing it are
$$
          t_n=2^n a\bmod q,\qquad v_n=\lfloor2^n a/q\rfloor .
$$
This is just $c\ge2^n a-qv$.
[Lean](../lean/Collatz/StreamThreshold.lean) proves the corresponding
separation criterion and constructs the word. If $j=\nu_3(a)$, the
period is $p=2\cdot3^{h-j-1}$, since two generates the units modulo
every positive power of three. See `Extremal.order` and
[the constructive lift](../lean/Collatz/StreamRotation.lean).

**Corollary [NoLean].** The number of $\mathrm{FL}_n$ classes is
$1+\min(n+1,p)$. Each new cut separates one interval. Hence the last
required length can be **exponential in the trit count**. We can
skip the individual rounds. Mark exactly the cuts of level $j$.

For adjacent carries $t-1,t$, a separating word exists iff $t$ has
level $j$. Start at $t$ and repeat the following operation until
reaching $a$. Emit $b=t\bmod2$, then replace $t$ by $(t+qb)/2$.
Each step undoes one doubling modulo $q$, so the first hit gives
the shortest length. The emitted bits are already in input order.
For $q=9,a=1$, separating carries 4 and 5 takes five bits, 11000.
The two final carries are 0 and 1. No shorter word distinguishes
them. A counterexample of exponential length can thus be generated
with only $O(h)$ bits of working memory.

## All exact quotients

**Theorem 1.** Let $P$ take values in any set. Mark level $j$ when
there is at least one $0<a<q$ with $\nu_3(a)=j$ and $P(a-1)\ne P(a)$.
Then $x\le y$ can be distinguished by some word exactly when there
is a cut $x<t\le y$ of a marked level.

If the answers differ, a change $a$ occurs between the two final
carries. Pull the cut back to $t=2^n a\bmod q$. This preserves the
level. Conversely, if $t$ has the level of some change $a$, choose
$n$ with $2^n a\equiv t\bmod q$ and $2^n\ge q$. By using $v_n$ above,
the final carries are **exactly** $a-1,a$. Choosing a sufficiently
long word is important when several changes might otherwise cancel.
[Lean](../lean/Collatz/StreamLevels.lean) proves the equivalence
(`Cuts.classify`).

**Theorem 2 [NoLean].** For marked set $J\subseteq\{0,\ldots,h-1\}$
the smallest exact observer has
$$
                  1+\sum_{j\in J}2\cdot3^{h-j-1}
$$
states. Moreover, the deterministic input action has exactly $2^h$
transition congruences. They form a Boolean lattice, with more marked
levels corresponding to finer partitions.

Indeed mark **every cut** of a marked level. There are
$2\cdot3^{h-j-1}$ such cuts at level $j$. The intervals between
them are exactly the equivalence classes from Theorem 1, and every
carry is reachable from any initial carry. To see that this accounts
for every stable equivalence, label each state by its equivalence
class and apply Theorem 1. Stability means the current class predicts
all future classes. Conversely choose any set of levels and toggle
a Boolean label precisely at their cuts. Its exact observer realizes
the desired partition. These statements concern deterministic
transition congruences within **one** component.

| Observation at $q=27$ | Levels | Exact size |
|---|---|---:|
| At least 9 | 2 | 3 |
| At least 3 | 1 | 7 |
| At least 1 | 0 | 19 |
| Leading two trits | 1, 2 | 9 |
| Remainder modulo 3 | 0, 1, 2 | 27 |
| Parity | 0, 1, 2 | 27 |

### A practical circuit abstraction

If all changes are divisible by $3^j$, the observation only uses the
leading $h-j$ trits. Just drop the lower $j$. This is a homomorphism,
by `Cuts.truncate` in Lean:
$$
 \lfloor F_{n,v}(c)/3^j\rfloor
   = \left\lfloor
       \frac{\lfloor c/3^j\rfloor+3^{h-j}v}{2^n}\right\rfloor .
$$
For nonconstant $P$ choose the largest such $j$, namely $\min J$.
The $3^{h-j}$ states of the smaller multiplier are fewer than
$3/2$ times the exact minimum, hence cost at most **one additional
register bit** in a dense binary code. The projection reduces the
transition arithmetic too. The final operation of evaluating an
arbitrary $P$ has its own cost. For a single threshold it is just
a comparison. The projection commutes with every input and therefore
remains valid on repeated compositions. It cannot be used blindly
while the multiplier is changing. Also, preserving even the very next
output on bit zero requires carry parity, so every cut matters if
the bit stream itself is required.

## Two actions on the same states

**Theorem 3 [NoLean].** Including the empty word, the transformations of
the $q=3^h>1$ carries induced by input words have cardinality
$$
              q+\frac{q^2-1}{2}+(q-2).
$$
The terms count transformations of ranks one, two, and at least
three. Here rank means the number of distinct images.

* A long enough word can reset the entire bank to any one target $s$.
  For $L=2^n\ge2q$ take $v=\lceil Ls/q\rceil$. Then all $c+qv$
  lie between $Ls$ and $L(s+1)-1$.
* A map of rank two jumps from $a-1$ to $a$ at a single cut $t$.
  We need exactly $\nu_3(t)=\nu_3(a)$. Necessity is the threshold
  calculation, and sufficiency is the long-word construction above.
  Thus the count is $\sum_{i=0}^{h-1}(2\cdot3^i)^2=(q^2-1)/2$.
* At rank at least three, the distance between successive jumps
  determines $L$. A jump position determines $v$ since $q$ is odd.
  The $q-1$ possible jumps are distributed according to their residue
  classes modulo $L$. The number of words with at least two jumps is
  $\min(L,\max(0,q-1-L))$. Summing over powers of two gives $q-2$.
  Indeed for the largest power $D<q$, the shorter lengths contribute
  $D-1$ and the last contributes $q-1-D$.

**Prescribe the output instead.** Each output bit forces one input
bit given the current carry. If the output word has value $w$ the
new carry is $2^{-n}(c-w)\bmod q$. This is a permutation. Conversely
every affine map with unit slope occurs. Choose $n$ large enough with
the desired power of two, then choose $0\le w<2^n$ for the translation.
So this action is the full affine group of size $2q^2/3$. Both actions
are trivial for $q=1$. They also project to smaller components in two
different ways. Prescribed inputs discard low trits, as above. Prescribed
outputs reduce modulo a smaller power of three, discarding high trits.
The [experiment](../research_directions/binary-transducers-2026-12-16/abstraction.py)
enumerates both transformation sets directly through $q=81$.

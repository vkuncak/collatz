# A first return can cost more than every fixed power

[Chapter 65](../lean/book/Chapter65.html) · [Guide](../guide/binary_transducers.md) ·
[Fixed powers](binary_transducers.md) ·
[Project record](../research_directions/binary-transducers-2026-12-16/README.md)

Here $T$ is the exact shortcut, $S=20+27\mathbb N$ and $F(j)$ is
the index of the first **positive-time** return of $27j+20$ to $S$,
with zero at a terminal landing. It is the original index map
[§4, S40–S42](../guide/parts/04_sufficient_set.md), even when we
restrict its inputs to $j\equiv83\bmod128$. The further accelerated
map on the retained states has different semantics. Nothing below
assumes or proves convergence.

## A regular input family with a nonregular test

In conventional written order let $j_n$ have binary expansion
$(10)^n1010011$. These are indices. The actual integer at which
the shortcut starts is $27j_n+20$. Then
$$
                 4F(j_n)+3=3\cdot9^n .
$$
Indeed $j_n=128m_n+83$ with $3m_n+2=2^{2n+1}$.
The seven-step prefix in the proof of S40 reaches $27(3m_n+2)-1$
without an earlier mark. During the next $2n+1$ rises every factor
two in $3m_n+2$ is traded for a three. The residue is 26 throughout.
Since $3^{2n+1}\equiv3\bmod4$, two falls give the first return
through residue 13. The time is $2n+10$ and the rise count is $2n+2$.
At $n=0$ the answer is the actual section index zero.

**Theorem 2.** No finite input automaton can even decide whether the
canonical binary output has even length on this family with $n\ge1$.
This holds in either digit order.

Appending two ones to $F(j_n)$ preserves the parity of the length and
gives $3\cdot 9^n$. More generally, for $x>0$ and odd $a>1$ the lengths
of $xa^n$ modulo two are never eventually periodic. Suppose they have
period $p>0$ eventually. Multiplication by $a^p$ always increases length
by $\lfloor\log_2(a^p)\rfloor$ or one more. The increase must be even,
so a fixed integer $j$ works at every sufficiently late date.
Along an arithmetic progression of difference $p$, multiplication by
$a^p$ and multiplication by $2^j$ from a common start give the same
lengths forever. Impossible, since the two distinct bases eventually
give a ratio at least two. The Lean proof uses only natural numbers.

A finite reader on the repeated input block must give eventually
periodic answers, including when it processes a fixed suffix at the end.
A finite transducer producing the correct output on these inputs
would give such a reader by tracking the parity of the number of output
digits. For a nondeterministic machine take the set of possible pairs
of state and parity, including input-free paths, and test the accepting
pairs with any final output included. Every promised input must have
an accepting path and all such paths must give its canonical output.

### How complicated is this one-bit sequence?

The observation has exactly $2l$ distinct contiguous factors of length
$l\ge1$. Here is a written proof. Write $\alpha=\log_2 9$ and
$\beta=\log_2 3$. Length parity is $1+\lfloor\beta+n\alpha\rfloor$
modulo two. Rotation by $\alpha$ on the circle of circumference 2
is irrational. The $l$ observations have $2l$ distinct partition
boundaries, at $-i\alpha$ and $1-i\alpha$ for $0\le i<l$.
The half-open arcs give at most $2l$ words and the orbit visits
every open arc. Translation by one supplies the complementary word.
Taking adjacent differences modulo two gives the parity of increments
3 or 4, which determines those increments. This difference sequence
is aperiodic, since its mean increment is irrational. By the
[one-sided Morse–Hedlund theorem](../lean/book/statements.html)
it has at least $l$ factors of length $l-1$ for $l>1$. Each has
two complementary lifts. Both single letters occur. The sequence
therefore has low linear factor complexity despite its infinite
state requirement.

## A stronger obstruction in arbitrary integer bases

**Theorem 3.** Take any ordinary integer input and output bases
$A,B\ge2$. There is no one-way finite-state transducer computing $F$,
even with nondeterminism, asynchronous labels, and correctness required
only on indices $83\bmod128$. Both tapes run low digit first, or both
run high digit first. Digits are canonical with a fixed convention for
zero. This also excludes a synchronous finite automaton recognizing the
graph with ordinary padding, since the padding can be removed by a
finite transducer.

The formula above works on entire progressions:
$$
        F(j_n+1024\cdot4^n t)=F(j_n)+9^{n+1}t,\qquad t\ge0.
$$
Indeed the factor $2^{2n+1}$ now has odd cofactor $1+12t$, preserving
the parity of both finishing steps. Consecutive slopes have ratio
$9/4$. No positive power of this ratio is an integer.

**The cut argument.** Reverse both tapes and paths if necessary.
Split transitions into edges consuming at most one input digit.
If there are $N$ states after splitting, fix a cut after $M$ input
digits. The amount of output written before the cut is bounded by
some $L$ independent of the unread input. A loop consuming no input
on a successful path cannot emit digits, because duplicating it
would change the answer. Delete such loops to bound the lengths
of all stretches between consumed digits.

For one fixed positive unread high part $u$, all successful runs
through the same state at this cut have the same output suffix.
We can swap their suffix paths without changing either input, and
the result on each promised input is unique. Thus at most $N$
different suffix values suffice for that $u$, allowing an independent
choice of output length $l\le L$ at the cut on each run.

Take $n=0,\ldots,N$ at the common spacing $D=1024\cdot4^N$.
The increments $q_n=9^{n+1}4^{N-n}$ are pairwise distinct even
up to powers of $B$. Take $M$ large enough that all $j_n<A^M$.
Increase $L$ if needed until all $F(j_n)<B^L$. Use the common high
input $u=DB^{2L}$, so the answers are
$F(j_n)+q_n A^M B^{2L}$. Removing the already emitted $l$ low
digits and dividing once more by $B^L A^M$ with truncation gives
exactly $q_n B^{L-l}$. This yields $N+1$ different values from
a list of size at most $N$, a contradiction.

The same reasoning applies to any function with infinitely many
affine progressions whose positive slopes are pairwise different
modulo powers of the output base. Use a common input spacing for
each finite selection of progressions, shifting their origins forward
to make the output offsets nonnegative. In particular it applies to
the first return on actual section values by replacing $j$ by $27j+20$
and $F(j)$ by $27F(j)+20$ on these progressions. The proof does not
address rational-base encodings or machines with two independent
directions of travel.

## Lean scope

* [StreamLanding](../lean/Collatz/StreamLanding.lean) proves the output
  identity by the first-hit semantics. [StreamLength](../lean/Collatz/StreamLength.lean)
  proves the geometric-sequence result with integer inequalities.
* [StreamObserver](../lean/Collatz/StreamObserver.lean) separates every
  two copy counts by a common continuation and rules out a finite
  memory with an answer function depending on the remaining copy count.
* [StreamScales](../lean/Collatz/StreamScales.lean) proves the full
  progression identity and separates the rescaled multipliers.
  [StreamCut](../lean/Collatz/StreamCut.lean) proves the impossibility
  of a finite suffix-list bound for every pair of integer bases.
* The translations from word transducers to the two abstract models,
  the factor count and the extension to general affine progressions are
  written proofs. The arithmetic results concern a single jump of $F$.

## How much memory buys a bounded first return?

**Theorem 4 (written).** In binary with one input bit or none per
transition, reading low bits first, the minimum number of states to
compute one landing index on the promise of at most $H$ rises is
$\Theta(3^H)$. This holds both for all positive returning indices
and for inputs restricted to $83\bmod128$. It holds for deterministic
subsequential machines and even for nondeterministic asynchronous
transducers, with the promise interpreted as total and single-valued
on the specified inputs. We count all rises from the section input up
to, but excluding, the return point. Require an actual return to $S$.
The two exceptional exits are irrelevant to the order of growth.

### Upper bound

Before the return, the current value on unread high part $u$ is
$27\cdot3^h u+c$ with $0\le c<27\cdot3^h$, initially $h=0,c=20$.
Read a bit $b$, put $z=27\cdot3^h b+c$, replace $c$ by $T(z)$
and increment $h$ on odd $z$. The bound on $c$ follows as in
[Theorem 1](binary_transducers.md). After each such step the
section test is just $c\bmod27=20$. On the first hit, switch to
the multiplication machine $3^h u+(c-20)/27$. No earlier 1 could
occur on a returning input since 1 cycles with 2. If the input ends
before a return, continue with zero bits to compute a final output
from the current state. Equivalently precompute that first hit,
stopping also at 1 or on exceeding the budget. The initial state
at 20 requests a positive-time return. This gives at most
$28\sum_{h=0}^H3^h+O(1)$ states. Use the empty word for zero,
or reserve a separate terminal output for the zero case.

### A lower bound that survives guessing

Here is a more general binary argument. Suppose for each $h$ in a
finite set there is one full promised branch
$$
        f(a_h+2^{d_h}u)=b_h+3^h u\quad (u\ge0),\qquad
        0\le a_h<2^{d_h}.
$$
Then at least $\sum_h3^h$ states are necessary.

For each $h$ let $q=3^h$. Extend the prefix by $t$ bits with
$2^t>\max(q,b_h)$. As their value $v$ goes from zero to $2^t-1$,
$\lfloor(b_h+qv)/2^t\rfloor$ visits every $c=0,\ldots,q-1$.
Choose one such prefix for each $(h,c)$. Its answer on a remaining
high part $u>0$ is
$$
                  p_{h,c}+2^t(qu+c),\qquad 0\le p_{h,c}<2^t.
$$

Cut successful runs just after this prefix. A state reached in
this way has a set $U$ of accepted positive continuations. Every
continuation in $U$ works with every such incoming prefix path.
As in Theorem 3, its output suffix is unique for each $u\in U$.
If $U$ has at least two elements, take differences between two
answers. The slope of the suffix as a function of $u$ is $3^h/2^j$,
where $j=l-t$ and $l$ output digits have been emitted. This fixes
both $h$ and $j$ *for the state*, by unique factorization.

* For $j\le0$ a common suffix determines $qu+c$ by discarding
  $-j$ more digits. The state can serve just one carry.
* For $j>0$ the suffix determines $\lfloor(qu+c)/2^j\rfloor$.
  At most $2^j$ carries can share it, and all $u\in U$ belong to a
  single class modulo $2^j$, since $q$ is odd and suffix differences
  are integral.

Take a consecutive interval of $P$ positive continuations beyond any
singleton sets $U$, with $P$ divisible by every $2^j$ for positive
$j$ among the finitely many states. Each state can serve at most $P$
pairs of prefix and continuation. There are $P\sum_h3^h$ pairs.
This proves the bound, with no assumption of a uniform output delay.
The same proof gives the entire carry term of Theorem 1 even for
nondeterministic machines. For the ordinary clock, use complete
branches when $2h\le k$ and remove the forced low zero from the
answer on the last partial rise if $k=2h-1$. In the proof this adds
one to the output width $t$ at the cut on that branch.

### Full branches for the sufficient class

For every $r\ge0$ choose the odd $w$ in $1,\ldots,11$ with
$2^rw\equiv2\bmod3$ and $3^rw\equiv3\bmod4$. The two congruences
specify one class modulo 12. Put $a=128(2^r w-2)/3+83$, where the
division is exact. Then $0<a<2^{r+9}$ and
$$
          F(a+2^{r+9}t)=\frac{3^rw-3}{4}+3^{r+1}t.
$$
Indeed the odd cofactor becomes $w+12t$. The prefix takes seven
steps with one rise. Exactly $r$ further rises and two falls return
to the mark. Thus $h=r+1$ covers every count $1,\ldots,H$ and
the bound is at least $(3^{H+1}-3)/2$.

There is also a time version. On a promise of a return within $k$
shortcut steps the minimum is $\Theta(3^k)$, even on the sufficient
class. For the upper bound, at depth $d<k$ take only $h\le d$ in
the initial phase and sum the geometric bound over $d$. Share the
carry components after the hit. For the lower bound use $r=k-9$
for $k\ge9$. A small fraction of all inputs can force a large
machine. These counts do not assert that the minimal machine must
be stored explicitly.

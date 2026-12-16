# Binary words found by working backwards from 1

[Chapter 78](../lean/book/Chapter78.html) · [Guide](../guide/binary_transducers.md) ·
[Program](../research_directions/binary-transducers-2026-12-16/backward.py)

## What converges to what?

Take all binary representations of each value, with any number
of leading zeros. For $5$, for example, include $101,0101,00101$
and so on. In the machines the bits arrive **least significant
first**, so the arbitrary padding arrives last. No register width
or cap on the number of digits is part of the language. The
dynamics use the exact shortcut $T$ with no modular overflow.

Identify a set of values with its padded language. Put
$$
 E_n=\{x:T^n(x)=1\},\quad B_n=\{x:\exists t\le n,\ T^t(x)=1\},
 \quad P(S)=T^{-1}S .
$$
Then $E_0=B_0=\{1\}$ and
$$
 E_{n+1}=P(E_n),\quad B_1=\{1,2\},\quad B_{n+2}=P(B_{n+1}).
$$
Indeed $1\to2\to1$, so $E_n$ and $E_{n+1}$ are disjoint,
$E_n\subset E_{n+2}$, and
$$
 B_{n+1}=E_n\sqcup E_{n+1}=\{x:T^n(x)\in\{1,2\}\}.
$$
The **union** is the same under either clock convention. It is
$0^*1(0|1)^*$ if and only if Collatz holds. The exact levels
themselves do not have a pointwise limit, as the example 1 shows.
The cumulative languages increase strictly and converge pointwise
to their union. At time $n$ their maximum value is $2^n$ since
$x\le 2^t T^t(x)$ for each $t$, and $2^n$ first reaches 1 at $n$.

Write $g_n$ for the least missing positive integer in $B_n$.
Then $g_n\le g_{n+1}\le 2g_n$ and Collatz is equivalent to
$g_n\to\infty$. The upper bound follows from $2x\in B_{n+1}$
exactly when $x\in B_n$. For the equivalence take the largest
first arrival time in each finite initial interval. This explains
why a count of all the values found does not suffice.

## An exact update of the minimal graph

For a set $S$, after reading $d$ bits of low value $x$, keep just
the question about the unread part
$$
             S_{d,x}=\{q\ge0:x+2^dq\in S\}.
$$
These are the residuals. Accept at end of input if $0$ belongs
to the current residual. On bit $b$ move to
$C_b(S)=\{q:2q+b\in S\}$. Two residuals agree exactly when no
suffix distinguishes them. Indeed every $q$ has a finite binary
encoding, and $q=0$ can already be tested by the empty suffix.
This is the usual Myhill–Nerode argument. Each distinct residual
is one state of the minimal complete deterministic automaton.

On a finite set two terminal states suffice, one for the empty
set and one for $\{0\}$. Their outgoing 0 edges are loops.
All other edges between nonterminal states strictly decrease
the largest integer in the set. Two states with the same ordered
pair of children are equal since the children specify the even
and the odd members. The program therefore stores just one node
per pair, including the two preinstalled terminal pairs.

To work backwards once, put $D_c(S)=\{q:3q+c\in S\}$. Then
$$
 C_0(P(S))=S,\qquad C_1(P(S))=D_2(S).
$$
For $b\in\{0,1\}$ put $z=3b+c$. We have
$$
 C_b(D_c(S))=D_{\lfloor z/2\rfloor}(C_{z\bmod 2}(S)).
$$
This uses only $c\in\{0,1,2\}$, as follows from $z\le5$.
It is a three-carry calculation on **states**. With $m$ old
states there are at most $3m$ pairs to process, plus the new
root. The whole old automaton survives via the 0 edge of this
root. No state is split or removed. This also holds at the
special step $B_0\to B_1$. In each sequence every root is
genuinely new since the maximum increases. All recursive calls
supply a child of a reachable node. Memoizing across successive
levels thus costs at most three transformations per state of
the **last** graph over the whole run. This counts graph
operations, ignoring dictionary and integer arithmetic costs.

## Computing observables on the graph

For a state with even and odd children $L,R$, the cardinality
is $|L|+|R|$. This counts **integers**. The number of words is
infinite as soon as there is one integer. If $a(S)$ is the
least missing nonnegative integer, then
$$
 a(S)=\min(2a(L),\,2a(R)+1).
$$
For the least missing **positive** integer use the positive
version in the left child only. The two terminal states give
base values directly. In particular one can ask which finite
initial intervals are included without first enumerating the
members. Equivalently, use the odd edge at the root to get
$$
 g_{n+1}=\min(2g_n,\ 2\min\{q\ge0:3q+2\notin B_n\}+1)
 \qquad(n\ge1).
$$

## Measured growth [NoLean]

The two columns headed states count **all** reachable states
including the two terminals. The final column refers to $B_n$.

| $n$ | Size of $E_n$ | Exact states | Size of $B_n$ | Cumulative states | First gap |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 3 | 1 | 3 | 2 |
| 1 | 1 | 4 | 2 | 4 | 3 |
| 4 | 4 | 9 | 6 | 9 | 3 |
| 8 | 14 | 19 | 24 | 20 | 7 |
| 16 | 157 | 75 | 274 | 76 | 27 |
| 24 | 1,534 | 346 | 2,688 | 376 | 27 |
| 32 | 15,290 | 1,593 | 26,762 | 1,808 | 27 |
| 40 | 152,589 | 7,221 | 267,024 | 8,332 | 27 |
| 48 | 1,524,013 | 33,143 | 2,667,068 | 38,936 | 27 |
| 56 | 15,223,274 | 153,518 | 26,640,717 | 182,166 | 27 |
| 64 | 152,069,925 | 719,019 | 266,121,949 | 861,962 | 27 |
| 69 | 640,830,355 | 1,896,178 | 1,121,453,540 | 2,288,862 | 27 |
| 70 | 854,438,881 | 2,301,445 | 1,495,269,236 | 2,780,784 | 54 |
| 71 | 1,139,254,016 | 2,795,667 | 1,993,692,897 | 3,381,559 | 73 |

At 64 steps the largest single layer is at depth 21 in both
machines, with 102,820 and 144,772 states respectively. With
the layer supplied for free, these take 17 and 18 bits of
state. An ordinary complete machine needs 20 bits in both cases.
These storage figures allow arbitrary transition logic.

The [program](../research_directions/binary-transducers-2026-12-16/backward.py)
checks against explicit residual sets through 32. A second
method checks $|E_{63}|$ and $|E_{64}|$. The number of $t$-step
predecessors of $y$ depends only on $y\bmod3^t$ by the two
inverse branches. Use a table for the last twelve inverse steps
and visit the remaining tree directly. The check of $|B_{64}|$
then uses the disjoint sum.

## Literature and formal scope

[Stérin, Theorem 1](https://arxiv.org/abs/1907.00775)
studies ancestors of a fixed target under a budget on **odd**
steps, allowing any number of halvings. That already gives
infinite sets of values at individual levels. Definition 29
and Lemma 30 select one representation per ancestor, which may
have leading zeros. Here we include all paddings. We keep total
shortcut time as the first parameter to study how the finite
levels fit together.

[StreamBasin](../lean/Collatz/StreamBasin.lean) and
[StreamPadded](../lean/Collatz/StreamPadded.lean) verify the two
recurrences, the union criterion and the strict growth of the
finite levels. [StreamLanguages](../lean/Collatz/StreamLanguages.lean)
through [StreamTrim](../lean/Collatz/StreamTrim.lean) prove the
minimality criterion, three-carry update, preservation of old
states and finite support bounds. [StreamFirstGap](../lean/Collatz/StreamFirstGap.lean)
proves the initial interval criterion and all the first gaps
displayed above, including the entire plateau from 16 to 69.
See the [receipt](../lean/stream_basin_verification.txt).
The Python implementation and large cardinalities are separate
computations.

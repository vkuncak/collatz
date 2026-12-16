# One search for a whole progression

[Chapter 88](../lean/book/Chapter88.html) · [Guide](../guide/binary_transducers.md) ·
[Core checks](../lean/stream_credit_verification.txt) ·
[Mathlib checks](../lean-mathlib/stream_credit_verification.txt)

## A meeting with extra time

Fix $d,c\ge0$. We ask whether some $0<V<X$ reaches $T^d(X)$
in $s\le d+c$ shortcut steps (`Credit.Meeting`). Equivalently,
we may ask about any earlier date $i\le d$ with $s\le i+c$.
Append the common tail. A positive answer eliminates $X$ as a
least counterexample by transferring convergence from $V$. No
claim about a drop by date $d$ is involved.

This is the event $V_{d,c}(X)>0$ in
[Weaver 207, §1](https://rstation.ai/problems/collatz/papers/207/v1).
Its Theorem 2 studies lists of visitors as $d$ varies along copies
of an escaping reference path. We fix **any** $d,c$ and vary the
integer start through a progression. There is no assumption on
orbits. We do not claim periodicity of the number of visitors.

For $h=h_d(x)$ odd steps on our path and $a=h_s(v)$ on a rival,
write $B(d,c,x)$ for the existence of $v\ge0$ and $s\le d+c$
reaching $T^d(x)$ with
$$
     3^a/2^s>3^h/2^d\quad\text{or}\quad
     (3^a/2^s=3^h/2^d\ \text{and}\ v<x).
$$
This is `Credit.byTime`. A strictly better multiplier can come
from a larger source. It takes a proof to pass from $B$ to an
actual smaller visitor.

## Changing clocks

**Theorem (core Lean).** Take any $r\ge0$ satisfying
$$
                   2^c<2\cdot3^r,\qquad 3^r<2^{c+1}.
$$
The test $B$ is unchanged if we **replace** $s\le d+c$ by
$a\le h+r$, or require both. The default
$r=\lfloor(c+1)\log_3 2\rfloor$ always works. The answer depends
only on $x$ modulo $P=2^d3^r$. If $2^c<3^r<2^{c+1}$ then $c$
and $c+1$ give the same test at every $d,x$.
In particular $3,4,5$ extra steps give identical answers. For
the first pair take $r=2$, and for the second take $r=3$.

Indeed, a path with too many rises can be shortened at the
beginning to leave $h+r$ rises and at most $d+c-1$ steps.
It still beats our path by the first inequality. A path with
at most $h+r$ rises taking more than $d+c$ steps cannot win by
the second. Increasing the start by $P$ adds $3^{h+r}$ to the
endpoint. The same change is effected on a rival with the capped
number of rises by adding $D=2^s3^{h+r-a}$ to its start. The
[inverse translation](multiplier_order.md) also works downwards.
At equal multiplier the increments agree, preserving ties.
See `Credit.clocks`, `period` and `plateau`.

## An exact instruction for every positive lift

**Theorem (Lean with Mathlib).** With the same two inequalities
on $r$, fix **any** $x\ge0$. The following are equivalent.

1. $B(d,c,x)$ holds.
2. Some $x+Pu$, $u\ge1$, admits a smaller positive visitor by
   the deadline.
3. Every such lift admits one.
4. There is a single pair $(s,v)$ passing the following checks
   (`Credit.Ticket`). We have $s\le d+c$, $a\le h+r$,
   $T^s(v)=T^d(x)$, the rival wins the multiplier comparison
   including the tie rule, and $v+D<x+P$.

The certificate gives an explicit function on **all** $u\ge1$,
$$
      0<v+Du<x+Pu,\qquad T^s(v+Du)=T^d(x+Pu).
$$
The win implies $D\le P$. The forward use of this instruction
needs only core Lean (`Ticket.run`). The test for actual visitors
therefore agrees with $B(d,c,X)$ whenever $X\ge P$. It is enough
to test $[1,P)$ and $[P,2P)$ to classify all positive starts.
The first interval is kept separate. The period need not be least.

**Why a single copy suffices.** The numerical input is
$$
             2^d3^r>2^s3^j
      \quad\Longrightarrow\quad d<3(2^d3^r-2^s3^j).
$$
After cancelling common factors, use $l<3(2^l-3^k)$
when $3^k<2^l$. For $l>2k$ the difference is at least
$2^{l-1}$. In the remaining range use the proved
[power gap](one_binary.md), $(3/2)^k<2^l-3^k$ for $k\ge2$,
with $(3/2)^k\ge k$. The proof (`Credit.margin`) includes
small exponents and the effect of restoring common factors.

At the first loss the prefix estimate of [Chapter 25](one_binary.md)
gives $3v\le3x+d$ for the capped winner. If $P>D$, the saving
$P-D$ exceeds $d/3$. At equality $v<x$ already. If there was an
earlier ordinary loss, extend its instruction along the common
tail. Each additional step doubles both increments. This proves
issuance (`Credit.issue`).

Conversely, suppose $B$ fails. A smaller visitor at the first
lift with too many rises would prove $B$ there, hence also at
the base. Translate any remaining visitor back to $v$ at the
base. We have $x\le v+s/3$ by the [inverse estimate](target_shifts.md)
since $x$ maximizes the multiplier. To be smaller on the first
lift without winning at the base would require $D>P$.
But then $D-P>s/3$, a contradiction (`Credit.no_first`).
Apply the argument at the preceding copy to reach every lift.
See [the unconditional theorems](../lean-mathlib/CollatzAnalysis/StreamCreditExact.lean).

## A verified search

**Theorem (Lean).** For any Boolean predicate $p$ on time and
source, `Credit.inspect p n 0 y` succeeds exactly when
$$
          \exists v\,\exists s\le n,\quad T^s(v)=y,\quad p(s,v).
$$
It searches the root, the subtree at $2y$ and, for $y\equiv2$
modulo three, the subtree at $(2y-1)/3$. The search short-circuits
and can still take exponential time in the deadline. For inverse
reachability one can test a prescribed source or a set of sources.
For the progression program (`Credit.emit`), use the instruction
checks above on the tree at $T^d(x)$ to depth $d+c$. The answer
is `none` exactly when **every** positive lift lacks such a meeting.
A returned pair is checked independently of search order.
See `found`, `missed`, `inverse`, `checked` and `decide_all`.
This separates three tasks that can have very different costs. They are
finding a witness, checking it, and describing the accepted set.

## Six steps really can be necessary

**Example (Lean with Mathlib).** For $u\ge0$ write
$$
         X=1275+1296u,\qquad V=1007+1024u .
$$
The search `emit 4 6 4 1275` returns $(10,1007)$.
Here $0<V<X$ and
$$
                 T^{10}(V)=2153+2187u=T^4(X).
$$
No smaller start reaches the fourth height within nine steps,
and none reaches the third height within nine. Thus neither the
date four nor the extra allowance six can individually be reduced.
The two exclusions follow by small inverse searches at $1275$
with periods $432$ and $648$, both dividing $1296$.
Nor can any smaller start ever reach $X$ itself. Since $3\mid X$,
its only ancestors are successive doublings. See `six_program`,
`six_values`, `six_first` and `no_direct`.

**Open question.** How many starts can this method eliminate
when both the date and the allowance grow? The isolation bound
of [Chapter 86](isolated_starts.md) allows no extra time in
its time test.

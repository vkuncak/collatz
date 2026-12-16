# Is the union regular?

[Chapter 80](../lean/book/Chapter80.html) concerns the union over
all dates of the [padded backwards languages](backward_languages.md).
The minimal machines for finite deadlines grow
[exponentially](backward_states.md). The union has either **two**
states or **infinitely many** distinguishable prefixes.

## A dichotomy for the limit

Write $S(x)$ for the question whether $x$ ever reaches 1, including
time zero. Read the binary digits from low to high, allowing any
number of additional zero bits at the high end. The following
statements are equivalent.

1. Every positive input reaches 1 under the shortcut $T$.
2. Some finite automaton recognizes $S$.
3. A two-state machine suffices. The machine accepts just when it
   has seen a 1.

The empty word and the bit 1 require different answers. For every
$n$, the existence of a deterministic machine with at most $n$
states is equivalent to (1) and $n\ge2$ together
(`Basin.union_regular`, `Basin.least`). Regularity is independent
of the choice of input direction by closure under reversal. The
proof in Lean uses the low end first.

**Open question.** Is this language regular? No finite stage
establishes (2). The finite machines retain the effect of a deadline
that does not occur in this question.

## Two bases from one kernel

Consider any question $S$ on natural numbers satisfying
$S(Tx)=S(x)$. The question above has this property since the
target returns to itself. Let $K_b(S)$ denote its base-$b$
kernel, all the questions $q\mapsto S(x+b^d q)$ for
$0\le x<b^d$. Then
$$
 K_2(S)=\{S\}\cup
 \{q\mapsto S(c+3^h q):h\ge1,\ 0<c<3^h,\ 3\nmid c\}.
$$
Indeed, take $d$ steps on a prefix. Its rise count $h$ and endpoint
$c$ give exactly this expression. Conversely every such pair occurs
already at depth $4h$ (`Basin.Invariant.kernel`).

Take $g(q)=S(3q+1)$. Its entire binary kernel is included in
$K_2(S)$ since $g$ belongs and binary prefixes can be concatenated.
So is its **ternary** kernel. The constants $3x+1$ are units even
when $x$ is a multiple of three (`Basin.Invariant.both`).
This restriction to one class avoids an unjustified assumption
about $S$ on multiples of three.

## The two-base theorem

We verify in core Lean that a yes/no sequence with finite binary
and ternary kernels is ultimately periodic (`TwoBases.cobham`).
This case of [Cobham's theorem](https://doi.org/10.1007/BF01746527)
uses the local periods in [Krebs](https://arxiv.org/abs/1801.06704).
We use three consecutive positions and one common multiple.

* Color $x$ by the values at $x,x+1,x+2$ of all the questions
  in the two finite kernels of $g$. If $x$ and $i$ agree in color,
  then $g(Bx+w)=g(Bi+w)$ for every power $B$ of either base and
  $0\le w<3B$. Divide $w$ by $B$ to see this.
* Every sufficiently late $x$ has two representatives $i<j$ of
  its color with $j\le M$ and $(j-i)\mid M$ for one fixed $M>0$.
  Discard the colors that occur only once and choose $M$ large
  enough and divisible by each chosen difference.
* Find powers $A>B$ from the two bases with $M(A-B)\le B$.
  For $2^{e_i}\le3^i<2^{e_i+1}$, two indices have the same
  integer part of $M3^i/2^{e_i}$. Their index and exponent
  differences give the two powers. They are distinct by parity.
* Put $e=A-B$, $p=(j-i)e$, $P=Me$. For $B\le w<3B-p$,
  $$g(Bx+w)=g(Bi+w)=g(Ai+w-ie)=g(Aj+w-ie)
        =g(Bj+w+p)=g(Bx+w+p).$$
  The offset $w-ie$ is nonnegative. Starting with $B\le w<2B$,
  repeat the equality $P/p$ times to get the common period $P$.
  Every sufficiently large integer is covered by such a window.

The result about a uniform finite kernel is qualitative.
[Mol, Rampersad, Shallit and Stipulanti](https://arxiv.org/abs/1809.00679)
also ask how long two different automatic sequences can agree on an
initial interval. That length and the step deadline on a Collatz
orbit are different parameters.

## Eliminating a periodic pattern of exceptions

If $S$ is regular, the preceding argument gives a tail period for
$g$. The dynamics supply two more identities
(`TwoBases.rules`),
$$g(4x+1)=g(x),\qquad g(6x+1)=g(2x).$$
The first multiplies $3x+1$ by four. For the second, $6x+1$
takes an odd step to $9x+2$ and we can double that value.

Iterate $x\mapsto4x+1$ to move both endpoints of any proposed
period comparison onto the periodic tail. The difference remains
a multiple of the period. This gives a period on the whole domain.
If $2d$ is a period then $d$ is one since applying $4x+1$ to the
two arguments multiplies their difference by four. For an odd
period, every class has an even representative, so the second
identity gives $g(3x+1)=g(x)$ everywhere. This in turn removes
factors of three from the period. With a period prime to 12 the
two orders of composition now give
$$g(12x+4)=g(x)=g(12x+5).$$
Every adjacent pair modulo that period is covered. Thus $g$ is
constant. Doubling covers the other unit class, and every positive
integer reaches a unit by dividing out twos and taking one odd
step.

**Conclusion** (`TwoBases.rigidity`). Every regular question
invariant under $T$ is constant on the positive integers. Zero
can have its own answer. This applies also to unboundedness of an
orbit or eventual membership in a specified cycle.

## Comparison with inverse orbit generating functions

[Bell and Lagarias, Theorem 1.2(2)](https://arxiv.org/abs/1408.6884)
show that the ordinary series $\sum_{x>0,\ x\to1} z^x$ is rational
if Collatz holds and otherwise has a natural boundary. Rationality
for a zero-one sequence gives ultimate periodicity by a finite-memory
linear recurrence. That would give a regular binary language.
In general regular binary digits allow much more, for instance
the powers of two. So their natural-boundary alternative alone
does not rule out an automatic counterexample set. The two-base
argument explains why even binary regularity would suffice here.
This comparison makes no priority claim.

[Verification commands](../research_directions/binary-transducers-2026-12-16/README.md)
and [axiom list](../lean/stream_rigidity_verification.txt) include
the proof of the two-base theorem. No external result on sequences
or on Collatz is assumed.

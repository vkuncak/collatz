# How many clauses does a shortcut save?

[Chapter 66](../lean/book/Chapter66.html) · [Guide](../guide/binary_transducers.md) ·
[Transducers](binary_transducers.md) · [Experiment](../research_directions/binary-transducers-2026-12-16/clauses.py)

[Esparza, Raskin and Welzel-Mohr](https://arxiv.org/abs/2205.03060)
study length-preserving regular transition systems. Their Theorem 10
and Corollary 11 (extended version) give finite machines for an
overapproximation to reachability by intersecting inductive invariants.
Their examples also show that fixed clause budgets can be insufficient.
Here is an exact calculation for an arithmetic example in our family.

## An exact product rule

Represent $0\le x<2^w$ by exactly $w$ bits, allowing padding. Take
all $x$ prime to three as starts. Keep an edge from $x$ to $y$ when
$y=T^k(x)$ fits. Arithmetic is exact, including the intermediate
steps. There is no reduction modulo $2^w$. This is regular for fixed
$k$ by the finite delay machine of [Chapter 64](binary_transducers.md)
or by Presburger arithmetic. The unsafe set consists of the multiples
of three, including zero. It is disjoint from reachability because a
rise ends at 2 modulo 3, and halving preserves coprimality to 3.

Use clauses made from disjunctions of individual bit tests. At each
width consider **all** inductive CNFs of at most $b$ clauses, each
containing every initial word, and take their intersection $I_{k,b}$.
Length is preserved, so any admissible formula at one width can be
extended by truth at every other width. The intersection may need
more clauses than any one member.

**Theorem 1.** If $b,k\ge1$ and $0\le y<2^w$, then
$$
   y\in I_{k,b}\quad\Longleftrightarrow\quad
   3\nmid y\quad\text{or}\quad 0<2^{kb}y<2^w .
$$
Thus $I_{k,b}=I_{1,kb}=I_{kb,1}$ and at width $w$ the intersection
is exact iff $kb\ge w-1$. For fixed $k,b$ the spurious state 3
survives already at width $kb+2$. With no clauses, everything survives.

* One clause fails on a subcube. If the subcube contains two points,
  it contains two differing in just one bit, whose difference is a
  power of two. Both cannot be multiples of three. Hence a clause
  respecting the starts can exclude at most one point.
* Every multiple of three has the unique $k$-step predecessor $2^ky$
  on the naturals. To exclude a positive $y$ one must exclude each
  of $y,2^ky,2^{2k}y,\ldots$ while it fits. If the entry numbered
  $b$ from zero fits, this requires at least $b+1$ clauses.
* Otherwise the first $b$ entries that fit suffice, with one clause
  forbidding each individual word. There are no other incoming edges.
  Zero is a separate fixed point with only itself as predecessor.
  It costs one clause. The last positive multiple to disappear is 3.

[Lean](../lean/Collatz/StreamInvariant.lean) proves the full
width-dependent result for the stated bit-test semantics, including
the equality for equal products and the witness at width $kb+2$.
The argument also applies if all intermediate steps must fit, since
the relevant inverse paths only double. A **single** invariant
separating all the multiples at once needs exactly
$\lfloor(2^w-1)/3\rfloor+1$ clauses. This is the distinction between
the intersection and the single-invariant question of §5 of the paper.

## The minimal safety automata

**Theorem 2 [NoLean].** Put $L=kb\ge1$. Across all widths the minimum
complete DFA for $I_{k,b}$ has exactly $L+5$ states reading high
bits first and $L+4$ reading low bits first. This is linear in $L$,
despite the exponential growth of the machines computing $T^k$.
The empty word represents zero. A positive word qualifies if it has
at least $L$ zeros at the high end or its value is prime to three.

**High first.** Until the first 1, keep a saturated count of zeros
from 0 through $L$. These states reject. On a 1 with saturated count,
enter the universal state. Otherwise enter residue 1 and track the
residue by $r\mapsto2r+a\bmod3$ on bit $a$, accepting the two units.
All three residues occur (words 11, 1, 10), as does the universal
state. Two zero counts $i<j$ are distinguished by $0^{L-j}11$.
Any zero count is separated from residue zero by $0^L11$.
The unit residues differ on appending 1. From any residue some two
bits make a multiple, distinguishing it from the universal state.
Immediate acceptance separates all other pairs.

**Low first.** Track the residue of the prefix divided by the current
place value modulo three, so $r\mapsto 2(r+a)\bmod3$. There are two
accepting unit states. At residue zero use an empty-of-ones state or
remember the saturated count $0,\ldots,L$ of zeros since the last
one. Accept just the saturated count there. Once a 1 arrives the
zero count resets, and appending zeros to a unit keeps a unit.
Reachability follows from the empty word, 1, 10, and $11\,0^i$.
Different zero counts separate on a string of zeros, which can
never make the empty-of-ones state accept. The unit states differ
on 1. The saturated count differs from unit 2 on 1 and from unit 1
on 11. This proves minimality in both orders.

## When does a change of representation help?

A finite interpreter can test membership in the initial set using
three residue states (in either order). Equivalently add a designated
bit recording $3\nmid x$, with initial and unsafe words well formed
and no edges touching inconsistent encodings. One clause now proves
safety at every width. The guarantee follows from
`Clauses.source_multiple`. This use of a regular predicate is in
the spirit of the general interpreters of Theorem 10. For the same
reason, in base three a single test of the units digit suffices
(the disjunction of the two legal values). Use a separate convention
for the empty word if zero widths are allowed.

The experiment [enumerates all possible exclusions](../research_directions/binary-transducers-2026-12-16/clauses.py)
through width five, closes them under the actual graph, and minimizes
the two automata independently. The safety fact itself is elementary.
The point is to quantify the cost of the proposed proof language. This
does not settle convergence, and the graph at width $w$ can miss
initially fitting orbits that leave the width and later return.

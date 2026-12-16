# Permitted dates for a first visit

[Chapter 83](../lean/book/Chapter83.html) keeps the same binary
language convention and shortcut clock as the
[inspection problem](arrival_phase.md). We now require that
the first visit itself occur at a permitted date.

## The classification

For any set $A\subseteq\mathbb N$, let $L_A$ be the language
of padded binary words whose integer reaches 1 for the first
time at some date in $A$. A start never reaching 1 is excluded.
We include time zero. Then
$$
 \boxed{L_A\text{ regular}\quad\Longleftrightarrow\quad
 A\text{ finite}\ \lor\
 (A\text{ cofinite and Collatz holds}).}
$$
No computability hypothesis on $A$ is required
(`Basin.first_dates`). Here cofinite means omitting just
finitely many natural numbers.

| Permitted dates | A visit on a permitted date | First visit on a permitted date |
|---|---|---|
| All dates through a bound | Regular | Regular |
| All dates from a bound on | Regular iff Collatz | Regular iff Collatz |
| Even dates | Nonregular | Nonregular |
| Multiples of three | Regular iff Collatz | Nonregular |
| Squares | Regular iff Collatz | Nonregular |

Both columns are unconditional classifications. The open
statements are exactly those labelled “iff Collatz”. For the
comparison at the squares the Lean theorem is `Basin.square_dates`.
For **every** single residue class modulo any integer $m>1$
the last column is nonregular (`Basin.one_residue`).

## Finite readers on powers of two

Work with any fixed positive target $y$. The first visit from
$2^j y$ is at $j$. On reading low zeros a finite automaton
eventually repeats a state. Appending the same remaining zeros
and digits for $y$ shows that membership of $j$ in $A$ must be
ultimately periodic (`Basin.dates_periodic`).

Suppose the period is $m>0$ from $L$ onwards. A start larger
than $2^{L+m}y$ cannot have reached $y$ by date $L+m$,
since each step divides by at most two. Thus taking $m$ steps
does not change the first-visit answer on these large starts
(`Basin.timed_step`).

## Rigidity with finitely many exceptions

Suppose a regular binary question $S$ satisfies $S(T^m x)=S(x)$
for all $x\ge L$, where $m>0$. There is a single answer for
**all sufficiently large $x$ that are odd or prime to three**
(`Basin.TailStep.units`). The hypotheses allow more freedom on
multiples of six. For instance the language of starts reaching 3
is just the dyadic ray $3\cdot2^j$, and its answer is invariant
except at 3.

The proof extends [fixed-block rigidity](arrival_phase.md).

1. The binary kernel of $g(x)=S(1+3x)$ is finite by closure under
   taking arithmetic progressions. The proof tracks the bounded
   carry in a multiplication and addition (`Basin.Regular.affine`).
2. In a binary residual for $x+2^d q$ with $q\ge L$, all the first
   $d$ values are at least $q$. At a block boundary we still have
   the ternary formula. Each ternary residual of $g$ agrees for
   $q\ge L$ with some binary residual of $S$. There are only $2^L$
   possible corrections to its smaller arguments, so the ternary
   kernel is finite too.
3. Cobham gives a period on a tail. To fill in the beginning,
   replace $S(x)$ by $D(x)=S(2^{Lm}x)$. This agrees with $S$
   for $x\ge L$ and satisfies $D(4^m x)=D(x)$ everywhere.
   Hence $D(3x+1)$ has a true period by expansion, just as in
   Chapter 82. The identity at even indices which uses common
   successors now holds far out, then everywhere by periodicity.
4. The question $S(2x)$ satisfies the block hypothesis above
   $2^mL$. Indeed $2T^m x$ and $T^m(2x)$ are both large there and
   have a common successor. Repeat the construction for $S(2x)$.
   We obtain two periodic sequences with periods prime to six,
   agreeing with $S(3x+1)$ and $S(2(3x+1))$ on tails. The link
   between them at large odd indices extends to all indices
   by their odd periods. The [two-position argument](arrival_phase.md)
   makes them constant with the same value.

This covers all large starts in class 1 modulo 3 and their
doubles. For large odd $x$, the starts $x,3x+1$ have a common
successor. An even start in class 2 is twice one in class 1.
These cases give the stated conclusion.

## Consequences for unit targets

For $3\nmid y$ the starts $2^j y$ are units, so the finite reader
must give the same answer at all sufficiently late dates
(`Basin.dates_constant`). This forces $A$ to be finite or cofinite.
The finite case gives a finite set of integers. In the cofinite
case only finitely many integers differ from the entire basin
of $y$, since an early visit bounds the start. Thus regularity
is then equivalent to regularity of that unrestricted basin
(`Basin.unit_dates`). For target 1 the
[regularity theorem](regular_limit.md) finishes the proof.

[Verification commands](../research_directions/binary-transducers-2026-12-16/README.md)
and [axiom list](../lean/stream_first_dates_verification.txt). The
two-base step is proved in core Lean. The statements use the
first time on the shortcut clock, with an odd step costing one.

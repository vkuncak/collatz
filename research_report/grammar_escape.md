# How much would one stack buy?

[Chapter 73](../lean/book/Chapter73.html) · [Guide](../guide/binary_transducers.md) ·
[Reproduction](../research_directions/binary-transducers-2026-12-16/README.md) ·
[Core receipt](../lean/stream_separation_verification.txt)

Read an unsigned binary word from the low end. Allow any number
of high zeros. A word of length $d$ and value $x$ **survives**
if $3^{h_i(x)}\ge2^i$ for every $i\le d$, where $h_i$ is the
number of odd inputs to the first $i$ shortcut steps. Write $A$
for this language. Write $\sigma_c(x)$ for the first $i$ with
$3^{h_i(x)}<2^i$, taking infinity if it never occurs.

Call a language $L$ a **separator** here if $A\subseteq L$ and,
for every positive integer $x$, some prefix of its digits continued
with zeros is outside $L$. We impose no condition on whether
longer prefixes are accepted again. The
[escape theorem](regular_escape.md) says that an unrestricted
separator exists iff no positive orbit escapes. We could use
$A$ itself. No regular separator exists, even if every positive
orbit converges.

## A grammar exists exactly under a time bound

**Theorem 1.** The following are equivalent.

* A context-free separator exists.
* A separator exists using just two nonterminals, one of which
  has the single rule $Z\to0$. Above the copies of $Z$ we
  need at most one copy of the other symbol.
* There is a constant $C$ such that
  $\sigma_c(x)\le C(1+\lfloor\log_2 x\rfloor)$ for every $x>0$.

The second assertion implies the first directly. For the
implication from the first to the third see the next two sections.
For the last implication see the final section. We may always round
$C$ up to a positive integer.

Lean verifies all three implications for the normal form given
below in [StreamSeparation](../lean/Collatz/StreamSeparation.lean).
We use [Greibach's theorem](https://doi.org/10.1145/321250.321254)
externally to pass from arbitrary context-free grammars to this
form for nonempty words. The empty word belongs to $A$ and is
included separately. Nonexistence of a regular separator does
not prove nonexistence of a context-free one.

**Open question.** Is this time estimate true? An affirmative
answer excludes every escaping orbit, even though the measured
time concerns a coefficient. The cycle question remains. The
criterion refers to all positive integers, including the point
1, whose coefficient contracts at step 2.

## Appending zeros to arbitrary words

**Lemma.** For every finite grammar in Greibach normal form there
are integers $B,D>0$ such that, simultaneously for all words $v$
of length $n>0$ and $j\ge Bn$,
$$
           v0^j\in L\quad\Longrightarrow\quad v0^{j+D}\in L.
$$
The choice of a common increment and the linear dependence of
the threshold on the preceding length are both important.

Every expansion replaces the first nonterminal on a stack by a
list of at most $b$ symbols while emitting one bit. After reading
$v$ the stack has at most $1+bn$ symbols, even for a nondeterministic
derivation. In an accepting derivation these symbols generate
strings of zeros whose lengths sum to $j$.
[StreamGrammar](../lean/Collatz/StreamGrammar.lean) proves this
decomposition including empty stacks.

For each symbol whose unary yields can always be increased by
some positive integer, choose one such integer. Let $D$ be their
product, using 1 for the empty product. Each chosen increment
can be iterated to add $D$. Let $r$ be the number of symbols and
$H=(b+1)^r$. If a single symbol produces more than $H$ zeros,
it can also produce $D$ more. Otherwise walk down a long branch
of that derivation. Failure to extend passes from parent to child,
since the remaining zeros could be kept unchanged. A repeated
symbol on the branch would give a positive increment valid for
every yield of that symbol by wrapping it in the context between
the two occurrences. This contradicts failure. But after $r$
choices of a long child we have $r+1$ distinct symbols.
[StreamPump](../lean/Collatz/StreamPump.lean) and
[StreamPumpBound](../lean/Collatz/StreamPumpBound.lean) formalize
this direct argument. Taking $B=(b+1)(H+1)$ ensures that some
pending symbol produces more than $H$ zeros.

Alternatively the unary case of
[Parikh's theorem](https://doi.org/10.1145/321356.321364) gives
ultimate periodicity of each symbol's unary language. That route
would still require the uniform stack bound. The usual statement
of the pumping lemma with an unspecified position in the word
does not by itself ensure that the two repetitions involve only
the final zeros.

## Why the common increment matters

**Theorem 2.** Any separator with this extension property forces
$\sigma_c(x)\le(1+B+D)n$ whenever $0<x<2^n$.

If the first $(1+B+D)n$ digits of the padded word survived,
every prefix through that time would be accepted. This supplies
$D$ consecutive accepted lengths starting at $n+Bn$. They seed
all residue classes modulo $D$, so every longer prefix would
also be accepted. The argument does not use prefix closure of
the approximation. See [StreamSeparator](../lean/Collatz/StreamSeparator.lean).

## A counter implements the converse

**Theorem 3.** Use start symbol $S$. Allow $Z\to0$ and, for
each $0\le i\le C$, the following three rules.
$$
          S\to0SZ^i,\qquad S\to1SZ^i,\qquad S\to1Z^i.
$$
Include the empty word. A nonempty word is accepted exactly if
its value is positive and its length is at most $(C+1)n$ where
$n$ is the position of the last 1 counted from one. Indeed each
of the first $n$ digits can contribute any number from 0 to $C$
to the stack of zeros. The last 1 must be guessed. Once it has
been emitted, every remaining digit costs one token. This is a
nondeterministic one-counter test. [StreamStack](../lean/Collatz/StreamStack.lean)
proves both directions of its recognition criterion.

Under the time bound all nonempty surviving words satisfy
$d<Cn$, so the grammar covers them. Each fixed positive value
is eventually rejected. For the sharper test $d<Cn$, again
including the empty word and excluding nonempty all-zero words,
coverage is **exactly equivalent** to the estimate with constant
$C>0$. Test the padded word of length $Cn$ to see necessity.

This distinction matters for circuit analysis. For example, a
register holding the last position of a 1 suffices at any given
width, alongside the input position. The representation is small.
Proving that no surviving word is lost at any width would resolve
the stated open time bound.

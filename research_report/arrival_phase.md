# What happens if we keep the parity of the arrival time?

[Chapter 82](../lean/book/Chapter82.html) treats exact dates in
the [backwards languages](backward_languages.md). All words may
be padded with any number of high-end zeros.

## The two limits of the exact-time search

There are two increasing chains, $E_0\subseteq E_2\subseteq\ldots$
and $E_1\subseteq E_3\subseteq\ldots$. Write $P_i$ for the union
of the chain with index $i=0,1$. A convergent start belongs
to exactly one, according to the parity of its first arrival.
A hypothetical nonconvergent start belongs to neither.

**Both $P_0$ and $P_1$ are nonregular, unconditionally**
(`Basin.phases_irregular`). In particular, if Collatz holds, a
two-state machine recognizes their union while no finite automaton
can identify the correct half. The proof is simple given the next
theorem. Each question is unchanged by two steps. Each gives
different answers at 1 and 2.

Both phases occur arbitrarily far out after every low binary
prefix, even fixing ternary digits as well (`Basin.both_after`).
This applies [the earlier result on prescribed visits](sections/sequence_patterns.tex)
(`Ternary.prescribed`). This density in the space of low digits
would not by itself give nonregularity. Even an automaton counting
the parity of the number of 1 bits allows both answers after every
prefix.

**Open question.** Could a regular language contain $P_0$ and be
disjoint from $P_1$ if it can assign either answer to inputs that
never reach 1? The precise nonregularity result requires rejection
on such inputs. A separator would disprove Collatz.

## Any fixed block of steps

Let $m>0$ and let a question $S$ on natural numbers be unchanged
by $T^m$. If its padded binary language is regular, **$S$ is
constant on the positive integers** (`Basin.Stride.rigid`).
Here is the argument extending [one-step rigidity](regular_limit.md).

The question $x\mapsto S(2x)$ inherits both hypotheses. It is a
binary residual. Also $2T^m x$ and $T^m(2x)$ have the same
immediate successor. Any such two starts share their answer
since they agree after the entire block.

Put $g(x)=S(3x+1)$ and $h(x)=S(2(3x+1))$. The binary and
ternary kernels of $g$ both lie inside the binary kernel of $S$.
All the necessary columns can still be realized because
[every depth from $4j$ on](backward_states.md) is available
for $j$ rises. Just choose a multiple of $m$. Apply the same
argument to $h$ with $S(2x)$. Cobham gives a period on a tail
of each sequence.

Multiplying $3x+1$ by $4^m$ adds two whole blocks, so
$g(4^m x+(4^m-1)/3)=g(x)$. This gives a positive even multiplier
and a positive shift. We can move every pair onto the tail and
remove powers of two from the period. For odd $y$, the starts
$y,3y+1$ share a successor. Thus $g(3x+1)=g(x)$ for even $x$.
This extends to odd $x$ by the odd period. Now remove factors
of three as well. The same holds for $h$. We have two sequences
with periods prime to six, both fixed under $x\mapsto3x+1$.

For odd $x$, apply the shared successor rule to $3x+2$ in
the doubled question. This gives the link
$$
            g(2x+1)=S(2(3x+2))=h(3x+2).
$$
It extends to every $x$ by adding the product of the odd periods
if necessary. Applying $x\mapsto3x+1$ twice on either side yields
$$
 \begin{aligned}
 g(2x+1)&=g(18x+13)=h(27x+20),\\
 h(3x+2)&=h(27x+22).
 \end{aligned}
$$
So $h$ agrees two positions apart on a progression covering
every class modulo its period. Two is a period. Since it also
has an odd period, it is constant. The link gives the same answer
everywhere for $g$.

In particular $S(1)=S(2)$. Every odd $y$ has the answer $g(y)$.
For the even case use strong induction on the start, applying
the theorem to the doubled question on half the input. The proof
uses no conjecture about positive trajectories.

## Arbitrary choices of observation dates

For any $A\subseteq\mathbb N$ ask whether $T^t x=1$ for **some**
$t\in A$. The classification (`Basin.scheduled`) is exact.

| Allowed dates | Accepted starts | Regularity |
|---|---|---|
| Finite | A finite set of integers | Yes |
| Only one parity unbounded | That phase plus a finite set | No |
| Both parities unbounded | All starts reaching 1 | Equivalent to Collatz |

The second row uses closure under finite changes of integers.
Each changed integer represents infinitely many words, but
each residual can change only on a bounded initial interval of
high values (`Basin.AgreeFrom.regular`). For example, sampling at
powers of two is unconditionally nonregular. Sampling at squares
detects every orbit that reaches 1.

The table allows repeated visits. Requiring that the *first* visit
be at a permitted date changes the question. In particular, the
fact that squares of both parities occur arbitrarily late no longer
suffices.

[Verification and reproduction](../research_directions/binary-transducers-2026-12-16/README.md)
and [axiom list](../lean/stream_phase_verification.txt). The proof
uses the two-base theorem verified in
[Chapter 80](../lean/book/Chapter80.html). The fixed number of
steps in this result is unrelated to the fixed number of odd
steps in [Stérin's languages](https://arxiv.org/abs/1907.00775).

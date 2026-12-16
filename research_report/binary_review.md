# What the binary experiments changed

[Chapters 64–90](../lean/book/Chapter64.html) ·
[Guide](../guide/binary_transducers.md) ·
[Reproduction](../research_directions/binary-transducers-2026-12-16/README.md) ·
[PR 76](https://github.com/vkuncak/collatz/pull/76)

**Main conclusion.** A good representation should let us deduce
something about a whole set of inputs. The best example so far
is the [inverse tree of winning visits](record_tree.md). One
label at a ternary prefix is an affine formula for infinitely
many inputs. Two consecutive labels tell us when a smaller
rival can matter, and give the old multiplier needed to recognize
new heights. The same tree counts first removals across deadlines.
It is a proof of reuse. Its explicit size can still be large.

## A short route through the work

| Question | What the work establishes | Boundary of the claim |
|---|---|---|
| [How much memory does iteration need?](binary_transducers.md) Chapters 64–71 | Exact transducer sizes, the cost of recognizing a pair, a carry quotient, a separation for [first returns](landing_transducers.md), and [linear gate constructions](sequential_circuits.md) in the streaming model. | Counting states, register bits, gates with sharing and executions of the same circuit answers four different questions. Writing a power by repeated squaring does not remove its data dependence. |
| [Could a small invariant prove escape impossible?](regular_escape.md) Chapters 72–74 | A regular separator fails. A [context-free separator](grammar_escape.md) exists exactly under a uniform linear bound in bit length for coefficient contraction. One counter would then do. The same premise bounds the [time of an all-time peak](recursive_peaks.md) for sufficiently large bands. | The linear bound is open. Contraction concerns the coefficient of the starting number. A positive integer cycle and an escaping path require different arguments. |
| [What can be learned from one count?](continuation_counts.md) Chapters 75–77 | On supplied parities a continuation count determines the entire remaining survival test. A [time and rank pairing](time_rank.md) holds on actual orbits on the specified high blocks and odd strides. | The carries in [ordinary binary](survival_machines.md) can separate two questions with identical counts. A pairing across starts is not a pointwise orbit law. |
| [Is the backward language simple?](backward_languages.md) Chapters 78–83 | Exact and cumulative finite deadlines force [exponentially many configurations](backward_states.md). Regularity of the [limiting language](regular_limit.md) is equivalent to convergence of every positive integer. The [two orders of limits](fixed_cut.md) differ. | A large graph at every finite deadline does not refute a two-state limit. Regularity of the limit is an open problem. |
| [How much can a diagram save?](decision_diagrams.md) Chapters 84–87 | At 64 steps the low-bit-first survival diagram has 2,411,472,684 internal tests by enumeration. The same question on chronological parities needs [501](parity_diagrams.md). [Beyond the width](window_diagrams.md) the address restriction has a square-root bound on distinct remaining questions. | Converting input digits into parities, restricting actual addresses, and processing survivors are separate costs. [Two meeting tests](isolated_starts.md) leave exponentially many distinct heights at the stated deadlines. |
| [What does more time for a rival buy?](credit_programs.md) Chapters 88–90 | A smaller visitor on one positive lift gives an affine formula on all positive lifts. [Full periods](credit_density.md) have a uniform survivor exponent and an effective allowance tail. The [tree](record_tree.md) locates every possible change of deadline. | A complete period may be much longer than the input interval. The sharper fair-bit density order already follows from Weaver 178. The biased comparison and exact instructions are distinct contributions. |

For formal status, use the [result index](../lean/book/results.html),
the [statement register](../lean/book/statements.html) and each
report's proof links. In particular the large enumerations and the
cost analysis of the diagram builder are experiments or written
arguments. The tree identity and full-period estimates have
Lean proofs. No new interval of convergence through $2^{64}$
follows. The earlier compiled Lean check through $2^{32}$
and the external computational records have different evidence.

## The most promising next question

**Open question.** Take $X$ in the high block $[2^n,2^{n+1})$
and let $d=n+m$, $m,c\ge0$ with $m+c=o(n)$. How many $X$ have
no smaller positive visitor to $T^d(X)$ by time $d+c$? Is it
$2^{(\eta+o(1))n}$ with $\eta=H_2(\log_3 2)$?

This is the gap between Chapters 86 and 89. Chapter 86 permits
a later observation on a short block with no extra time for
the rival. Chapter 89 permits arbitrary additional time over a
full period. At $d=n+m$ and $R=\lfloor(c+1)\log_3 2\rfloor$
the new period is $2^{n+m}3^R$. Even a tiny fraction of bad
addresses in that table might contain the entire input block.
An independent-digit heuristic is especially dangerous here.

One route combines four existing proofs.

1. **Start with room for the trits.** Shorten the binary prefix
   to $b$ so $2^b3^R\le2^n$. Chapter 89 supplies positive biased
   mass in this table. Keep the actual ternary address.
2. **Align a first defeat.** Chapter 19 bounds first meetings of
   aligned paths. If the rival takes $i$ extra steps, remove $i$
   leading steps of the rival for that estimate. Bound the new
   range of offsets and keep track of which prefix determines
   the original start. The [allowed slots](record_tree.md#a-list-of-allowed-extra-times)
   restrict the possible excess rise and time pairs for a first
   successful allowance. For a first successful observation date
   one must still justify this reduction, for example by minimizing
   the allowance at that date before aligning.
3. **Pay for the unused digits.** Seek an exponential bound on
   losing for the first time after $b$, with a factor at most
   exponential in $c$. The [all-continuations argument](isolated_starts.md)
   could then pay for all $d-b$ missing bits. It must address
   joint binary and ternary refinements.
4. **Return to actual visitors.** The first-period threshold of
   Chapter 88 no longer applies. Revisit the [fall-sensitive
   estimate](odd_visitors.md) with the additional rises allowed.
   A multiplier argument by itself leaves this step open.

A useful intermediate success would be a uniform result for
each fixed $c>0$, including the allowance six example. The
target is a statement about actual visits. A sharper lower
bound would also explain when a verification method must
handle surviving starts in bulk.

## Other connections worth pursuing

**Inverse reachability and meetings, Chapters 64, 73, 78–79,
88–90.** Use an affine description $u\mapsto b+qu$ of what
remains after reading a prefix. Fixing the output asks an
inverse question. Equating two outputs asks a meeting question.
Add operations only with proved rules for substitution, projecting
a source, or returning a certificate for a whole class. The
[bounded-counter obstruction](record_tree.md#what-is-the-right-program-model-nolean)
explains why counting rises alone cannot answer exact inverse
queries. For each proposed abstraction, test two prefixes with
the same proposed summary and look for a suffix separating them.
A concrete first task is to count the removals on a subtree
without expanding every ordinary winner.

**Peaks and time, Chapters 16, 21, 74, 77, 90.** An edge with
gaps $i,j$ gives the old-to-new multiplier ratio $2^i/3^j$.
Near equality makes many copies necessary in the sufficient
bound for first appearances. Use actual edge frequencies,
conditioned on the endpoint and rise count, to test whether
those near ties affect extremal heights. Compare a band maximum
$M(k,t)$ with the maximum through time $t$ on the same starting
band. A replacement by a different source may control a band
maximum even when it cannot control a single trajectory.
The second, smaller source in [the two-contraction
argument](recursive_peaks.md) suggests looking for a uniform deadline on the small inputs.

**Checking intervals, Chapters 51, 84–87.** Split the acyclic
parity graph where the number of ways into a vertex first
exceeds the number of ways out. On a fixed crossing edge
the two lists have sizes at most the square root of the total
path count. Investigate splitting each part again and using
the [sorted streams](stream_search.md) to count or enumerate
addresses under the cutoff. Account for duplicate handling,
temporary storage, and the cost per reported start. A useful
benchmark would reduce total work for a complete interval,
including what happens after the diagram emits an address.
The proposed fourth-root space bound for listing has not been
established here.

**Universal convergence, Chapters 65, 72–73, 80–83.** The landing
restriction $83\bmod128$ and the fixed-cut criterion are useful
changes of quantifiers. Neither makes all iterations finite
state. At fixed low width $d\ge2$, [Chapter 81](fixed_cut.md)
asks for arbitrarily large finite tables with at most $d$
different rows. Any proposed symbolic procedure should explain
which rows it proves equivalent, what happens as the high width
grows, and whether the deadline depends on that width.

## When to stop expanding a representation

A small program that decides membership may have no useful
operation for counting, proving emptiness, or showing strict
progress. Record the input convention, cost of the state
updates, property preserved, and a theorem or benchmark that
would falsify the hoped-for advantage. Keep exact arithmetic
separate from [machine overflow](machine_words.md).
The next investigation should start from the open questions
above, with the standing two-hour review rule of
[AGENTS.md](../AGENTS.md) for constant refinements.

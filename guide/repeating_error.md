# The error repeats even if the trajectory does not

[Chapter 37](../lean/book/Chapter37.html) · [Proof and Lean names](../research_report/repeating_error.md) ·
[What zero error means](exact_inverse.md)

Fix a positive start $x$. At date $n$ consider all visits to
$T^n(x)$ taking at most $n$ steps. Keep three numbers.

| Symbol | What it records |
| --- | --- |
| $A_n$ | Least start visiting the target in time |
| $B_n$ | Least start attaining the greatest multiplier $3^h/2^s$ among these visits |
| $D_n$ | Target divided by that multiplier, rounded down |

Here $h$ is the number of rises in $s$ steps. We always
have $A_n\le B_n\le D_n$. After five steps from 27 the
numbers are $(27,27,28)$.

**Theorem (core Lean).** For each fixed $x$, the sequence
of triples eventually repeats. On a hypothetical escape it
becomes constant, with
$$
                          A\le B<D .
$$
In particular even after choosing the best possible
multiplier we pay at least one row of rounding error.

## How can the error stop changing on an unbounded path?

An [earlier bound](../research_report/rival_ranges.md)
puts every possible winning source in a fixed finite
interval depending only on $x$. Once a start gets to
a target by its deadline, it can follow the rest of the
path in time too. After a while everyone in this interval
who ever joins has joined.

An escaping path never visits a height twice. This fixes
how many steps each competitor saves. The additional
steps multiply every eligible multiplier by the same
factor. All the winners stay winners. The added ones
can only increase the rounded estimate. It is a bounded
integer, so after a while it too stops changing. Finally,
an [exact visit from the fixed winner](exact_inverse.md)
could never reach arbitrarily large heights.

On a repeated path the reason is different. Only finitely
many heights occur. For each one only finitely many starts
matter. Going round a loop lowers the multiplier, so each
start needs only its first visit to that height.

## Reading an entire column

Take the starts $0,\ldots,N-1$. Each date, keep only
heights that no one in the table saw earlier. For each,
write down its least starting row $x$, the error $u=D-x$
and the rounding loss $v=D-B$. Sort the triples by $x$.

**Theorem (core Lean).** This list becomes constant. It
has one entry per escaping component represented in the
table. Two starts are in the same component if their
paths ever meet, perhaps at different times. On the
eventual list $0<v\le u$. A blank list means that all
the starts in this particular table are bounded.

The entry $(27,1,1)$ at date five for $N=28$ means that
the estimate for 71 misses the cutoff 28. The table
contains row 27, and the estimate 28 is outside it.
At cutoff 32 the same estimate is good enough to detect
the visit. These finite examples say nothing about the
existence of an escaping path.

The distinction from the [worst case](bounded_winners.md)
is the order of choices. When taking the maximum error
at each date we are free to choose a larger and larger
table. No fixed table can keep up.

**Open question** Which of these misses could disappear
if we allow a longer deadline? For 27 the peak 4,616
is [missed forever](../lean/Collatz/OnlyVisit.lean)
at cutoff 28. This happens even on a trajectory reaching
one.

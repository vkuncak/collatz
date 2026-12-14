# Replay a height by appending bits

[Proofs and references](../research_report/binary_delays.md) ·
[Chapter 18](../lean/book/Chapter18.html)

Start at 31. Its binary expansion is 11111. Among all
five-bit starts, 31 sets a strict new record of **350**
at step 14. Append six digits in either of two ways.

| Appended bits | New start | Step 10 | Step 20 |
| --- | ---: | ---: | ---: |
| 010101 | 2005 | 161 | 350 |
| 100011 | 2019 | 161 | 350 |

Why 161? This is the fourth iterate of 31. Both longer
strings have already joined the old path by then on
their delayed clocks. The old winner is replayed in a
different band, which can have its own higher records.

## Two reasons the construction works

For **any strict record** $M(k,t)$ with $t\ge4$, every
winning start has two such extensions for each delay
$d\ge6$. Append $d$ bits to spend $d$ extra steps.
The extensions are odd, and their residues modulo three
differ. At least one can itself have an odd predecessor.

For **any shortest path** from an odd start to a specified
height with a prescribed number $h\ge3$ of rises, the
same conclusion holds. This time there is no band in
the question. These are different hypotheses. The
[proof](../research_report/binary_delays.md) explains why
both let us use the same short substitutions.

## Who wins after the first climb?

In the $k$-bit band the largest start $2^k-1$ wins the
first $k$ columns. At a strict record after step $k$,
look at what follows the winner's first fall. It has
to be a rise. Otherwise deleting a final binary one
would give a shorter path, and padding that path with
one fall gives a tied **even** winner. Every new-record
winner has to leave the band upwards on the first step.

For $2^k-1$ there are $k$ initial rises ending at $3^k-1$.
If $k$ is even, that number is divisible by four. So
the first fall is followed by another fall. This rules
out the largest start at **all** strict records after
time $k$ in every even bit length. For example the
first later record in the six-bit band is 890 at time
18 from 47.

## How do the two gaps fit in?

Return to the [inverse problem](inverse_lengths.md).
When neither exceptional divisibility holds, the larger
neighbor $2x+1$ of a shortest odd source $x$ arrives
one step later. From these two starts, replace $v$ by
$4v+1$ to spend two extra steps at a time. Among the
first six delays this gives six witnesses, of which
just two are multiples of three. Their positions add
to five. Other witnesses can fill either gap.

For three rises every possible pair actually occurs.

| Target | Shortest odd source | First time | Delays missing if the source must be prime to three |
| ---: | ---: | ---: | --- |
| 17 | 9 | 4 | 0, 5 |
| 31 | 145 | 7 | 1, 4 |
| 5 | 11 | 6 | 2, 3 |

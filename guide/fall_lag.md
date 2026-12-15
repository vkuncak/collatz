# Three columns per saved fall

[Chapter 46](../lean/book/Chapter46.html) · [Proof and precise assumptions](../research_report/fall_lag.md)

Take $N$ rows, starting at $0,\ldots,N-1$. Let $k$ be the integer
with $2^k\le N<2^{k+1}$. One step halves an even input (a **fall**)
or takes an odd input $v$ to $(3v+1)/2$ (a **rise**).

Suppose we want to know if a new running record at step $t$ is
missed by the inverse estimate and attained with $b$ falls.
For $b\ge1$, $2b\le N$ and $8(b-1)\le N$ the procedure below
is exact. It does not need the record height as input.

1. Try the possible winners in the last $\lceil b/2\rceil$
   rows. Require $v\equiv3\bmod4$ and $3v+1\ge2N$.
   There are at most $\lceil b/8\rceil$ choices. Check the
   actual fall count at $t$.
2. Put $y=T^t v$. We need $t\ge k+2$, $y\ge3^k$ and
   $2^t y\ge3^{t-b}N$. For the same fall count at the
   same time, every row from step 1 must finish at or
   below $y$.
3. A rival saving $r$ falls can spoil the record only in
   the last $3r$ columns, **including** $t$. Test columns
   from $k+2$ on. The rival must be strictly lower. Even
   a tie would let the inverse estimate succeed.

## How to find those rivals

The first two inputs can be assumed odd. Prescribe the next
$k-1$ parities, with fewer than $b$ falls. Grow the low
bits of the start one at a time. Given the first $d$ bits,
the next bit chooses between two values at step $d$ differing
by a power of three. Exactly one gives the desired parity.
Discard starts outside the table and those with $3v+1<2N$.
There are at most $k^{b-1}$ starts to consider even before
this filtering. Reuse the list for every proposed date.

* In a table with 28 rows, 27 reaches 91 at eleven steps
  after three falls. The earlier 242 at step eight disqualifies it.
* With 32 rows, only 27 and 31 survive the filter for
  $b=3$. The test confirms that 350 from 31 at step fourteen
  sets a missed record.
* With 105 rows, 103 sets a missed record of 1079 at step
  22 with six falls. The list for fewer falls has nine
  entries. The winning row is **one before the last**.
  Compare [111 reaching the same height at eleven steps](record_window.md).

[Lean checks all three examples](../lean/Collatz/RecordExamples.lean).

## What this tells us about bigger computations

The proof can even use different bounds $D\le N$ on the
estimated source and the actual start. A proposed height
can be high enough to cover a slightly wider table than
the inverse calculation suggests. Check the two size
inequalities and the altered final comparison in
[the theorem](../research_report/fall_lag.md#two-cutoffs).

The list is polynomial in bit length for each fixed $b$.
Small $b$ is useful near the growth ceiling, where too many
falls rule out a record. During a long first descent the
fall count can be large. That is why [the drop test](drop_scan.md)
still has to deal with much larger families of rows.

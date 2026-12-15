# A record after two falls

[Guide](../guide/record_window.md) · [Chapter 45](../lean/book/Chapter45.html) ·
[Kernel dependencies](../lean/fall_clock_verification.txt)

Use the notation of [the last-exit analysis](outside_cost.md).
The table contains starts $0\le x<N$. A strict running record
at date $t$ may tie **within** the last column. The inverse
test predicts a visit to $y$ by $t$ if for some $i\le t$ and
$x<N$ with $T^i x=y$ we have $2^iy<N3^{i-f_i(x)}$.
Here $f_i$ counts the even inputs. The test is equivalent
to the one allowing unrestricted preimages, since each true
source is at most the corresponding rescaled height.

## From a missed record to a run

**Theorem.** Let $y$ be a missed record at $t$. If $2^L$
divides $y+1$, then at every date $t+j$, $0\le j\le L$,
the new record is $T^j y$ and is missed at its date.
If a visit at $t$ has at most two falls, the converse
holds even if one only requires a missed record of
unspecified origin at each date.

For odd $y$ the only way to reach $T(y)$ in the enlarged
table is to come from $y$ on the last step. The only
possible even predecessor is too large. Removing that final
rise takes a predicting path to a predicting path since
$3y<2T(y)$. Iterate. For the converse, the last-row
theorem forces the start $N-1$. We have $N\ge8$
(the small possible start 3 returns inside by step four).
The shifted height $y+1$ is at least $3^{t-2}N/2^t$.
At time $t+1$, three or more falls on row $v<N$ give
shifted height at most $3^{t-2}(v+8)/2^{t+1}\le y+1$.
Every next miss must therefore occur on the same row
with the same fall count. Successive rises are equivalent
to the divisibility assertion. See [OddRecord](../lean/Collatz/OddRecord.lean)
and [RecordRun](../lean/Collatz/RecordRun.lean), `odd_run` and `few_run`.

## A necessary and sufficient test

**Theorem.** Write $2^k\le N<2^{k+1}$. There is a
record attained with two falls at date $t$ and a run
of $L+1$ missed records starting then if and only if
all the following hold.

1. $N\ge8$, $t\ge k+4$ and $f_t(N-1)=2$.
2. $y=T^t(N-1)\ge3^k$ and $2^L\mid y+1$.
3. For each $0\le a\le k+1$, take the least nonnegative
   $d$ with $3^a d+1\equiv0\bmod 2^{t-2-a}$.
   If $v=2^a d-1<N$, require $T^i(v)<y$ for all
   $i=t-2,t-1,t$.

The complete climb gives the lower bound on $y$. The
two-fall ceiling through $k+3$ is too low to reach it.
The lower bound on $y+1$ from the last row is now
strict, since there was a fall. At $i=t-3$ the
one-fall ceiling for $v$ is at most this lower bound
since $8(v+2)\le9N$. The same holds for two falls at
$i=t-1$ since $2(v+4)\le3N$. Both ceilings decrease
when moved to earlier dates. See [TwoWait](../lean/Collatz/TwoWait.lean).

Any one-fall rival at the last three dates must have
one fall at $t-2$. Writing $v+1=2^a d$ with $d$ odd
gives exactly the congruence in step 3. The bound
$v<2^{k+1}$ and $t-2\ge k+2$ ensure the least root
suffices. Necessity of the strict comparisons follows
from uniqueness of the visit, since the final two
inputs of any strict record are odd when $t\ge2$.
For sufficiency, three falls at $t$ are too many.
A higher rival at $t$ with two falls would be a first
arrival, giving $T^i v\ge N$ throughout $1\le i\le t$.
For $v\le N-2$ the half-row bound in [OutsideCost](../lean/Collatz/OutsideCost.lean)
then contradicts the strict lower bound from $N-1$.
Thus this is a record and the last-row theorem forces
a miss. Use the run theorem above.
[ThreeDates](../lean/Collatz/ThreeDates.lean) and
[SecondTest](../lean/Collatz/SecondTest.lean) prove
`two_record` and `second_test`.

## Example and comparison

For $N=112$ and $t=11$ all eight roots give starts
above the cutoff. At $L=3$ the test succeeds. At $L=4$
it fails. The kernel checks the candidate list and all
four heights in `four_misses`.

The modular root calculation is an instance of the
classical parity correspondence of [Terras](https://doi.org/10.4064/aa-30-3-241-252).
The [earlier run theorem](missed_runs.md) selected the
first possible date in a band and varied the cutoff.
Here the cutoff and date can both be prescribed. The new
restriction is a bound on the fall count of one attaining
row. No density assumption or inverse-tree enumeration is used.

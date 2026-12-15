# How many are still waiting after the input bits run out?

[Chapter 50](../lean/book/Chapter50.html) · [Proof and full table](../research_report/count_dates.md)

For $x<2^{64}$ the first 64 parities of the shortcut
trajectory are easy to count. Every word occurs once.
But at step 65 each word occurs once among **twice**
as many numbers as we want. An average over both halves
does not settle the answer for the first half.

Give each word its address in the period. For example,
two odd steps followed by two even steps give
$16T^4(x)=9x+5$. Solve $9x+5\equiv0\bmod16$.
The answer is $x=3$ among the starts from 0 through 15.
It belongs to the first half.

Now cut the word in two. Group the first halves by
their number of odd letters. In such a group the
address is the sum of one contribution from each half,
modulo the period. The tests on the number of odd
inputs before a [first drop](drop_scores.md) can also
be made on each half separately. Which sums land in
the interval of interest?

Suppose we want the first six positions modulo 16.
If the first contribution is 3, the second must be
13, 14, 15, 0, 1 or 2. Count entries below 3 and
entries at least 13 in the second list. With these
two counts we can answer for all second halves at once.
To economize on memory we can split each half once
more, keeping short lists and generating only the sums
we currently need.

The [formal proof](../lean/Collatz/CountDeadline.lean)
subtracts the first drops at each new date. A count
of zero proves a uniform deadline. For 2 through 8
only 3 and 7 are waiting after step 3. Subtract 1, 0,
0 and 1, and we have proved that seven steps suffice.

## Large computation [NoLean]

For $2\le x<2^{64}$ there are 27,542,195,013,871,668
still waiting at step 64 by a kernel check. A separate
[C++ computation](../research_directions/inverse-error-2026-12-15/count.cpp)
gives 3,056,696,450,454,984 first drops at 65.
Taking half of the full-period count misses 42,288,324.
After nine more steps from 64 we are down to
16,277,367,199,623,761 starts. Even though we know the
[highest value through 73](peak_interval.md), extending
convergence requires a reason for every remaining start
to descend. Some could take far longer.

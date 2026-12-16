import Collatz.StreamParityState

/-!
# How many distinct counts are possible?

Keep $r$ fixed. Vary both the length and the value of the
surviving prefix. The number of **distinct answers** to our
count question is
$$
          1+\sum_{i=1}^{r}\lceil i\log_3 2\rceil.
$$
At $r=64$ this gives 1,345 counts. Eleven bits can name an
entry in a table of answers. Writing the full count can take
65 bits. Neither number measures the cost of determining the
right entry from a stream of actual input bits.

To see the formula, list the thresholds $2^i/3^m>1$ for
$1\le i\le r$ and $0\le m\le i$. Distinct pairs give
distinct thresholds by unique factorization. Include the
default threshold 1. The profile is determined by the largest
threshold reached by the initial multiplier. Different such
thresholds give different counts by the profile theorem.

Every interval between consecutive thresholds is reached by
a surviving prefix. On the logarithmic scale the attainable
values are $h\log(3/2)-f\log 2$, with $h$ rises and $f$ falls.
They meet every positive interval. Indeed two multiples of
$\log(3/2)$ have arbitrarily close remainders modulo $\log 2$.
The difference gives a tiny step. If it is negative we start
with one rise and add copies of that step until we are just
above zero. Multiples of a tiny positive step hit the desired
interval. All rises may come first.

The [Mathlib proof](https://github.com/vkuncak/collatz/blob/main/lean-mathlib/CollatzAnalysis/StreamCounts.lean)
checks the exact count of answers coming from actual prefixes.
In the core we can see directly what happens with one more bit.
Starting from 7 or 11 and taking four shortcut steps gives 13 or
20, respectively. Adding the fifth input bit adds 27 at that
point. The next step must be odd to keep the coefficient at
least one. Therefore the acceptable fifth bits are opposite.
-/

namespace Collatz.Survival

theorem example_counts :
    oddCount 4 7=3 ∧ oddCount 4 11=3 ∧ walk 4 7=13 ∧ walk 4 11=20 ∧
    count 1 4 3 27 13=1 ∧ count 1 4 3 27 20=1 ∧
    check 5 0 0 7=true ∧ check 5 0 0 23=false ∧
    check 5 0 0 11=false ∧ check 5 0 0 27=true := by decide +kernel

theorem example_stairs :
    number 3 0 0=2 ∧ number 3 1 1=3 ∧ number 3 2 2=4 ∧
    number 3 3 3=6 ∧ number 3 4 4=7 ∧ number 3 6 6=8 := by decide +kernel

end Collatz.Survival

/-!
## Exercise 75.1

**Statement.** With two unread bits, find the four possible
positive counts and the ranges of initial multipliers giving
them. Which of the four words becomes acceptable last?

<details class="proof" markdown="1">
<summary>Solution</summary>

The possible losses above one are $4/3,2,4$. Below $4/3$
only two rises work. At $4/3$ a rise followed by a fall
becomes possible. At 2 a fall followed by a rise joins them.
At 4 even two falls work. The counts are $1,2,3,4$. The words
here describe parities of the orbit. The order of the corresponding
input bit strings depends on the carry.

</details>
-/

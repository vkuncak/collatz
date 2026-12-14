import Collatz.SourceDigits
import Collatz.PowerSample

/-!
# One fifth in the last column

For 16 starts the last step gave us the value 80.
It added $6400$ to the sum of squares, close to half the
final $13568$. Our [geometric bounds](results.html#r-power-clock)
put most of the square weight near the end in large tables.
Can we identify the share of **one** column?

We will compare two sums which show little resemblance at
first. Return to the nine numbers $4U_2(y)$ in Chapter 13
(`FirstRows.profile`). This time **cube** them.
-/

namespace Collatz.FirstRows

def profileCubes (t : Nat) :=
  ((List.range (3^t)).map (fun y => (profile t y)^3)).sum

theorem squares_and_cubes :
    votes 4 2 2 = 103 ∧ profileCubes 2 = 1545 ∧
    votes 16 3 2 = 7168 ∧ votes 16 4 2 - votes 16 3 2 = 6400 := by
  decide +kernel

/-!
## The two limits agree

Take $2^t$ starts and $t$ steps. Compare the following.

* Add the **squares** of the distinct entries and divide by $10^t$.
* Add the **cubes** of $2^t U_t(y)$ on the $3^t$ residues
  (`FirstRows.profileCubes`) and divide by $3\cdot 3^t 10^t$.

At $t=2$ the first answer is $103/100$, the second
$1545/2700$. The [limit theorem](results.html#r-power-limit)
says the difference tends to zero. Both ratios tend to the
same strictly positive constant $L_2$. We know an expression
for this constant, $L_2=5J_2$, in terms of the limiting
contribution $J_2$ of discoveries in the last column.
The Lean theorems `CollatzAnalysis.Survival.square_total` and
`CollatzAnalysis.Survival.cube_profile` refer directly to
these integer sums. [Chapter 22](Chapter22.html) explains
the exact identity behind the two limits.

Why the cube? Think of including all heights from zero to
a ceiling $A$. The integral of $y^2$ is $A^3/3$. Chapter 13
already used such an integral with a fixed number of steps.
Now the last column has only **one** source for each word.
An average across many words must replace the missing points.

## How one source per word can be enough

Give a word with $h$ rises weight $9^h$. Choosing each bit
independently with a nine in ten chance of a rise gives
exactly these proportions. The all-rise word of length
$t$ picks the start $2^t-1$ with probability $(9/10)^t$.
That can be much more than the probability $2^{-t}$ for
a fair coin. What if we ask only whether the start lies
in the lower half of its range?

The probability tends to **one half**. More generally divide
the least start by its period (`CollatzAnalysis.Mixing.source`).
For each $0\le a\le1$ the probability this fraction lies
below $a$ [tends to $a$](results.html#r-source-uniform).
The same holds for the least endpoint divided by $3^h$
(`CollatzAnalysis.Mixing.endpoint`). Either assertion holds
for any fixed rise probability strictly between zero and one.

We can prescribe as many initial letters as we like. Only
the number of **fresh** letters has to tend to infinity.
The prescribed part fixes low bits of the start, while our
question concerns its high bits.

## Can we pick the cutoff after seeing the word?

Hide just the last block. Allow a reader to see a prescribed
prefix and then $n$ fresh letters before choosing $a$. For
example, the reader could choose $1/2$ after an odd number
of rises and $1/3$ otherwise. For each choice, compare $a$
with the fraction of hidden completions below the cutoff,
using the same biased probabilities. Take the absolute
difference **before** averaging over the visible letters.
[Even this error](results.html#r-predict-source) can be made
arbitrarily small. First choose a long enough hidden block,
then take $n$ large depending on its length.

The [digit formula](results.html#r-source-digits) lets the
visible letters multiply and translate the high bits.
The power of three in this formula comes from counting
rises. [Averaging around a circle](results.html#r-rise-mixing)
explains why those powers become equally frequent. The
[interval estimate](results.html#r-source-pairs) works
even when the same visible letters choose the translation.

## Using the cutoff to count distinct values [NoLean]

Now recall the [priority rule](results.html#r-preferred-word).
The competitors impose a lower cutoff on the heights that
can be assigned to a word. Relative to its slope, that cutoff
increases with the length of the prefix. We can approximate
the final cutoff using a fixed long prefix and apply uniformity
to what remains. That is the argument using the priority rule.
The formal proof [counts first appearances directly](results.html#r-discovery-mean)
and then [adds the columns](results.html#r-whole-comparison).

## Back to first appearances

The counting representative may have reached an entry late.
To recover the true discovery times, keep **the same starts**
and compare two whole tables. Removing the last column
reduces the limiting scale of the sum of squares by a factor
$4/5$. Indeed the formula for $N\ge c2^t$ with any fixed $c>0$ is
$$
 W_2(N,t)\sim L_2 N^3(5/4)^t.
$$
The entries that disappear when we remove that column
carry the remaining **one fifth**. Removing $d$ columns
leaves a fraction tending to $(4/5)^d$ for each fixed $d$.
See `CollatzAnalysis.Survival.through_fraction` and
`CollatzAnalysis.Survival.last_fifth`.

## The height of the selected entry [NoLean]

The [joint law](results.html#r-power-location) also locates
the heights that carry the weight. Its assertion about
normal fluctuations has a written proof.

**Open question** Does this law still hold when the number
of starts is exponentially smaller than $2^t$, for instance
$N=2^{\lfloor 9t/10\rfloor}$?
-/

end Collatz.FirstRows

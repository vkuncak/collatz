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
## The two limits agree [NoLean]

Take $2^t$ starts and $t$ steps. Compare the following.

* Add the **squares** of the distinct entries and divide by $10^t$.
* Add the **cubes** of $2^t U_t(y)$ on the $3^t$ residues
  (`FirstRows.profileCubes`) and divide by $3\cdot 3^t 10^t$.

At $t=2$ the first answer is $103/100$, the second
$1545/2700$. The [limit theorem](results.html#r-power-limit)
says the difference tends to zero. Both ratios tend to the
same strictly positive constant $L_2$. We know an expression
for this constant without having a simple numerical value.

Why the cube? Think of including all heights from zero to
a ceiling $A$. The integral of $y^2$ is $A^3/3$. Chapter 13
already used such an integral with a fixed number of steps.
Now the last column has only **one** source for each word.
An average across many words must replace the missing points.

## How one source per word can be enough [NoLean]

Give a word with $h$ rises weight $9^h$. Choosing each bit
independently with a nine in ten chance of a rise gives
exactly these proportions. At this bias, even after any
fixed prefix, the least source divided by its period
[becomes uniform](results.html#r-biased-source) on $[0,1]$.

Here is the mechanism. Keep the last few letters separate.
The number of rises in the initial part decides the odd
multiplier acting on the [remaining digits](results.html#r-source-digits).
This multiplier samples a large group of permutations.
An estimate on finite Fourier sums works for **any** shift
chosen by that initial part. This matters because the shift
and the multiplier use the same bits.

Now recall the [priority rule](results.html#r-preferred-word).
The competitors impose a lower cutoff on the heights that
can be assigned to a word. Relative to its slope, that cutoff
increases with the length of the prefix. We can approximate
the final cutoff using a fixed long prefix and apply uniformity
to what remains. The [written proof](results.html#r-power-limit)
controls the error in this order of limits.

## Back to first appearances [NoLean]

The counting representative may have reached an entry late.
To recover the true discovery times, keep **the same starts**
and compare two whole tables. Removing the last column
reduces the limiting scale of the sum of squares by a factor
$4/5$. Indeed the general formula for $N\ge2^t$ is
$$
 W_2(N,t)\sim L_2 N^3(5/4)^t.
$$
The entries that disappear when we remove that column
carry the remaining **one fifth**. Removing $d$ columns
leaves a fraction tending to $(4/5)^d$ for each fixed $d$.
The [joint law](results.html#r-power-location) also locates
the heights that carry the weight.

**Open question** Does this law still hold when the number
of starts is exponentially smaller than $2^t$, for instance
$N=2^{\lfloor 9t/10\rfloor}$?
-/

end Collatz.FirstRows

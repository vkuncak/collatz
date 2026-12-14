import Collatz.PairWeights

/-!
# A limit for products of neighboring heights

Take three steps from each start from 0 through 8. Here
is the entire column. The last entry supplies the neighbor
of the start 7.
$$
 0,\ 2,\ 1,\ 4,\ 2,\ 2,\ 8,\ 26,\ 1 .
$$
The sum of the first eight squares is 769. Multiply each
entry by the next and sum instead. This gives 268. How
does the ratio $268/769$ behave in longer columns?

The functions below make the three sums explicit.
`Neighbors.products` uses a gap $d$. At $d=0$ it adds
squares. `Neighbors.differences` adds squared differences
for neighboring starts. We take the absolute difference
before squaring to stay within natural numbers.
-/

namespace Collatz.Neighbors

def products (d n : Nat) :=
  tally n (fun x => walk n x * walk n (x+d))

def differences (n : Nat) :=
  tally n (fun x =>
    ((walk n x - walk n (x+1)) + (walk n (x+1) - walk n x))^2)

theorem eight_pairs : products 0 3 = 769 ∧ products 1 3 = 268 ∧
    differences 3 = 1003 := by decide +kernel

/-!
## The answer for every fixed gap

Use $Y_x=T^t(x)$ and sum over $0\le x<2^t$ in each expression.
For any fixed $d\ge0$ the [product theorem](results.html#r-neighbor-products)
states that
$$
 \frac{\sum_x Y_xY_{x+d}}{\sum_x Y_x^2}\to\rho(d).
$$
This limit is the probability of **ever** having a balanced
meeting when the parity word of the first row has independent
letters and rise probability $9/10$. You can compute this
number to any desired precision using [finite lower and
upper bounds](results.html#r-neighbor-brackets)
(`CollatzAnalysis.Pairs.lower`, `CollatzAnalysis.Pairs.smaller`).
The computation may take a long time.

For $d=1$ the first three rounds already give
$$
 0.009\le\rho(1)\le0.128.
$$
That interval concerns the **limit**. Our example at time
three lies well above it.

## The proof in three steps

1. At each depth divide the three totals in the preceding
   section by $10^t$. The total on rows already matched goes
   up. The other two go down. The [loss at disagreements](results.html#r-pair-factor)
   bounds what can remain on paths making any later disagreement.
   For paths with a long run of matching parities use the
   [quotient count](results.html#r-quiet-rows). The three
   normalized totals converge to the same number
   (`CollatzAnalysis.Pairs.rho`).
2. Return to **actual** heights. Fix a cutoff time $k$. Count
   the products of those pairs already matched by $k$. They
   are squares. On each such prefix, the endpoint divided
   by its scale becomes [uniform on the unit interval](results.html#r-source-uniform).
   Its mean square tends to $1/3$. In particular for the
   whole column [the sum of squares](results.html#r-column-square)
   divided by $10^t$ tends to $1/3$.
3. All pairs outside this fixed list together contribute at
   most a constant times the weight still unaccounted for
   in step 1. First take $t$ large, then increase $k$. The
   limiting product sum divided by $10^t$ is $\rho(d)/3$.
   Dividing by the normalized sum of squares cancels $1/3$.

## Most neighbors agree, yet large differences remain

[The earlier count](statements.html#guide-D10) says that the
**fraction of starts** at which neighboring outputs differ
tends to zero. This input to the comparison has a written
proof [NoLean in this project]. The product theorem and the
following [difference theorem](results.html#r-neighbor-differences)
are proved in Lean independently.
$$
 \frac{\sum_x (Y_{x+1}-Y_x)^2}{\sum_x Y_x^2}
 \to 2(1-\rho(1))\ge1.744 .
$$
All of the numerator comes from the exceptional starts.
A typical pair by count tells us little about a pair chosen
for its height.

To see the formula, expand the square. The shifted list of
squares drops $Y_0^2=0$ and adds $Y_{2^t}^2=1$. Thus in the
example the numerator is exactly $2\cdot769+1-2\cdot268$.
The extra one has no effect on the limit.

The proof takes $d$ fixed throughout. We next return to the
correction term from the study of long climbs. It gives
[one bound for all the gaps](results.html#r-gap-series).
-/

end Collatz.Neighbors

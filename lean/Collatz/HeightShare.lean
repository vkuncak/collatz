import Collatz.RootPath

/-!
# Almost all the values carry half the sum

Write down the different integers in a shortcut table
(`FirstRows.seen`) and sort them. What happens if we
keep most of the list but throw away its largest entries?

Try the 16 starts of the previous lesson. Through step 4 the
list has 23 numbers with sum 374. The numbers below 21
are $0,1,\ldots,15,17,20$. We have kept 18 of the 23
numbers, but only 157 of the 374 units of height.
-/

namespace Collatz.FirstRows

/-- Values strictly below the cut in the table through step t. -/
def underCut (N t cut : Nat) :=
  (seen T N t).filter (fun y => y < cut)

theorem split_sixteen :
    (seen T 16 4).length = 23 ∧
    underCut 16 4 21 = List.range 16 ++ [17,20] ∧
    (underCut 16 4 21).sum = 157 := by
  decide +kernel

/-!
## One question with two answers

Now take all starts $0\le x<256^n$ and all shortcut times
$0\le i\le8n$. Keep each value $T^i(x)$ just once.
Split this list at $432^n$. For $n=1$ we keep 318 of
376 numbers below the cut. They sum to 53,225 out of
112,993. For $n=2$ the shares are about 90.5% and 49.4%.

**Theorem.** As $n$ grows, the part strictly below $432^n$
accounts for **almost all the values** and **half their sum**
in the limit. The remaining count is still exponentially
large. It is asymptotic to $K(4096/27)^n$ with the
[coefficient from the height tail](results.html#r-two-tails).
See [both limits in Lean](results.html#r-half-height)
(`CollatzAnalysis.Table.half_the_sum`).

## Why 432?

Let $N$ be the number of starts, $t$ the deadline, and
$y$ a distinct value. Put a weight of $y$ on it, so that
zero contributes nothing. Mark its position $\log(y/N)$
on a ruler. Equal lengths now represent equal **ratios**
of heights. Far from either end of the interval $[0,\gamma t]$,
equal fractions of the ruler account for about equal
fractions of the weight.

More precisely, if $2^t/(N\sqrt{t+1})\to0$ and $b\ge0$,
the share of the sum below $Ne^{bt}$ tends to
$\min(b,\gamma)/\gamma$. The halfway mark is $b=\gamma/2$.
For $N=256^n$ and $t=8n$ this gives
$$
   N e^{\gamma t/2}=256^n(27/16)^n=432^n.
$$

## How to weigh a list by counting

First give each $y$ a maximum weight of $Ne^x$, so its
contribution is $\min(y,Ne^x)$. Raising this cap increases
the total at a rate of $Ne^x$ times the number of entries
still above it, except at the instants they cross the cap.

In the inverse profile, after division by $N^2$, the
corresponding capped weight (`CollatzAnalysis.Table.clipped`)
has derivative **exactly** $e^x E_t(e^x)$, even at ties.
We already [know the derivative](results.html#r-depth-rate)
approaches $K$ well before the dividing line and zero well
after it. That gives the [straight line for the sum](results.html#r-height-share).
Subtracting the capped contributions of the discarded entries
costs a vanishing fraction of the whole. The shape of the
narrow transition at the dividing line is unnecessary here.

This law concerns distinct entries, each weighted by its value.
It does not predict how high an individual row climbs or
whether that row returns to one.
-/

end Collatz.FirstRows

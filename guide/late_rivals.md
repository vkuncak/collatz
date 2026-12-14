# Can we stop the word test early?

A row at time $n$ wins if it beats every path to its height
by the same deadline. We compare the multipliers, breaking a
tie by the smaller start. A losing row can never recover.
The [previous chapter of the argument](surviving_words.md)
showed that at rise probability $p=9/10$ the limiting chance
of winning equals the limiting share of squared heights kept
by the winning rows. Can we calculate that chance with a
guarantee on the error?

The missing ingredient is the chance of a **first loss**
at a very late time. Summing those probabilities after the
stopping time gives the exact error.

## Why the first meeting matters

Take a race that the original path loses at time $n$ for
the first time. Suppose the winner saves $d$ steps. Start
the original path $d$ steps later and run the two paths
together for $n-d$ steps. They must have their first
meeting at the last step. If they had met earlier the
original path would already have lost.

For instance 15 loses at 20 to the shorter path from 7.
Skip the first step from 15 to align the clocks.

| Aligned clock | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| From 23 | 23 | 35 | 53 | 80 | 40 | 20 |
| From 7 | 7 | 11 | 17 | 26 | 13 | 20 |

The last inputs 40 and 13 differ in parity. On either
one branch alone two different inputs could never meet.

## Predicting disagreement

At any column of the race let $U,V$ be the two current
numbers and let $a,b$ be the numbers of rises **still
to come**. Keep a single signed integer as well
(`Multiplier.offset`),
$$
 c=3^a U-3^b V.
$$
When $c$ is odd the next parities must differ. When it
is even they must agree. At the start of the aligned
race above we have $(a,b,c)=(3,4,54)$. This predicts
agreement even without knowing the two inputs.

Give a pair of words the geometric mean of their
probabilities. At a disagreement the two branches together
cost $2\sqrt{p(1-p)}$, strictly below one for biased bits.
At an agreement they can cost the full one. The trick is
to track $c/(3^a+3^b)$. When this is small a short prescribed
sequence of agreements can make it large. When it is large,
a small negative power of its size decreases on average
for $p>\log_3 2$.

**Theorem (Lean).** For any given triple the total weight
of pairs that first meet after $s$ steps is at most
$2\rho^s$, for a constant $\rho<1$ depending only on the
bias above this threshold (`Survival.first_meet_exp`).

## Two ways to count the same late loss

If the rival saves **few** steps, only a limited number of
triples need to be checked. Use the theorem on first meetings.
If it saves **many**, apply the earlier count by discarded
prefixes. Both estimates give exponential decay in their
respective ranges. There is also the easy case of a word
whose multiplier first drops below one. Its probability
is exponentially small by positive average growth.

**Theorem (Lean).** The error after $n$ tests decreases at
least exponentially for each fixed bias strictly between
$\log_3 2$ and 1 (`Survival.exponential_error`).

## How many steps would be enough for one bit?

At $p=9/10$ there is now an explicit integer function
(`Multiplier.winningBits`). Its value divided by $2^k$ is
within $2^{-k}$ of the limit. Even one bit already asks for
a calculation on all parity words of length
$481\cdot25(8\cdot20^{20}+1)$ with the constants used in
this proof. This is a sufficient length. It would be a
mistake to read it as a lower bound on the work required.
The [four-step example](../lean/Collatz/WinningMass.lean)
illustrates the calculation at a feasible depth.

**Further consequence (Lean).** The limit is real analytic
throughout this open interval. It cannot be analytic across
the threshold because it vanishes on one side and is positive
on the other.

[Chapter 19](../lean/book/Chapter19.html) ·
[Detailed argument and formal scope](../research_report/late_rivals.md)

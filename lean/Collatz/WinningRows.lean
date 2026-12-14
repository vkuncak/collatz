import Collatz.WinningMass

/-!
# Chapter overview

[Chapter 19](Chapter19.html) compared paths to the
same height. A winning row (`Multiplier.Live`) has
survived every comparison so far. The necessary condition
(`Multiplier.Ballot`) asks only whether every prefix
has multiplier at least one. How much more severe is
the full test?

Choose the probability of an odd step so the logarithm
of the multiplier has mean zero. Then a vanishing
fraction of the total probability survives. **The main
result** is that even after all comparisons this
probability has order $1/\sqrt n$ at time $n$. The
score carried by the winning rows explains the rate.
We start with a tiny complete example, then follow the
first two moments of the score. See the
[comparison with first passage results](related-work.html#lit-inverse).
-/

/-!
# How quickly do winning paths disappear?

Start at each $x$ from $0$ to $2^n-1$ and apply the
shortcut map $T$ exactly $n$ times. At a meeting prefer
the path with the larger multiplier $3^h/2^n$, where
$h$ counts the odd inputs (`oddCount`). For equal
multipliers prefer the smaller start. A row wins if
**no** path from any nonnegative integer reaches its
height in at most $n$ steps with a better claim.
[Chapter 19](Chapter19.html) gave a finite test
(`Multiplier.rejected`) for this comparison.

Group the winning starts by their number of rises
(`Multiplier.winningRows`). Each start stands for one
parity word. With independent rise probability $p$,
each row in group $h$ gets weight $p^h(1-p)^{n-h}$.
Write $W_n(p)$ for the sum of these weights
(`CollatzAnalysis.Survival.wins`, with odds $z=p/(1-p)$).
This is a choice of weights on a complete table.
It makes no assumption about the future of any one start.
-/

namespace Collatz.Multiplier

def winningRows (n h : Nat) :=
  (List.range (2^n)).filter fun x => decide (¬rejected x n ∧ oddCount n x=h)

theorem winningRows_iff {n h x : Nat} :
    x ∈ winningRows n h ↔ x<2^n ∧ ¬Loss x n ∧ oddCount n x=h := by
  simp [winningRows,rejected_iff_loss]

theorem four_steps : (List.range 5).map (winningRows 4) =
    [[], [], [], [7,11], [15]] := by decide +kernel

/-!
The three rows end at $13,20,80$. For example, the
word for $11$ is $1101$ because the inputs are
$11,17,26,13$. Two words have three rises and one has
four. Thus
$$
 W_4(p)=2p^3(1-p)+p^4.
$$
Putting $p=9/10$ recovers $8019/10000$.

## A centered score

Write $\kappa=\log_2 3$, $\alpha=1/\kappa$,
$v=\kappa-1$. The score $S_n=h\kappa-n$
(`CollatzAnalysis.Survival.score`) is the logarithm
in bits of the multiplier. A rise adds $v$ and a
fall subtracts one. A winning path can never have negative
score. At the first negative value the empty path from the
current height has a larger multiplier, and a loss persists.

At $p=\alpha$ the mean increment is zero. Keeping
a path above zero is already unlikely. Can the extra
competition against **all** paths to the same height
change the order of this probability?

**Theorem.** At $p=\alpha$ there exist constants
$a,b>0$ such that, for every $n\ge1$,
$$
 \frac a{\sqrt n}\le W_n(\alpha)\le \frac b{\sqrt n}.
$$
See [the two bounds](results.html#r-critical-order)
(`CollatzAnalysis.Survival.critical_order`). The proof
uses the following weighted sum over the winners
(`CollatzAnalysis.Survival.capital`),
$$
 H_n=\sum_{\text{winning }w}\Pr_\alpha(w)(1+S_n(w)).
$$
The extra one covers the largest fall. If both children of
a winning row are retained, their combined contribution
equals the parent's. A rejected child removes a
nonnegative amount. Hence $H_n$ decreases. The crucial
step is showing that it has a **positive** limit $\Lambda$
[despite all the rejections](results.html#r-positive-reserve).

## Exercise 20.1

**Statement.** Suppose we know $\Lambda>0$ and the
upper estimate $W_n\le b/\sqrt n$ for positive $n$.
Why must there be a matching lower estimate?

<details class="proof" markdown="1">
<summary>Solution</summary>

The increment has variance $v$. Before removing children
the expected square of $1+S$ increases by $v$ for each
surviving row, weighted by its probability. Thus the
sum of squares at step $n$ is at most
$1+v\sum_{j<n}W_j=O(\sqrt n)$. Cauchy–Schwarz gives
$\Lambda^2\le H_n^2\le W_n O(\sqrt n)$.
See [the formal estimate](results.html#r-critical-second).

</details>

## How can a positive amount survive?

First compare just with the empty path at every prefix.
This leaves the ballot words (`Multiplier.Ballot`).
Removing a child of negative score can only **increase**
the total of the score itself. The first rise gives
a positive lower bound that works at every later time.

To make the comparison with all rivals, we need many
of these words to have bounded offset in the affine
formula $T^n(x)=2^{S_n}(x+A)$. A rise at score $s$
adds $2^{-s}/3$ to $A$. Visits close to zero are
therefore the costly ones. [An exponential weight](results.html#r-low-visits)
bounds their combined cost over **all** times.
We can discard words with large $A$ while retaining a
positive amount of $H_n$ for the remaining ballot words.

Assign each remaining word to a winning rival as in
[Chapter 19](Chapter19.html). The rival has score at
least as high. The [bound for delayed sums](results.html#r-delay-sum)
controls repeated uses of the same rival, including
rivals that reached the endpoint at an earlier time.
This gives $\Lambda>0$. It also explains how a
vanishing probability and a positive total coexist.
The mean score **among the winners** grows on the
scale $\sqrt n$.
-/

end Collatz.Multiplier

import Collatz.ReachRight

/-!
# When one height stands alone

At time four start with 6, 7 and 8. The three heights are
$4,13,2$. In the next two positions we get $17,2$.
Both 13 and 17 exceed three times either immediate neighbor.
The test below moves a window with $R$ starts on each side.
Its leftmost start is $x$ and its center is $x+R$. The
integer $L$ is the factor we ask the center to beat.
-/

namespace Collatz.Neighbors

def standsOut (t R L x : Nat) : Bool :=
  (List.range (2*R+1)).all fun j =>
    decide (j = R ∨ L * walk t (x+j) < walk t (x+R))

theorem standsOut_iff (t R L x : Nat) : standsOut t R L x = true ↔
    ∀ j, j ≤ 2*R → j ≠ R → L * walk t (x+j) < walk t (x+R) := by
  simp only [standsOut,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]
  grind

theorem two_peaks : (List.range 5).map (fun j => walk 4 (6+j)) = [4,13,2,17,2] ∧
    standsOut 4 1 3 6 ∧ standsOut 4 1 3 8 := by decide +kernel

/-!
## Count rows by the squares of their heights

Fix the window and the factor. Let $x$ run from 0 to $2^t-1$,
allowing the end of the window to cross $2^t$. Give the
window weight $Y_{x+R}^2$, with $Y_z=T^t(z)$ as before.

**Theorem.** More than **one twentieth** of that weight
eventually comes from windows passing the test
(`Neighbors.standsOut`). This holds for **any** fixed positive
integer factor, even a million. We can also ask for a million
neighbors on either side. The threshold time depends on the
two choices. See [isolated heights](results.html#r-isolated-share).

The result concerns the graph across the starting numbers
at one time. It says nothing about the two times before and
after a high point of one trajectory.

## The price of excluding a window

Take just two positions $i,j$ in the window. Choose a window
with probability proportional to $Y_{x+i}^2$. The chances of
the following two outcomes have [the same limit](results.html#r-neighbor-test).

* The other height is exactly equal to this one.
* The other height is at least a fixed fraction of this one,
  for any fraction in $(0,1]$.

The limit is $\rho(|i-j|)$. Indeed, pairs already matched at
an early time account for as much of the product sum as we
please in the limit. On any additional pair passing the second
test we can bound the square by the product divided by that
fraction. So these extra pairs have vanishing weight.

Now exclude the windows where some other height is at least
$1/L$ times the center. Each positive gap occurs at most twice.
The total excluded share is bounded in the limit by
$2\sum_{d\ge1}\rho(d)$. We need a **strict** improvement over
the bound $1/2$ from the previous lesson on the sum.

## A reason to count whole units

If $e=0.8$ we have room for **zero** positive gaps.
For every $e\ge0$,
$$
 \lfloor e\rfloor \le e,\qquad \lfloor e\rfloor\le e^2.
$$
Use the second estimate after four initial rises and the
first otherwise. Four rises multiply the allowance from
the remaining word by $(2/3)^4$. The [second moment](results.html#r-room-moments)
of that remaining allowance is at most $3/2$. This gives
$$
 \begin{aligned}
 \sum_{d\ge1}\rho(d)
 &\le \tfrac15\sum_{j=0}^3(3/5)^j\\
 &\quad+\tfrac32(2/5)^4\\
 &=296/625<1/2.
 \end{aligned}
$$
Each term of the first sum allows $j$ rises followed by
one fall. The final term allows four rises. See the [sum
over all gaps](results.html#r-gap-series) for the argument
passing from finite words to the limit.

The share that remains has lower limit at least
$1-2\cdot296/625=33/625$, which exceeds $1/20$.

## Exercise 15.3

**Statement.** Suppose $0\le j<4$. Why does the event of
$j$ initial rises followed by a fall contribute at most
$(3/5)^j/5$ to the expected number of whole units?

<details class="proof" markdown="1">
<summary>Solution</summary>

The event has probability $(9/10)^j/10$. The fall changes
the mean of the remaining correction from at most $1/2$
to at most $2$. The initial rises multiply this by
$(2/3)^j$. Multiply the three factors.

</details>
-/

end Collatz.Neighbors

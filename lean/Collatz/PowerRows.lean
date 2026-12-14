import Collatz.WaitingRows

/-!
# Which powers of actual heights do the winners carry?

Return to the full table from $0$ to $2^n-1$ at **exactly**
$n$ shortcut steps. Let $F_s(n)$ be the sum of $Y^s$
over the rows, with $Y=T^n(x)$. Let $G_s(n)$ keep just
the winning rows. Their heights are distinct
(`Multiplier.one_per_height`). The full sum still counts
every occurrence of a repeated height.

For an integer exponent we can calculate both sums using
only natural numbers (`Multiplier.rowPower` and
`Multiplier.keptPower`). At exponent zero the weight of
every row, including zero, is one. At $n=4$ the winners end
at $13,20,80$. Compare how much they contribute as we vary
the exponent.
-/

namespace Collatz.Multiplier

open Neighbors

def rowPower (s n : Nat) := tally n fun x => walk n x ^ s

def keptPower (s n : Nat) :=
  tally n fun x => if rejected x n then 0 else walk n x ^ s

theorem kept_le_full (s n : Nat) : keptPower s n ≤ rowPower s n := by
  unfold keptPower rowPower tally
  induction List.range (2^n) with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    split <;> omega

theorem powers_four : (List.range 3).map (fun s => (keptPower s 4,rowPower s 4)) =
    [(3,16),(113,187),(6969,8097)] := by decide +kernel

/-!
At four steps three rows out of sixteen contribute
$113/187$ of the total height and $6969/8097$ of
the squared height. An exponent between zero and one
also gives more weight to taller rows, though less
sharply. Is a small *positive* exponent enough to
keep a positive limiting share?

## A threshold between counting and summing

**Theorem.** Put $v=\log_2 3-1$ and
$$
 s_*=\log_3(1/v)\simeq 0.488077.
$$
For fixed real $s>0$ the [share of height powers](results.html#r-power-threshold)
$G_s(n)/F_s(n)$ has three regimes.

* For $0<s<s_*$ the share goes to zero exponentially.
* At $s_*$ it is asymptotic to $c/\sqrt n$, with
  the same $c$ as in the waiting-time theorem.
* For $s>s_*$ it tends to a strictly positive number.

In particular even the **square roots** of the heights
give a positive limiting share
(`CollatzAnalysis.Survival.root_column`).
The square root exponent $1/2$ here concerns the weighting
of the height. The square root of $n$ in the middle case
concerns time.

## Exercise 20.3

**Statement.** A word has $h$ rises, and its normalized
endpoint is $R=Y/3^h$. Which rise probability turns
$Y^s$ into $R^s$ times the word probability and a
factor independent of $h$?

<details class="proof" markdown="1">
<summary>Solution</summary>

Choose odds $z=3^s$, hence $p=z/(1+z)$. Then
$$
 \frac{Y^s}{(1+3^s)^n}=p^h(1-p)^{n-h}R^s .
$$
The critical probability $\alpha=1/\log_2 3$
has odds $1/v$, explaining the value $s_*$.
See [the finite identities](results.html#r-power-columns).

</details>

## Why the endpoints still look uniform

After **any** initial word, a sufficiently long block
of new parities makes the normalized endpoint
(`CollatzAnalysis.Mixing.endpoint`) nearly uniform on
$[0,1]$. The same holds for the normalized start $x/2^n$.
Given an accuracy, choose a fixed block length $k$
that works for all initial words. Test for winning
only through $n-k$, then leave those last $k$ steps free.

At and above the critical bias, $W_{n-k}/W_n\to1$.
Thus imposing the last $k$ comparisons removes a
vanishing fraction of the retained probability. This
argument works even at the threshold where $W_n\to0$.
It gives a [conditional uniform distribution](results.html#r-slow-conditioning)
on the winning rows. For each of the two populations
the limiting mean of $R^s$ is $1/(1+s)$.
This factor cancels when comparing the sums.
Below the threshold we only need the upper bound $R^s\le1$.
-/

end Collatz.Multiplier

import Collatz.VisitorGap
import Collatz.TwoSided

/-!
# A faster clock for the next compulsory fall

An exception with $e$ falls can persist at several
odd depths $h$. We need a deadline in terms of $e$.

Start below $2^m$. There must be a fall in $m+1$
steps because $2^{m+1}$ cannot divide $x+1$
(`WordGrowth.compulsory`). How large a starting
value must we allow for the next block?

Even a path made entirely of rises would satisfy
$$
 T^{m+1}(x)+1\le (3/2)^{m+1}(x+1)\le3^{m+1}.
$$
This uses `TwoSided.forward`. Since $3^3<2^5$,
we can take the next bit allowance to be
$d=\lfloor5(m+1)/3\rfloor+1$.
In particular $d+5\le(5/3)(m+5)$.

Induction on the number $b$ of allowed falls now
gives a uniform bound on **time**, for every start
$x<2^m$ and every $n$ with at most $b$ falls:
$$
          n+2(m+5)\le3(m+5)(5/3)^b.
$$
The term $2(m+5)$ lets us pay for the first block
of $m+1$ steps when replacing $m$ by $d$. This
reduces the exponential base from the earlier
[clock bound](Chapter26.html) of two. It is an
upper estimate on time. It supplies no trajectory
coming close to the bound.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {m x n b h e : Nat}

theorem bits_after_chunk (u : x<2^m) :
    walk (m+1) x < 2^(5*(m+1)/3+1) := by
  have a : walk (m+1) x + 1 ≤ 3^(m+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m+1))
    apply Nat.le_trans (TwoSided.forward (m+1) x)
    rw [Nat.mul_comm (2^_)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans u (Nat.pow_le_pow_right (by decide) (by omega)))
  suffices l : 3^(m+1)≤2^(5*(m+1)/3+1) from Nat.le_trans a l
  have j : (3^(m+1))^3 ≤ (2^(5*(m+1)/3+1))^3 := by
    rw [← Nat.pow_mul,Nat.mul_comm _ 3,Nat.pow_mul,← Nat.pow_mul 2]
    apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3^3≤2^5) _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge j (Nat.pow_lt_pow_left g (by decide)))

theorem fall_duration (u : x<2^m) (p : falls n x≤b) :
    3^b*(n+2*(m+5)) ≤ 5^b*(3*(m+5)) := by
  induction b generalizing n m x with
  | zero =>
    have v : n≤m := Nat.le_of_not_gt fun l => Nat.not_le_of_gt (compulsory u l) p
    simp only [Nat.pow_zero,Nat.one_mul]
    omega
  | succ b ih =>
    rcases Nat.lt_or_ge m n with l|l
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show m+1≤n from l)
      rw [falls_add] at p
      have : 0<falls (m+1) x := compulsory u (Nat.lt_succ_self _)
      let d := 5*(m+1)/3+1
      have z := ih (bits_after_chunk u) (show falls t (walk (m+1) x)≤b by omega)
      rw [Nat.pow_succ',Nat.pow_succ, Nat.mul_assoc 3, Nat.mul_assoc (5^b)]
      apply Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_trans
        (Nat.mul_le_mul_left (3^b) (show m+1+t+2*(m+5)≤t+2*(d+5) by unfold d;omega)) z))
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)

/-!
# Adding all the odd depths

For the odd map, take a start's next $h$ odd steps
and record the divisions by two in each jump. The
resulting word determines one class of odd starts.
Let $E_h$ denote the fraction of odd starts in classes
which pass the test for all sufficiently large members,
yet fail it for at least one member. This is
[the finite weighted count](results.html#r-odd-mass)
called `oddMass` in the Mathlib development.

**Theorem (Lean with Mathlib).** We have
$$
     \sum_{h\ge1} 2^h E_h<\infty,\qquad
     h\,2^h E_h\longrightarrow 0.
$$
This is stronger than knowing $2^h E_h$ tends to
zero. For example $1/h$ tends to zero and fails
both stronger tests.

Fix the number $e$ of falls. Each class has weight
$2^{-h-e}$, hence $2^{-e}$ after rescaling. How many
terms could there be?

* **Number of depths.** An exception (`Multiplier.LiftException`)
  starts below $2^{e+2}$ by [Chapter 26](Chapter26.html).
  The time bound with $m=e+2$ gives
  $h\le 3(e+7)(5/3)^e$. This is the Lean theorem below.
* **Number of starts at each depth.** The power-gap
  argument gives a new [cutoff](results.html#r-slow-visitors)
  of $e\,2^{343+\lfloor e/8\rfloor}$. We can bound
  $2^{\lfloor e/8\rfloor}$ by $(9/8)^e$.
  Use this second bound for counting the starts.
  Each one specifies at most one class for these $h,e$.

The product of the two bases, including the weight,
is $(5/3)(9/8)/2=15/16$. A polynomial factor in $e$
times this geometric sequence has finite sum.
For the limit, the same estimate bounds $h$ times
the rescaled contribution of each column $e$, which
eventually vanishes. See the [array lemma](results.html#r-column-deadlines)
and [the two conclusions](results.html#r-odd-total).

[Chapter 33](Chapter33.html) now tests the individual
rows. The [theorem through 646 jumps](results.html#r-no-646)
uses a separate native check.

**Open question** Is the exceptional fraction ever
positive beyond that range? These estimates allow one
small exceptional class at every large depth.
-/

theorem LiftException.short (p : LiftException h e x) (g : GapBelow) :
    3^e*h ≤ 5^e*(3*(e+7)) := by
  have := split_count (h+e) x
  have := p.2.1
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : h≤h+e+2*(e+2+5)))
    (fall_duration (p.small g) (show falls (h+e) x≤e by omega))

end Collatz.Multiplier

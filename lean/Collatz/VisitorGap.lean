import Collatz.FallCharge

/-!
# Chapter overview

Does winning a comparison tell us the *least* start
that can reach a height? [Chapter 26](Chapter26.html)
allows a competitor as much time as it wants, as long
as it uses no more rises than we did. It applies to
the odd map, where one jump takes one rise.

A winning word (one with no `Multiplier.Loss`) works for
all sufficiently large starts in its binary residue
class. There is just one possible exception. The least
positive member could pass the multiplier comparison
and fail the test on actual starting values
(`Multiplier.OddPrefixes`).

We will use the [cost of falls](Chapter27.html) to
bound how often this could happen. The new result
allows us to add the exceptional fractions over **all**
odd depths $h$, even after multiplying each one by
$2^h$. Lean proves convergence of the sum. A separate
question remains whether even one summand is positive.
-/

/-!
# How much could a smaller visitor gain?

We start at $x>0$ and reach $y$ in $n$ steps with $h$
rises and $e$ falls. A visitor from $v\le x$ arrives
in $s$ steps with $a\le h$ rises. Write
$$
             P=3^h2^s,\qquad Q=3^a2^n.
$$
For a winning word, any other visit has $Q<P$
(`Multiplier.visitor_strict`). This is where the
smaller-start rule on ties matters.

The lower estimate on $y+1$ from our row and the
upper estimate on the visitor give
$$
  P(x+1)+2^s e\le 2^{n+s}(y+1)
        \le Qx+P(1+e).
$$
For the upper bound, pay for at most $e$ falls on
the visitor's path (`Multiplier.shifted_charge`).
Every suffix has multiplier at most ours, even
if the visitor takes more time. Thus
$$
              (P-Q)x+2^s e\le Pe .
$$
When $e=0$ a second visit is impossible. For $e>0$
it requires $x<eP/(P-Q)$.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x n v s h a M e k : Nat}

theorem visitor_strict (p : ¬Loss x n) (q : oddCount s v≤oddCount n x)
    (t : walk s v=walk n x) (b : v≤x) (d : ¬(v=x ∧ s=n)) :
    3^oddCount s v*2^n<3^oddCount n x*2^s := by
  have r : 3^oddCount s v*2^n≤3^oddCount n x*2^s :=
    Nat.le_of_not_gt fun g => p ((loss_iff_rises ..).mpr ⟨v,s,q,t,Or.inl g⟩)
  apply Nat.lt_of_le_of_ne r
  intro w
  have l : s≤n := by
    apply Nat.le_of_not_gt
    intro g
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) q))
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) g)
        (Nat.pow_pos (by decide)))) w
  exact d ⟨Nat.le_antisymm b (Nat.le_of_not_gt (fun c =>
    p ⟨v,s,l,q,t,Or.inr ⟨w.symm,c⟩⟩)),(tie_counts l w.symm).1⟩

theorem lower_visit (p : ¬Loss x n) (q : oddCount s v≤oddCount n x)
    (t : walk s v=walk n x) :
    3^oddCount n x*2^s*x + 2^s*falls n x ≤
      3^oddCount s v*2^n*v + 3^oddCount n x*2^s*falls n x := by
  have u := shifted_charge (winner_cap p t q) (split_count n x) (Nat.le_refl _) (Or.inr q)
  have w := Nat.mul_le_mul_left (2^s) (shifted_lower n x)
  rw [t,Nat.mul_add (3^_*2^_),Nat.mul_one,Nat.mul_comm (2^n) (2^s),
    Nat.mul_comm (2^n) (3^_)] at u
  rw [Nat.mul_add,Nat.mul_left_comm (2^s) (3^_),← Nat.mul_assoc (3^_),
    Nat.mul_add,Nat.mul_one,← Nat.mul_assoc (2^s) (2^n)] at w
  have r := Nat.mul_le_mul_left (3^oddCount n x*2^s) (Nat.min_le_right (falls s v) (falls n x))
  omega

theorem fall_room (p : ¬Loss x n) (q : oddCount s v≤oddCount n x)
    (t : walk s v=walk n x) (b : v≤x) :
    (3^oddCount n x*2^s-3^oddCount s v*2^n)*x + 2^s*falls n x ≤
      3^oddCount n x*2^s*falls n x := by
  have w := lower_visit p q t
  have c := Nat.mul_le_mul_left (3^oddCount s v*2^n) b
  have z := Nat.mul_le_mul_right x (winner_cap p t q v s (Nat.le_refl _) (Nat.le_refl _) rfl)
  rw [Nat.mul_comm (2^n) (3^_)] at z
  rw [Nat.sub_mul]
  omega

/-!
# Only small exponents are needed

We want a single bound $M$ on $P/(P-Q)$. If
$P\ge2Q$, any $M\ge2$ works. Otherwise $s<n$,
since $a\le h$ and equality in both counts is
excluded. Write $d=n-s$ and $k=h-a$. Then
$$
       1<P/Q=3^k/2^d<2,\qquad d\le k+e.
$$
If $k\ge 2(e+1)$ then $(3/2)^k\ge2^{e+1}$, a
contradiction. So $k\le2e+1$ and $d\le 3e+1$.
The power comparisons in `Multiplier.CoversGaps`
only have to go that far. Neither $h$ nor $s$ occurs
in the cutoff.

The resulting test (`Multiplier.strict_visitors`)
checks all prefixes via the last endpoint. A visitor
to an earlier endpoint can follow our remaining steps
without exceeding the total rise budget.

## Exercise 32.1

**Statement.** With one fall, which $M$ suffices
if we use the full test through exponent four?

<details class="proof" markdown="1">
<summary>Solution</summary>

For $k=1,2,3,4$ the largest allowed powers of two
below $3^k$ are respectively $2,8,16,16$. The
ratios $3^k/(3^k-2^d)$ are at most $3,9,27/11,81/65$.
Thus $M=9$ works. The [older cutoff](Chapter26.html)
gives eight in this small case. Our gain comes when
many falls are allowed.
</details>
-/

theorem rise_surplus (k e : Nat) (w : 2*(e+1)≤k) : 2*2^(k+e) ≤ 3^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [← Nat.pow_succ',Nat.succ_eq_add_one,show 2*(e+1)+j+e+1=3*(e+1)+j by omega,
    Nat.pow_add,Nat.pow_mul,Nat.pow_add 3,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem fall_cover_at {N : Nat} (c : CoversGaps N M) (m : 2≤M)
    (limit : min n (3*e+1) ≤ N)
    (q : a≤h) (r : h+e=n) (l : a≤s) (t : 3^a*2^n<3^h*2^s) :
    3^h*2^s ≤ M*(3^h*2^s-3^a*2^n) := by
  by_cases f : 2*(3^a*2^n)≤3^h*2^s
  · exact Nat.le_trans (by omega) (Nat.mul_le_mul_right _ m)
  have i : 3^h*2^s=3^a*2^s*3^(h-a) := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le q]
  have j : h-a≤2*e+1 := by
    apply Nat.le_of_not_gt
    intro u
    apply f
    rw [i,Nat.mul_left_comm,Nat.mul_assoc (3^a) (2^s)]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ 2*(2^s*2^((h-a)+e)) := by
        rw [← Nat.pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (rise_surplus _ _ (by omega))
  have b : s<n := by
    apply Nat.lt_of_not_ge
    intro w
    apply f
    by_cases y : a=h
    · rw [y] at t ⊢
      have z := Nat.lt_of_mul_lt_mul_left t
      have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp z
      rw [Nat.mul_left_comm,← Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) v)
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) w)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2≤3))
      (by rw [← Nat.pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega))
  have z : 3^a*2^n=3^a*2^s*2^(n-s) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt b)]
  rw [i,z] at t ⊢
  have p := Nat.lt_of_mul_lt_mul_left t
  have g : 0<h-a := by
    apply Nat.pos_of_ne_zero
    intro v
    rw [v,Nat.pow_zero] at p
    have := Nat.two_pow_pos (n-s)
    omega
  rw [← Nat.mul_sub,Nat.mul_left_comm M]
  exact Nat.mul_le_mul_left _ (c.2 _ _ (by omega) (by omega) g (by omega) p)

theorem fall_cover (c : CoversGaps (3*e+1) M) (m : 2≤M)
    (q : a≤h) (r : h+e=n) (l : a≤s) (t : 3^a*2^n<3^h*2^s) :
    3^h*2^s ≤ M*(3^h*2^s-3^a*2^n) :=
  fall_cover_at c m (Nat.min_le_right _ _) q r l t

theorem strict_visitors (p : ¬Loss x n) (pos : 0<x) (r : falls n x=e)
    (c : CoversGaps (3*e+1) M) (m : 2≤M) (z : M*e≤x) :
    OddPrefixes x n := by
  rw [odd_prefix_iff]
  intro v s b q t
  apply Classical.byContradiction
  intro d
  have l := visitor_strict p q t b d
  have g := split_count n x
  rw [r] at g
  have j := split_count s v
  have w := fall_cover c m q g (by omega : oddCount s v≤s) l
  have u := fall_room p q t b
  rw [r] at u
  by_cases a : e=0
  · rw [a,Nat.mul_zero,Nat.mul_zero] at u
    have := Nat.mul_pos (Nat.sub_pos_of_lt l) pos
    omega
  have f := Nat.mul_pos (Nat.two_pow_pos s) (show 0<e by omega)
  have k := Nat.mul_le_mul_right e w
  rw [Nat.mul_comm M,Nat.mul_assoc (_-_) M] at k
  have j' := Nat.le_trans k (Nat.mul_le_mul_left _ z)
  omega

theorem LiftException.cutoff (p : LiftException h e x)
    (c : CoversGaps (3*e+1) M) (m : 2≤M) :
    x<M*e := by
  have := split_count (h+e) x
  have := p.2.1
  exact Nat.lt_of_not_ge (fun l => p.2.2.2 (strict_visitors p.2.2.1 p.1 (by omega) c m l))

end Collatz.Multiplier

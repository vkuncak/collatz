import Collatz.FallVisitor

/-!
# How many exceptions could there be?

Keep the number $h\ge2$ of odd steps fixed. Let the number
$e$ of falls vary. We count positive starts $x$ whose word
wins at time $h+e$ but fails at least one prefix test
(`Multiplier.LiftException`).

These are the only possible failures when passing from
large copies to all positive copies. There are only finitely
many starts to check. In fact $e<h$, since the endpoint
must be higher than $x$. Also $x<2^{h+e}$, by the test
beyond the first binary period.

With the power gap we can do better. There are fewer
than $2^{e+2}$ positive integers below the new cutoff,
and every winning word grows on every nonempty prefix
in the multiplier sense (`BandRecord.Growing`).
That includes the first $e+2$ steps since $h\ge2$.
So we can use the same list `BandRecord.active` as
for the [correction rows](results.html#r-recovery-list)
and save one bit per twenty steps in the count.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord WordGrowth

variable {x n e h b m : Nat}

def LiftException (h e x : Nat) : Prop :=
  0<x ∧ oddCount (h+e) x=h ∧ ¬Loss x (h+e) ∧ ¬OddPrefixes x (h+e)

theorem winner_growing (p : ¬Loss x n) : Growing n x := by
  intro i l t
  apply Nat.lt_of_le_of_ne (test_bound (no_loss_prefix p l))
  intro v
  have f : 3^oddCount i x%2=1 := by rw [Nat.pow_mod];simp
  have j : 2^i%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 t)
  omega

theorem LiftException.duration (p : LiftException h e x) (a : 0<h) : e<h := by
  have z := odd_finite p.2.2.1 p.1 (by omega) (Nat.le_refl x) (rfl : walk (h+e) x=_)
  rw [p.2.1] at z
  omega

theorem LiftException.range (p : LiftException h e x) : x<2^(h+e) :=
  Nat.lt_of_not_ge (fun v => p.2.2.2 (odd_prefix_large v p.2.2.1))

theorem LiftException.small (p : LiftException h e x) (g : GapBelow) : x<2^(e+2) := by
  have u : falls (h+e) x=e := by have := split_count (h+e) x; have := p.2.1;omega
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.lt_of_not_ge fun l => p.2.2.2 (odd_all_falls g p.2.2.1 (by rw [u];exact l))

theorem LiftException.listed (p : LiftException h e x) (g : GapBelow) (a : 2≤h) :
    x ∈ active (e+2) :=
  mem_active.mpr ⟨p.small g, winner_growing (no_loss_prefix p.2.2.1 (by omega))⟩

theorem small_list (e : Nat) : 2^(e/20)*(active (e+2)).length ≤ 2^(e+2) := by
  suffices l : (2^(e/20)*(active (e+2)).length)^20 ≤ (2^(e+2))^20 from
    Nat.le_of_not_gt (fun bad => Nat.not_lt_of_ge l (Nat.pow_lt_pow_left bad (by decide)))
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (active_size _))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-!
# A deadline for each fall count

For fixed $e$, even this short list disappears when
$h$ is large. To see why, start with any $x<2^m$.
In $m+1$ steps a fall must occur since $x+1$ cannot
be divisible by $2^{m+1}$. Each step at most doubles
the value, so we are now below $2^{2m+1}$. The time
to the next compulsory fall has at most doubled.
Allowing $b$ falls, we obtain the general clock bound
$$
         n+(m+1)\le(m+1)2^{b+1}.
$$
It is deliberately coarse. We need only a deadline
uniform over all starts with the indicated bit bound.

Apply this with $m=e+2$ and $b=e$. Any exception
has $h+e<(e+3)2^{e+1}$ (`Multiplier.exceptionHorizon`).
We will now sum the savings over $e$.
-/

theorem bits_spent (u : x<2^m) (t : Nat) : walk t x < 2^(m+t) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    rw [show walk (t+1) x=T (walk t x) from orbit_succ ..,
      ← Nat.add_assoc,Nat.pow_succ,T]
    split <;> omega

theorem duration_by_falls (u : x<2^m) (p : falls n x≤b) :
    n+(m+1)≤(m+1)*2^(b+1) := by
  induction b generalizing n m x with
  | zero =>
    have v : n≤m := Nat.le_of_not_gt fun l => Nat.not_le_of_gt (compulsory u l) p
    omega
  | succ b ih =>
    have a := Nat.two_pow_pos (b+1)
    rw [Nat.pow_succ,← Nat.mul_assoc]
    rcases Nat.lt_or_ge m n with l|l
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show m+1≤n from l)
      rw [falls_add] at p
      have : 0<falls (m+1) x := compulsory u (Nat.lt_succ_self _)
      have z := ih (bits_spent u (m+1)) (show falls t (walk (m+1) x)≤b by omega)
      rw [show m+(m+1)+1=(m+1)*2 by omega,Nat.mul_right_comm] at z
      omega
    have := Nat.le_mul_of_pos_right (m+1) a
    omega

def exceptionHorizon (e : Nat) := (e+3)*2^(e+1)

theorem LiftException.horizon (p : LiftException h e x) (g : GapBelow) :
    h+e<exceptionHorizon e := by
  have u : falls (h+e) x=e := by have := split_count (h+e) x; have := p.2.1;omega
  have z := duration_by_falls (p.small g) (Nat.le_of_eq u)
  rw [show e+2+1=e+3 from rfl] at z
  unfold exceptionHorizon
  omega

theorem exceptionHorizon_mono {d : Nat} (l : e≤d) :
    exceptionHorizon e ≤ exceptionHorizon d :=
  Nat.mul_le_mul (by omega : e+3≤d+3) (Nat.pow_le_pow_right (by decide) (by omega))

theorem exceptionHorizon_size (e : Nat) :
    exceptionHorizon e ≤ 8*2^(2*e) := by
  have p : e+3≤4*2^e := by have := Nat.lt_two_pow_self (n:=e); omega
  unfold exceptionHorizon
  apply Nat.le_trans (Nat.mul_le_mul_right _ p)
  rw [Nat.mul_assoc,← Nat.pow_add,show e+(e+1)=2*e+1 by omega,Nat.pow_succ]
  omega

end Collatz.Multiplier

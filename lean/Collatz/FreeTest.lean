import Collatz.WordTest

/-!
# Why the profile decision depends only on the word

Suppose a rival arrives by our deadline with **more**
than our $h$ rises. Start it later, deleting just enough
of its initial segment to leave $h$ rises. Now it has
the same number of rises as our path in **less time**.
It still beats us. We do not even need to know how big
the intermediate start is. For example, at time seven
from 95 the rival 31 has six rises. Drop its first
step $31\to47$. Now 47 reaches 182 at time six with
the same five rises as 95.

Conversely, if the rival has at most $h$ rises and
takes more steps, it cannot possibly win. So either
of the two restrictions on rivals suffices for the test
that breaks ties. For the profile test we repeat the
argument with strict comparisons only.
-/

namespace Collatz.Multiplier

open ResidueProduct FirstRows Neighbors

theorem trim {x t h : Nat} (p : h<oddCount t x) :
    ∃ v s, s<t ∧ oddCount s v=h ∧ walk s v=walk t x := by
  induction t generalizing x with
  | zero => simp [oddCount] at p
  | succ t ih =>
    rw [oddCount] at p
    by_cases l : h<oddCount t (T x)
    · obtain ⟨v,s,a,b,c⟩ := ih l
      exact ⟨v,s,by omega,b,c⟩
    exact ⟨T x,t,Nat.lt_succ_self _,by omega,rfl⟩

def Strict (x t : Nat) := ∃ v s, s≤t ∧ oddCount s v≤oddCount t x ∧
    walk s v=walk t x ∧ 3^oddCount t x*2^s < 3^oddCount s v*2^t

theorem more_rises {x t v s : Nat} (e : walk s v=walk t x) (l : s≤t)
    (g : oddCount t x<oddCount s v) : Strict x t := by
  obtain ⟨u,r,p,q,w⟩ := trim g
  refine ⟨u,r,by omega,Nat.le_of_eq q,w.trans e,?_⟩
  rw [q]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega))
    (Nat.pow_pos (by decide))

theorem Strict.loss {x t : Nat} (p : Strict x t) : Loss x t := by
  obtain ⟨v,s,l,b,e,g⟩ := p
  exact ⟨v,s,l,b,e,Or.inl g⟩

theorem loss_iff_deadline (x t : Nat) :
    Loss x t ↔ ∃ v s, s≤t ∧ walk s v=walk t x ∧ Wins v s x t := by
  constructor
  · rintro ⟨v,s,l,_,e,g⟩
    exact ⟨v,s,l,e,g⟩
  rintro ⟨v,s,l,e,g⟩
  rcases Nat.lt_or_ge (oddCount t x) (oddCount s v) with a|a
  · exact (more_rises e l a).loss
  exact ⟨v,s,l,a,e,g⟩

theorem loss_iff_rises (x t : Nat) :
    Loss x t ↔ ∃ v s, oddCount s v≤oddCount t x ∧ walk s v=walk t x ∧ Wins v s x t := by
  constructor
  · rintro ⟨v,s,_,a,e,g⟩
    exact ⟨v,s,a,e,g⟩
  rintro ⟨v,s,a,e,g⟩
  rcases Nat.lt_or_ge t s with l|l
  · have f := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (2^t) (Nat.pow_le_pow_right (by decide : 0<3) a))
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1<2) l)
        (Nat.pow_pos (by decide)))
    unfold Wins Prefer at g
    omega
  exact ⟨v,s,l,a,e,g⟩

theorem profile_next (t y : Nat) : 2*profile t y≤profile (t+1) y := by
  induction t generalizing y with
  | zero => exact (profile_bounds 1 y).1
  | succ t ih =>
    have a := ih (2*y)
    have b := ih (prior y)
    conv => lhs;arg 2;rw [profile]
    conv => rhs;rw [profile]
    rw [Nat.pow_succ' (n:=t+1)]
    split <;> omega

theorem profile_dom {x t s : Nat} (l : s≤t) :
    3^oddCount s x*2^t ≤ profile t (walk s x)*2^s := by
  induction l with
  | refl => exact Nat.mul_le_mul_right _ (profile_ge ..)
  | @step i _ ih =>
    rw [Nat.pow_succ',Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih)
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (profile_next ..))

theorem strict_iff (x t : Nat) : Strict x t ↔ ¬passes x t := by
  constructor
  · rintro ⟨v,s,l,_,e,g⟩ p
    have m := profile_dom (x:=v) l
    rw [e,show profile t (walk t x)=_ from p] at m
    exact Nat.not_lt_of_ge m g
  intro f
  obtain ⟨v,s,l,e,g⟩ := witness_of_loss f
  rcases Nat.lt_or_ge (oddCount t x) (oddCount s v) with a|a
  · exact more_rises e l a
  exact ⟨v,s,l,a,e,g⟩

theorem strict_step (x t : Nat) : Strict (x+2^t) t ↔ Strict x t := by
  have z := walk_lift t x 1
  simp only [Nat.mul_one] at z
  constructor
  · rintro ⟨v,s,l,p,e,g⟩
    rw [z.1] at e
    rw [z.2] at p g
    obtain ⟨u,_,b,c⟩ := rival_down p e
    exact ⟨u,s,l,by omega,b,by rw [c];exact g⟩
  rintro ⟨v,s,l,p,e,g⟩
  obtain ⟨a,b⟩ := rival_lift p e
  exact ⟨_,s,l,by rw [b,z.2];exact p,a.trans z.1.symm,by rw [z.2,b];exact g⟩

theorem passes_step (x t : Nat) : passes (x+2^t) t ↔ passes x t := by
  have a := strict_step x t
  rw [strict_iff,strict_iff] at a
  exact ⟨fun p => Classical.byContradiction (fun d => a.mpr d p),
    fun p => Classical.byContradiction (fun d => a.mp d p)⟩

theorem passes_word (x t : Nat) : passes x t ↔ passes (x%2^t) t := by
  have f (m : Nat) : passes (x%2^t+2^t*m) t ↔ passes (x%2^t) t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,passes_step,ih]
  simpa only [Nat.mod_add_div] using f (x/2^t)

theorem passes_of_survives {x t : Nat} (p : ¬Loss x t) : passes x t := by
  apply Classical.byContradiction
  exact fun q => p (((strict_iff ..).mpr q).loss)

/-!
## What can a tie change?

The multipliers of two paths are equal only if they
have the same numbers of steps and rises. Cancel the
common powers of two. A remaining factor of two on
either side would make an odd number even.

Thus `Multiplier.rejected` checks the very same
comparison as `Multiplier.passes` with just one
extra rule. At equal time and equal rise count keep
only the smallest start for this endpoint.
-/

theorem tie_counts {h a t s : Nat} (l : s≤t) (e : 3^h*2^s=3^a*2^t) :
    s=t ∧ a=h := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.pow_add,Nat.mul_comm (2^s),← Nat.mul_assoc] at e
  have f := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e
  cases d with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at f
    have p := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq f)
    have q := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq f.symm)
    omega
  | succ d =>
    have o : 3^h%2=1 := by rw [Nat.pow_mod];simp
    rw [Nat.pow_succ,← Nat.mul_assoc] at f
    omega

theorem rejected_iff (x t : Nat) :
    rejected x t ↔ ¬passes x t ∨
      ∃ v, v<x ∧ walk t v=walk t x ∧ oddCount t v=oddCount t x := by
  rw [rejected_iff_loss,← strict_iff]
  constructor
  · rintro ⟨v,s,l,a,e,g|⟨b,c⟩⟩
    · exact Or.inl ⟨v,s,l,a,e,g⟩
    obtain ⟨rfl,j⟩ := tie_counts l b
    exact Or.inr ⟨v,c,e,j⟩
  rintro (p|⟨v,c,e,j⟩)
  · exact p.loss
  exact ⟨v,t,Nat.le_refl _,Nat.le_of_eq j,e,Or.inr ⟨by rw [j],c⟩⟩

theorem trim_example :
    walk 3 2=1 ∧ walk 3 10=4 ∧ profile 3 1=8 ∧ profile 3 4=9 ∧
    walk 6 47=182 ∧ oddCount 6 47=5 ∧ ¬passes 95 7 ∧
    walk 6 (15+64)=101 ∧ ¬passes (15+64) 6 := by decide +kernel

end Collatz.Multiplier

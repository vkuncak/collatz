import Collatz.StreamProfile

/-!
# At a fixed depth, how many rises must we remember?

Suppose the prefix has survived, so $3^h\ge2^d$. If
$3^h\ge2^{d+r}$, even taking only falls in the remaining
$r$ steps leaves the coefficient at least one. Otherwise
each possible rise count $h$ gives a different count of
continuations. Indeed after $i$ more falls we test
$2^{d+i}\le3^h$. The first failing date distinguishes
adjacent values of $h$, since $3>2$.

For the converse, every feasible pair of a length $d$ and a
rise count $h$ actually occurs. Put all the rises first and
then all the falls. The smallest multiplier is at one end
of the word. Use the [parity construction](Chapter49.html)
to realize it and keep just the low $d$ bits.
-/

namespace Collatz.Survival

open Coverage

variable {r d h g e : Nat}

theorem realize (cnt : h≤d) (ok : Good d h) :
    ∃ x, x<2^d ∧ ¬Contracts d x ∧ oddCount d x=h := by
  obtain ⟨v,_,_,f⟩ := DropScan.extend 0 0 d h 0
  simp only [Nat.zero_add,oddCount] at f
  refine ⟨v%2^d,Nat.mod_lt _ (Nat.two_pow_pos _),?_,?_⟩
  · intro bad
    have hit := (contract_lift (Nat.le_refl d) _ (v/2^d)).mpr bad
    rw [Nat.mod_add_div] at hit
    obtain ⟨i,l,p⟩ := hit
    rw [f i l] at p
    rcases Nat.le_total i h with a|a
    · rw [Nat.min_eq_left a] at p
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (by decide) _) p
    · rw [Nat.min_eq_right a] at p
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) l) ok) p
  · rw [Bands.reduce,f _ (Nat.le_refl _),Nat.min_eq_right cnt]

theorem plateau (hi : Good (d+r) h) : number r d h=2^r := by
  induction r generalizing d h with
  | zero =>
    have a : 2^d≤3^h := hi
    simp [number,a]
  | succ r ih =>
    have a : 2^d≤3^h := Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right d (r+1))) hi
    rw [number,ite_eq_left a,Nat.pow_succ',Nat.two_mul]
    rw [show d+(r+1)=d+1+r by omega] at hi
    rw [ih hi,ih (h:=h+1) (d:=d+1)
      (Nat.le_trans hi (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))]

theorem strict (ok : Good d h) (lt : h<g) (open' : ¬Good (d+r) h) :
    number r d h<number r d g := by
  have le : 3^h≤3^g := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)
  have good : Good d g := Nat.le_trans ok le
  apply Nat.lt_of_le_of_ne (weaker (Nat.mul_le_mul_right (2^d) le)).le
  intro eq
  have w := ((profile_iff ok good).mp eq).2
  apply open'
  clear open'
  induction r with
  | zero => exact ok
  | succ r ih =>
    have cut : number r d h=number r d g := earlier ok good eq (Nat.le_succ r)
    have val := ih cut ((profile_iff ok good).mp cut).2
    apply w _ (Nat.le_refl _) 0 (Nat.zero_le _)
    have m : 3^(h+1)≤3^g := Nat.pow_le_pow_right (by decide) lt
    rw [Nat.pow_succ] at m
    unfold Good at *
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.add_zero]
    omega

theorem count_key (ok : Good d h) (valid : Good d g) :
    number r d h=number r d g ↔ h=g ∨ Good (d+r) h ∧ Good (d+r) g := by
  constructor
  · intro eq
    rcases Nat.lt_trichotomy h g with l|l|l
    · have p := Classical.byContradiction (fun n => Nat.ne_of_lt (strict ok l n) eq)
      exact Or.inr ⟨p,Nat.le_trans p (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l))⟩
    · exact Or.inl l
    · have p := Classical.byContradiction (fun n => Nat.ne_of_lt (strict valid l n) eq.symm)
      exact Or.inr ⟨Nat.le_trans p (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l)),p⟩
  · rintro (rfl|⟨a,b⟩)
    · rfl
    rw [plateau a,plateau b]

end Collatz.Survival

import CollatzAnalysis.LastStepBound

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Detecting the last drop with the power of two

A list of earlier drops, viewed from its most recent one,
will have a normalized value built from the number one
by repeatedly taking 1 + 2 (2/3)^k x. We need the exact
position of its first nonconstant term. All the normalized
values are odd fractions with denominator a power of three.
-/

def decay : ℚ := 2/3

theorem decay_pos : 0 < decay := by norm_num [decay]

theorem decay_le : decay ≤ 1 := by norm_num [decay]

def oddThird (x : ℚ) : Prop := ∃ m z : ℕ, x * 3^m = 2 * (z:ℚ)+1

theorem odd_one : oddThird 1 := ⟨0,0,by norm_num⟩

theorem odd_nine : oddThird 9 := ⟨0,4,by norm_num⟩

theorem odd_power (m : ℕ) : ∃ z : ℕ, (3:ℚ)^m = 2*z+1 := by
  induction m with
  | zero => exact ⟨0,by norm_num⟩
  | succ m ih =>
    obtain ⟨z,e⟩ := ih
    exact ⟨3*z+1,by rw [pow_succ,e]; push_cast; ring⟩

theorem odd_step {x : ℚ} (p : oddThird x) (k : ℕ) :
    oddThird (1+2*decay^k*x) := by
  obtain ⟨m,z,e⟩ := p
  obtain ⟨s,g⟩ := odd_power (k+m)
  refine ⟨k+m,s+2^k*(2*z+1),?_⟩
  push_cast
  calc
    _ = 3^(k+m) + 2 * 2^k * (x * 3^m) := by
      rw [decay,div_pow,pow_add]
      field_simp
    _ = _ := by rw [e,g]; ring

theorem odd_not_even {x y : ℚ} (p : oddThird x) (q : oddThird y) (s : ℕ) :
    x ≠ 2^(s+1)*y := by
  obtain ⟨m,u,e⟩ := p
  obtain ⟨n,v,f⟩ := q
  obtain ⟨a,g⟩ := odd_power n
  intro h
  have r : 2 * (2*u*a+u+a:ℕ) + 1 = 2 * (2^s * 3^m * (2*v+1)) := by
    apply Nat.cast_injective (R:=ℚ)
    push_cast
    calc
      _ = (2*u+1:ℚ) * (2*a+1) := by ring
      _ = 2 * (2^s * 3^m * (2*v+1)) := by rw [← e,← g,← f,h,pow_succ]; ring
  omega

theorem same_twos {x y : ℚ} (p : oddThird x) (q : oddThird y)
    {a b : ℕ} (e : 2^a*x=2^b*y) : a=b ∧ x=y := by
  have ne : ∀ {a b : ℕ} {x y : ℚ}, oddThird x → oddThird y →
      2^a*x=2^b*y → a<b → False := by
    intro i j u v hu hv E s
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le s
    apply odd_not_even hu hv k
    rw [show i+1+k=i+(k+1) by omega,pow_add,mul_assoc] at E
    exact mul_left_cancel₀ (by positivity) E
  obtain rfl : a=b := le_antisymm (le_of_not_gt (ne q p e.symm)) (le_of_not_gt (ne p q e))
  exact ⟨rfl,mul_left_cancel₀ (by positivity) e⟩

theorem odd_scale {x : ℚ} (p : oddThird x) (k : ℕ) : oddThird (3^k*x) := by
  obtain ⟨m,z,e⟩ := p
  obtain ⟨a,f⟩ := odd_power k
  exact ⟨m,2*a*z+a+z,by rw [mul_assoc,e,f]; push_cast; ring⟩

theorem scaled_odd {x y : ℚ} (p : oddThird x) (q : oddThird y)
    {a e k l : ℕ} (h : 2^a*decay^k*x=2^(a+e)*decay^l*y) :
    k=l+e ∧ x=3^e*y := by
  have b : 2^(a+k)*(3^l*x)=2^(a+e+l)*(3^k*y) := by
    unfold decay at h
    rw [div_pow,div_pow] at h
    field_simp at h
    rw [pow_add,pow_add _ (a+e)]
    convert h using 1 <;> ring
  obtain ⟨u,v⟩ := same_twos (odd_scale p l) (odd_scale q k) b
  have s : k=l+e := by omega
  rw [s,pow_add,mul_assoc] at v
  exact ⟨s,mul_left_cancel₀ (by positivity) v⟩

theorem step_unique {x y : ℚ} (p : oddThird x) (q : oddThird y)
    {k l : ℕ} (e : 1+2*decay^k*x = 1+2*decay^l*y) : k=l ∧ x=y := by
  have t := scaled_odd p q (a:=1) (e:=0) (k:=k) (l:=l)
    (by simpa using add_left_cancel e)
  simpa using t

end

end CollatzAnalysis.Collisions

import CollatzAnalysis.CriticalBudget

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# The same packing inequality with terminal credit

A winning rival has at least as large a score. Multiplication
by $1+S_n$ therefore preserves the earlier counting bound.
We keep the dependence on the prefix length. The weight
assigned to it will be summable even at zero drift.
-/

def price (z : ℝ) : Slip → ℝ
  | s@⟨_,_,_,v,_⟩ => fee z s * (1+score v)

def recover (t : Slip) : Word :=
  if h : ∃ w, records w t then h.choose else []

theorem recover_record {w : Word} {t : Slip} (e : records w t) : recover t=w := by
  rw [recover,dite_eq_left (show ∃ w, records w t from ⟨w,e⟩)]
  exact decode (Exists.choose_spec (show ∃ w, records w t from ⟨w,e⟩)) e

variable {z r : ℝ}

theorem total_price (z : ℝ) (K n : ℕ) :
    (∑ s ∈ slips K n (fun _ _ => True), price z s) =
      ∑ g ∈ range (n+1), ∑ m ∈ range (n-g+1),
        K*(2/(1+z))^g * mass z (front g) m * capital z (n-g-m) := by
  rw [slips,sum_sigma]
  apply sum_congr rfl
  intro g _
  rw [sum_sigma]
  apply sum_congr rfl
  intro m _
  rw [sum_product,mass,capital,assets]
  have e : back (fun _ => True)=Live := by funext;unfold back;simp
  rw [e]
  conv => rhs;lhs;rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [price,fee,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow]
  ring

theorem score_packing (hz : 0<z) (K n : ℕ) :
    assets z (capped K) n ≤
      ∑ g ∈ range (n+1), ∑ m ∈ range (n-g+1),
        K*(2/(1+z))^g * mass z (front g) m * capital z (n-g-m) := by
  let T := slips K n (fun _ _ => True)
  let F := fun w => wt z w * (1+score w)
  have pos (t : Slip) (e : t∈T) : 0≤price z t := by
    obtain ⟨g,m,p,v,j⟩ := t
    simp only [T,slips,mem_sigma,mem_product,mem_pool,back] at e
    have a := score_nonneg e.2.2.2.1.2.1.ballot
    exact mul_nonneg (mul_nonneg (mul_nonneg (wt_nonneg hz p) (wt_nonneg hz v))
      (by positivity)) (by linarith)
  rw [← total_price]
  let J := fun t => max 0 (price z t)
  have q : (∑ t ∈ T, J t)=∑ t ∈ T, price z t :=
    sum_congr rfl fun t h => max_eq_right (pos t h)
  rw [← q]
  apply cover_sum _ _ recover F J (fun _ => le_max_left ..)
  intro w h
  obtain ⟨t,e,a,b⟩ := enough_slips (K:=K) (P:=fun _ => True)
    (Q:=fun _ _ => True) z (by intros;trivial) w h
  refine ⟨t,e,recover_record a,le_trans ?_ (le_max_right ..)⟩
  obtain ⟨g,m,p,v,j⟩ := t
  obtain ⟨u,rfl,k,_⟩ := a
  rw [price,← b]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (score_split k).2.1) (wt_nonneg hz _)

end

end CollatzAnalysis.Survival

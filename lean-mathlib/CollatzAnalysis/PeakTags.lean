import CollatzAnalysis.PeakWords

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# At most three witnesses for any one height

The output lies between one twenty-seventh of its period
and the period. Thus the rise count is determined by the
output and the rise count modulo three. At equal rise count
and equal height a second witness would be a balanced
partner. The correction forces it inside the excluded window.
-/

def tag (w : Word) := (residue w, ones w % 3)

theorem short_rise_gap {e : ℝ} {R n : ℕ} {w v : Word}
    (h : w ∈ retained e R n) (g : v ∈ retained e R n) (p : residue w = residue v) :
    ones w < ones v + 3 := by
  have a := (retained_band h).1
  have c := (retained_band g).2
  rw [p] at a
  by_contra! b
  have f := Nat.pow_le_pow_right (by decide : 0 < 3) b
  rw [pow_add] at f
  norm_num at f
  omega

theorem same_rises {e : ℝ} {R n : ℕ} {w v : Word}
    (h : w ∈ retained e R n) (g : v ∈ retained e R n) (p : tag w = tag v) :
    ones w = ones v := by
  obtain ⟨l,m⟩ := Prod.mk.inj p
  have := short_rise_gap h g l
  have := short_rise_gap g h l.symm
  omega

theorem inside_alone {e : ℝ} {R x d n : ℕ} (q : e≤1)
    (h : inside e R n x) (p : 0<d) (l : d≤R) :
    Collatz.walk n x ≠ Collatz.walk n (x+d) := by
  obtain ⟨a,_,b⟩ := h
  have f := b (R+d) (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩)
  rw [show x-R+(R+d)=x+d by omega, Nat.sub_add_cancel a] at f
  intro g
  rw [g] at f
  exact (not_lt.mpr (mul_le_of_le_one_left (by positivity) q)) f

theorem tag_order {e : ℝ} {R n : ℕ} {w v : Word} (a : 100≤R) (q : e≤1)
    (h : w ∈ retained e R n) (g : v ∈ retained e R n) (p : tag w = tag v) :
    firstSource v ≤ firstSource w := by
  by_contra! t
  obtain ⟨d,m⟩ := Nat.exists_eq_add_of_lt t
  rw [Nat.add_assoc] at m
  have u := retained_data h
  have z := retained_data g
  have meet : Met (d+1) n (firstSource w) := by
    unfold Met
    rw [← m,(row_data u.1).1,(row_data z.1).1,(row_data u.1).2,(row_data z.1).2]
    exact ⟨(Prod.mk.inj p).1,same_rises h g p⟩
  have v1 := (Nat.cast_le (α := ℝ)).mpr (mark_room u.1 meet)
  have v2 := (v1.trans (Nat.floor_le (room_nonneg w))).trans u.2.2.2.1
  have v3 : d+1 ≤ 100 := by exact_mod_cast v2
  exact inside_alone q u.2.1 (Nat.succ_pos _) (v3.trans a) meet.1

theorem tag_injective {e : ℝ} {R n : ℕ} (a : 100≤R) (q : e≤1) :
    Set.InjOn tag (retained e R n) := by
  intro w h v g p
  exact source_inj ((retained_data h).1.trans (retained_data g).1.symm)
    (le_antisymm (tag_order a q g h p.symm) (tag_order a q h g p))

def destinations (e : ℝ) (R n : ℕ) := (retained e R n).image residue

def distinctMass (e : ℝ) (R n : ℕ) :=
  ∑ y ∈ destinations e R n, paid n y

theorem pay_tags {e : ℝ} {R n : ℕ} (a : 100≤R) (q : e≤1) :
    ∑ w ∈ retained e R n, paid n (residue w) ≤ 3*distinctMass e R n := by
  let B := (destinations e R n) ×ˢ (range 3)
  have p (w : Word) (h : w ∈ retained e R n) : tag w ∈ B :=
    mem_product.mpr ⟨mem_image.mpr ⟨w,h,rfl⟩,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  apply le_trans (inject_sum tag (tag_injective a q) p (fun t => paid n t.1)
    (fun _ _ => paid_nonneg ..))
  unfold B distinctMass
  rw [sum_product,mul_sum]
  apply sum_le_sum
  intro y _
  simp

theorem distinct_lower {R : ℕ} (a : 100≤R) {e : ℝ} (p : 0<e) (q : e≤1) :
    ∀ᶠ n in atTop, 1/500 < distinctMass e R n := by
  filter_upwards [retained_mass R p q] with n hn
  linarith [pay_tags (n := n) a q]

theorem distinct_upper (R n : ℕ) (e : ℝ) : distinctMass e R n ≤ 1 := by
  apply le_trans (sum_image_le_of_nonneg fun _ _ => paid_nonneg ..)
  apply le_trans _ (draw nine n).total.le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show retained e R n ⊆ (draw nine n).support from filter_subset ..)
    (fun w _ _ => (draw nine n).nonneg w))
  apply sum_le_sum
  intro w hw
  rw [paid_row (retained_data hw).1]
  obtain ⟨b,c⟩ := endpoint_mem w
  exact mul_le_of_le_one_right ((draw nine n).nonneg w) (by nlinarith)

end

end CollatzAnalysis.Pairs

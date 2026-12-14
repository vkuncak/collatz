import CollatzAnalysis.Shortfall
import CollatzAnalysis.AdjacentCounts

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Combining disjoint output layers above a height threshold

At step t let the starts have t+1 bits. A threshold of
3^(t-d) accepts exactly the layers with at most d falls.
The height determines the layer, even when several starts
give the same height. This makes the sum of the individual
height counts exact.
-/

def topValues (t d : ℕ) := (Peaks.highRows t d).image (walk t)

theorem top_first {t : ℕ} (pos : 0<t) :
    topValues t 0 = heights 0 t := by
  rw [topValues,all_heights,add_zero]
  congr 1
  ext x
  rw [Peaks.high_by_budget pos,mem_bandRows,add_zero,Nat.le_zero]

theorem top_step {t d : ℕ} (lt : d+1<t) :
    topValues t (d+1) = topValues t d ∪ heights (d+1) (t-(d+1)) := by
  rw [topValues,topValues,all_heights,Nat.sub_add_cancel lt.le,← image_union]
  congr 1
  ext x
  rw [mem_union,Peaks.high_by_budget lt,Peaks.high_by_budget (by omega : d<t),
      mem_bandRows,Nat.sub_add_cancel lt.le]
  grind

theorem top_apart {t d : ℕ} (lt : d+1<t) :
    Disjoint (topValues t d) (heights (d+1) (t-(d+1))) := by
  rw [disjoint_left,topValues,all_heights,Nat.sub_add_cancel lt.le]
  intro y p q
  obtain ⟨x,px,rfl⟩ := mem_image.mp p
  obtain ⟨z,pz,e⟩ := mem_image.mp q
  obtain ⟨_,h⟩ := Peaks.mem_high.mp px
  rw [mem_bandRows,Nat.sub_add_cancel lt.le] at pz
  have u := (upper_band_iff pz.1 (by omega : d<t)).mpr (by rwa [e])
  omega

theorem top_size {t d : ℕ} (lt : d<t) :
    (topValues t d).card = ∑ i ∈ range (d+1), (heights i (t-i)).card := by
  induction d with
  | zero => simp [top_first lt]
  | succ d ih =>
    rw [top_step lt,card_union_of_disjoint (top_apart lt),sum_range_succ,ih (by omega)]

theorem zero_layer (h : ℕ) : (heights 0 h).card=1 := by
  have p : (lists 0 h).card=1 := by simp [list_size]
  obtain ⟨u,e⟩ := card_eq_one.mp p
  simp [heights,e]

def losses (d t : ℕ) := (Peaks.highRows t d).card - (topValues t d).card

def excessLoss (d t : ℕ) := ∑ i ∈ range d, deficitCount i (t-(i+1))

theorem value_le_rows (d t : ℕ) :
    (topValues t d).card ≤ (Peaks.highRows t d).card :=
  card_image_le

theorem loss_plus (d t : ℕ) :
    losses d t + (topValues t d).card = (Peaks.highRows t d).card :=
  Nat.sub_add_cancel (value_le_rows d t)

theorem zero_loss {t : ℕ} (p : 0<t) : losses 0 t=0 := by
  simp [losses,top_first p,Peaks.high_count p,zero_layer]

theorem step_loss {d t : ℕ} (lt : d+1<t) :
    losses (d+1) t + 1 =
      losses d t + (t-1).choose d + deficitCount d (t-(d+1)) := by
  have p : d<t := by omega
  have a := loss_plus d t
  have b := loss_plus (d+1) t
  rw [Peaks.high_count p] at a
  rw [Peaks.high_count lt,sum_range_succ,top_step lt,card_union_of_disjoint (top_apart lt)] at b
  have lo := last_bound d (t-(d+1))
  have c : t.choose (d+1) = (t-1).choose d + (t-1).choose (d+1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1≤t)]
    exact Nat.choose_succ_succ ..
  unfold deficitCount ceiling
  unfold ceiling at lo
  rw [show t-(d+1)+d=t-1 by omega] at lo ⊢
  omega

theorem top_losses {t d : ℕ} (lt : d+1<t) :
    losses (d+1) t + (d+1) = (Peaks.highRows (t-1) d).card + excessLoss (d+1) t := by
  rw [Peaks.high_count (by omega : d<t-1)]
  unfold excessLoss
  induction d with
  | zero =>
    have e := step_loss lt
    rw [zero_loss (by omega)] at e
    simpa using e
  | succ d ih =>
    have e := step_loss lt
    have q := ih (by omega)
    rw [sum_range_succ,sum_range_succ (f:=fun i => deficitCount i (t-(i+1)))]
    omega

theorem excess_zero_iff {t d : ℕ} (lt : d<t) :
    excessLoss d t = 0 ↔ d≤3 ∨ t≤6 := by
  rw [excessLoss,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  have z (i : ℕ) : deficitCount i (t-(i+1)) = 0 ↔
      i≤2 ∨ t-(i+1)≤1 ∨ i=3 ∧ t-(i+1)=2 := by
    rw [deficitCount,Nat.sub_eq_zero_iff_le,← ceiling_iff]
    exact ⟨fun h => le_antisymm (last_bound ..) h,fun e => e.ge⟩
  constructor
  · intro p
    by_cases h : 3<d
    · have w := (z 3).mp (p 3 (mem_range.mpr h))
      omega
    · omega
  · intro p i h
    have := mem_range.mp h
    exact (z i).mpr (by omega)

theorem least_loss {t d : ℕ} (lt : d+1<t) :
    (Peaks.highRows (t-1) d).card ≤ losses (d+1) t + (d+1) := by
  rw [top_losses lt]
  exact Nat.le_add_right ..

theorem least_loss_iff {t d : ℕ} (lt : d+1<t) :
    losses (d+1) t + (d+1) = (Peaks.highRows (t-1) d).card ↔ d+1≤3 ∨ t≤6 := by
  rw [top_losses lt,Nat.add_eq_left,excess_zero_iff lt]

theorem excess_lower {b t : ℕ} (l : b+7≤t) :
    (t-6).choose (b+1) ≤ excessLoss (b+4) t := by
  have w := shortfall_lower b (t-(b+7))
  rw [show t-(b+7)+(b+1)=t-6 by omega,show t-(b+7)+3=t-(b+4) by omega] at w
  unfold excessLoss
  exact le_trans w (single_le_sum (f:=fun i => deficitCount i (t-(i+1)))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : b+3<b+4)))

end

end CollatzAnalysis.Collisions

import CollatzAnalysis.HighCover
import Collatz.PadClimbs

namespace CollatzAnalysis.Peaks

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.WordGrowth Near

/-!
# Counting above a fixed-time threshold

Use exactly t steps and the band of (t+1)-bit starts. Each word
occurs once. The height threshold corresponds to a bound on
the number of falls. All sets use the actual shortcut map.
-/

def highRows (t d : ℕ) :=
  (Ico (2^t) (2^(t+1))).filter fun x => 3^(t-d) ≤ walk t x

def highPoints (t d m g : ℕ) :=
  (highRows t d).filter (prominent t d m g)

def highHeights (t d m g : ℕ) := (highPoints t d m g).image (walk t)

theorem mem_high {x d t : ℕ} :
    x ∈ highRows t d ↔ bits (t+1) x ∧ 3^(t-d) ≤ walk t x := by
  simp only [highRows,mem_filter,mem_Ico,bits,Nat.add_sub_cancel]

theorem high_by_budget {x d t : ℕ} (dt : d<t) :
    x ∈ highRows t d ↔ bits (t+1) x ∧ falls t x ≤ d := by
  rw [mem_high]
  exact and_congr_right fun sz => (upper_band_iff sz dt).symm

theorem mem_point {x d m g t : ℕ} :
    x ∈ highPoints t d m g ↔ prominent t d m g x :=
  ⟨fun h => (mem_filter.mp h).2,fun h =>
    mem_filter.mpr ⟨mem_high.mpr ⟨h.1.size,h.2.1⟩,h⟩⟩

theorem high_inj (t d m g : ℕ) : Set.InjOn (walk t) ↑(highPoints t d m g) := by
  intro x hx y hy h
  exact (mem_point.mp hy).2.2.2 _ (mem_point.mp hx).1.size h

theorem height_count (t d m g : ℕ) :
    (highHeights t d m g).card = (highPoints t d m g).card :=
  card_image_of_injOn (high_inj t d m g)

theorem at_most_rows (t d m g : ℕ) :
    (highHeights t d m g).card ≤ (highRows t d).card := by
  rw [height_count]
  exact card_le_card (filter_subset ..)

theorem layer {t j d : ℕ} (dt : d<t) (jd : j≤d) :
    (highRows t d).filter (fun x => falls t x=j) =
      (Near.level t (t-j)).image upperStart := by
  ext x
  rw [mem_filter,high_by_budget dt,mem_image]
  constructor
  · rintro ⟨⟨sz,_⟩,e⟩
    obtain ⟨w,l,rfl⟩ := in_upper_band sz
    have c := path_count (upper_path w)
    rw [l] at c
    refine ⟨w,Near.mem_level.mpr ⟨l,?_⟩,rfl⟩
    have h := split_count t (upperStart w)
    omega
  · rintro ⟨w,h,rfl⟩
    obtain ⟨l,u⟩ := Near.mem_level.mp h
    have f := upper_falls w
    have sz := upper_start_size w
    rw [l,u] at f
    rw [l] at sz
    exact ⟨⟨sz,by omega⟩,by omega⟩

theorem layer_size {t j d : ℕ} (dt : d<t) (jd : j≤d) :
    ((highRows t d).filter (fun x => falls t x=j)).card=t.choose j := by
  rw [layer dt jd,card_image_of_injOn,Near.level_size,Nat.choose_symm (jd.trans dt.le)]
  intro v hv w hw eq
  exact upper_start_inj ((Near.mem_level.mp hv).1.trans (Near.mem_level.mp hw).1.symm) eq

theorem high_count {t d : ℕ} (dt : d<t) :
    (highRows t d).card = ∑ j ∈ range (d+1), t.choose j := by
  have f : Set.MapsTo (falls t) ↑(highRows t d) ↑(range (d+1)) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le ((high_by_budget dt).mp hx).2)
  rw [card_eq_sum_card_fiberwise f]
  exact sum_congr rfl fun _ h => layer_size dt (Nat.le_of_lt_succ (mem_range.mp h))

/-!
# Injection of the shorter words into actual heights

Every inserted rise belongs to one of the first two climbs.
The only length restriction below is built into the lower
binomial coefficient, which vanishes when there is no room.
-/

theorem padded_count {d m : ℕ} (pos : 0<d) (room : d≤m) (g t : ℕ) :
    (t-reserve d m g).choose d ≤ (highHeights t d m g).card := by
  let s := t-reserve d m g
  by_cases le : d≤s
  · have place : s+reserve d m g=t := by unfold s at *; omega
    have stats (w : Word) (h : w ∈ Near.level s (s-d)) :
        w.length+reserve d m g=t ∧ ones w+d=w.length := by
      obtain ⟨l,c⟩ := Near.mem_level.mp h
      omega
    change s.choose d ≤ _
    rw [← Nat.choose_symm le,← Near.level_size]
    apply card_le_card_of_injOn (fun v => walk t (upperStart (stretch d m g v)))
    · intro v hv
      exact mem_image.mpr ⟨_,mem_point.mpr
        (short_word_peak room pos (stats _ hv).1 (stats _ hv).2),rfl⟩
    · intro w hw v hv h
      have e := (Near.mem_level.mp hv).1.trans (Near.mem_level.mp hw).1.symm
      exact peak_height_inj room pos (stats _ hv).1 (stats _ hv).2 e h
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le)]
    exact Nat.zero_le _

end

end CollatzAnalysis.Peaks

import CollatzAnalysis.HighBand
import Collatz.LongDigit

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Count every witness for a height

Enumerate the weakly decreasing digit lists of length h
with entries at most d. The first digit partitions them
into disjoint sets. This verifies the executable carry count
against the sizes of the actual fibers of the output map.
-/

def lists (d : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | h+1 => (range (d+1)).biUnion fun b => (lists b h).image (List.cons b)

theorem mem_lists {u : List ℕ} {d h : ℕ} :
    u ∈ lists d h ↔ u.length=h ∧ legal d u := by
  induction h generalizing u d with
  | zero =>
    cases u <;> simp [lists,legal]
  | succ h ih =>
    cases u with
    | nil => simp [lists]
    | cons a u =>
      simp [lists,ih,legal,and_comm,and_left_comm,and_assoc]

theorem sum_lists {M : Type} [AddCommMonoid M] (f : List ℕ → M) (d h : ℕ) :
    ∑ u ∈ lists d (h+1), f u =
      ∑ b ∈ range (d+1), ∑ v ∈ lists b h, f (b::v) := by
  rw [lists,sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image (by simp [Set.InjOn])
  · intro a _ b _ ne
    rw [Function.onFun,disjoint_left]
    intro v x y
    obtain ⟨u,_,rfl⟩ := mem_image.mp x
    obtain ⟨w,_,eq⟩ := mem_image.mp y
    exact ne (List.cons.inj eq).1.symm

theorem sum_step {M : Type} [AddCommMonoid M] (f : List ℕ → M) (d h : ℕ) :
    ∑ u ∈ lists (d+1) (h+1), f u = (∑ u ∈ lists d (h+1), f u) +
      ∑ u ∈ lists (d+1) h, f ((d+1)::u) := by
  rw [sum_lists,sum_lists,sum_range_succ _ (d+1)]

theorem count_routes (u : List ℕ) (s : ℕ) (q : ℤ) :
    routes s q u = ∑ v ∈ lists s u.length, if pass u v q then 1 else 0 := by
  induction u generalizing s q with
  | nil => rw [routes,List.length_nil,lists,sum_singleton]; rfl
  | cons a u ih =>
    rw [routes,candidates,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
        List.length_cons,sum_lists]
    apply sum_congr rfl
    intro b _
    by_cases ok : 3 ∣ num a b q
    · simp only [pass,ok,ite_true,ih]
    · simp [pass,ok]

def mult (d h y : ℕ) := ((lists d h).filter fun v => output d v=y).card

def heights (d h : ℕ) := (lists d h).image (output d)

theorem mult_eq {d h : ℕ} {u : List ℕ} (p : u ∈ lists d h) :
    multiplicity d u=mult d h (output d u) := by
  obtain ⟨l,ok⟩ := mem_lists.mp p
  rw [Fibers.multiplicity,count_routes,l,mult]
  symm
  refine Eq.trans (by simpa only [Nat.cast_id] using
    (sum_boole (R:=ℕ) (fun v => output d v=output d u) (lists d h)).symm) ?_
  apply sum_congr rfl
  intro v e
  obtain ⟨s,r⟩ := mem_lists.mp e
  simp only [test_output ok r (l.trans s.symm),eq_comm (a:=output d u)]

theorem mult_pos {d h y : ℕ} (p : y ∈ heights d h) : 0 < mult d h y := by
  obtain ⟨u,q,rfl⟩ := mem_image.mp p
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨q,rfl⟩⟩

end

end CollatzAnalysis.Collisions

import CollatzAnalysis.LoopDistance
import CollatzAnalysis.WitnessBound
import Collatz.LoopSpacing

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Count continuations of a pair of reversed lists

Each allowed digit pair determines a unique successor.
The count at positive length is the sum of shorter counts
over those successors. We also isolate the first step in
the last-step intersection problem.
-/

def continuations (s : PairState) (n : ℕ) : ℕ :=
  ∑ u ∈ lists s.a n, ∑ v ∈ lists s.b n, if pass u v s.q then 1 else 0

def children (s : PairState) : Finset PairState :=
  (((range (s.a+1)) ×ˢ range (s.b+1)).filter fun p =>
    3 ∣ Fibers.num p.1 p.2 s.q).image (fun p => nextPair s.q p.1 p.2)

theorem mem_children {s t : PairState} : t ∈ children s ↔ Move s t := by
  rw [move_iff]
  simp only [children,mem_image,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨l,r⟩,p⟩,rfl⟩
    exact ⟨l,r,p,rfl⟩
  · rintro ⟨l,r,p,e⟩
    exact ⟨(t.a,t.b),⟨⟨l,r⟩,p⟩,e.symm⟩

theorem cont_zero (s : PairState) : continuations s 0 = 1 := by
  rw [continuations,lists,lists,sum_singleton,sum_singleton]; rfl

theorem add_pair (s : PairState) (a b n : ℕ) :
    (∑ u ∈ lists a n, ∑ v ∈ lists b n,
        if pass (a::u) (b::v) s.q then 1 else 0) =
      if 3 ∣ Fibers.num a b s.q then continuations (nextPair s.q a b) n else 0 := by
  by_cases e : 3 ∣ Fibers.num a b s.q
  · simp only [e,pass,continuations,nextPair,ite_true]
    rfl
  · simp [e,pass]

theorem cont_succ (s : PairState) (n : ℕ) :
    continuations s (n+1) = ∑ t ∈ children s, continuations t n := by
  conv_lhs => rw [continuations,sum_lists]
  rw [children,sum_image]
  · rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro a ha
    simp only [sum_lists (d:=s.b) (h:=n)]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => add_pair s a b n
  · intro p _ q _ e
    exact Prod.ext (congrArg PairState.a e) (congrArg PairState.b e)

def matching (d h : ℕ) :=
  ((lists (d+1) h) ×ˢ lists d (h+1)).filter fun p =>
    pass ((d+1)::p.1) p.2 0

theorem matching_size (d h : ℕ) :
    (matching d h).card =
      ∑ b ∈ range (d+1), if 3 ∣ Fibers.num (d+1) b 0
        then continuations (nextPair 0 (d+1) b) h else 0 := by
  rw [matching,card_filter,sum_product]
  simp only [sum_lists (d:=d) (h:=h)]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => add_pair ⟨d,d,0⟩ (d+1) b h

theorem matching_image (d h : ℕ) :
    (matching d h).image (fun p => output (d+1) p.2) = overlap d h := by
  ext y
  rw [in_overlap]
  simp only [mem_image,matching,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨p,q⟩,e⟩,f⟩
    exact ⟨u,p,v,q,e,f⟩
  · rintro ⟨u,p,v,q,e,f⟩
    exact ⟨(u,v),⟨⟨p,q⟩,e⟩,f⟩

theorem overlap_le_pairs (d h : ℕ) : (overlap d h).card ≤ (matching d h).card := by
  rw [← matching_image]
  exact card_image_le

theorem pairs_witnesses (d h y : ℕ) :
    ((matching d h).filter fun p => output (d+1) p.2=y).card ≤
      mult (d+1) (h+1) y * mult (d+1) (h+1) y := by
  rw [mult,← card_product]
  apply card_le_card_of_injOn (fun p => ((d+1)::p.1,p.2))
  · rintro ⟨u,v⟩ m
    simp only [mem_coe,mem_filter,matching,mem_product,mem_lists] at m
    obtain ⟨⟨⟨⟨l,x⟩,⟨g,z⟩⟩,e⟩,f⟩ := m
    have a : legal (d+1) ((d+1)::u) := ⟨le_rfl,x⟩
    have b := legal_more z
    have t := (test_output a b (by simp [l,g])).mp e
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_lists.mpr ⟨congrArg Nat.succ l,a⟩,t.trans f⟩,
      mem_filter.mpr ⟨mem_lists.mpr ⟨g,b⟩,f⟩⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
    simpa using e

theorem pairs_le_overlap (d h : ℕ) :
    (matching d h).card ≤ (2^(d+1)-1)^2 * (overlap d h).card := by
  have r : ∀ p ∈ matching d h, output (d+1) p.2 ∈ overlap d h := by
    rw [← matching_image]
    exact fun p hp => mem_image_of_mem _ hp
  have z := sum_fiberwise_of_maps_to (g:=fun p : List ℕ × List ℕ => output (d+1) p.2) r (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at z
  rw [← z]
  refine le_trans (b:=∑ _ ∈ overlap d h, (2^(d+1)-1)^2) ?_ (by simp [mul_comm])
  apply sum_le_sum
  intro y _
  rw [sq]
  exact (pairs_witnesses d h y).trans (Nat.mul_le_mul (positive_mult_bound (Nat.succ_pos _) _ _) (positive_mult_bound (Nat.succ_pos _) _ _))

end

end CollatzAnalysis.Collisions

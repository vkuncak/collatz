import Collatz.Sparse.Search
import Collatz.Sparse.Growth
import Collatz.Sparse.Depth

/-!
# Recurrence at every prescribed depth and at the current index's own depth

The adaptive test (`Sparse.Adaptive`) asks an index $k$ to pass the backwards
test (`Sparse.Ad`) at its own depth $d(k)$. On an orbit of $F$ avoiding zero
there are arbitrarily late visits that pass both a fixed requested depth and
their own test. Indeed one can restart the hitting argument after any finite
prefix. The next adaptive visit or zero is computable (`Sparse.sparseStep`).
-/
namespace Collatz.Sparse

/-- The index $k$ passes the ternary filter at the depth chosen from its own size. -/
def Adaptive (k : Nat) : Prop := Ad (depth k) k

instance (k : Nat) : Decidable (Adaptive k) := by unfold Adaptive; infer_instance

theorem adaptive_projects {d k : Nat} (hd : 3 ≤ d) (h : 3^d ≤ k) (hk : Adaptive k) :
    Ad d (k % 3^d) :=
  (ad_mod _ _).mpr (ad_nested hd (depth_ge h) hk)

/-- A record with sufficiently many prior odd steps passes both tests. -/
theorem joint_record {x t : Nat} (hx : InSix x) (ht : Record x t)
    (d : Nat) (hd : 3 ≤ d)
    (big : ((317 * (d + 3*(x.log2+1)) : Nat) : Int) ≤ score x t) :
    InS (walk t x) ∧ Ad d (walk t x / 27) ∧ Adaptive (walk t x / 27) := by
  unfold score at big
  have ho : 3*(x.log2+1) ≤ oddCount t x := by omega
  have enough := depth_covered ho
  refine ⟨ht.1.inS,record_ad hx ht hd (by omega),?_⟩
  exact record_ad hx ht (min_depth _) (by omega)

/-- At one visit we can require both an arbitrary fixed depth and the
depth chosen from the size of the index at that very visit. -/
theorem joint_hits (d : Nat) (hd : 3 ≤ d) :
    IndexHits (fun k => Ad d k ∧ Adaptive k) := by
  intro x hx hn
  obtain ⟨s,hs⟩ := reaches_six hx hn
  have pos := walk_pos hx s
  have tail : ¬ Reaches T (walk s x) 1 :=
    fun h => hn (Reaches.trans ⟨s,rfl⟩ h)
  obtain ⟨a,ha⟩ := score_large pos tail (317 * (d + 3*((walk s x).log2+1)))
  obtain ⟨b,hb,visit⟩ := recurrent_six pos tail a
  obtain ⟨t,_,recT,le⟩ := record_in_prefix visit
  refine ⟨s+t,?_⟩
  rw [walk, orbit_add]
  exact joint_record hs recT d hd (Int.le_trans (ha b hb) le)

theorem ad_hits (d : Nat) (hd : 3 ≤ d) : IndexHits (Ad d) := by
  intro x hx hn
  obtain ⟨t,hs,a,_⟩ := joint_hits d hd x hx hn
  exact ⟨t,hs,a⟩

theorem adaptive_hits : IndexHits Adaptive := by
  intro x hx hn
  obtain ⟨t,hs,_,a⟩ := joint_hits 3 (by decide) x hx hn
  exact ⟨t,hs,a⟩

theorem joint_recurrent (d : Nat) (hd : 3 ≤ d) {k : Nat}
    (hk : ¬ Reaches indexStep k 0) (n : Nat) :
    ∃ i, n < i ∧ Ad d (orbit indexStep i k) ∧ Adaptive (orbit indexStep i k) :=
  (joint_hits d hd).tails hk n

theorem ad_recurrent (d : Nat) (hd : 3 ≤ d) {k : Nat}
    (hk : ¬ Reaches indexStep k 0) (n : Nat) :
    ∃ i, n < i ∧ Ad d (orbit indexStep i k % 3^d) := by
  obtain ⟨i,hi,h⟩ := (ad_hits d hd).tails hk n
  exact ⟨i,hi,(ad_mod d _).mpr h⟩

theorem adaptive_recurrent {k : Nat} (hk : ¬ Reaches indexStep k 0) (n : Nat) :
    ∃ i, n < i ∧ Adaptive (orbit indexStep i k) :=
  adaptive_hits.tails hk n

theorem adaptive_sufficient :
    (∀ k, Adaptive k → Reaches indexStep k 0) ↔ CollatzConjecture :=
  adaptive_hits.conjecture

theorem ad_sufficient (d : Nat) (hd : 3 ≤ d) :
    (∀ k, Ad d k → Reaches indexStep k 0) ↔ CollatzConjecture :=
  (ad_hits d hd).conjecture

/-- First strictly positive F-visit to the adaptive set or to zero. -/
def sparseStep := adaptive_hits.step

theorem sparseStep_spec (k : Nat) :
    0 < adaptive_hits.gap k ∧ sparseStep k = orbit indexStep (adaptive_hits.gap k) k ∧
    (sparseStep k = 0 ∨ Adaptive (sparseStep k)) ∧
    ∀ i, 0 < i → i < adaptive_hits.gap k →
      ¬(orbit indexStep i k = 0 ∨ Adaptive (orbit indexStep i k)) :=
  adaptive_hits.spec k

theorem sparseStep_periodic (k : Nat) :
    Periodic sparseStep k ↔ (k = 0 ∨ Adaptive k) ∧ Periodic indexStep k :=
  adaptive_hits.periodic k

theorem sparseStep_reaches (k : Nat) :
    Reaches sparseStep k 0 ↔ Reaches indexStep k 0 :=
  adaptive_hits.reaches k

end Collatz.Sparse

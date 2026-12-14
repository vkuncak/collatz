import CollatzAnalysis.AllBands
import Collatz.RecordCount
import Collatz.Modification

/-!
# The late-record list is the change set of the modified map

For each positive start $x$, look at the first $d=\lfloor\log_2 x\rfloor$
steps. The coefficient is greater than one on all nonempty prefixes
if and only if there is **no actual drop below the start** by step $d$.

This bounded case of the classical coefficient question identifies
two sets from different problems. The list for all late band records
coincides exactly with the places where the modification in Chapter 7
changes the rule. No delay table or native computation is needed.

For $d<19$ we check only pairs of counts. All higher ranges follow
from the existing order certificates, including the Gelfond bound.
-/

namespace CollatzAnalysis.Comparison

open Collatz Collatz.BandRecord Collatz.WordComparison Collatz.WordGrowth

theorem initial_gap :
    ∀ t < 19, ∀ h ≤ t, 0 < t → 3^h ≤ 2^t → 0 < 2^t-3^h ∧ t-h ≤ 2^t-3^h := by
  decide +kernel

theorem log_accuracy {d : ℕ} (lo : 19 ≤ d) : Accurate (2^d) d := by
  by_cases h : d ≤ 2500
  · exact at_19.higher_floor (Nat.pow_le_pow_right (by decide) lo) h
  exact Accurate.higher_floor (growing (u:=d/2) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)

theorem above_start {x d t : ℕ} (start : 2^d ≤ x) (pos : 0<t) (le : t ≤ d)
    (stay : ∀ i, i ≤ t → x ≤ walk i x) : 2^t < 3^oddCount t x := by
  have high : Floor (2^d) t x := fun i h _ => start.trans (stay _ h)
  by_cases lo : 19 ≤ d
  · rcases Accurate.comparison (log_accuracy lo) pos le high with a | a
    · have := stay _ (Nat.le_refl _)
      omega
    exact a.2
  by_contra! low
  have u := split_count t x
  obtain ⟨p,g⟩ := initial_gap t (by omega) (oddCount t x) (by omega) pos low
  have a := gap_cost (ratio (W:=1) high (by simpa using stay _ (Nat.le_refl _)))
  rw [Nat.mul_one] at a
  have short : 2^t < 2*(2^d+1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have bad := Nat.mul_lt_mul_of_pos_right short p
  rw [Nat.mul_comm (2^t)] at bad
  exact (Nat.not_le_of_gt bad) (a.trans (Nat.mul_le_mul_right _ (by omega)))

theorem active_iff {x d b : ℕ} (start : 2^d ≤ x) (le : b ≤ d) :
    Growing b x ↔ ∀ i, i ≤ b → x ≤ walk i x := by
  constructor
  · intro g i bound
    by_cases h : i=0
    · subst i; exact Nat.le_refl _
    have a := bigger (W:=1) (x:=x) (t:=i) (by simpa using g i bound (by omega))
    rw [one_mul] at a
    omega
  intro stay i bound pos
  exact above_start start pos (bound.trans le) fun j lt => stay _ (lt.trans bound)

theorem changed_iff {d x : ℕ} (pos : 0 < d) (sx : bits (d+1) x) :
    Modification.Change x ↔ Growing d x := by
  have lower : 2^d ≤ x := by simpa using sx.1
  have big : 2 ≤ x := (show 2 ≤ 2^d by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) pos).trans lower
  have eq : x.log2=d := by
    have l := (Nat.le_log2 (by omega : x ≠ 0)).mpr lower
    have u := (Nat.log2_lt (by omega : x ≠ 0)).mpr sx.2
    omega
  rw [Modification.change_iff,eq,active_iff lower (Nat.le_refl d)]
  exact and_iff_right big

theorem list_iff {d r x : ℕ} (pos : 0<d) (late : d ≤ r) :
    x ∈ starts d r ↔ bits (d+1) x ∧ Modification.Change x := by
  rw [mem_starts,late_possible pos late]
  exact and_congr_right fun sx => (changed_iff pos sx).symm

theorem change_index {x : ℕ} :
    Modification.Change x ↔ ∃ d, 0<d ∧ x ∈ starts d d := by
  constructor
  · intro c
    have hx := c.large
    have h := (Nat.le_log2 (show x≠0 by omega)).mpr (show 2^1 ≤ x by omega)
    refine ⟨x.log2,h,(list_iff h (Nat.le_refl _)).mpr ⟨?_,c⟩⟩
    unfold bits
    rw [Nat.add_sub_cancel]
    exact ⟨(Nat.le_log2 (by omega : x≠0)).mp (Nat.le_refl _),
      (Nat.log2_lt (by omega : x≠0)).mp (Nat.lt_succ_self _)⟩
  rintro ⟨d,h,g⟩
  exact ((list_iff h (Nat.le_refl _)).mp g).2

theorem list_sufficient :
    (∀ d, 0<d → ∀ x, x ∈ starts d d → Reaches T x 1) ↔ CollatzConjecture := by
  rw [← Modification.sufficient]
  exact ⟨fun a x c => (change_index.mp c).elim fun d h => a d h.1 x h.2,
    fun a d p x g => a _ (change_index.mpr ⟨d,p,g⟩)⟩

theorem list_recurrent {x : ℕ} (hx : 0<x) (hn : ¬ Reaches T x 1) (n : ℕ) :
    ∃ i d, n < i ∧ 0<d ∧ walk i x ∈ starts d d := by
  obtain ⟨i,gt,c⟩ := Modification.recurrent hx hn n
  obtain ⟨d,p,g⟩ := change_index.mp c
  exact ⟨i,d,gt,p,g⟩

end CollatzAnalysis.Comparison

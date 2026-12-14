import CollatzAnalysis.PeakRate
import Collatz.PeakValues

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification Mixing

/-!
# Comparing the integer test with the two sets in the proof

The executable test uses the actual rise count and the
height at the center. The retained witnesses pass it.
Every value it returns lies in the prescribed band.
-/

def found (r L n : ℕ) := (peakValues n r L).toFinset

def fraction (L : ℕ) : ℝ := 1/(L:ℝ)

theorem fraction_mem {L : ℕ} (p : 0<L) : 0 < fraction L ∧ fraction L ≤ 1 :=
  ⟨by unfold fraction; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast p)⟩

theorem central_iff {n : ℕ} {w : Word} (l : w.length=n) :
    centralCount n (ones w) ↔ typical w := by
  rw [centralCount,typical,centered,l]
  have t : 100*ones w^2 + 81*n^2 ≤ 180*ones w*n + 3600*n ↔
      (100:ℝ)*ones w^2 + 81*n^2 ≤ 180*ones w*n + 3600*n := by norm_cast
  rw [t]
  constructor <;> intro h <;> nlinarith

theorem window_test {L : ℕ} (p : 0<L) (n r x : ℕ) :
    standsOut n r L x = true ↔ apart (fraction L) (window r) r n x := by
  have v (a b : ℕ) : L*a < b ↔ (a:ℝ) < fraction L * b := by
    rw [fraction,div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast Iff.rfl
  rw [standsOut_iff]
  constructor
  · intro h j hj
    obtain ⟨t,k⟩ := mem_erase.mp hj
    exact (v ..).mp (h j (Nat.le_of_lt_succ (mem_range.mp k)) t)
  intro h j l g
  exact (v ..).mpr (h j (mem_erase.mpr ⟨g,mem_range.mpr (by omega)⟩))

theorem found_iff {L : ℕ} (p : 0<L) (r n y : ℕ) :
    y ∈ found r L n ↔ ∃ w : Word, w.length=n ∧ inside (fraction L) r n (firstSource w) ∧
      typical w ∧ 3^ones w ≤ 27*residue w ∧ residue w=y := by
  rw [found,List.mem_toFinset,peakValues_iff]
  constructor
  · rintro ⟨x,l,s,t⟩
    obtain ⟨w,m,rfl⟩ := row_exists l
    have h := mem_words.mp m
    obtain ⟨u,a⟩ := row_data h
    rw [highPeak,decide_eq_true_eq,window_test p,u,a,central_iff h] at s
    exact ⟨w,h,⟨s.1,s.2.1,s.2.2.1⟩,s.2.2.2.1,s.2.2.2.2,a.symm.trans t⟩
  rintro ⟨w,h,⟨l,g,b⟩,d,m,rfl⟩
  obtain ⟨u,a⟩ := row_data h
  refine ⟨firstSource w,by omega,?_,a⟩
  rw [highPeak,decide_eq_true_eq,window_test p,u,a,central_iff h]
  exact ⟨l,g,b,d,m⟩

theorem kept_in_test {L : ℕ} (p : 0<L) (r n : ℕ) :
    destinations (fraction L) (r+100) n ⊆ found r L n := by
  intro y h
  obtain ⟨w,u,rfl⟩ := mem_image.mp h
  obtain ⟨l,g,b⟩ := retained_data u
  exact (found_iff p ..).mpr ⟨w,l,inside_restrict (by omega) g,b.1,(retained_band u).1,rfl⟩

theorem test_in_band {L : ℕ} (p : 0<L) (r n : ℕ) :
    found r L n ⊆ peaks (fraction L) r n := by
  intro y h
  obtain ⟨w,l,g,b,k,rfl⟩ := (found_iff p ..).mp h
  have t := (row_data l).2
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (by have := g.2.1; omega),g,?_⟩,t⟩
  rw [t]
  exact window_from_word l b k

theorem found_mass (r : ℕ) {L : ℕ} (p : 0<L) :
    ∀ᶠ n in atTop, 1/500 < ∑ y ∈ found r L n, paid n y := by
  obtain ⟨u,v⟩ := fraction_mem p
  filter_upwards [distinct_lower (R := r+100) (by omega) u v] with n hn
  exact lt_of_lt_of_le hn (sum_le_sum_of_subset_of_nonneg (kept_in_test p r n)
    fun _ _ _ => paid_nonneg ..)

theorem found_card (n r L : ℕ) :
    (found r L n).card = (peakValues n r L).length :=
  List.toFinset_card_of_nodup (peakValues_nodup ..)

theorem list_bounds (r : ℕ) {L : ℕ} (p : 0<L) :
    countBounds (fun n => (peakValues n r L).length) := by
  filter_upwards [found_mass r p] with n h
  have inc := test_in_band p r n
  have u : ∑ y ∈ found r L n, paid n y ≤ 1 := by
    apply le_trans _ (peak_upper (fraction L) r n)
    exact sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => paid_nonneg ..
  rw [← found_card]
  exact count_by_mass n _ (fun _ m => (peak_iff.mp (inc m)).1) h u

theorem list_rate (r : ℕ) {L : ℕ} (p : 0<L) :
    Tendsto (fun n : ℕ => Real.log (peakValues n r L).length / n) atTop (𝓝 exponent) :=
  rate_from_counts (list_bounds r p)

theorem list_squares (r : ℕ) {L : ℕ} (p : 0<L) :
    ∀ᶠ (n : ℕ) in atTop, (10:ℝ)^n / 500 < ∑ y ∈ (peakValues n r L).toFinset, (y:ℝ)^2 := by
  filter_upwards [found_mass r p] with n h
  simp only [paid,found,← sum_div] at h
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul] at h
  rwa [div_lt_iff₀ (by norm_num)]

end

end CollatzAnalysis.Pairs

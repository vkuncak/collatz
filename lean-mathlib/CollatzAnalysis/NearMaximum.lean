import CollatzAnalysis.ColumnBound

/-!
# The order of the high count and the time needed to see it

For starts below b·2^(m+1), consider the distinct values at
least b·3^h through column m+1. If h/m stays a fixed amount
above three quarters, their number is comparable to b times
the binomial coefficient m choose h. The fraction already
seen by m−d has a bound tending to zero just in d.
-/

namespace CollatzAnalysis.Near

open Finset Filter Topology

noncomputable def remaining (r : ℝ) (d : ℕ) :=
  (r^d+(d:ℝ)*r^d*(1-r))/(1-r)^2

theorem remaining_pos {r : ℝ} (p : 0<r) (q : r<1) (d : ℕ) : 0<remaining r d := by
  have : 0<1-r := sub_pos.mpr q
  unfold remaining
  positivity

theorem remaining_zero {r : ℝ} (p : 0<r) (q : r<1) :
    Tendsto (remaining r) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one p.le q
  have b := tendsto_self_mul_const_pow_of_lt_one p.le q
  simpa [remaining] using! (a.add (b.mul_const (1-r))).div_const ((1-r)^2)

theorem remaining_step {r : ℝ} (q : r<1) (d : ℕ) :
    remaining r d = ((d:ℝ)+1)*r^d+remaining r (d+1) := by
  have : 0<1-r := sub_pos.mpr q
  rw [remaining,remaining,pow_succ]
  push_cast
  field_simp
  ring

theorem remaining_sum {r : ℝ} (p : 0<r) (q : r<1) (d n : ℕ) :
    (∑ l ∈ (range n).filter (d≤·), ((l:ℝ)+1)*r^l) ≤ remaining r d := by
  have t : (∑ l ∈ (range n).filter (d≤·), ((l:ℝ)+1)*r^l) + remaining r (max d n)
      = remaining r d := by
    simp only [sum_filter]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      by_cases e : d≤n
      · rw [ite_eq_left e,add_assoc, max_eq_right (by omega : d≤n+1),← remaining_step q]
        rwa [max_eq_right e] at ih
      rw [ite_eq_right e,add_zero,max_eq_left (by omega : n+1≤d)]
      rwa [max_eq_left (by omega : n≤d)] at ih
  linarith [remaining_pos p q (max d n)]

theorem cover_bound (b d : ℕ) {m h : ℕ} {u : ℝ} (p : 1<u) (e : Steep m h u) :
    ((cover b m h d).card:ℝ) ≤
      2*(3+u)^2*b*m.choose h*remaining (ratio u) d := by
  obtain ⟨a,q⟩ := ratio_range p
  rw [cover]
  have l := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le
    (s:=(range (m+1)).filter (d≤·)) (t:=fun j => candidates b (m-j) j h))
  rw [Nat.cast_sum] at l
  apply l.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (remaining_sum a q d (m+1)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro j mem
  have k := mem_range.mp (mem_filter.mp mem).1
  exact candidates_le b p e (by omega)

theorem high_count (b : ℕ) {m h : ℕ} {u : ℝ} (p : 1<u) (e : Steep m h u) :
    b*m.choose h ≤ 3*(high b m h).card ∧
    ((high b m h).card:ℝ) ≤ 4*(3+u)^2/(1-ratio u)^2*b*m.choose h := by
  refine ⟨high_lower b (e.thirds p.le),?_⟩
  have f := Nat.cast_le (α:=ℝ) |>.mpr (high_le_cover b m h)
  push_cast at f
  apply f.trans
  convert mul_le_mul_of_nonneg_left (cover_bound b 0 p e) (by norm_num : (0:ℝ)≤2) using 1
  simp [remaining]
  ring

noncomputable def shareBound (u : ℝ) (d : ℕ) :=
  6*(3+u)^2*remaining (ratio u) d

theorem early_fraction (b d : ℕ) {m h : ℕ} {u : ℝ} (p : 1<u) (e : Steep m h u) :
    ((early b m h d).card:ℝ) ≤ shareBound u d*(high b m h).card := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (early_covered b m h d))
  have k := Nat.cast_le (α:=ℝ) |>.mpr (high_count b p e).1
  push_cast at k
  obtain ⟨v,q⟩ := ratio_range p
  have z := remaining_pos v q d
  apply (a.trans (cover_bound b d p e)).trans
  unfold shareBound
  convert mul_le_mul_of_nonneg_left k
    (by positivity : 0≤2*(3+u)^2*remaining (ratio u) d) using 1 <;> ring

theorem late {u : ℝ} (p : 1<u) : Tendsto (shareBound u) atTop (𝓝 0) := by
  obtain ⟨v,q⟩ := ratio_range p
  simpa [shareBound] using! (remaining_zero v q).const_mul (6*(3+u)^2)

theorem steep_for {p : ℝ} (a : 3/4<p) (c : p<1) :
    ∃ u : ℝ, 1<u ∧ ∀ m h : ℕ, p*m≤h → h≤m → Steep m h u := by
  let u := (18+4*p)/21
  have t : 1<u := by unfold u; linarith
  have k : u≤2 := by unfold u; linarith
  have g : 3*u^3 ≤ 4*p := by
    have l : u^2+u+1 ≤ 7 := by nlinarith
    have z := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr t.le)
    unfold u at z ⊢
    linarith
  have s : 3*u^3*(1-p) ≤ p :=
    (mul_le_mul_of_nonneg_right g (sub_nonneg.mpr c.le)).trans
      (by nlinarith)
  refine ⟨u,t,?_⟩
  intro m h l b
  refine ⟨b,?_⟩
  have z : (m-h:ℝ)≤(1-p)*m := by linarith
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0≤3*u^3)).trans
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right s (by positivity)).trans l)

theorem uniform_count {p : ℝ} (a : 3/4<p) (c : p<1) :
    ∃ C : ℝ, 0<C ∧ ∀ b m h : ℕ, p*m≤h → h≤m →
      b*m.choose h ≤ 3*(high b m h).card ∧ ((high b m h).card:ℝ) ≤ C*b*m.choose h := by
  obtain ⟨u,t,r⟩ := steep_for a c
  have z := sub_pos.mpr (ratio_range t).2
  exact ⟨4*(3+u)^2/(1-ratio u)^2,by positivity,fun b m h q l => high_count b t (r m h q l)⟩

theorem uniform_time {p ε : ℝ} (a : 3/4<p) (c : p<1) (e : 0<ε) :
    ∃ d : ℕ, ∀ b m h : ℕ, p*m≤h → h≤m →
      ((early b m h d).card:ℝ) ≤ ε*(high b m h).card := by
  obtain ⟨u,t,r⟩ := steep_for a c
  obtain ⟨d,l⟩ := ((late t).eventually (gt_mem_nhds e)).exists
  exact ⟨d,fun b m h q k => (early_fraction b d t (r m h q k)).trans
    (mul_le_mul_of_nonneg_right l.le (by positivity))⟩

end CollatzAnalysis.Near

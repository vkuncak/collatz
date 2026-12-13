import CollatzAnalysis.Forms
import CollatzAnalysis.Reals

/-!
# Positive sums at the place 2

Here the first coordinate is chosen for its low binary cost.
It need not be the largest. A relation between the first coordinate
and the other terms therefore needs to be handled, even if it
contains the first coordinate. Positivity lets us do so without
ever discarding the first coordinate.
-/

namespace CollatzAnalysis

/-- The same rational S-adic Subspace Theorem as in Forms, now with
a height bound on **all** coordinates. For fixed coefficients, an
unbounded form value implies an unbounded vector. -/
def SubspaceHeight : Prop :=
  ∀ (I : Finset ℕ) (L : Form) (r : ℕ), L.1 ≠ 0 → 0 < r →
    ∃ (K : ℕ) (exceptions : Finset Form),
    ∀ (u h U H t : ℕ) (f : ℕ → Column),
      0 < u → u ≤ 2^U →
      K < max (u*3^h) (evalForm I L (u*3^h) f).natAbs →
      u*3^h ≤ 2^H → (∀ i ∈ I, (f i).valid ∧ (f i).val ≤ 2^H) →
      (2:ℤ)^t ∣ evalForm I L (u*3^h) f →
      r*(U + ∑ i ∈ I, (f i).cost) + H < r*t →
      ∃ E ∈ exceptions, relation I E (u*3^h) f

theorem SubspaceHeight.atTwo (st : SubspaceHeight) : SubspaceAtTwo := by
  intro I L r nz pos
  obtain ⟨K,F,exc⟩ := st I L r nz pos
  refine ⟨K,F,?_⟩
  intro u h U H t f p lo large hi val
  exact exc u h U H t f p lo (large.trans_le (le_max_left _ _)) hi
    (fun i hi' => ⟨(val i hi').1,(val i hi').2.trans hi⟩)

/-- A positive leading coefficient and nonnegative coefficients on all the selected columns. -/
def PositiveForm (I : Finset ℕ) (L : Form) : Prop :=
  0 < L.1 ∧ ∀ i ∈ I, 0 ≤ L.2 i

/-- Orient the exceptional relation so its first coefficient is nonpositive. -/
def orient (E : Form) : Form :=
  if E.1 ≤ 0 then E else (-E.1,fun i => -E.2 i)

theorem orient_relation {E : Form} {I : Finset ℕ} {X : ℕ} {f : ℕ → Column}
    (rel : relation I E X f) :
    (orient E).1 ≤ 0 ∧ relation I (orient E) X f := by
  unfold orient
  split
  · exact ⟨by assumption,rel⟩
  · rename_i h
    refine ⟨by dsimp; omega, .inl (by dsimp; omega), ?_⟩
    simpa only [evalForm,neg_mul,Finset.sum_neg_distrib,← neg_add,neg_zero] using congrArg Neg.neg rel.2

theorem Column.val_pos {a : Column} (h : a.valid) : 0 < a.val :=
  Nat.mul_pos (by positivity) h.1

private theorem positive_term {E : Form} {I : Finset ℕ} {X : ℕ} {f : ℕ → Column}
    (xp : 0 < X) (val : ∀ i ∈ I, (f i).valid)
    (first : E.1 ≤ 0) (rel : relation I E X f) :
    ∃ j ∈ I, 0 < E.2 j := by
  by_contra! bad
  have rest : ∀ i ∈ I, E.2 i * (f i).val ≤ 0 := fun i hi =>
    mul_nonpos_of_nonpos_of_nonneg (bad i hi) (by positivity)
  have vanish := rel.2
  unfold evalForm at vanish
  rcases rel.1 with a|⟨j,mem,ne⟩
  · have s := Finset.sum_nonpos rest
    have m := mul_neg_of_neg_of_pos (show E.1 < 0 by omega) (show 0 < (X:ℤ) by positivity)
    omega
  · have p := Column.val_pos (val j mem)
    have s := Finset.sum_neg' rest ⟨j,mem,mul_neg_of_neg_of_pos
      (lt_of_le_of_ne (bad j mem) ne) (by positivity)⟩
    have q := mul_nonpos_of_nonpos_of_nonneg first (show 0 ≤ (X:ℤ) by positivity)
    omega

/-- Clear the coefficient of j. Unlike the version with a dominant
coordinate, the exceptional relation may involve the first column. -/
def cancelTerm (L E : Form) (j : ℕ) : Form :=
  (E.2 j * L.1 - L.2 j * E.1, fun i => E.2 j * L.2 i - L.2 j * E.2 i)

/-- Among the positive entries of the oriented relation, take j
minimizing Lⱼ/Eⱼ. This keeps every new coefficient nonnegative. -/
theorem choose_term {I : Finset ℕ} {L E : Form} (good : PositiveForm I L)
    (first : E.1 ≤ 0) (existsPos : ∃ j ∈ I, 0 < E.2 j) :
    ∃ j ∈ I, 0 < E.2 j ∧ PositiveForm (I.erase j) (cancelTerm L E j) := by
  let J := I.filter (fun i => 0 < E.2 i)
  have nonempty : J.Nonempty := by
    obtain ⟨i,hi,p⟩ := existsPos
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,p⟩⟩
  obtain ⟨j,hj,small⟩ := J.exists_min_image (fun i => (L.2 i:ℚ) / (E.2 i:ℚ)) nonempty
  obtain ⟨mem,p⟩ := Finset.mem_filter.mp hj
  have ll := good.2 j mem
  refine ⟨j,mem,p,sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ll first)
    (mul_pos p good.1)),?_⟩
  intro i hi
  have orig := Finset.mem_of_mem_erase hi
  have n := good.2 i orig
  change 0 ≤ E.2 j * L.2 i - L.2 j * E.2 i
  apply sub_nonneg.mpr
  by_cases ip : 0 < E.2 i
  · have h := small i (Finset.mem_filter.mpr ⟨orig,ip⟩)
    have cmp := (div_le_div_iff₀ (show 0 < (E.2 j:ℚ) by exact_mod_cast p)
      (show 0 < (E.2 i:ℚ) by exact_mod_cast ip)).mp h
    rw [mul_comm (E.2 j)]
    exact_mod_cast cmp
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ll (not_lt.mp ip)) (mul_nonneg p.le n)

theorem cancelTerm_value {I : Finset ℕ} {L E : Form} {X : ℕ} {f : ℕ → Column}
    {j : ℕ} (mem : j ∈ I) (vanish : evalForm I E X f = 0) :
    evalForm (I.erase j) (cancelTerm L E j) X f = E.2 j * evalForm I L X f := by
  calc
    _ = E.2 j * evalForm I L X f - L.2 j * evalForm I E X f := by
      unfold evalForm cancelTerm
      dsimp only
      rw [← Finset.add_sum_erase I (fun i => L.2 i*(f i).val) mem,
          ← Finset.add_sum_erase I (fun i => E.2 i*(f i).val) mem]
      simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
      ring
    _ = _ := by rw [vanish,mul_zero,sub_zero]

/-- No comparison between the coordinates is required. The form
has to be positive on the first coordinate and nonnegative on the
others. The cutoff depends only on dimension, coefficients and
precision, even when some new coefficients are zero. -/
theorem positive_budget (st : SubspaceHeight) (I : Finset ℕ) (L : Form)
    (r : ℕ) (good : PositiveForm I L) (pr : 0 < r) :
    ∃ K : ℕ, ∀ (u h U H t : ℕ) (f : ℕ → Column),
      0 < u → u ≤ 2^U → u*3^h ≤ 2^H →
      K < (evalForm I L (u*3^h) f).natAbs →
      (∀ i ∈ I, (f i).valid ∧ (f i).val ≤ 2^H) →
      (2:ℤ)^t ∣ evalForm I L (u*3^h) f →
      r*t ≤ r*(U + ∑ i ∈ I, (f i).cost) + H := by
  classical
  induction I using Finset.strongInductionOn generalizing L with
  | _ I ih =>
    obtain ⟨K,F,exc⟩ := st I L r good.1.ne' pr
    have sub (E : Form) : ∃ k : ℕ, ∀ (u h U H t : ℕ) (f : ℕ → Column),
        0 < u → u ≤ 2^U → u*3^h ≤ 2^H →
        k < (evalForm I L (u*3^h) f).natAbs →
        (∀ i ∈ I, (f i).valid ∧ (f i).val ≤ 2^H) →
        (2:ℤ)^t ∣ evalForm I L (u*3^h) f → relation I E (u*3^h) f →
        r*t ≤ r*(U + ∑ i ∈ I, (f i).cost) + H := by
      have first : (orient E).1 ≤ 0 := by unfold orient; split <;> (try dsimp) <;> omega
      by_cases yes : ∃ j ∈ I, 0 < (orient E).2 j
      · obtain ⟨j,mem,p,new⟩ := choose_term good first yes
        obtain ⟨k,smaller⟩ := ih _ (Finset.erase_ssubset mem) _ new
        refine ⟨k,?_⟩
        intro u h U H t f pos lo hi high vals dv van
        have eq := cancelTerm_value (L:=L) mem (orient_relation van).2.2
        have scale : 0 < ((orient E).2 j).natAbs := Int.natAbs_pos.mpr p.ne'
        have bound := smaller u h U H t f pos lo hi
          (by rw [eq,Int.natAbs_mul]; exact high.trans_le (Nat.le_mul_of_pos_left _ scale))
          (fun i h => vals i (Finset.mem_of_mem_erase h)) (by rw [eq]; exact dvd_mul_of_dvd_right dv _)
        rw [← Finset.add_sum_erase I (fun i => (f i).cost) mem]
        exact bound.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_left _ _) _)) _)
      · refine ⟨0,?_⟩
        intro u h U H t f pos _ _ _ vals _ van
        exact (yes (positive_term (by positivity) (fun i h => (vals i h).1) first
          (orient_relation van).2)).elim
    let cut := fun E => Classical.choose (sub E)
    refine ⟨max K (F.sup cut),?_⟩
    intro u h U H t f pos lo hi large vals dv
    by_contra! fail
    have hit := ((le_max_left _ _).trans_lt large).trans_le (le_max_right (u*3^h) _)
    obtain ⟨E,hE,van⟩ := exc u h U H t f pos lo hit hi vals dv fail
    have le : cut E ≤ max K (F.sup cut) :=
      (Finset.le_sup (f:=cut) hE).trans (le_max_right _ _)
    exact fail.not_ge (Classical.choose_spec (sub E) u h U H t f pos lo hi
      (le.trans_lt large) vals dv van)

/-- A uniform bound on the binary valuation of any sufficiently large
positive sum with at most d auxiliary terms. The distinguished term
needs no comparison in size with the other summands. -/
theorem sum_budget (st : SubspaceHeight) (d r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ (u h U H t : ℕ) (w : List Column),
      w.length ≤ d → 0 < u → u ≤ 2^U → (∀ a ∈ w, a.valid) →
      K < u*3^h + (w.map Column.val).sum →
      u*3^h + (w.map Column.val).sum ≤ 2^H →
      2^t ∣ u*3^h + (w.map Column.val).sum →
      r*t ≤ r*(U + (w.map Column.cost).sum) + H := by
  let L : Form := (1,fun _ => 1)
  have budget (n : ℕ) := positive_budget st (Finset.range n) L r
    ⟨by decide,fun _ _ => by show (0:ℤ) ≤ 1; decide⟩ pr
  let cut := fun n => Classical.choose (budget n)
  let K := (Finset.range (d+1)).sup cut
  refine ⟨K,?_⟩
  intro u h U H t w len pos lo good large hi dv
  have le : cut w.length ≤ K := Finset.le_sup (f:=cut) (Finset.mem_range.mpr (by omega))
  have vals : ∀ i ∈ Finset.range w.length, (col w i).valid ∧ (col w i).val ≤ 2^H := by
    intro i mem
    have m := col_mem (Finset.mem_range.mp mem)
    exact ⟨good _ m, (List.le_sum_of_mem (List.mem_map.mpr ⟨_,m,rfl⟩)).trans
      ((Nat.le_add_left _ _).trans hi)⟩
  have ev : evalForm (Finset.range w.length) L (u*3^h) (col w) =
      ((u*3^h + (w.map Column.val).sum : ℕ):ℤ) := by
    rw [← list_sum]
    simp [evalForm,L]
  rw [← list_sum]
  apply Classical.choose_spec (budget w.length) u h U H t (col w) pos lo
    ((Nat.le_add_right _ _).trans hi) _ vals
  · rw [ev]; exact_mod_cast dv
  · rw [ev,Int.natAbs_natCast]; exact le.trans_lt large

end CollatzAnalysis

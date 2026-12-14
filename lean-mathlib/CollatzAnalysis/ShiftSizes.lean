module

public import CollatzAnalysis.ShiftExtrema

/-!
# From two lengths to arbitrarily small lengths

If an increment of $F$ over an interval of length $d$ tends
to $dc$, then adjacent intervals can be added or subtracted.
We want short lengths with this property. If $a/b$ is
irrational, the remainders of $0,a,2a,\ldots$ on division
by $b$ are all distinct. Divide $[0,b)$ into short bins.
Eventually two of these remainders share a bin. Their
positive difference is short and inherits the limiting
increment from the original two lengths.
-/

@[expose] public section

namespace CollatzAnalysis.Shifts

open Filter Topology

def Length (F : ℝ → ℝ) (c d : ℝ) : Prop :=
  Tendsto (jump F d) atTop (𝓝 (d*c))

def Separate (a b : ℝ) : Prop := ∀ m n : ℕ, 0<m → (m:ℝ)*a ≠ n*b

variable {F : ℝ → ℝ} {c d e a b : ℝ}

theorem Length.zero (F : ℝ → ℝ) (c : ℝ) : Length F c 0 := by
  unfold Length jump
  simp

theorem Length.add (h : Length F c d) (g : Length F c e) : Length F c (d+e) := by
  unfold Length at *
  rw [add_mul]
  refine (h.add (g.comp (shift_top tendsto_id d))).congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,id,jump,add_assoc]
  ring

theorem Length.neg (h : Length F c d) : Length F c (-d) := by
  unfold Length at *
  rw [neg_mul]
  refine (h.comp (shift_bot tendsto_id d)).neg.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,id,jump,sub_add_cancel,neg_sub]
  rw [sub_eq_add_neg i d]

theorem Length.sub (h : Length F c d) (g : Length F c e) : Length F c (d-e) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Length.multiple (h : Length F c d) (k : ℕ) : Length F c (k*d) := by
  induction k with
  | zero => simpa using zero F c
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.add h

theorem short_length (ap : 0<a) (bp : 0<b) (free : Separate a b)
    (ha : Length F c a) (hb : Length F c b) {ε : ℝ} (ep : 0<ε) :
    ∃ d : ℝ, 0<d ∧ d<ε ∧ Length F c d := by
  let q (i : ℕ) := ⌊i*a/b⌋₊
  let u (i : ℕ) := (i:ℝ)*a-q i*b
  have h (i : ℕ) : 0 ≤ u i ∧ u i < b := by
    have l := (le_div_iff₀ bp).mp (Nat.floor_le (by positivity : 0 ≤ (i:ℝ)*a/b))
    have g := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one ((i:ℝ)*a/b))
    unfold u q
    constructor <;> linarith
  have v (i : ℕ) : Length F c (u i) :=
    (ha.multiple i).sub (hb.multiple _)
  have diff (i j : ℕ) (lt : i<j) : u i ≠ u j := by
    have lo : q i ≤ q j := Nat.floor_mono (by gcongr)
    intro eq
    apply free (j-i) (q j-q i) (by omega)
    rw [Nat.cast_sub lt.le,Nat.cast_sub lo,sub_mul,sub_mul]
    unfold u at eq
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (b/ε)
  let cell : ℕ → Fin n := fun i => ⟨⌊u i/ε⌋₊,
    (Nat.floor_lt (div_nonneg (h i).1 ep.le)).mpr
      ((div_lt_div_of_pos_right (h i).2 ep).trans hn)⟩
  have inside (i : ℕ) : (cell i).val * ε ≤ u i ∧ u i < ((cell i).val+1:ℝ)*ε := by
    exact ⟨(le_div_iff₀ ep).mp (Nat.floor_le (div_nonneg (h i).1 ep.le)),
      (div_lt_iff₀ ep).mp (Nat.lt_floor_add_one _)⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite cell
  have s : u i ≠ u j := (lt_or_gt_of_ne ne).elim (diff i j) (fun h => (diff j i h).symm)
  have lo := inside i
  have hi := inside j
  rw [eq] at lo
  rcases lt_or_gt_of_ne s with l|g
  · exact ⟨u j-u i,sub_pos.mpr l,by linarith,(v j).sub (v i)⟩
  exact ⟨u i-u j,sub_pos.mpr g,by linarith,(v i).sub (v j)⟩

end CollatzAnalysis.Shifts

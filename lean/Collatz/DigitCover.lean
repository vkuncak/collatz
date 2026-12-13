import Std

/-!
# A counting principle for sequences of tests

Suppose we test a property of an integer by exposing digits from right to left
in base $B$. After any allowed lower digits, at most $D$ choices of the next
digit can still lead to failure (`DigitCover.Branches`). The list of these
choices may depend on all the digits already seen. Every other choice
guarantees success whatever the higher digits are.

After $j$ digits there are at most $D^j$ possible failures out of
$B^j$ trials. No probability law is needed. The important condition
is that a discarded choice guarantees success **whatever the
remaining digits are**.

Our next application takes the integer being tested to be the bit
length $k$ of a Collatz starting number. It is useful to prove the
counting principle independently of that application.
-/

namespace Collatz.DigitCover

/-- Combine short lists of exceptions, allowing repetitions in the cover. -/
private theorem union_bound {D : Nat} {P : Nat → Nat → Prop} (a : List Nat)
    (each : ∀ i ∈ a, ∃ w : List Nat, w.length ≤ D ∧ ∀ y, P i y → y ∈ w) :
    ∃ w : List Nat, w.length ≤ a.length*D ∧ ∀ i ∈ a, ∀ y, P i y → y ∈ w := by
  induction a with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i a ih =>
    obtain ⟨w,bw,hw⟩ := each i (by simp)
    obtain ⟨z,bz,hz⟩ := ih (fun j hj => each j (List.mem_cons_of_mem _ hj))
    refine ⟨w ++ z,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro j hj y hy
      rw [List.mem_append]
      rcases List.mem_cons.mp hj with rfl | h
      · exact Or.inl (hw y hy)
      · exact Or.inr (hz _ h y hy)

/-- Each level skips a possibly different set of digits in each progression. -/
def Branches (P : Nat → Prop) (C w B D n : Nat) : Prop :=
  ∀ i, i < n → ∀ c, C ≤ c →
    ∃ bad : List Nat, bad.length ≤ D ∧
      ∀ d, d < B → d ∉ bad → ∀ q, P (c+w*B^i*d+w*B^(i+1)*q)

/-!
## From digit choices to a cover

At level $i$, $c$ is a possible base point and $wB^i$ is the
spacing between its possible continuations. The next digit $d$
chooses the progression starting at $c+wB^i d$ with new spacing
$wB^{i+1}$. Increasing the base point allows the same proof on
every subinterval starting sufficiently far out.
-/

theorem cover {P : Nat → Prop} {C w B D n : Nat} (pos : 0 < B)
    (h : Branches P C w B D n) :
    ∃ a : List Nat, a.length ≤ D^n ∧
      ∀ j, j < B^n → ¬P (C+w*j) → C+w*j ∈ a := by
  induction n generalizing C w with
  | zero =>
    refine ⟨[C],by simp,?_⟩
    intro j hj _
    rw [Nat.pow_zero] at hj
    simp [show j = 0 by omega]
  | succ n ih =>
    obtain ⟨bad,short,safe⟩ := h 0 (by omega) C (Nat.le_refl _)
    simp only [Nat.zero_add,Nat.pow_zero,Nat.pow_one,Nat.mul_one] at safe
    let Q := fun d y => ∃ j, j < B^n ∧ y = C+w*d+w*B*j ∧ ¬P y
    have part (d) (_ : d ∈ bad) :
        ∃ z : List Nat, z.length ≤ D^n ∧ ∀ y, Q d y → y ∈ z := by
      have finer : Branches P (C+w*d) (w*B) B D n := by
        intro i hi c hc
        have g := h (i+1) (by omega) c (by omega)
        rw [Nat.pow_succ' (n := i+1),Nat.pow_succ' (n := i),
            ← Nat.mul_assoc, ← Nat.mul_assoc w B] at g
        simpa only [Nat.pow_succ' (n := i)] using g
      obtain ⟨z,bz,hz⟩ := ih finer
      refine ⟨z,bz,?_⟩
      rintro y ⟨j,l,rfl,no⟩
      exact hz j l no
    obtain ⟨z,bz,hz⟩ := union_bound (P := Q) bad part
    refine ⟨z,Nat.le_trans bz ?_,?_⟩
    · rw [Nat.pow_succ']
      exact Nat.mul_le_mul_right _ short
    intro j hj no
    have dec : C+w*j = C+w*(j%B)+w*B*(j/B) := by
      rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
    have mem : j%B ∈ bad := by
      apply Classical.byContradiction
      intro outside
      exact no (dec ▸ safe _ (Nat.mod_lt j pos) outside (j/B))
    rw [Nat.pow_succ] at hj
    exact hz _ mem _ ⟨j/B,(Nat.div_lt_iff_lt_mul pos).mpr hj,dec,no⟩

/-!
## A bound on the number of actual failures

Begin with $w$ residue classes. Each contributes at most $D^n$
exceptions. A list with no repetitions inside the interval has
length at most $wD^n$ if all its entries fail the test.
-/

theorem count {P : Nat → Prop} {C w B D n : Nat} (pos : 0 < B) (stride : 0 < w)
    (h : Branches P C w B D n) (a : List Nat) (distinct : a.Nodup)
    (fails : ∀ x ∈ a, C ≤ x ∧ x < C+w*B^n ∧ ¬P x) :
    a.length ≤ w*D^n := by
  let Q := fun r y => ∃ j, j < B^n ∧ y = C+r+w*j ∧ ¬P y
  have part (r) (_ : r ∈ List.range w) :
      ∃ z : List Nat, z.length ≤ D^n ∧ ∀ y, Q r y → y ∈ z := by
    have g : Branches P (C+r) w B D n :=
      fun i hi c hc => h i hi c (by omega)
    obtain ⟨z,bz,hz⟩ := cover pos g
    refine ⟨z,bz,?_⟩
    rintro y ⟨j,l,rfl,no⟩
    exact hz j l no
  obtain ⟨z,bz,hz⟩ := union_bound (P := Q) _ part
  rw [List.length_range] at bz
  refine Nat.le_trans (distinct.length_le_of_subset ?_) bz
  intro y hy
  obtain ⟨lo,hi,no⟩ := fails y hy
  have eq := Nat.mod_add_div (y-C) w
  rw [Nat.mul_comm w] at hi
  exact hz _ (List.mem_range.mpr (Nat.mod_lt (y-C) stride)) y
    ⟨(y-C)/w,(Nat.div_lt_iff_lt_mul stride).mpr (by omega),by omega,no⟩

theorem one_choice {P : Nat → Prop} {C w B n : Nat}
    (h : ∀ i, i < n → ∀ c, C ≤ c →
      ∃ d, d < B ∧ ∀ q, P (c+w*B^i*d+w*B^(i+1)*q)) :
    Branches P C w B (B-1) n := by
  intro i hi c hc
  obtain ⟨d,hd,safe⟩ := h i hi c hc
  refine ⟨(List.range B).erase d,?_,?_⟩
  · rw [List.length_erase_of_mem (List.mem_range.mpr hd),List.length_range]
    exact Nat.le_refl _
  · intro e he outside
    have : e = d := by
      apply Classical.byContradiction
      intro ne
      exact outside ((List.mem_erase_of_ne ne).mpr (List.mem_range.mpr he))
    exact this.symm ▸ safe

end Collatz.DigitCover

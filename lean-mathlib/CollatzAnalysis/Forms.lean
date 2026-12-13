module

public import Collatz.Sums
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A fixed system of linear forms at 2

The definitions below isolate the external number theory. The only
altered form is the first one at the place 2. At infinity and at 3
use the coordinates. The coefficients and the set of coordinates
must be fixed before choosing a bound on exceptional points.

The main coordinate is X = u * 3^h. Each further coordinate is an
integer Yᵢ divisible by 2^aᵢ * 3^bᵢ with quotient ≤ 2^costᵢ.
If 2^t divides the altered form, the product of all local absolute
values is at most u * 2^(Σcostᵢ - t). We use integer exponents
U,H with u ≤ 2^U and X ≤ 2^H. The smallness condition below forces
this product below X^(-1/r). No Collatz dynamics enter the hypothesis.
-/

@[expose] public section

namespace CollatzAnalysis

/-- Integer coefficients for one distinguished variable and a finite selection of
other coordinates. -/
abbrev Form := ℤ × (ℕ → ℤ)

/-- The integer obtained by evaluating the linear form on the leading value $X$
and the selected columns. -/
def evalForm (I : Finset ℕ) (L : Form) (X : ℕ) (f : ℕ → Column) : ℤ :=
  L.1 * X + ∑ i ∈ I, L.2 i * (f i).val

/-- A nonzero list of coefficients gives an exact zero linear combination of the selected values. -/
def relation (I : Finset ℕ) (E : Form) (X : ℕ) (f : ℕ → Column) : Prop :=
  (E.1 ≠ 0 ∨ ∃ i ∈ I, E.2 i ≠ 0) ∧ evalForm I E X f = 0

/-- The rational S-adic Subspace Theorem in the special case used
here, with powers of 2 and 3 explicitly factored out. The conclusion
allows a finite height cutoff, covering the one-dimensional case. -/
def SubspaceAtTwo : Prop :=
  ∀ (I : Finset ℕ) (L : Form) (r : ℕ), L.1 ≠ 0 → 0 < r →
    ∃ (K : ℕ) (exceptions : Finset Form),
    ∀ (u h U H t : ℕ) (f : ℕ → Column),
      0 < u → u ≤ 2^U → K < u*3^h → u*3^h ≤ 2^H →
      (∀ i ∈ I, (f i).valid ∧ (f i).val ≤ u*3^h) →
      (2:ℤ)^t ∣ evalForm I L (u*3^h) f →
      r*(U + ∑ i ∈ I, (f i).cost) + H < r*t →
      ∃ E ∈ exceptions, relation I E (u*3^h) f

/-- A coefficient bound for one exceptional relation. -/
def mass (I : Finset ℕ) (E : Form) := ∑ i ∈ I, (E.2 i).natAbs

/-- Sufficient dominance of the first coordinate rules out any
fixed exceptional relation which uses it. -/
theorem absent_anchor {I : Finset ℕ} {E : Form} {X : ℕ} {f : ℕ → Column}
    (large : 0 < X) (small : ∀ i ∈ I, (mass I E + 1)*(f i).val ≤ X)
    (vanish : evalForm I E X f = 0) : E.1 = 0 := by
  unfold evalForm at vanish
  have bound : |E.1| * (X : ℤ) ≤ ∑ i ∈ I, |E.2 i| * (f i).val := by
    have eq : E.1*X = -(∑ i ∈ I, E.2 i*(f i).val) := eq_neg_of_add_eq_zero_left vanish
    have h := Finset.abs_sum_le_sum_abs (fun i => E.2 i*(f i).val) I
    rw [show |E.1| * (X:ℤ) = |E.1*X| by simp [abs_mul], eq, abs_neg]
    simpa [abs_mul] using h
  have nbound : E.1.natAbs*X ≤ ∑ i ∈ I, (E.2 i).natAbs*(f i).val := by
    exact_mod_cast (by simpa [Int.natCast_natAbs] using bound :
      ((E.1.natAbs*X : ℕ) : ℤ) ≤ ((∑ i ∈ I, (E.2 i).natAbs*(f i).val : ℕ) : ℤ))
  by_contra ne
  have low : X ≤ E.1.natAbs*X := Nat.le_mul_of_pos_left _ (by omega)
  have contra : (mass I E+1)*X ≤ mass I E*X := by
    apply le_trans (Nat.mul_le_mul_left _ (low.trans nbound))
    rw [Finset.mul_sum]
    conv => rhs; unfold mass; rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (small i hi)
  rw [Nat.succ_mul] at contra
  omega

/-- If the leading coefficient of $E$ is zero, combine the forms to cancel
coordinate $j$ without dividing. -/
def eliminate (L E : Form) (j : ℕ) : Form :=
  (E.2 j * L.1, fun i => E.2 j * L.2 i - L.2 j * E.2 i)

theorem eliminate_dvd {I : Finset ℕ} {L E : Form} {X : ℕ} {f : ℕ → Column}
    {j : ℕ} (mem : j ∈ I) (zero : E.1 = 0) (vanish : evalForm I E X f = 0)
    {t : ℕ} (dv : (2 : ℤ)^t ∣ evalForm I L X f) :
    (2 : ℤ)^t ∣ evalForm (I.erase j) (eliminate L E j) X f := by
  have eq : evalForm (I.erase j) (eliminate L E j) X f =
      E.2 j * evalForm I L X f - L.2 j * evalForm I E X f := by
    unfold evalForm eliminate
    dsimp only
    rw [← Finset.add_sum_erase I (fun i => L.2 i*(f i).val) mem,
        ← Finset.add_sum_erase I (fun i => E.2 i*(f i).val) mem, zero]
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [eq,vanish,mul_zero,sub_zero]
  exact dvd_mul_of_dvd_right dv _

/-- The relative separation needed at a fixed height cutoff. -/
def Separated (I : Finset ℕ) (K X : ℕ) (f : ℕ → Column) : Prop :=
  K < X ∧ ∀ i ∈ I, (f i).valid ∧ (K+1)*(f i).val ≤ X

theorem Separated.shrink {I J : Finset ℕ} {k K X : ℕ} {f : ℕ → Column}
    (sep : Separated I K X f) (sub : J ⊆ I) (le : k ≤ K) :
    Separated J k X f := by
  refine ⟨le.trans_lt sep.1,fun i hi => ?_⟩
  obtain ⟨valid,hi'⟩ := sep.2 i (sub hi)
  exact ⟨valid,(Nat.mul_le_mul_right _ (Nat.succ_le_succ le)).trans hi'⟩

/-- The exceptional set disappears at a uniform separation.
A relation using the main coordinate is impossible when it dominates.
For a relation among the other coordinates we eliminate one of them,
without charging a denominator or weakening the divisibility. -/
theorem separated_budget (st : SubspaceAtTwo) (I : Finset ℕ) (L : Form)
    (r : ℕ) (nz : L.1 ≠ 0) (pr : 0 < r) :
    ∃ K : ℕ, ∀ (u h U H t : ℕ) (f : ℕ → Column),
      0 < u → u ≤ 2^U → u*3^h ≤ 2^H → Separated I K (u*3^h) f →
      (2:ℤ)^t ∣ evalForm I L (u*3^h) f →
      r*t ≤ r*(U + ∑ i ∈ I, (f i).cost) + H := by
  classical
  induction I using Finset.strongInductionOn generalizing L with
  | _ I ih =>
    obtain ⟨K,F,exception⟩ := st I L r nz pr
    have sub (E : Form) : ∃ k : ℕ, ∀ (u h U H t : ℕ) (f : ℕ → Column),
        0 < u → u ≤ 2^U → u*3^h ≤ 2^H → Separated I k (u*3^h) f →
        (2:ℤ)^t ∣ evalForm I L (u*3^h) f → relation I E (u*3^h) f →
        r*t ≤ r*(U + ∑ i ∈ I, (f i).cost) + H := by
      by_cases pivot : ∃ i ∈ I, E.2 i ≠ 0
      · obtain ⟨j,hj,p⟩ := pivot
        have new : (eliminate L E j).1 ≠ 0 := mul_ne_zero p nz
        obtain ⟨b,smaller⟩ := ih _ (Finset.erase_ssubset hj) _ new
        refine ⟨max b (mass I E),?_⟩
        intro u h U H t f pos lo hi sep div zero
        have shrunk := sep.shrink (Finset.erase_subset j I) (le_max_left b (mass I E))
        have here := sep.shrink (Finset.Subset.refl I) (le_max_right b (mass I E))
        have v := absent_anchor (Nat.zero_lt_of_lt sep.1)
          (fun i hi => (here.2 i hi).2) zero.2
        have cost := smaller u h U H t f pos lo hi shrunk (eliminate_dvd hj v zero.2 div)
        rw [← Finset.add_sum_erase I (fun i => (f i).cost) hj]
        exact cost.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_left _ _) _)) _)
      · refine ⟨mass I E,?_⟩
        intro u h U H t f _ _ _ sep _ zero
        have v := absent_anchor (Nat.zero_lt_of_lt sep.1)
          (fun i hi => (sep.2 i hi).2) zero.2
        exact (zero.1.elim (fun h => h v) pivot).elim
    let cut := fun E => Classical.choose (sub E)
    refine ⟨max K (F.sup cut),?_⟩
    intro u h U H t f pos lo hi sep div
    by_contra! fail
    have weak := sep.shrink (Finset.Subset.refl I) (Nat.zero_le _)
    obtain ⟨E,hE,rel⟩ := exception u h U H t f pos lo
      ((le_max_left _ _).trans_lt sep.1) hi (by simpa using weak.2) div fail
    have le : cut E ≤ max K (F.sup cut) :=
      (Finset.le_sup (f:=cut) hE).trans (le_max_right _ _)
    exact fail.not_ge (Classical.choose_spec (sub E) u h U H t f pos lo hi
      (sep.shrink (Finset.Subset.refl I) le) div rel)

/-- Read one term by position, returning a zero term for an index beyond the list. -/
def col (w : List Column) (i : ℕ) := w.getD i ⟨0,0,0,0⟩

theorem col_mem {w : List Column} {i : ℕ} (hi : i < w.length) :
    col w i ∈ w := by
  simp only [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

theorem list_sum (f : Column → ℕ) (w : List Column) :
    ∑ i ∈ Finset.range w.length, f (col w i) = (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.map_cons,List.sum_cons,add_comm]
    simpa [col] using congrArg (· + f a) ih

/-- The sum version. The cutoff works for every list up to the
given length, including the empty list. Repetitions are allowed. -/
theorem list_budget (st : SubspaceAtTwo) (d r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ (u h U H t : ℕ) (w : List Column),
      w.length ≤ d → 0 < u → u ≤ 2^U → K < u*3^h → u*3^h ≤ 2^H →
      (∀ a ∈ w, a.valid ∧ (K+1)*a.val ≤ u*3^h) →
      2^t ∣ u*3^h + (w.map Column.val).sum →
      r*t ≤ r*(U + (w.map Column.cost).sum) + H := by
  let L : Form := (1,fun _ => 1)
  have budget (n : ℕ) := separated_budget st (Finset.range n) L r (by decide) pr
  let cut := fun n => Classical.choose (budget n)
  let K := (Finset.range (d+1)).sup cut
  refine ⟨K,?_⟩
  intro u h U H t w len pos lo large hi good dv
  have sep : Separated (Finset.range w.length) K (u*3^h) (col w) :=
    ⟨large,fun _ mem => good _ (col_mem (Finset.mem_range.mp mem))⟩
  have le : cut w.length ≤ K := Finset.le_sup (f:=cut) (Finset.mem_range.mpr (by omega))
  have div : (2 : ℤ)^t ∣ evalForm (Finset.range w.length) L (u*3^h) (col w) := by
    rw [← list_sum] at dv
    simp only [evalForm,L,one_mul]
    exact_mod_cast dv
  rw [← list_sum]
  exact Classical.choose_spec (budget w.length) u h U H t (col w) pos lo hi
    (sep.shrink (Finset.Subset.refl _) le) div

end CollatzAnalysis

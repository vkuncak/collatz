import Collatz.HighArc
import Collatz.BinaryWords

/-!
# Counting small inputs along one path

Can we prove a version of the comparison for all fall budgets
entirely in Lean? We need to control how often a long path
can be near the bottom of its range. The key point is that
distinct inputs on **one** trajectory occupy a sparse set.

Here is an elementary estimate with convenient integer powers.
On a segment with distinct inputs, at most $4\cdot29^m$ of them
can be below $32^m$ (`BandRecord.count_small`). Set aside the
last $5m$ inputs. From each remaining input below the cutoff,
read the next $5m$ parities.

* At most $3m$ rises put the endpoint below $2\cdot27^m$.
  The endpoints are still on the segment, so they are distinct.
* At least $3m$ rises give the parity word weight at least
  $3^{3m}2^{2m}=108^m$. We use weight three on a rise, two on a
  fall. The sum over the entire input interval is $5^{5m}=3125^m$
  by the binary lifting rule (`Modification.binary_weight_sum`).
  Since $3125<29\cdot108$, there are at most $29^m$ such inputs.

This is the counting argument from the report on
[sparsity of one orbit](https://github.com/vkuncak/collatz/blob/38305f52dd247fde3037661d952021aad1d84ec5/research_report/sections/orbit_sparsity_proof.tex),
specialized to a simple segment and an interval starting at zero.
Compare [Garcia and Tal](https://doi.org/10.4064/aa-90-3-245-250)
for the classical sparse set of representatives.
-/

namespace Collatz.BandRecord

open WordGrowth Modification

theorem few_rises {m z : Nat} (small : z < 32^m) (few : oddCount (5*m) z ≤ 3*m) :
    walk (5*m) z < 2*27^m := by
  have f := split_count (5*m) z
  have a := Nat.pow_le_pow_right (by decide : 0 < 3) few
  have b := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show falls (5*m) z ≤ 5*m by omega)
  rw [Nat.pow_mul] at a
  rw [show 32^m=2^(5*m) by rw [Nat.pow_mul]] at small
  have h : 2^(5*m)*(walk (5*m) z+1) ≤ 2^(5*m)*(2*27^m) := by
    refine Nat.le_trans (envelope _ _) ?_
    rw [show 2^(5*m)*(2*27^m)=27^m*(2*2^(5*m)) by ac_rfl]
    exact Nat.mul_le_mul a (by omega)
  exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)

private theorem heavy {m z : Nat} (many : 3*m ≤ oddCount (5*m) z) :
    108^m ≤ binaryWeight 3 2 (5*m) z := by
  let h := oddCount (5*m) z
  have hle : h ≤ 5*m := by have := split_count (5*m) z; unfold h; omega
  have extra := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (h-3*m)
  change 108^m ≤ 3^h * 2^(5*m-h)
  have eq : 108^m = 3^(3*m)*2^(2*m) := by
    rw [Nat.pow_mul, Nat.pow_mul,← Nat.mul_pow]
  rw [eq,show 2*m=h-3*m+(5*m-h) by unfold h at *; omega,Nat.pow_add,← Nat.mul_assoc,
    show 3^h=3^(3*m)*3^(h-3*m) by rw [← Nat.pow_add, Nat.add_sub_of_le many]]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ extra)

theorem many_rises (m : Nat) :
    ((List.range' 0 (32^m)).filter
      (fun z => decide (3*m ≤ oddCount (5*m) z))).length ≤ 29^m := by
  have h := count_by_weight (fun z => 3*m ≤ oddCount (5*m) z)
    (binaryWeight 3 2 (5*m)) (108^m) (fun _ => heavy) (List.range' 0 (2^(5*m)))
  rw [binary_weight_sum, Nat.pow_mul 2, Nat.pow_mul (3+2)] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<108) (n:=m))
  rw [← Nat.mul_pow]
  exact Nat.le_trans h (Nat.pow_le_pow_left (by decide) _)

/-!
## Why shifting the time is legitimate

The bound on small endpoints is a count of *values*. To count
the positions they came from we need the map from those positions
to values to be injective. We use it first at the positions themselves,
then $5m$ steps later. This explains the separate allowance for the
last few positions. A path might enter a cycle right after the cut.
-/

theorem Simple.inj {x t i j : Nat} (simp : Simple t x)
    (i0 : i < t) (j0 : j < t) (e : walk i x = walk j x) : i = j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (simp i j l j0 e)
  · exact l
  · exact False.elim (simp j i l i0 e.symm)

private theorem inject {L : List Nat} (nd : L.Nodup) (f : Nat → Nat)
    (inj : ∀ i ∈ L, ∀ j ∈ L, f i = f j → i = j) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons i l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro mem
      obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
      have := inj j (by simp [hj]) i (by simp) e
      exact no (this ▸ hj)
    · exact ih tail (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))

private theorem split_count_at {L : List Nat} (nd : L.Nodup) (p : Nat → Bool)
    {a b : Nat}
    (yes : ∀ A : List Nat, A.Nodup → (∀ i ∈ A, i ∈ L ∧ p i = true) → A.length ≤ a)
    (no : ∀ A : List Nat, A.Nodup → (∀ i ∈ A, i ∈ L ∧ p i = false) → A.length ≤ b) :
    L.length ≤ a+b := by
  have add (l : List Nat) :
      l.length = (l.filter p).length + (l.filter (fun i => !p i)).length := by
    induction l with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp [h] <;> omega
  rw [add]
  exact Nat.add_le_add
    (yes _ (List.Nodup.sublist List.filter_sublist nd)
      (fun _ e => List.mem_filter.mp e))
    (no _ (List.Nodup.sublist List.filter_sublist nd)
      (fun _ e => by simpa using List.mem_filter.mp e))

/-- A list of distinct times before the cut at which the input is small.
There is no condition on what happens after the cut. -/
theorem count_small {t x m : Nat} (simple : Simple t x)
    {L : List Nat} (nd : L.Nodup) (ok : ∀ i ∈ L, i < t ∧ walk i x < 32^m) :
    L.length ≤ 4*29^m := by
  have five : 5*m ≤ 29^m := by
    clear ok
    induction m with
    | zero => decide
    | succ m ih =>
      have p : 0 < 29^m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  have cmp := Nat.pow_le_pow_left (by decide : 27≤29) m
  suffices L.length ≤ 5*m + (29^m+2*27^m) by omega
  apply split_count_at nd (fun i => decide (t ≤ i+5*m))
  · intro l nl g
    have sub : l ⊆ List.range' (t-5*m) (5*m) := by
      intro i h
      obtain ⟨hi,e⟩ := g i h
      have := (ok i hi).1
      rw [decide_eq_true_eq] at e
      exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
    simpa using nl.length_le_of_subset sub
  intro l nl g
  have valid (i) (h : i ∈ l) : i+5*m < t ∧ walk i x < 32^m := by
    obtain ⟨hi,e⟩ := g i h
    rw [decide_eq_false_iff_not] at e
    exact ⟨by omega,(ok i hi).2⟩
  apply split_count_at nl (fun i => decide (3*m ≤ oddCount (5*m) (walk i x)))
  · intro a na h
    let f (i : Nat) := walk i x
    have mem (i) (hi : i ∈ a) := valid i (h i hi).1
    have distinct := inject na f (fun i hi j hj e =>
      simple.inj (by have := (mem i hi).1; omega) (by have := (mem j hj).1; omega) e)
    have sub : a.map f ⊆ (List.range' 0 (32^m)).filter
        (fun z => decide (3*m ≤ oddCount (5*m) z)) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr
        ⟨Nat.zero_le _,by simpa [f] using (mem i hi).2⟩,(h i hi).2⟩
    simpa using Nat.le_trans (distinct.length_le_of_subset sub) (many_rises m)
  · intro a na h
    let f (i : Nat) := walk (i+5*m) x
    have mem (i) (hi : i ∈ a) := valid i (h i hi).1
    have distinct := inject na f (fun i hi j hj e =>
      Nat.add_right_cancel (simple.inj (mem i hi).1 (mem j hj).1 e))
    have sub : a.map f ⊆ List.range (2*27^m) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have few := (h i hi).2
      rw [decide_eq_false_iff_not] at few
      apply List.mem_range.mpr
      rw [show f i = walk (5*m) (walk i x) from orbit_add _ _ _ _]
      exact few_rises (mem i hi).2 (by omega)
    simpa using distinct.length_le_of_subset sub

end Collatz.BandRecord

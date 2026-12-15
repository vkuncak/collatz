import Collatz.DigitCycle

/-!
# A deadline for seeing a one

Let $2^b\le x<2^{b+1+k}$. Under `Digit.Faithful`, bit
$b$ must be set by time
$$
                        k+2^{b+1}
$$
(`Digit.high_hit`). The bound is coarse but also covers
a trajectory that escapes to infinity.

Write $B=2^b$. If we see only zeros through the deadline,
two times $0\le i<j\le B$ have equal low $b$ bits, by
pigeonhole. We can compare at least $k+B+1$ more readings
starting at these two times. Hence the two values agree
modulo $2^{b+k+B+1}$ by `Digit.same_digits`.

Each step can at most double the current number
(`Digit.double_bound`). Both values are smaller than the
modulus, so they are **equal** (`Digit.early_repeat`).
This gives a high exact cycle missing the digit. The
previous section ruled it out.
-/

namespace Collatz.Digit

theorem pair {L : Nat} (f : Nat → Nat) (lo : ∀ i ≤ L, f i < L) :
    ∃ i j, i < j ∧ j ≤ L ∧ f i = f j := by
  apply Classical.byContradiction
  intro none
  have nd : ((List.range (L+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj d e => ?_) List.nodup_range
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    rcases Nat.lt_or_gt_of_ne d with l|l
    · exact none ⟨i,j,l,by omega,e⟩
    exact none ⟨j,i,l,by omega,e.symm⟩
  have sub : (List.range (L+1)).map f ⊆ List.range L := by
    intro y h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (lo _ (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  have h := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at h
  omega

theorem double_bound {x d : Nat} (lt : x < 2^d) (i : Nat) :
    walk i x < 2^(d+i) := by
  induction i with
  | zero => exact lt
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.pow_succ,walk,orbit_succ]
    change T (walk i x) < _
    unfold T
    split <;> omega

theorem early_repeat {x b k : Nat} (size : x < 2^((b+1)+k))
    (h : ZeroRun b (k+2^(b+1)) x) :
    ∃ i j, i < j ∧ j ≤ 2^b ∧ walk i x = walk j x := by
  obtain ⟨i,j,p,l,e⟩ := pair (L:=2^b) (fun t => walk t x%2^b)
    (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos b))
  have d : ∀ s < k+2^b+1, bit b (walk s (walk i x)) = bit b (walk s (walk j x)) := by
    intro s u
    have r : 2^(b+1) = 2^b*2 := Nat.pow_succ _ _
    change bit b (orbit T s (orbit T i x)) = bit b (orbit T s (orbit T j x))
    rw [← orbit_add,← orbit_add]
    exact (h (i+s) (by omega)).trans (h (j+s) (by omega)).symm
  have a := same_digits e d
  have lt (m : Nat) (bound : m ≤ 2^b) : walk m x < 2^(b+(k+2^b+1)) :=
    Nat.lt_of_lt_of_le (double_bound size m) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt (lt i (by omega)),Nat.mod_eq_of_lt (lt j l)] at a
  exact ⟨i,j,p,l,a⟩

theorem high_hit {b : Nat} (sep : Faithful b) {k x : Nat} (lo : 2^b ≤ x)
    (size : x < 2^(b+1+k)) :
    ∃ i ≤ k+2^(b+1), bit b (walk i x) = 1 := by
  apply Classical.byContradiction
  intro none
  have z : ZeroRun b (k+2^(b+1)) x := by
    intro i l
    have p : bit b (walk i x) ≠ 1 := fun u => none ⟨i,l,u⟩
    unfold bit at *
    omega
  have lim : 2^(b+1)=2^b*2 := Nat.pow_succ _ _
  obtain ⟨i,j,p,l,e⟩ := early_repeat size z
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt p)
  have pos : 0 < t := by omega
  have r : walk t (walk i x) = walk i x := (orbit_add T i t x).symm.trans e.symm
  have s : ZeroRun b t (walk i x) := by
    intro u h
    rw [walk,← orbit_add]
    exact z (i+u) (by omega)
  exact Nat.not_lt_of_ge (z.high lo i (by omega)) (small_copy sep pos r s)

end Collatz.Digit

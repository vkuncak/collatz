import Collatz.Sparse.Basic

/-!
# Counting ternary residues and their lifts on integer intervals

We want a bound that works even very far from zero. In the interval $[a,a+n)$,
the count (`Sparse.countIn`) includes $a$ and excludes $a+n$. A given
remainder modulo $3^d$ occurs once per complete block of $3^d$ consecutive
indices and at most once in the final partial block. Summing over permitted
remainders turns a list of addresses into an interval estimate.
-/

namespace Collatz.Sparse

/-- Number of indices satisfying P in the half-open interval [a,a+n). -/
def countIn (P : Nat → Prop) [DecidablePred P] (a n : Nat) : Nat :=
  ((List.range' a n).filter (fun i => decide (P i))).length

theorem countIn_le (P : Nat → Prop) [DecidablePred P] (a n : Nat) : countIn P a n ≤ n := by
  unfold countIn
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem countIn_add (P : Nat → Prop) [DecidablePred P] (a n m : Nat) :
    countIn P a (n+m) = countIn P a n + countIn P (a+n) m := by
  unfold countIn
  rw [← List.range'_append_1, List.filter_append, List.length_append]

theorem countIn_mono {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    {a n b m : Nat} (start : b ≤ a) (stop : a+n ≤ b+m)
    (imp : ∀ k, a ≤ k → k < a+n → P k → Q k) :
    countIn P a n ≤ countIn Q b m := by
  unfold countIn
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist (List.nodup_range' 1))
  intro k hk
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hk ⊢
  exact ⟨⟨Nat.le_trans start hk.1.1, Nat.lt_of_lt_of_le hk.1.2 stop⟩, imp k hk.1.1 hk.1.2 hk.2⟩

/-- Give each allowed address at most b labels, permitting duplicates in the
address list or the reconstruction. Only the input interval needs distinct entries. -/
private theorem count_labels (P : Nat → Prop) [DecidablePred P] (a n b : Nat)
    (addrs : List Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ k, a ≤ k → k < a+n → P k → ∃ r ∈ addrs, ∃ i < b, decode r i = k) :
    countIn P a n ≤ b * addrs.length := by
  let lift := fun r => (List.range b).map (decode r)
  have size (rs : List Nat) : (rs.flatMap lift).length = b * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
      simp only [lift, List.length_map, List.length_range]
      omega
  unfold countIn
  rw [← size addrs]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist (List.nodup_range' 1))
  intro k hk
  simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hk
  obtain ⟨r, hr, i, hi, e⟩ := cover k hk.1.1 hk.1.2 hk.2
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩⟩

/-- Modulo 3^(d-3), a single address for 27k+20 has at most 3^6 lifts
to indices in [0,3^d). This also covers d < 3 via natural subtraction. -/
theorem count_addresses (P : Nat → Prop) [DecidablePred P] (d : Nat) (addrs : List Nat)
    (trace : ∀ k, P k → point k % 3^(d-3) ∈ addrs) :
    countIn P 0 (3^d) ≤ 729 * addrs.length := by
  let m := 3^(d-3)
  have bound : 27 * 3^d ≤ 729 * m := by
    have h := Nat.pow_le_pow_right (show 0 < 3 by decide) (show 3+d ≤ 6+(d-3) by omega)
    rw [Nat.pow_add, Nat.pow_add 3 6] at h
    exact h
  apply count_labels P 0 (3^d) 729 addrs (fun r i => (r+m*i)/27)
  intro k _ hk hp
  refine ⟨point k % m, trace k hp, point k / m, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (show 0 < m by exact Nat.pow_pos (by decide))).mpr
    unfold point
    omega
  · rw [Nat.mod_add_div]
    unfold point
    omega

/-- Any interval of length at most three periods contains at most three
copies of a given residue. The interval need not start at a multiple of m. -/
theorem count_period_local (P : Nat → Prop) [DecidablePred P]
    (A : Nat → Prop) [DecidablePred A] (a n m : Nat) (hm : 0 < m) (hs : n ≤ 3*m)
    (h : ∀ k, a ≤ k → k < a+n → P k → A (k % m)) :
    countIn P a n ≤ 3 * countIn A 0 m := by
  let addrs := (List.range' 0 m).filter (fun i => decide (A i))
  apply count_labels P a n 3 addrs (fun r i => a + ((r+(m-a%m))%m + m*i))
  intro k lo hi hp
  refine ⟨k%m, ?_, (k-a)/m, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨Nat.zero_le _,
        by rw [Nat.zero_add]; exact Nat.mod_lt k hm⟩, decide_eq_true (h k lo hi hp)⟩
  · exact (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  · have e : (k%m + (m-a%m))%m = (k-a)%m := by
      rw [Nat.mod_add_mod, show k+(m-a%m) = k-a + (a+(m-a%m)) by omega]
      rw [← Nat.add_mod_mod (k-a), ← Nat.mod_add_mod a m,
          Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt a hm)), Nat.add_mod_mod, Nat.add_mod_right]
    rw [e, Nat.mod_add_div, Nat.add_sub_of_le lo]

theorem count_period (P : Nat → Prop) [DecidablePred P]
    (A : Nat → Prop) [DecidablePred A] (a n m : Nat) (hm : 0 < m) (hs : n ≤ 3*m)
    (h : ∀ k, P k → A (k % m)) :
    countIn P a n ≤ 3 * countIn A 0 m :=
  count_period_local P A a n m hm hs (fun k _ _ => h k)

end Collatz.Sparse

import Std

/-!
# Subset sums of units modulo q

Here is another way to count choices in a word. A **unit** modulo $q$ is an
integer coprime to $q$. Repeatedly adding it visits every residue. Translating
a nonempty proper set by a unit therefore contributes at least one new residue
to the union.

Start with the empty sum, which gives 0. At each position include the term or
skip it. With at least $q-1$ terms, all units, these subset sums attain every
residue modulo $q>0$ (`subset_sum_mod`). Equal terms in distinct positions may
be chosen independently.
-/

namespace Collatz

private theorem unit_mod_sub {a q i j : Nat} (ha : Nat.Coprime a q)
    (e : i*a % q = j*a % q) : q ∣ i-j := by
  apply ha.symm.dvd_of_dvd_mul_right
  rw [Nat.sub_mul]
  have h : i*a - j*a = (i*a - i*a % q) - (j*a - j*a % q) := by
    have := Nat.mod_le (j*a) q
    omega
  rw [h]
  exact Nat.dvd_sub (Nat.dvd_sub_mod _) (Nat.dvd_sub_mod _)

/-- Multiplying by a unit permutes the residues. -/
theorem unit_mod_inj {a q i j : Nat} (ha : Nat.Coprime a q)
    (hi : i < q) (hj : j < q) (e : i*a % q = j*a % q) : i = j := by
  have h := Nat.mod_eq_zero_of_dvd (unit_mod_sub ha e)
  have g := Nat.mod_eq_zero_of_dvd (unit_mod_sub ha e.symm)
  rw [Nat.mod_eq_of_lt (show i-j < q by omega)] at h
  rw [Nat.mod_eq_of_lt (show j-i < q by omega)] at g
  omega

private theorem full {q : Nat} {rs : List Nat}
    (nd : rs.Nodup) (size : q ≤ rs.length)
    (small : ∀ r ∈ rs, r < q) {t : Nat} (ht : t < q) : t ∈ rs := by
  apply Decidable.byContradiction
  intro hn
  have hnd : (t :: rs).Nodup := List.nodup_cons.mpr ⟨hn, nd⟩
  have hsub : t :: rs ⊆ List.range q := by
    intro r h
    apply List.mem_range.mpr
    rcases List.mem_cons.mp h with rfl | h
    · exact ht
    · exact small r h
  have := hnd.length_le_of_subset hsub
  simp at this
  omega

theorem unit_mod_surj {a q : Nat} (hq : 0 < q) (ha : Nat.Coprime a q)
    (t : Nat) : ∃ i, i < q ∧ i*a % q = t % q := by
  let rs := (List.range q).map fun i => i*a % q
  have nd : rs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := q))
    intro i j hi hj ne e
    exact ne (unit_mod_inj ha (List.mem_range.mp hi) (List.mem_range.mp hj) e)
  have small : ∀ r ∈ rs, r < q := by
    intro r h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ hq
  have h := full nd (by simp [rs]) small (Nat.mod_lt t hq)
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, e⟩

/-- A proper set containing zero grows on adjoining its translate by a unit. -/
private theorem fresh {q a : Nat} (hq : 0 < q) (ha : Nat.Coprime a q)
    {rs : List Nat} (zero : 0 ∈ rs) (short : rs.length < q) :
    ∃ r ∈ rs, (a+r) % q ∉ rs := by
  apply Decidable.byContradiction
  intro h
  have all (i : Nat) : i*a % q ∈ rs := by
    induction i with
    | zero => simpa using zero
    | succ i ih =>
      rw [Nat.succ_mul, Nat.add_comm, ← Nat.add_mod_mod]
      exact Decidable.byContradiction fun hn => h ⟨_, ih, hn⟩
  have sub : List.range q ⊆ rs := by
    intro t ht
    obtain ⟨i, _, e⟩ := unit_mod_surj hq ha t
    rw [Nat.mod_eq_of_lt (List.mem_range.mp ht)] at e
    exact e ▸ all i
  have := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at this
  omega

/-- A list of units of length n yields at least min(q,n+1) distinct
subset sums modulo q. Equal entries at different positions are allowed. -/
theorem subset_sum_growth {q : Nat} (hq : 0 < q) (xs : List Nat)
    (units : ∀ a ∈ xs, Nat.Coprime a q) :
    ∃ rs : List Nat, rs.Nodup ∧ 0 ∈ rs ∧ min q (xs.length+1) ≤ rs.length ∧
      ∀ r ∈ rs, ∃ ys : List Nat, ys.Sublist xs ∧ ys.sum % q = r := by
  induction xs with
  | nil =>
    refine ⟨[0], by simp, by simp, Nat.min_le_right _ _, ?_⟩
    intro r hr
    simp at hr
    exact ⟨[], .slnil, by simp [hr]⟩
  | cons a xs ih =>
    obtain ⟨rs, nd, zero, size, sums⟩ := ih fun b hb => units b (by simp [hb])
    have keep (r : Nat) (hr : r ∈ rs) :
        ∃ ys : List Nat, ys.Sublist (a :: xs) ∧ ys.sum % q = r := by
      obtain ⟨ys, sub, e⟩ := sums r hr
      exact ⟨ys, sub.cons a, e⟩
    by_cases short : rs.length < q
    · obtain ⟨r, hr, hn⟩ := fresh hq (units a (by simp)) zero short
      refine ⟨(a+r)%q :: rs, List.nodup_cons.mpr ⟨hn, nd⟩, by simp [zero], ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨ys, sub, e⟩ := sums r hr
        exact ⟨a :: ys, sub.cons_cons a, by rw [List.sum_cons, ← e, Nat.add_mod_mod]⟩
      · exact keep s hs
    · exact ⟨rs, nd, zero, by omega, keep⟩

/-- Any q−1 units, or more, have subset sums covering every residue mod q. -/
theorem subset_sum_mod {q : Nat} (hq : 0 < q) (xs : List Nat)
    (units : ∀ a ∈ xs, Nat.Coprime a q) (len : q ≤ xs.length + 1) (t : Nat) :
    ∃ ys : List Nat, ys.Sublist xs ∧ ys.sum % q = t % q := by
  obtain ⟨rs, nd, _, size, sums⟩ := subset_sum_growth hq xs units
  have small : ∀ r ∈ rs, r < q := by
    intro r hr
    obtain ⟨ys, _, rfl⟩ := sums r hr
    exact Nat.mod_lt _ hq
  exact sums _ (full nd (by omega) small (Nat.mod_lt t hq))

end Collatz

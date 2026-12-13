import Collatz.Sparse.Search

/-!
# One point passes every depth on a periodic orbit

## Switching the order of the quantifiers

Suppose a positive index returns to itself after $p>0$ applications of $F$.
Some index on that lap passes the backwards test (`Sparse.Ad`) at **every**
depth $d\ge3$ (`Sparse.A_cycle`). The point is that the same index works at
all depths.

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose each point of one lap failed at some depth. Choose the largest
of those finitely many depths. By nesting, all points would fail there,
contradicting recurrence at that depth. This argument uses the finiteness
of the orbit. It does not give a bound on the number of points.

</details>

Nesting permits one common witness on the finite list of visits within
a period. We do not require that period to be minimal.
-/

namespace Collatz.Sparse

private theorem within_period {k p : Nat} (hp : 0 < p) (loop : orbit indexStep p k = k)
    (t : Nat) : ∃ i, i < p ∧ orbit indexStep i k = orbit indexStep t k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < p
    · exact ⟨t, lt, rfl⟩
    obtain ⟨i,hi,e⟩ := ih (t-p) (by omega)
    refine ⟨i, hi, e.trans ?_⟩
    have eq := orbit_add indexStep p (t-p) k
    rw [loop, Nat.add_sub_of_le (by omega)] at eq
    exact eq.symm

/-- If the last entry fails at one level, nesting excludes it from all
higher levels. The shorter list then still witnesses every level. -/
private theorem common_index (k p : Nat)
    (each : ∀ d, 3 ≤ d → ∃ i, i < p ∧ Ad d (orbit indexStep i k)) :
    ∃ i, i < p ∧ ∀ d, 3 ≤ d → Ad d (orbit indexStep i k) := by
  induction p with
  | zero =>
    obtain ⟨i,hi,_⟩ := each 3 (Nat.le_refl _)
    omega
  | succ p ih =>
    by_cases ok : ∀ d, 3 ≤ d → Ad d (orbit indexStep p k)
    · exact ⟨p, Nat.lt_succ_self _, ok⟩
    obtain ⟨d,miss⟩ := Classical.not_forall.mp ok
    have shorter : ∀ e, 3 ≤ e → ∃ i, i < p ∧ Ad e (orbit indexStep i k) := by
      intro e he
      obtain ⟨i,hi,mem⟩ := each (d+e) (by omega)
      have ne : i ≠ p := by
        intro eq
        subst i
        exact miss (fun hd => ad_nested hd (by omega) mem)
      exact ⟨i, by omega, ad_nested he (by omega) mem⟩
    obtain ⟨i,hi,all⟩ := ih shorter
    exact ⟨i, by omega, all⟩

/-- A positive index cycle has a single visit passing every ternary test. -/
theorem cycle_joint (hits : ∀ d, 3 ≤ d → IndexHits (Ad d)) {k p : Nat}
    (hk : 0 < k) (hp : 0 < p) (loop : orbit indexStep p k = k) :
    ∃ i, i < p ∧ ∀ d, 3 ≤ d → Ad d (orbit indexStep i k) := by
  apply common_index
  intro d hd
  obtain ⟨t,_,mem⟩ := (hits d hd).cycle hk ⟨p, hp, loop⟩ 0
  obtain ⟨i,hi,e⟩ := within_period hp loop t
  exact ⟨i, hi, e.symm ▸ mem⟩

end Collatz.Sparse

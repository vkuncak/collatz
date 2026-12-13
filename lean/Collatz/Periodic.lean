import Collatz.BinaryWords
import Collatz.Sparse.Interval

/-!
# A periodic modification with a contracting prefix on every graph path

Fix a horizon $k>0$. From $x$, count the odd inputs $h$ in each prefix of
length $t\le k$. If $317h\ge200t$ for **every** such prefix
(`Modification.periodicChange`), replace the next step by
$\lfloor(x+1)/2\rfloor$. Otherwise take the original shortcut
(`Modification.periodicStep`).

The decision repeats modulo $2^k$ because the parities depend only on the low
$k$ bits. Draw an edge between two residues whenever some actual input
realizes that transition (`Modification.periodicEdge`). Different edges along
a path may come from different integers, so a bound for every graph path has
to allow this extra choice.
-/

namespace Collatz.Modification

open Sparse

/-- The classes removed from the odd inputs, tested on the original map.
Time zero imposes the trivial inequality 0 ≤ 0. -/
def periodicChange (k x : Nat) : Prop :=
  0 < k ∧ ∀ j, j ≤ k → 200*j ≤ 317*oddCount j x

instance (k x : Nat) : Decidable (periodicChange k x) := by
  unfold periodicChange
  infer_instance

/-- The multiplier at a vertex is 3^periodicUp / 2. -/
def periodicUp (k x : Nat) : Nat :=
  if periodicChange k x then 0 else x%2

/-- At positions selected by the length-$k$ prefix test round half the input up.
Elsewhere use the shortcut. -/
def periodicStep (k x : Nat) : Nat :=
  if periodicChange k x then (x+1)/2 else T x

/-- Every representative gives an edge. A vertex may have two successors. -/
def periodicEdge (k x y : Nat) : Prop :=
  ∃ z : Nat, z%2^k = x ∧ periodicStep k z % 2^k = y

/-- Every successive pair follows the specified edge relation at depth $k$. -/
def periodicPath (k : Nat) (p : Nat → Nat) : Prop :=
  ∀ i, periodicEdge k (p i) (p (i+1))

/-- Up steps along the first n edges of the path. -/
def periodicOdds (k : Nat) (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => periodicOdds k p n + periodicUp k (p n)

theorem periodicChange_odd {k x : Nat} (h : periodicChange k x) : x%2 = 1 := by
  have e := h.2 1 h.1
  simp only [oddCount] at e
  omega

theorem periodicStep_changed (k x : Nat) :
    periodicStep k x ≠ T x ↔ periodicChange k x := by
  by_cases h : periodicChange k x
  · have e := periodicChange_odd h
    rw [periodicStep,ite_eq_left h,T,ite_eq_right (by omega)]
    exact ⟨fun _ => h,fun _ => by omega⟩
  · simp [periodicStep,h]

theorem periodicStep_formula (k x : Nat) :
    periodicStep k x = if periodicUp k x = 1 then (3*x+1)/2 else (x+1)/2 := by
  unfold periodicStep periodicUp T
  split <;> split <;> first | omega | (split <;> omega)

private theorem odd_mod_le (x : Nat) {j k : Nat} (le : j ≤ k) :
    oddCount j (x % 2^k) = oddCount j x := by
  rw [← binary_odd_mod (x % 2^k),Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 le),
    binary_odd_mod]

theorem periodicChange_mod (k x : Nat) :
    periodicChange k (x % 2^k) ↔ periodicChange k x := by
  constructor
  · rintro ⟨hk,h⟩
    exact ⟨hk,fun j hj => by simpa only [odd_mod_le x hj] using h j hj⟩
  · rintro ⟨hk,h⟩
    exact ⟨hk,fun j hj => by rw [odd_mod_le x hj]; exact h j hj⟩

theorem periodicChange_period (k x : Nat) :
    periodicChange k (x + 2^k) ↔ periodicChange k x := by
  rw [← periodicChange_mod k (x + 2^k),Nat.add_mod_right,periodicChange_mod]

private theorem parity_mod {k : Nat} (hk : 0 < k) (x : Nat) :
    x % 2^k % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (show 1 ≤ k from hk))

theorem periodicUp_mod {k : Nat} (hk : 0 < k) (x : Nat) :
    periodicUp k (x % 2^k) = periodicUp k x := by
  simp only [periodicUp,periodicChange_mod,parity_mod hk]

theorem periodicStep_path (k x : Nat) :
    periodicPath k (fun i => orbit (periodicStep k) i x % 2^k) := by
  intro i
  exact ⟨_,rfl,congrArg (fun y => y % 2^k) (orbit_succ (periodicStep k) i x).symm⟩

/-- The count is over a complete period, with the same exact exponent
as the endpoint-only binary estimate. -/
theorem periodic_count (k : Nat) :
    countIn (periodicChange k) 0 (2^k) ^ 20 ≤ 2^(19*k) := by
  have le : countIn (periodicChange k) 0 (2^k) ≤
      countIn (fun x => 200*k ≤ 317*oddCount k x) 0 (2^k) :=
    countIn_mono (Nat.le_refl _) (Nat.le_refl _) (fun _ _ _ h => h.2 k (Nat.le_refl _))
  exact Nat.le_trans (Nat.pow_le_pow_left le 20) (binary_count k)

/-- On an unchanged edge the remaining count of the original map
can be read at the next vertex for any choice of lift. -/
private theorem split_suffix {k x y r : Nat} (edge : periodicEdge k x y)
    (le : r+1 ≤ k) (keep : ¬ periodicChange k x) :
    oddCount (r+1) x = periodicUp k x + oddCount r y := by
  obtain ⟨z,rfl,rfl⟩ := edge
  have no : ¬ periodicChange k z := fun h => keep ((periodicChange_mod k z).mpr h)
  rw [odd_mod_le _ le,periodicUp,ite_eq_right keep,parity_mod (by omega : 0 < k),
      periodicStep,ite_eq_right no,odd_mod_le _ (show r ≤ k by omega),oddCount]

/-- A finite path of length k contains a strictly contracting prefix.
If no graph prefix loses score, every remaining suffix of an originally
losing word still loses score. Its first step is therefore unchanged. -/
theorem periodic_prefix {k : Nat} (hk : 0 < k) {p : Nat → Nat}
    (hp : ∀ i, i < k → periodicEdge k (p i) (p (i+1))) :
    ∃ j, 0 < j ∧ j ≤ k ∧ 317 * periodicOdds k p j < 200*j := by
  by_cases first : periodicChange k (p 0)
  · exact ⟨1,by decide,hk,by simp [periodicOdds,periodicUp,first]⟩
  apply Classical.byContradiction
  intro absent
  have safe (i : Nat) (hi : i ≤ k) : 200*i ≤ 317 * periodicOdds k p i := by
    apply Nat.le_of_not_gt
    exact fun h => absent ⟨i,by omega,hi,h⟩
  apply first
  refine ⟨hk,?_⟩
  intro m hm
  apply Nat.le_of_not_gt
  intro bad
  -- Keep the graph count up to i and the original count from i to m.
  have loss (i : Nat) (hi : i ≤ m) :
      317 * (periodicOdds k p i + oddCount (m-i) (p i)) < 200*m := by
    induction i with
    | zero => simpa [periodicOdds] using bad
    | succ i ih =>
      have prev := ih (by omega)
      have prefixScore := safe i (by omega)
      have keep : ¬ periodicChange k (p i) := by
        intro change
        have tail := change.2 (m-i) (by omega)
        omega
      rw [show m-i = m-(i+1)+1 by omega,
          split_suffix (hp i (by omega)) (by omega) keep] at prev
      rw [periodicOdds,Nat.add_assoc]
      exact prev
  have endLoss := loss m (Nat.le_refl _)
  have endSafe := safe m hm
  omega

/-- Infinite paths, including periodic traversals of any directed cycle. -/
theorem periodic_drop {k : Nat} (hk : 0 < k) {p : Nat → Nat} (hp : periodicPath k p) :
    ∃ j, 0 < j ∧ j ≤ k ∧ 317 * periodicOdds k p j < 200*j :=
  periodic_prefix hk (fun i _ => hp i)

/-- The changed fraction is below 1/m whenever the period exceeds m^20. -/
theorem periodic_density (k m : Nat) (hk : m^20 < 2^k) :
    m * countIn (periodicChange k) 0 (2^k) < 2^k := by
  apply density_bound (C:=1)
  · rw [Nat.one_pow,Nat.one_mul,← Nat.pow_mul,Nat.mul_comm k 19]
    exact periodic_count k
  · rwa [Nat.mul_one]

/-- Each reciprocal threshold holds for every sufficiently large period. -/
theorem periodic_density_zero (m : Nat) :
    ∃ K : Nat, ∀ k, K ≤ k → m * countIn (periodicChange k) 0 (2^k) < 2^k := by
  exact ⟨m^20,fun k hk => periodic_density k m (Nat.lt_of_le_of_lt hk Nat.lt_two_pow_self)⟩

/-- Adding an even number of periods preserves the projected successor. -/
private theorem lift_step (k x q : Nat) :
    periodicStep k (x + 2^(k+1)*q) % 2^k = periodicStep k x % 2^k := by
  have shift : 2^(k+1)*q = 2*(2^k*q) := by rw [Nat.pow_succ',Nat.mul_assoc]
  have e : (x + 2^(k+1)*q) % 2^k = x % 2^k := by
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have same : periodicChange k (x + 2^(k+1)*q) ↔ periodicChange k x := by
    rw [← periodicChange_mod k (x + 2^(k+1)*q),e,periodicChange_mod]
  simp only [periodicStep,same]
  simp only [shift,T,show (x+2*(2^k*q))%2 = x%2 by omega]
  by_cases simple : periodicChange k x
  · rw [ite_eq_left simple,ite_eq_left simple,
      show (x+2*(2^k*q)+1)/2 = (x+1)/2 + 2^k*q by omega,Nat.add_mul_mod_self_left]
  rw [ite_eq_right simple,ite_eq_right simple]
  by_cases even : x%2 = 0
  · rw [ite_eq_left even,ite_eq_left even,
      show (x+2*(2^k*q))/2 = x/2 + 2^k*q by omega,Nat.add_mul_mod_self_left]
  rw [ite_eq_right even,ite_eq_right even,
    show (3*(x+2*(2^k*q))+1)/2 = (3*x+1)/2 + 2^k*(3*q) by
      rw [Nat.mul_left_comm (2^k) 3]; omega,Nat.add_mul_mod_self_left]

/-- A finite edge test. Only the two lifts modulo 2^(k+1) need checking. -/
theorem periodicEdge_iff (k x y : Nat) :
    periodicEdge k x y ↔ x < 2^k ∧
      (periodicStep k x % 2^k = y ∨ periodicStep k (x+2^k) % 2^k = y) := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
    let r := z % 2^(k+1)
    have out : periodicStep k r % 2^k = periodicStep k z % 2^k := by
      have h := lift_step k r (z / 2^(k+1))
      unfold r at h
      rw [Nat.mod_add_div] at h
      exact h.symm
    have rmod : r % 2^k = z % 2^k :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_succ _))
    have q : r / 2^k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_succ']
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have split := Nat.mod_add_div r (2^k)
    rw [rmod] at split
    have two (a : Nat) (ha : a < 2) : a = 0 ∨ a = 1 := by omega
    rcases two _ q with h | h
    · rw [h,Nat.mul_zero,Nat.add_zero] at split
      exact .inl (by rw [split]; exact out)
    · rw [h,Nat.mul_one] at split
      exact .inr (by rw [split]; exact out)
  · rintro ⟨lt,e | e⟩
    · exact ⟨x,Nat.mod_eq_of_lt lt,e⟩
    · exact ⟨x+2^k,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt lt],e⟩

instance (k x y : Nat) : Decidable (periodicEdge k x y) :=
  decidable_of_iff _ (periodicEdge_iff k x y).symm

end Collatz.Modification

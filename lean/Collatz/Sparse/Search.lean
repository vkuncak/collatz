import Collatz.Sparse.Potential

/-!
# Backward tests for the nested sets of landing indices

## Testing a candidate backwards

The predecessors of $v$ are $2v$ and, only if $v\equiv2\pmod3$,
$(2v-1)/3$. For instance 182 has predecessors 364 and 121. Each reverse
odd step divides by three, consuming one ternary digit of precision.
To test an index at depth $d\ge3$, start at $27k+20$ and ask for a
permitted backwards path with $d-3$ odd steps.

Read one step backwards. Undoing an even step adds 200 to the debt. Undoing an
odd step subtracts 117. Reject multiples of three and debt above the table
entry. After $t$ inversions with $h$ odd ones the debt is $200t-317h$. The
bound of 502 therefore supplies a finite budget of
$\lfloor(317(d-3)+502)/200\rfloor$ steps.

The test (`Sparse.Ad`) requires the starting value $27k+20$ to lie in the six
classes. It accepts when some search branch reaches $d-3$ odd inversions.
Cutting a successful branch short proves nesting (`Sparse.ad_nested`).
Conversely, a record reached from the six classes after at least $d-3$ odd
inputs supplies a genuine history that passes this test (`Sparse.record_ad`).
A candidate found by the search need not be part of a cycle.
-/

namespace Collatz.Sparse

private def Allowed (v : Nat) (debt : Int) : Prop :=
  v % 3 ≠ 0 ∧ debt ≤ potential (v % 729)

private instance (v : Nat) (z : Int) : Decidable (Allowed v z) := by
  unfold Allowed
  infer_instance

/-- Search backwards from v with h odd steps still required. -/
private def search : Nat → Nat → Nat → Int → Bool
  | 0, v, h, z => decide (Allowed v z ∧ h = 0)
  | n+1, v, h, z =>
    decide (Allowed v z) &&
      (decide (h = 0) || (search n (2*v) h (z+200) ||
        (decide (v % 3 = 2) && search n ((2*v-1)/3) (h-1) (z-117))))

private def fuel (h : Nat) := (317*h + 502) / 200

/-- Membership at depth d, on an arbitrary index without prior reduction.
Levels below 3 are empty. -/
def Ad (d k : Nat) : Prop :=
  3 ≤ d ∧ InSix (point k) ∧ search (fuel (d-3)) (point k) (d-3) 0 = true

instance (d k : Nat) : Decidable (Ad d k) := by
  unfold Ad
  infer_instance

private theorem finish (n v : Nat) (z : Int) :
    search n v 0 z = true ↔ Allowed v z := by
  cases n <;> simp [search]

private theorem branch (n v h : Nat) (z : Int) :
    search (n+1) v (h+1) z = true ↔
    Allowed v z ∧ (search n (2*v) (h+1) (z+200) = true ∨
      (v % 3 = 2 ∧ search n ((2*v-1)/3) h (z-117) = true)) := by
  simp [search]

private theorem guard_of_success {n v h : Nat} {z : Int}
    (p : search n v h z = true) : Allowed v z := by
  cases n <;> simp only [search, Bool.and_eq_true, decide_eq_true_eq] at p <;> exact p.1

theorem ad_base (k : Nat) : Ad 3 k ↔ GoodIndex k := by
  rw [good_iff]
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨by decide, h, (finish _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact walk_unit h 0
    · rw [potential_target h]; decide

/-- Changing the higher ternary digits preserves every test. An even
step doubles the displacement. An odd step also removes a factor of 3. -/
private theorem search_shift (n v h m : Nat) (z : Int) :
    search n (v + 729 * (3^h * m)) h z = true ↔ search n v h z = true := by
  induction n generalizing v h m z with
  | zero =>
    rw [search, search, decide_eq_true_eq, decide_eq_true_eq]
    unfold Allowed
    rw [show (v + 729 * (3^h * m)) % 729 = v % 729 by omega,
        show (v + 729 * (3^h * m)) % 3 = v % 3 by omega]
  | succ n ih =>
    have keep : Allowed (v + 729 * (3^h * m)) z ↔ Allowed v z := by
      unfold Allowed
      rw [show (v + 729 * (3^h * m)) % 729 = v % 729 by omega,
          show (v + 729 * (3^h * m)) % 3 = v % 3 by omega]
    cases h with
    | zero => rw [finish, finish, keep]
    | succ h =>
      have e : 2 * (v + 729 * (3^(h+1) * m)) =
          2*v + 729 * (3^(h+1) * (2*m)) := by rw [Nat.mul_add]; ac_rfl
      rw [branch, branch, keep, e, ih, show (v + 729 * (3^(h+1) * m)) % 3 = v % 3 by omega]
      by_cases hv : v % 3 = 2
      · have o : (2 * (v + 729 * (3^(h+1) * m)) - 1) / 3 =
            (2*v-1)/3 + 729 * (3^h * (2*m)) := by
          rw [Nat.pow_succ', Nat.mul_assoc 3, Nat.mul_left_comm (3^h) 2]
          omega
        rw [e] at o
        rw [o, ih]
      · simp only [hv, false_and, or_false]

theorem ad_mod (d k : Nat) : Ad d (k % 3^d) ↔ Ad d k := by
  by_cases hd : 3 ≤ d
  · have mul : 3^d = 27 * 3^(d-3) := by
      rw [show 27 = (3:Nat)^3 from rfl, ← Nat.pow_add, Nat.add_sub_of_le hd]
    have e : point k = point (k % 3^d) + 729 * (3^(d-3) * (k / 3^d)) := by
      have a := Nat.div_add_mod k (3^d)
      rw [show 3^d * (k/3^d) = 27 * (3^(d-3) * (k/3^d)) by
        rw [← Nat.mul_assoc, ← mul]] at a
      unfold point
      omega
    unfold Ad
    rw [e, search_shift]
    unfold InSix
    rw [show (point (k % 3^d) + 729 * (3^(d-3) * (k / 3^d))) % 729 = point (k % 3^d) % 729 by omega]
  · simp [Ad, hd]

/-- If a node is allowed, positive remaining work and a sufficient
time budget imply that at least one step is available. -/
private theorem fuel_pos {n v h : Nat} {z : Int} (p : Allowed v z)
    (b : 317 * ((h : Int) + 1) + 502 < z + 200 * ((n : Int) + 1)) :
    0 < n := by
  have upper := Int.le_trans p.2 (potential_le _)
  omega

private theorem fuel_bound (h : Nat) :
    317 * (h : Int) + 502 < 0 + 200 * ((fuel h : Int) + 1) := by
  unfold fuel
  omega

/-- A shorter odd prefix of a successful reverse search fits its own
smaller budget. The budget inequality is unchanged by either step. -/
private theorem truncate_search {n v h : Nat} {z : Int}
    (p : search n v h z = true) (m l : Nat) (le : l ≤ h)
    (b : 317 * (l : Int) + 502 < z + 200 * ((m : Int) + 1)) :
    search m v l z = true := by
  induction n generalizing v h z m l with
  | zero =>
    rw [search, decide_eq_true_eq] at p
    rw [show l = 0 by omega, finish]
    exact p.1
  | succ n ih =>
    cases l with
    | zero => exact (finish _ _ _).mpr (guard_of_success p)
    | succ l =>
      cases h with
      | zero => omega
      | succ h =>
        obtain ⟨ok,path⟩ := (branch _ _ _ _).mp p
        have pos := fuel_pos (n := m) (h := l) ok (by omega)
        cases m with
        | zero => omega
        | succ m =>
          refine (branch _ _ _ _).mpr ⟨ok, ?_⟩
          rcases path with even | ⟨r,odd⟩
          · exact .inl (ih even m (l+1) le (by omega))
          · exact .inr ⟨r, ih odd m l (by omega) (by omega)⟩

theorem ad_nested {d e k : Nat} (hd : 3 ≤ d) (hle : d ≤ e) (h : Ad e k) : Ad d k :=
  ⟨hd, h.2.1, truncate_search h.2.2 _ _ (by omega) (fuel_bound _)⟩

/-- Turn a reversed step into an actual last step of a forward walk. -/
private theorem extend_trace {n u v h : Nat} (back : T u = v)
    (p : ∃ t y : Nat, t ≤ n ∧ oddCount t y = h ∧ walk t y = u) :
    ∃ t y : Nat, t ≤ n+1 ∧ oddCount t y = h + u%2 ∧ walk t y = v := by
  obtain ⟨t,y,le,c,e⟩ := p
  refine ⟨t+1, y, by omega, ?_, ?_⟩
  · rw [oddCount_add, c, e, oddCount, oddCount, Nat.add_zero]
  · exact (orbit_succ T t y).trans ((congrArg T e).trans back)

private theorem search_trace {n v h : Nat} {z : Int} (p : search n v h z = true) :
    ∃ t y : Nat, t ≤ n ∧ oddCount t y = h ∧ walk t y = v := by
  induction n generalizing v h z with
  | zero =>
    rw [search, decide_eq_true_eq] at p
    exact ⟨0, v, Nat.le_refl _, p.2.symm, rfl⟩
  | succ n ih =>
    cases h with
    | zero => exact ⟨0, v, Nat.zero_le _, rfl, rfl⟩
    | succ h =>
      rcases ((branch _ _ _ _).mp p).2 with even | ⟨r,odd⟩
      · have back : T (2*v) = v := by unfold T; split <;> omega
        have trace := extend_trace back (ih even)
        rwa [show (2*v)%2 = 0 by omega, Nat.add_zero] at trace
      · have back : T ((2*v-1)/3) = v := by unfold T; split <;> omega
        have trace := extend_trace back (ih odd)
        rwa [show ((2*v-1)/3)%2 = 1 by omega] at trace

/-- Successful indices have short histories with the prescribed odd count. -/
theorem ad_trace {d k : Nat} (h : Ad d k) :
    ∃ t y : Nat, 200*t ≤ 317*(d-3)+502 ∧ oddCount t y = d-3 ∧ walk t y = point k := by
  obtain ⟨t,y,le,c,e⟩ := search_trace h.2.2
  unfold fuel at le
  exact ⟨t, y, by omega, c, e⟩

/-- Read a record trajectory backwards. At time i its accumulated debt
is the difference of the scores at i and t. -/
private theorem search_record {x t : Nat} (hx : InSix x) (ht : Record x t)
    (i : Nat) (hi : i ≤ t) (n h : Nat) (ho : h ≤ oddCount i x)
    (b : 317 * (h : Int) + 502 < (score x i - score x t) + 200 * ((n : Int) + 1)) :
    search n (walk i x) h (score x i - score x t) = true := by
  induction i generalizing n h with
  | zero =>
    rw [oddCount] at ho
    rw [show h = 0 by omega, finish]
    exact ⟨walk_unit hx 0, record_bound hx ht _ hi⟩
  | succ i ih =>
    have ok : Allowed (walk (i+1) x) (score x (i+1) - score x t) :=
      ⟨walk_unit hx _, record_bound hx ht _ hi⟩
    cases h with
    | zero => exact (finish _ _ _).mpr ok
    | succ h =>
      have pos := fuel_pos (n := n) (h := h) ok (by omega)
      cases n with
      | zero => omega
      | succ n =>
        refine (branch _ _ _ _).mpr ⟨ok, ?_⟩
        have step : walk (i+1) x = T (walk i x) := orbit_succ T i x
        have odd : oddCount (i+1) x = oddCount i x + walk i x % 2 := by
          rw [oddCount_add, oddCount, oddCount, Nat.add_zero]
        have inc := score_succ x i
        by_cases he : walk i x % 2 = 0
        · left
          have e : 2 * walk (i+1) x = walk i x := by
            rw [step, T, ite_eq_left he]
            omega
          rw [e, show score x (i+1) - score x t + 200 = score x i - score x t by omega]
          exact ih (by omega) n (h+1) (by omega) (by omega)
        · right
          rw [T, ite_eq_right he] at step
          have o : (2 * walk (i+1) x - 1)/3 = walk i x := by omega
          refine ⟨by omega, ?_⟩
          rw [o, show score x (i+1) - score x t - 117 = score x i - score x t by omega]
          exact ih (by omega) n h (by omega) (by omega)

/-- A score record with sufficient odd history passes the depth-d test. -/
theorem record_ad {x t d : Nat} (hx : InSix x) (ht : Record x t)
    (hd : 3 ≤ d) (ho : d-3 ≤ oddCount t x) : Ad d (walk t x / 27) := by
  unfold Ad
  rw [point_index ht.1.inS]
  refine ⟨hd, ht.1, ?_⟩
  have p := search_record hx ht t (Nat.le_refl _) (fuel (d-3)) (d-3) ho
    (by have := fuel_bound (d-3); omega)
  rwa [Int.sub_self] at p

end Collatz.Sparse

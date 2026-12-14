import Collatz.BandFilter

/-!
# Which starts do we have to visit?

Here is a search before we start the long part of a trajectory.
At a deadline $k+r$ we already have $3^k-1$ in hand. Chapter 3
gave two necessary conditions on a start to beat that value
(`BandRecord.Possible`). Every prefix through length $k-1$
must have multiplier above one, and the number $e$ of falls in
that prefix must satisfy $3^e<(3/2)^r$.

At depth $d$ keep the low $d$ bits of a start. A failed test is
permanent. The next bit produces two lifts, adding either zero
or $2^d$. Their first $d$ parity bits are unchanged and their
next ones are opposite. We need only test the new prefix at each
lift. At depth $k-1$ set the top bit to one. Each remaining row
now has exactly one representative (`BandRecord.starts`).
-/

namespace Collatz.BandRecord

open WordGrowth WordShape WordComparison

theorem room_iff (d x : Nat) :
    Room d (falls d x) ↔ 2^d < 3^oddCount d x := by
  unfold Room
  have e : 3^d = 3^falls d x * 3^oddCount d x := by
    rw [← Nat.pow_add,Nat.add_comm,split_count]
  rw [e]
  exact ⟨Nat.lt_of_mul_lt_mul_left,fun h => Nat.mul_lt_mul_of_pos_left h
    (Nat.pow_pos (by decide))⟩

theorem possible_step (d r x : Nat) :
    Possible (d+1) r x ↔ Possible d r x ∧
      (2^(d+1) < 3^oddCount (d+1) x ∧ Room r (falls (d+1) x)) := by
  constructor
  · rintro ⟨g,u⟩
    have h := falls_add d 1 x
    exact ⟨⟨fun i t p => g i (by omega) p,u.more (Nat.le_refl _) (by omega)⟩,
      g _ (Nat.le_refl _) (by omega),u⟩
  rintro ⟨⟨g,_⟩,e,u⟩
  refine ⟨?_,u⟩
  intro i t p
  by_cases h : i = d+1
  · rwa [h]
  exact g i (by omega) p

theorem lift_counts {i d : Nat} (x : Nat) (le : i ≤ d) :
    oddCount i (2^d+x) = oddCount i x := by
  have e := (walk_lift i x (2^(d-i))).2
  rwa [← Nat.pow_add,Nat.add_sub_of_le le,Nat.add_comm] at e

theorem possible_lift (d r x : Nat) : Possible d r (2^d+x) ↔ Possible d r x := by
  unfold Possible Growing falls
  rw [lift_counts _ (Nat.le_refl _)]
  exact and_congr (forall_congr' (fun i => forall_congr' (fun le => by
    rw [lift_counts _ le]))) Iff.rfl

/-- Only the current length needs a fresh test. -/
def allow (d r x : Nat) : Bool :=
  decide (2^d < 3^oddCount d x ∧ Room r (falls d x))

/-- Surviving low bits at depth $d$. Put the lower half first. -/
def tree (r : Nat) : Nat → List Nat
  | 0 => if Room r 0 then [0] else []
  | d+1 =>
    let prev := tree r d
    (prev ++ prev.map (fun x => 2^d+x)).filter (allow (d+1) r)

/-- The actual starts have one additional high bit. -/
def starts (d r : Nat) := (tree r d).map (fun x => 2^d+x)

theorem tree_eq (d r : Nat) :
    tree r d = (List.range' 0 (2^d)).filter (fun x => decide (Possible d r x)) := by
  induction d with
  | zero =>
    by_cases h : Room r 0 <;> simp [tree,List.range'_succ,Possible,Growing,falls,oddCount,h]
  | succ d ih =>
    have e : List.range' (0+2^d) (2^d) =
        (List.range' 0 (2^d)).map (fun x => 2^d+x) := by
      rw [List.map_add_range']; simp
    rw [tree,ih,Nat.pow_succ 2 d,Nat.mul_two,← List.range'_append_1,e,
      List.filter_append,List.filter_append,List.filter_filter,List.filter_map,
      List.filter_map,List.filter_filter]
    congr 1
    · apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp [allow,possible_step d,and_comm]
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp [allow,possible_step d,possible_lift,and_comm]

theorem mem_starts {x d r : Nat} :
    x ∈ starts d r ↔ bits (d+1) x ∧ Possible d r x := by
  rw [starts,List.mem_map,tree_eq]
  simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq,bits,Nat.pow_succ,
     Nat.add_sub_cancel,Nat.zero_add]
  constructor
  · rintro ⟨y,⟨le,h⟩,rfl⟩
    exact ⟨by omega,(possible_lift _ _ _).mpr h⟩
  rintro ⟨⟨lo,hi⟩,h⟩
  have e := Nat.add_sub_of_le lo
  refine ⟨x-2^d,⟨by omega,(possible_lift _ _ _).mp ?_⟩,e⟩
  rwa [e]

/-!
## The value after pruning

Compute the greatest height seen through the deadline on each
remaining row, with $3^k-1$ as a starting value. This gives
the **running** maximum. A later column which sets no record
can have its largest entry on a discarded row. For example,
the test with no extra time returns the empty list even though
there is a winner at time $k$.
-/

def bestOn (u base : Nat) : List Nat → Nat
  | [] => base
  | x::xs => max (height x u) (bestOn u base xs)

theorem bestOn_le {u base n : Nat} (xs : List Nat) :
    bestOn u base xs ≤ n ↔ base ≤ n ∧ ∀ x, x ∈ xs → height x u ≤ n := by
  induction xs with
  | nil => simp [bestOn]
  | cons x xs ih =>
    rw [bestOn,Nat.max_le,ih]
    simp only [List.mem_cons,forall_eq_or_imp]
    exact and_left_comm

/-- Run the pruned search in the band with $d+1$ bits. -/
def records (d r : Nat) :=
  bestOn (d+1+r) (3^(d+1)-1) (starts d r)

theorem records_eq (d r : Nat) : records d r = runningMax (d+1) (d+1+r) := by
  rw [← filtered_eq (d:=d) (by omega) (by omega)]
  unfold records filtered
  obtain ⟨⟨x,sx,e⟩,all⟩ := band_spec (show 0<d+1 by omega)
    (fun y => if Possible d r y then height y (d+1+r) else 0)
  apply Nat.le_antisymm
  · refine (bestOn_le _).mpr ⟨Nat.le_max_left _ _,?_⟩
    intro y hy
    obtain ⟨sy,g⟩ := mem_starts.mp hy
    have h := all y sy
    rw [ite_eq_left g] at h
    exact Nat.le_trans h (Nat.le_max_right _ _)
  have l := (bestOn_le _).mp (Nat.le_refl (bestOn (d+1+r) (3^(d+1)-1) (starts d r)))
  refine Nat.max_le.mpr ⟨l.1,?_⟩
  rw [e]
  split
  · rename_i h
    exact l.2 x (mem_starts.mpr ⟨sx,h⟩)
  exact Nat.zero_le _

/-!
## One small set for every later deadline

If the time allowance $r$ is at least $d$, the second test
adds nothing to the first. Thus a **single list** works for
all late records. Its length is at most $2^{19d/20}$, by
the earlier binary weight sum (`Modification.binary_count`).
The bound applies separately at every level of the tree,
so generating the list does not require scanning the band.

This is still exponential in the input length. The improvement
comes from asking about the first time a height is reached
anywhere in the band. No density statement by itself would
let us discard even one row safely.
-/

theorem late_possible {d r x : Nat} (p : 0 < d) (time : d ≤ r) :
    Possible d r x ↔ Growing d x :=
  ⟨And.left,fun g => ⟨g,((room_iff d x).mpr (g d (Nat.le_refl _) p)).more time
    (Nat.le_refl _)⟩⟩

theorem late_starts {d r : Nat} (p : 0 < d) (time : d ≤ r) :
    starts d r = starts d d := by
  unfold starts
  rw [tree_eq,tree_eq]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [late_possible p time,late_possible p (Nat.le_refl d)]

set_option exponentiation.threshold 317 in
theorem Growing.slope {d x : Nat} (g : Growing d x) : 200*d ≤ 317*oddCount d x := by
  by_cases p : d = 0
  · simp [p]
  have a := Nat.pow_lt_pow_left (g d (Nat.le_refl _) (by omega)) (by decide : 200 ≠ 0)
  have b := Nat.pow_le_pow_left (by decide +kernel : 3^200 ≤ 2^317) (oddCount d x)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm d,Nat.mul_comm (oddCount d x),Nat.pow_mul 3] at a
  rw [← Nat.pow_mul 2] at b
  exact Nat.le_of_not_gt fun bad =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le a b) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tree_size (d r : Nat) : (tree r d).length ^ 20 ≤ 2^(19*d) := by
  have h := Sparse.countIn_mono (P:=Possible d r)
    (Q:=fun x => 200*d ≤ 317*oddCount d x) (Nat.le_refl 0)
    (Nat.le_refl (0+2^d)) (fun _ _ _ g => g.1.slope)
  rw [tree_eq]
  exact Nat.le_trans (Nat.pow_le_pow_left h _) (Modification.binary_count d)

theorem starts_size (d r : Nat) : (starts d r).length ^ 20 ≤ 2^(19*d) := by
  rw [starts,List.length_map]
  exact tree_size d r

end Collatz.BandRecord

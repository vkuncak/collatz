import Collatz.JumpGrowth
import Collatz.TupleBound

/-!
# Ranking excursions between finite tests for a new low

Pick a nondecreasing deadline $D$. Call $x>32$ hard if it fails to
drop below itself by time $D(x)$. Find the first hard value or the
verified base. Use the pair (value found, time to it) as a label.
Before arriving, the first coordinate stays fixed and the second
counts down. For sufficiently long deadlines `FloorRank.miss_iff` pinpoints
the remaining obstruction on marked jumps, a hard start whose next
such target is at least as high.

A nondecreasing deadline D determines a set of inputs with no strict
drop by their own deadline. The first visit to this set or to the
base is computable with bounded search. Its value and distance rank
all steps except departures from the set that preserve the floor.
-/

namespace Collatz.FloorRank

open Excursion TupleBound

/-- A larger input has at least as much time to find a strict drop. -/
def Mono (D : Nat → Nat) := ∀ {x y}, x ≤ y → D x ≤ D y

/-- The start lies above 32 and every value through its deadline is at least the start itself. -/
def Hard (D : Nat → Nat) (x : Nat) : Prop :=
  32 < x ∧ ¬ ∃ j < D x + 1, walk j x < x

instance (D : Nat → Nat) (x : Nat) : Decidable (Hard D x) := by
  unfold Hard
  infer_instance

/-- Stop the scan at a value at most 32 or at one surviving its own deadline
without a strict drop. -/
def Stop (D : Nat → Nat) (x : Nat) := x ≤ 32 ∨ Hard D x

instance (D : Nat → Nat) (x : Nat) : Decidable (Stop D x) := by
  unfold Stop
  infer_instance

variable {D : Nat → Nat} {x t : Nat}

private theorem witness (h : ¬ Stop D x) : ∃ j ≤ D x, walk j x < x := by
  obtain ⟨j,l,b⟩ := Classical.byContradiction fun p =>
    h (.inr ⟨Nat.lt_of_not_ge (fun le => h (.inl le)), p⟩)
  exact ⟨j,by omega,b⟩

theorem deadline (mon : Mono D) (x : Nat) :
    ∃ t ≤ x * D x, Stop D (walk t x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases b : Stop D x
    · exact ⟨0,Nat.zero_le _,b⟩
    obtain ⟨j,le,lt⟩ := witness b
    obtain ⟨i,hi,endpt⟩ := ih _ lt
    refine ⟨j+i,?_,by rw [show walk (j+i) x = walk i (walk j x) from orbit_add T _ _ _]; exact endpt⟩
    have v := Nat.mul_le_mul_right (D x) lt
    rw [Nat.succ_mul] at v
    have w := Nat.mul_le_mul_left (walk j x) (mon (Nat.le_of_lt lt))
    omega

/-- First hitting time, with failure returning the fuel. -/
def scan (D : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if Stop D x then 0 else scan D n (T x) + 1

/-- The time of the first stop found within the bound $xD(x)$. It can be zero. -/
def clock (D : Nat → Nat) (x : Nat) := scan D (x * D x) x
/-- The value at the stopping time of the bounded scan. -/
def target (D : Nat → Nat) (x : Nat) := walk (clock D x) x

/-- The scan's stopping test succeeds at $t$ and at no earlier time. -/
structure First (D : Nat → Nat) (x t : Nat) : Prop where
  found : Stop D (walk t x)
  before : ∀ i, i < t → ¬ Stop D (walk i x)

private theorem scan_eq (h : First D x t) {n : Nat} (le : t ≤ n) : scan D n x = t := by
  induction t generalizing n x with
  | zero =>
    have b : Stop D x := h.found
    cases n <;> simp [scan,b]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have b : ¬ Stop D x := h.before 0 (Nat.succ_pos _)
      rw [scan,ite_eq_right b,ih (x := T x) ⟨h.found,fun i hi =>
        h.before (i+1) (Nat.succ_lt_succ hi)⟩ (by omega)]

theorem first (mon : Mono D) (x : Nat) :
    First D x (clock D x) ∧ clock D x ≤ x * D x := by
  obtain ⟨s,le,hit⟩ := deadline mon x
  obtain ⟨t,found,before⟩ := Excursion.least_time
    (show ∃ i, Stop D (walk i x) from ⟨s,hit⟩)
  have h : First D x t := ⟨found,before⟩
  have b := Nat.le_trans (Nat.le_of_not_gt fun lt => before s lt hit) le
  rw [clock,scan_eq h b]
  exact ⟨h,b⟩

theorem First.unique (a : First D x t) {u : Nat} (b : First D x u) : t = u :=
  Nat.le_antisymm (Nat.le_of_not_gt fun lt => a.before u lt b.found)
    (Nat.le_of_not_gt fun lt => b.before t lt a.found)

theorem First.tail (a : First D x t) {s : Nat} (le : s ≤ t) :
    First D (walk s x) (t-s) := by
  constructor
  · rw [show walk (t-s) (walk s x) = walk (s+(t-s)) x from (orbit_add T _ _ _).symm,
      Nat.add_sub_of_le le]
    exact a.found
  · intro i lt
    rw [show walk i (walk s x) = walk (s+i) x from (orbit_add T _ _ _).symm]
    exact a.before _ (by omega)

/-- The first target is strictly below every preceding input. -/
theorem First.lower (mon : Mono D) (a : First D x t) (pos : 0 < t) : walk t x < x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    have start : ¬ Stop D x := a.before 0 pos
    obtain ⟨j,le,drop⟩ := witness start
    have jp : 0 < j := Nat.pos_of_ne_zero fun eq => by
      rw [eq] at drop
      exact Nat.lt_irrefl _ drop
    rcases Nat.lt_trichotomy j t with lt|eq|gt
    · have b := ih (t-j) (by omega) (a.tail (Nat.le_of_lt lt)) (by omega)
      rw [show walk (t-j) (walk j x) = walk (j+(t-j)) x from (orbit_add T _ _ _).symm,
        Nat.add_sub_of_le (by omega)] at b
      exact Nat.lt_trans b drop
    · exact eq ▸ drop
    · apply Nat.lt_of_not_ge
      intro high
      have ld := mon high
      rcases a.found with small|hard
      · exact start (.inl (Nat.le_trans high small))
      · apply hard.2
        refine ⟨j-t,by omega,?_⟩
        rw [show walk (j-t) (walk t x) = walk (t+(j-t)) x from (orbit_add T _ _ _).symm,
          Nat.add_sub_of_le (by omega)]
        exact Nat.lt_of_lt_of_le drop high

theorem target_le (mon : Mono D) (x : Nat) : target D x ≤ x := by
  by_cases p : 0 < clock D x
  · exact Nat.le_of_lt ((first mon x).1.lower mon p)
  · rw [target,show clock D x = 0 by omega]
    exact Nat.le_refl x

/-- Each deadline is at least the floor of the input's binary logarithm. -/
def Long (D : Nat → Nat) := ∀ x, x.log2 ≤ D x

theorem marked (long : Long D) (hard : Hard D x) : Exceptional x := by
  refine ⟨hard.1,?_⟩
  rintro ⟨j,lj,pos,few⟩
  have high (i) (le : i ≤ j) : x ≤ walk i x :=
    Nat.le_of_not_gt fun lt => hard.2 ⟨i,by have := long x; omega,lt⟩
  have growth := growth_score pos
    (fun i hi => Nat.lt_of_lt_of_le hard.1 (high i (Nat.le_of_lt hi))) (high j (Nat.le_refl j))
  omega

/-- The endpoint projected from just after a hard state. -/
def next (D : Nat → Nat) (x : Nat) := target D (T x)

/-- Compare the value found by the scan first and the time to reach it second. A
smaller time breaks a tie. -/
def rank (D : Nat → Nat) (x : Nat) : Tuple 2 := (target D x,clock D x,())

theorem shift (mon : Mono D) {s : Nat}
    (pre : ∀ i, i < s → ¬ Stop D (walk i x)) :
    target D (walk s x) = target D x ∧ clock D (walk s x) + s = clock D x := by
  have a := (first mon x).1
  have le : s ≤ clock D x := Nat.le_of_not_gt fun h => pre _ h a.found
  have eq := ((first mon (walk s x)).1.unique (a.tail le))
  rw [target,eq,show walk (clock D x-s) (walk s x) = walk (s+(clock D x-s)) x
    from (orbit_add T _ _ _).symm, Nat.add_sub_of_le le]
  exact ⟨rfl,by omega⟩

private theorem between (long : Long D) {t : Nat}
    (before : ∀ i, 0 < i → i < t → 32 < walk i x ∧ ¬ Exceptional (walk i x))
    (i : Nat) (p : 0 < i) (lt : i < t) : ¬ Stop D (walk i x) :=
  fun h => h.elim (Nat.not_le_of_gt (before i p lt).1)
    (fun hard => (before i p lt).2 (marked long hard))

theorem miss_iff (mon : Mono D) (long : Long D) (ex : Exceptional x) :
    ¬ Lex (rank D (jump x)) (rank D x) ↔ Hard D x ∧ x ≤ next D x := by
  obtain ⟨s,pos,_,eq,_,before⟩ := jump_spec ex
  have pre := between long before
  rw [← eq]
  by_cases hard : Hard D x
  · have clk := (first mon x).1.unique (show First D x 0 from
      ⟨Or.inr hard, fun i hi => by omega⟩)
    have tgt : target D x = x := by rw [target,clk]; rfl
    cases s with
    | zero => omega
    | succ s =>
      have e : target D (walk (s+1) x) = next D x :=
        (shift mon (x := T x) (s := s) (fun i hi =>
          pre (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ hi))).1
      simp [rank,Lex,e,tgt,clk,hard]
  · have b := shift mon (x := x) (s := s) fun i hi => by
      by_cases z : i = 0
      · subst i
        exact fun h => h.elim (Nat.not_le_of_gt ex.1) hard
      exact pre i (by omega) hi
    have lt : clock D (walk s x) < clock D x := by omega
    simp [rank,Lex,b.1,lt,hard]

/-- Every missed decrease projects to a nondecreasing jump.
In particular the order test in jump_growth_cases is necessary. -/
theorem miss_grows (mon : Mono D) (long : Long D) (ex : Exceptional x)
    (miss : ¬ Lex (rank D (jump x)) (rank D x)) :
    x ≤ jump x ∧ Exceptional (jump x) := by
  have h := ((miss_iff mon long ex).mp miss).2
  obtain ⟨s,pos,_,eq,stop,before⟩ := jump_spec ex
  cases s with
  | zero => omega
  | succ s =>
    have e : target D (walk (s+1) x) = next D x :=
      (shift mon (x := T x) (s := s) (fun i hi =>
        between long before (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ hi))).1
    rw [eq] at e
    have le := Nat.le_trans (Nat.le_trans h (Nat.le_of_eq e.symm)) (target_le mon _)
    exact ⟨le,stop.resolve_left (Nat.not_le_of_gt (Nat.lt_of_lt_of_le ex.1 le))⟩

end Collatz.FloorRank

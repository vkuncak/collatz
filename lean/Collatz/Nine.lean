import Collatz.Accelerate
import Collatz.Hit

/-!
# Chapter overview

If a trajectory never reached 1, it would keep giving us longer
histories. In Chapter 6 we compared starts that gave the same
first landing. Here we compare ever longer paths.

The new coordinate is $9n-1$ for $n>0$ (`Nine.point`), so the
selected numbers have remainder 8 modulo 9. This is a different
section from $27k+20$. We also introduce a different clock.
Give an odd input a score of $+1$ and an even input $-1$.
The running sum is the **balance** (`Record.excess`).
Stop at 1 or the first time the balance reaches $+1$.
This is a **record** of the balance, even when the current
number is smaller than a number visited earlier.

One record step on indices (`Record.step`) can pass earlier
visits to the section. When we compare starts after $k$ record
steps (`Record.K`), we must therefore preserve this count.
We prove that the absence of a permanent least source for
positive outputs is equivalent to the Collatz conjecture
(`Record.intersection_empty_iff`). Compare [Chapter 13](Chapter13.html),
where we keep the first arrival at each number, regardless
of the number of balance records in its history.

**Open question** Can one fixed start stay least for a positive
output at every record depth?
-/

/-!
# First return to 8 modulo 9

We change section and indices here. A positive $n$ now represents $9n-1$
(`Nine.point`). Zero represents 1. For example $n=2$ stands for 17. Its
shortcut successor 26 is already in the class $8\bmod9$ and has index 3.

There are two ways to sample this walk. First take the next positive-time
visit to 1 or to this class (`Nine.landing`). On indices the resulting map
(`Nine.step`) grows exactly for positive even $n$ and for $n\equiv7\bmod8$
(`Nine.step_growth_iff`). These cases give the words $1$ and $011$ in
execution order. The second sampling rule, below, may pass over earlier
visits.
-/

namespace Collatz.Nine

/-- The state is 1 or lies in the residue class $8\bmod9$. -/
def Stops (x : Nat) : Prop := x = 1 ∨ x%9 = 8

instance (x : Nat) : Decidable (Stops x) :=
  inferInstanceAs (Decidable (x = 1 ∨ x%9 = 8))

/-- The earliest strictly positive time at which we reach 1 or the class $8\bmod9$. -/
def First (v t : Nat) : Prop :=
  0 < t ∧ Stops (walk t v) ∧ ∀ i, 0 < i → i < t → ¬ Stops (walk i v)

/-- The weights at residues 2 and 5 account for the possible final odd
step into the section. The other residues can need two such steps. -/
def potential (x : Nat) : Nat :=
  if x%9 = 8 then 4*(x+1) else
  if x%9 = 2 ∨ x%9 = 5 then 6*(x+1) else 9*(x+1)

theorem potential_le (x : Nat) : 4*(x+1) ≤ potential x := by
  unfold potential
  split
  · omega
  · split <;> omega

theorem potential_step {x : Nat} (hx : 0 < x) (h : ¬ Stops x) :
    potential (T x) ≤ potential x := by
  unfold Stops at h
  unfold T
  split <;> unfold potential <;> repeat' first | split | omega

/-- A tie-breaker on the incoming odd transitions makes the descent strict.
Assigning rank zero to 1 also handles the last step from 2. -/
def rank (x : Nat) : Nat :=
  if Stops x then 0 else
  if x%9 = 2 ∨ x%9 = 5 then 6*(x+1) else 9*(x+1)+1

theorem rank_drop {x : Nat} (hx : 0 < x) (h : ¬ Stops x) :
    rank (T x) < rank x := by
  unfold rank
  rw [ite_eq_right h]
  unfold Stops T at *
  split <;> repeat' first | split | omega

/-- Skip intermediate states until the shortcut reaches 1 or the residue class $8\bmod9$. -/
def rule : Acceleration T where
  guard x := 0 < x ∧ ¬ Stops x
  test x := inferInstanceAs (Decidable (0 < x ∧ ¬ Stops x))
  rank := rank
  zero := rfl
  drop h := rank_drop h.1 h.2

/-- First positive return, with 1 as an additional terminal point. -/
def landing := rule.step

theorem landing_spec {v : Nat} (hv : 0 < v) :
    ∃ t ≤ rank (T v) + 1, First v t ∧ walk t v = landing v := by
  obtain ⟨t,ht,le,e,min⟩ := rule.step_spec v
  have stop : Stops (walk t v) := by
    apply Decidable.byContradiction
    intro bad
    exact rule.step_mem v (e ▸ show rule.guard (walk t v) from ⟨walk_pos hv t,bad⟩)
  exact ⟨t,le,⟨ht,stop,fun i hi lt => (min i hi lt).2⟩,e⟩

theorem reaches_iff (v : Nat) : Reaches landing v 1 ↔ Reaches T v 1 :=
  rule.reaches_iff_of_unguarded (fun h => h.2 (.inl rfl)) v

theorem First.unique {v t u : Nat} (h : First v t) (h' : First v u) : t = u := by
  rcases Nat.lt_trichotomy t u with lt | eq | gt
  · exact (h'.2.2 t h.1 lt h.2.1).elim
  · exact eq
  · exact (h.2.2 u h'.1 gt h'.2.1).elim

private theorem segment {v i t : Nat} (hv : 0 < v) (hi : 0 < i) (le : i ≤ t)
    (minimal : ∀ j, 0 < j → j < t → ¬ Stops (walk j v)) :
    potential (walk t v) ≤ potential (walk i v) := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step t le ih =>
    have drop := potential_step (walk_pos hv t) (minimal t (Nat.lt_of_lt_of_le hi le) (Nat.lt_succ_self t))
    change potential (orbit T (t+1) v) ≤ _
    rw [orbit_succ]
    exact Nat.le_trans drop (ih (fun j hj lt => minimal j hj (by omega)))

theorem First.bound {v t i : Nat} (h : First v t) (hv : 0 < v) (hi : 0 < i) (le : i ≤ t) :
    4*(walk t v+1) ≤ potential (walk i v) :=
  Nat.le_trans (potential_le _) (segment hv hi le h.2.2)

private theorem odd_prefix {v n : Nat} (start : v+1 = 9*n) (odd : n%2 = 1) :
    T v = v/2 ∧ ¬ Stops (T v) ∧ T (T v)%9 = 2 := by
  have e : T v = v/2 := by rw [T,ite_eq_left (by omega)]
  refine ⟨e,?_,?_⟩
  · rw [e]
    unfold Stops
    omega
  · rw [e,T]
    split <;> omega

theorem even {v n t : Nat} (start : v+1 = 9*n) (h : First v t) (he : n%2 = 0) :
    t = 1 ∧ walk t v+1 = 9*(3*n/2) := by
  have e : T v+1 = 9*(3*n/2) := by rw [T,ite_eq_right (by omega)]; omega
  have one : First v 1 := ⟨Nat.succ_pos _,.inr (show T v%9 = 8 by omega),by intros; omega⟩
  exact ⟨h.unique one,by rw [h.unique one]; exact e⟩

theorem word011 {v n t q : Nat} (start : v+1 = 9*n) (h : First v t) (hq : n+1 = 8*q) :
    t = 3 ∧ walk t v+1 = 9*(9*q-1) := by
  obtain ⟨e1,h1,h2⟩ := odd_prefix start (by omega)
  have e2 : T (T v) = 54*q-7 := by rw [e1,T,ite_eq_right (by omega)]; omega
  have e3 : T (T (T v))+1 = 9*(9*q-1) := by rw [e2,T,ite_eq_right (by omega)]; omega
  have three : First v 3 := by
    refine ⟨by decide,.inr (show T (T (T v))%9 = 8 by omega),?_⟩
    intro i hi lt
    rcases (show i=1 ∨ i=2 by omega) with rfl | rfl
    · exact h1
    · change ¬ Stops (T (T v))
      unfold Stops
      omega
  exact ⟨h.unique three,by rw [h.unique three]; exact e3⟩

/-- Index of a point on the section, taking value zero for terminal 1. -/
def index (v : Nat) : Nat := (v+1)/9

/-- All other branches contract, with a uniform factor on the shifted
index. The estimate includes the exceptional terminal visit to 1. -/
theorem contraction {v n t : Nat} (start : v+1 = 9*n) (h : First v t)
    (odd : n%2 = 1) (other : n%8 ≠ 7) :
    32 * index (walk t v) ≤ 27*n+7 ∧
    7 * (index (walk t v)+1) ≤ 6*(n+1) ∧ walk t v < v := by
  obtain ⟨e1,h1,h2⟩ := odd_prefix start odd
  have ht : 3 ≤ t := by
    have pos := h.1
    have stop := h.2.1
    by_cases small : t < 3
    · rcases (show t=1 ∨ t=2 by omega) with rfl | rfl
      · exact (h1 stop).elim
      · change Stops (T (T v)) at stop
        unfold Stops at stop
        omega
    · omega
  unfold index
  by_cases even2 : n%4 = 1
  · have e2 : T (T v) = v/4 := by rw [e1,T,ite_eq_left (by omega)]; omega
    have b := h.bound (by omega) (show 0 < 2 by decide) (by omega)
    change 4*(walk t v+1) ≤ potential (T (T v)) at b
    rw [potential,ite_eq_right (by omega),ite_eq_left (.inl h2),e2] at b
    omega
  · have res : n%8 = 3 := by omega
    have e2 : T (T v) = (27*n-1)/4 := by rw [e1,T,ite_eq_right (by omega)]; omega
    have e3 : T (T (T v)) = (27*n-1)/8 := by rw [e2,T,ite_eq_left (by omega)]; omega
    have b := h.bound (by omega) (show 0 < 3 by decide) ht
    change 4*(walk t v+1) ≤ potential (T (T (T v))) at b
    rw [e3,potential] at b
    have sharp : 32*(walk t v+1) ≤ 9*(27*n+7) := by
      split at b
      · omega
      · split at b <;> omega
    have cases : n = 3 ∨ n = 11 ∨ n = 19 ∨ 27 ≤ n := by omega
    rcases cases with rfl | rfl | rfl | big <;> omega

theorem nondecreasing {v n t : Nat} (start : v+1 = 9*n) (h : First v t)
    (ge : v ≤ walk t v) :
    (n%2=0 ∧ t=1 ∧ walk t v+1 = 9*(3*n/2)) ∨
    ∃ q, n+1=8*q ∧ t=3 ∧ walk t v+1 = 9*(9*q-1) := by
  by_cases he : n%2 = 0
  · exact .inl ⟨he,even start h he⟩
  by_cases hb : n%8 = 7
  · have eq : n+1 = 8*((n+1)/8) := by omega
    exact .inr ⟨_,eq,word011 start h eq⟩
  · exact (Nat.not_lt_of_ge ge (contraction start h (by omega) hb).2.2).elim

theorem growth_iff {v n t : Nat} (start : v+1 = 9*n) (h : First v t) :
    v < walk t v ↔ n%2 = 0 ∨ n%8 = 7 := by
  constructor
  · intro gt
    rcases nondecreasing start h (Nat.le_of_lt gt) with a | ⟨q,hq,_⟩
    · exact .inl a.1
    · exact .inr (by omega)
  · rintro (he | hb)
    · have := (even start h he).2
      omega
    · have := (word011 start h (q := (n+1)/8) (by omega)).2
      omega

/-- The affine contraction bound is attained on a full progression.
The five shortcut steps have parity word 01011. -/
theorem sharp {v n t : Nat} (start : v+1 = 9*n) (h : First v t) (res : n%32 = 27) :
    t = 5 ∧ 32 * index (walk t v) = 27*n+7 := by
  obtain ⟨e1,h1,h2⟩ := odd_prefix start (by omega)
  have e2 : T (T v) = (27*n-1)/4 := by rw [e1,T,ite_eq_right (by omega)]; omega
  have e3 : T (T (T v)) = (27*n-1)/8 := by rw [e2,T,ite_eq_left (by omega)]; omega
  have e4 : T (T (T (T v))) = (81*n+5)/16 := by rw [e3,T,ite_eq_right (by omega)]; omega
  have e5 : T (T (T (T (T v)))) = (243*n+31)/32 := by
    rw [e4,T,ite_eq_right (by omega)]
    omega
  have five : First v 5 := by
    refine ⟨by decide,.inr (show T (T (T (T (T v))))%9 = 8 by omega),?_⟩
    intro i hi lt
    rcases (show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl | rfl | rfl | rfl
    · exact h1
    · change ¬ Stops (T (T v))
      unfold Stops
      omega
    · change ¬ Stops (T (T (T v)))
      unfold Stops
      omega
    · change ¬ Stops (T (T (T (T v))))
      unfold Stops
      omega
  refine ⟨h.unique five,?_⟩
  rw [h.unique five]
  change 32 * index (T (T (T (T (T v))))) = _
  unfold index
  omega

theorem sharp_iff {v n t : Nat} (start : v+1 = 9*n) (h : First v t) :
    32 * index (walk t v) = 27*n+7 ↔ n%32 = 27 := by
  constructor
  · intro eq
    omega
  · exact fun res => (sharp start h res).2

/-! ## Executable index map

The terminal point 1 has index zero. All other points on the section have
the form `9*n-1` with positive `n`.
-/

/-- Decode a positive index $n$ as $9n-1$. Index zero represents the terminal state 1. -/
def point (n : Nat) : Nat := if n=0 then 1 else 9*n-1

/-- Take the first positive visit to 1 or $8\bmod9$ and return its index. -/
def step (n : Nat) : Nat := index (landing (point n))

theorem point_pos (n : Nat) : 0 < point n := by unfold point; split <;> omega

theorem point_eq {n : Nat} (hn : 0 < n) : point n+1 = 9*n := by
  unfold point
  split <;> omega

theorem index_point (n : Nat) : index (point n) = n := by
  unfold index point
  split <;> omega

theorem point_index {x : Nat} (h : Stops x) : point (index x) = x := by
  unfold Stops at h
  unfold point index
  split <;> omega

theorem point_step (n : Nat) : point (step n) = landing (point n) := by
  obtain ⟨t,_,h,e⟩ := landing_spec (point_pos n)
  exact point_index (e ▸ h.2.1)

theorem step_zero : step 0 = 0 := by
  have ret : First 1 2 := by
    refine ⟨by decide,.inl rfl,?_⟩
    intro i hi lt
    have : i = 1 := by omega
    subst i
    decide
  obtain ⟨t,_,h,e⟩ := landing_spec (show 0 < 1 by decide)
  rw [h.unique ret] at e
  change index (landing 1) = 0
  rw [← e]
  rfl

theorem point_orbit (n i : Nat) : point (orbit step i n) = orbit landing i (point n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [orbit,ih,point_step,orbit]

theorem step_reaches_iff (n : Nat) : Reaches step n 0 ↔ Reaches T (point n) 1 := by
  rw [← reaches_iff]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,by rw [← point_orbit,e]; rfl⟩
  · rintro ⟨i,e⟩
    rw [← point_orbit] at e
    exact ⟨i,by rw [← index_point (orbit step i n),e]; rfl⟩

theorem step_periodic_iff (n : Nat) : Periodic step n ↔ Periodic T (point n) := by
  have eq : Periodic step n ↔ Periodic landing (point n) := by
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨i,hi,by rw [← point_orbit,e]⟩
    · rintro ⟨i,hi,e⟩
      rw [← point_orbit] at e
      exact ⟨i,hi,by rw [← index_point (orbit step i n),e,index_point]⟩
  have h : Stops (point n) := by unfold Stops point; split <;> omega
  exact eq.trans ((rule.periodic_iff _).trans (and_iff_right (fun g => g.2 h)))

theorem step_even {n : Nat} (he : n%2 = 0) : step n = 3*n/2 := by
  by_cases hn : n = 0
  · rw [hn,step_zero]
  obtain ⟨t,_,h,e⟩ := landing_spec (point_pos n)
  have := (even (point_eq (by omega)) h he).2
  rw [step,index,← e]
  omega

theorem step_011 {n q : Nat} (hq : n+1 = 8*q) : step n = 9*q-1 := by
  obtain ⟨t,_,h,e⟩ := landing_spec (point_pos n)
  have := (word011 (point_eq (by omega)) h hq).2
  rw [step,index,← e]
  omega

theorem step_contracts {n : Nat} (odd : n%2 = 1) (other : n%8 ≠ 7) :
    32 * step n ≤ 27*n+7 ∧ 7 * (step n+1) ≤ 6*(n+1) ∧ step n < n := by
  obtain ⟨t,_,h,e⟩ := landing_spec (point_pos n)
  obtain ⟨sharp,shifted,_⟩ := contraction (point_eq (by omega)) h odd other
  rw [step,← e]
  exact ⟨sharp,shifted,by omega⟩

theorem step_sharp_iff {n : Nat} (hn : 0 < n) :
    32 * step n = 27*n+7 ↔ n%32 = 27 := by
  obtain ⟨t,_,h,e⟩ := landing_spec (point_pos n)
  rw [step,← e]
  exact sharp_iff (point_eq hn) h

theorem step_growth_iff {n : Nat} (hn : 0 < n) :
    n < step n ↔ n%2 = 0 ∨ n%8 = 7 := by
  by_cases he : n%2 = 0
  · rw [step_even he]
    omega
  by_cases hb : n%8 = 7
  · rw [step_011 (q := (n+1)/8) (by omega)]
    omega
  · have := (step_contracts (n := n) (by omega) hb).2.2
    omega

/-- The shifted factor 6/7 is attained at n = 27. -/
theorem shifted_sharp : 7 * (step 27+1) = 6*(27+1) := by
  have := (step_sharp_iff (n := 27) (by decide)).mpr (by decide)
  omega

theorem step_conjecture_iff : (∀ n, Reaches step n 0) ↔ CollatzConjecture := by
  rw [Collatz.conjecture_iff]
  constructor
  · intro all x hx
    obtain ⟨t,_,h,_⟩ := landing_spec hx
    have ret := (step_reaches_iff _).mp (all (index (walk t x)))
    rw [point_index h.2.1] at ret
    exact Reaches.trans ⟨t,rfl⟩ ret
  · exact fun all n => (step_reaches_iff _).mpr (all _ (point_pos n))

theorem positive_cycle_iff :
    (∃ n, 0 < n ∧ Periodic step n) ↔ ∃ x, NontrivialCycle x := by
  constructor
  · rintro ⟨n,hn,p⟩
    have := point_eq hn
    exact ⟨point n,point_pos _,(step_periodic_iff _).mp p,by omega,by omega⟩
  · rintro ⟨x,p⟩
    obtain ⟨t,_,h,_⟩ := landing_spec p.1
    have q := p.forward t
    have eq := point_index h.2.1
    refine ⟨index (walk t x),Nat.pos_of_ne_zero ?_,(step_periodic_iff _).mpr (by rw [eq]; exact q.2.1)⟩
    intro z
    rw [z] at eq
    exact q.2.2.1 eq.symm

end Collatz.Nine

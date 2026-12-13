import Collatz.Spacing
import Collatz.ShiftBridge

/-!
# Comparing every inverse history

Require two rises before the first fall and at least two rises between
consecutive falls (`Spread.Spaced`). How small a start could get to the same
endpoint in exactly the same number of steps?

The original start wins, uniquely. In fact, a rival from a different start
needs fewer rises. For every rise it gives up, it must multiply the starting
value by at least **three** (`Spread.Dominates`, `Spread.Unique`). This frees
us from the previous requirement of a long initial climb. Later we will vary
the time as well.

We also compare suffixes, which may start on a fall. Use the weaker rule that
every fall is followed by two rises when there is room, and that its input
differs from 1 modulo 3 (`Spread.Safe`). This residue condition holds
automatically after a rise. It means the output of that fall has no odd
immediate predecessor. Thus the reverse path chooses an odd predecessor
whenever possible.

Here and below, the two-rise condition is truncated at the end.
For instance, if the word ends in a fall we make no demand on
what follows it.
-/

namespace Collatz.Spread

open WordGrowth ShiftBridge

/-- Demand two initial rises, or all available steps if shorter. -/
def Head (t x : Nat) : Prop :=
  (0<t → x%2=1) ∧ (1<t → T x%2=1)

/-- Check each fall, its input residue and the next two bits. -/
def Safe (t x : Nat) : Prop :=
  ∀ i, i<t → walk i x%2=0 →
    walk i x%3≠1 ∧ Head (t-(i+1)) (walk (i+1) x)

/-- At a fixed duration, every lost rise costs the rival
a factor of at least three in the size of its start. -/
def Dominates (t x : Nat) : Prop :=
  ∀ y, walk t y=walk t x → ∃ r, oddCount t x=oddCount t y+r ∧ 3^r*x≤y

theorem Safe.tail {x t : Nat} (h : Safe (t+1) x) : Safe t (T x) := by
  intro i hi even
  have g := h (i+1) (by omega) even
  rw [Nat.succ_sub_succ] at g
  exact g

theorem Safe.first {x t : Nat} (h : Safe (t+1) x) (even : x%2=0) :
    x%3≠1 ∧ Head t (T x) := by
  have g := h 0 (Nat.succ_pos _) even
  rw [Nat.add_sub_cancel] at g
  exact g

/-!
## A correction smaller than nine

Write $B=C/3^h$ for the shifted correction measured at the input.
Prepending a rise multiplies $B$ by $2/3$. Prepending a fall
replaces it by $1+2B$. Two rises turn the bound 9 into 4, and
the fall preceding them then restores 9. All three inequalities
are strict. They are sharp in the limit along repetitions of 011.
-/

/-- Three upper estimates for the shifted correction. Stronger initial parity
conditions give smaller constants. -/
structure Budget (t x : Nat) : Prop where
  nine : C t x < 9*3^oddCount t x
  six : (0<t → x%2=1) → C t x < 6*3^oddCount t x
  four : Head t x → C t x < 4*3^oddCount t x

theorem budget {t x : Nat} (h : Safe t x) : Budget t x := by
  induction t generalizing x with
  | zero =>
    have z : C 0 x=0 := rfl
    constructor <;> simp [z,oddCount]
  | succ t ih =>
    have b := ih h.tail
    by_cases ev : x%2=0
    · have cap := b.four (h.first ev).2
      refine ⟨?_,fun g => ?_,fun g => ?_⟩
      · rw [C_succ,ite_eq_left ev,oddCount,ev,Nat.zero_add]
        omega
      · have := g (Nat.succ_pos _); omega
      · have := g.1 (Nat.succ_pos _); omega
    have up : x%2=1 := by omega
    have cap := b.nine
    refine ⟨?_,fun _ => ?_,fun g => ?_⟩
    · rw [C_succ,ite_eq_right ev,oddCount,up,Nat.add_comm 1,Nat.pow_succ]
      omega
    · rw [C_succ,ite_eq_right ev,oddCount,up,Nat.add_comm 1,Nat.pow_succ]
      omega
    · have six := b.six (fun l => g.2 (by omega))
      rw [C_succ,ite_eq_right ev,oddCount,up,Nat.add_comm 1,Nat.pow_succ]
      omega

private theorem up_eq {x : Nat} (p : x%2=1) : 2*T x=3*x+1 := by
  unfold T
  split <;> omega

private theorem down_eq {x : Nat} (p : x%2=0) : 2*T x=x := by
  unfold T
  split <;> omega

/-- If the first step is a rise, equality of counts forces
the rival's first step to be a rise too. -/
theorem equal_up {x t y : Nat} (up : x%2=1) (h : Dominates t (T x))
    (eq : walk (t+1) y=walk (t+1) x)
    (cnt : oddCount (t+1) x=oddCount (t+1) y) :
    y%2=1 ∧ oddCount t (T x)=oddCount t (T y) := by
  obtain ⟨r,c,_⟩ := h (T y) eq
  simp only [oddCount] at cnt
  omega

theorem same_floor {x t y : Nat} (dom : Dominates t x)
    (eq : walk t y=walk t x) (cnt : oddCount t x=oddCount t y) : x≤y := by
  obtain ⟨r,c,le⟩ := dom y eq
  rwa [show r=0 by omega,Nat.pow_zero,Nat.one_mul] at le

theorem same_ceiling {x t y : Nat} (ok : Safe t x) (beginning : Head t x)
    (eq : walk t y=walk t x) (cnt : oddCount t x=oddCount t y) : y<x+4 := by
  have small := (budget ok).four beginning
  have a := identity t x
  have b := identity t y
  rw [eq,← cnt] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount t x)
  rw [Nat.mul_add _ _ 4,Nat.mul_comm _ 4]
  rw [Nat.mul_add (3^_),Nat.mul_one] at a b
  omega

/-- At the fixed time and endpoint, no different start can have the same odd count as $x$. -/
def Unique (t x : Nat) : Prop :=
  ∀ y, walk t y=walk t x → oddCount t x=oddCount t y → y=x

/-!
## The induction step

Compare the tails first. The only way for the rival to gain a
rise is for us to fall, for the rival to rise and for the tails
to tie. If the tail tie forces the same source, the two inputs
of different parity would give the same output. That is impossible
at one of our allowed falls.

In the other cases the inequality for the sources passes through
one more step. The additive one on an odd step is harmless even
when only the rival rises, by rounding to integers.
-/

theorem one_more {x t : Nat} (ok : Safe (t+1) x) (dom : Dominates t (T x))
    (tie : Head t (T x) → Unique t (T x)) : Dominates (t+1) x := by
  intro y eq
  obtain ⟨r,c,le⟩ := dom (T y) eq
  have b := Nat.mul_le_mul_left 2 le
  rw [Nat.mul_left_comm] at b
  simp only [oddCount]
  have pos : 0<3^r := Nat.pow_pos (by decide)
  by_cases ev : x%2=0
  · rw [down_eq ev] at b
    by_cases ey : y%2=0
    · rw [down_eq ey] at b
      exact ⟨r,by omega,b⟩
    rw [up_eq (by omega)] at b
    cases r with
    | zero =>
      have z := tie (ok.first ev).2 (T y) eq c
      have := (ok.first ev).1
      have := down_eq ev
      have := up_eq (show y%2=1 by omega)
      omega
    | succ r =>
      rw [Nat.pow_succ',Nat.mul_assoc] at b
      exact ⟨r,by omega,by omega⟩
  rw [up_eq (by omega),Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^r)] at b
  by_cases ey : y%2=0
  · rw [down_eq ey] at b
    exact ⟨r+1,by omega,by rw [Nat.pow_succ',Nat.mul_assoc]; omega⟩
  rw [up_eq (by omega)] at b
  exact ⟨r,by omega,by omega⟩

/-!
## Why four is enough

With two initial rises, a tie forces the rival to begin with
two rises too, by applying the comparison to the shorter tails.
Thus the two starts agree modulo 4. The correction bound puts
one in the half-open interval of length 4 starting at the other.
Only one integer in it can be in that residue class.
-/

theorem optimal {t x : Nat} (h : Safe t x) :
    Dominates t x ∧ (Head t x → Unique t x) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    cases t with
    | zero =>
      refine ⟨fun y eq => ⟨0,rfl,?_⟩,fun _ _ eq _ => eq⟩
      change y=x at eq
      simp [eq]
    | succ t =>
      obtain ⟨dom,tie⟩ := ih t (by omega) h.tail
      have step := one_more h dom tie
      refine ⟨step,?_⟩
      intro head y eq cnt
      have ox := head.1 (Nat.succ_pos _)
      obtain ⟨oy,same⟩ := equal_up ox dom eq cnt
      have ux := up_eq ox
      have uy := up_eq oy
      cases t with
      | zero =>
        change T y=T x at eq
        omega
      | succ t =>
        have ox' := head.2 (by omega)
        have dom' := (ih t (by omega) h.tail.tail).1
        have oy' := (equal_up (y:=T y) ox' dom' eq same).1
        have lo := same_floor step eq cnt
        have hi := same_ceiling h head eq cnt
        omega

/-- The least start reaching this endpoint in exactly t steps,
with a factor of three to the next possibility. -/
theorem fixed_time {t x y : Nat} (h : Safe t x) (head : Head t x)
    (eq : walk t y=walk t x) : y=x ∨ 3*x≤y := by
  obtain ⟨dom,tie⟩ := optimal h
  obtain ⟨r,c,le⟩ := dom y eq
  cases r with
  | zero => exact .inl (tie head y eq c)
  | succ r =>
    exact .inr (Nat.le_trans (Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤r+1 by omega))) le)

theorem Safe.drop {t x : Nat} (h : Safe t x) {i : Nat} (le : i≤t) :
    Safe (t-i) (walk i x) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  intro j hj ev
  have now := h (i+j) (by omega)
  rw [show i+j+1=i+(j+1) by omega,Nat.add_sub_add_left,
    walk,orbit_add,orbit_add T i (j+1)] at now
  exact now ev

/-- The order on rise counts holds at every common distance
from the endpoint. -/
theorem aligned_suffix {x t y : Nat} (h : Safe t x) (eq : walk t y=walk t x)
    {i : Nat} (le : i≤t) : ∃ r,
    oddCount (t-i) (walk i x)=oddCount (t-i) (walk i y)+r ∧
    3^r*walk i x ≤ walk i y := by
  apply (optimal (h.drop le)).1
  unfold walk
  rw [← orbit_add,← orbit_add,Nat.add_sub_of_le le]
  exact eq

theorem Safe.prefix {t x : Nat} (h : Safe t x) {i : Nat} (le : i≤t) : Safe i x := by
  intro j hj even
  obtain ⟨res,a,b⟩ := h j (by omega) even
  exact ⟨res,fun p => a (by omega),fun p => b (by omega)⟩

theorem first_two {t x : Nat} (h : Safe t x) (head : Head t x) (pos : 0<t) :
    x<3*x+1 ∧ walk t (3*x+1)=walk t x ∧
    ∀ y, walk t y=walk t x → y≠x → 3*x+1≤y := by
  cases t with
  | zero => omega
  | succ t =>
    have up := head.1 pos
    have ux := up_eq up
    have twin : T (3*x+1)=T x := by
      have := down_eq (show (3*x+1)%2=0 by omega)
      omega
    refine ⟨by omega,congrArg (walk t) twin,?_⟩
    intro y eq ne
    obtain ⟨dom,tie⟩ := optimal h
    obtain ⟨r,c,le⟩ := dom y eq
    have rp : 0<r := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero] at c
      exact ne (tie head y eq c)
    have low : 3*x≤y := (fixed_time h head eq).resolve_left ne
    by_cases ev : y%2=0
    · omega
    have uy := up_eq (show y%2=1 by omega)
    obtain ⟨s,tail,large⟩ := (optimal h.tail).1 (T y) eq
    simp only [oddCount] at c
    have : 3*T x ≤ T y := Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤s by omega))) large
    omega

/-!
## A condition on the word alone

Number the inputs starting with zero. The first fall, if present,
is at position at least two. Successive falls are at least three
positions apart. Every fall follows a rise and so is at 2 modulo 3.

For example, 7 follows 11101 to reach 20. The next smallest
start to reach 20 in five steps is 22. The paths from 7 and 22
already agree at the first step. The previous argument is what
rules out every other source below 22.
-/

/-- The first fall, if present, comes after at least two rises. Consecutive falls
have at least two rises between them. -/
def Spaced (t x : Nat) : Prop :=
  ∀ i, i<t → walk i x%2=0 → 2≤i ∧
    ∀ j, i<j → j<t → walk j x%2=0 → i+3≤j

theorem Spaced.head {t x : Nat} (h : Spaced t x) : Head t x := by
  constructor
  · intro p
    have := fun e : x%2=0 => (h 0 p e).1
    omega
  · intro p
    have := fun e : T x%2=0 => (h 1 p e).1
    omega

theorem Spaced.safe {t x : Nat} (h : Spaced t x) : Safe t x := by
  intro i hi even
  obtain ⟨two,following⟩ := h i hi even
  have prev : walk (i-1) x%2=1 := by
    have bad := fun ev : walk (i-1) x%2=0 =>
      (h (i-1) (by omega) ev).2 i (by omega) hi even
    omega
  refine ⟨?_,?_,?_⟩
  · have p := up_eq prev
    unfold walk at p
    rw [← orbit_succ T (i-1) x,show i-1+1=i by omega] at p
    unfold walk
    omega
  · intro pos
    have := following (i+1) (by omega) (by omega)
    omega
  · intro pos
    have := following (i+1+1) (by omega) (by omega)
    rw [walk,orbit_succ] at this
    unfold walk
    omega

theorem Spaced.first_two {t x : Nat} (h : Spaced t x) {i : Nat} (pos : 0<i) (le : i≤t) :
    x<3*x+1 ∧ walk i (3*x+1)=walk i x ∧
    ∀ y, walk i y=walk i x → y≠x → 3*x+1≤y :=
  Spread.first_two (h.safe.prefix le)
    ⟨fun p => h.head.1 (by omega),fun p => h.head.2 (by omega)⟩ pos

end Collatz.Spread

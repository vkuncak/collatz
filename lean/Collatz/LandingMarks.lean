import Collatz.LandingBalance
import Collatz.MarkRun
import Collatz.SlotCount

/-!
# Charging every mark to ternary digits of a landing

A long initial odd run supplies powers of three to a later shifted value.
Assign a mark at time $i$ a slot $d$ at an arrival at time $j+2$, with $d$
smaller than the arrival weight. The slot relation (`LandingBalance.Slot`)
uses the parity at time $j+1$. It requires $j=i+d+2$ for an odd input and
$j=i+d+3$ for an even input.

Thus the date and slot determine $i$ uniquely (`LandingBalance.unique`). The
coverage argument (`LandingBalance.cover`) shows how to find a slot. On a loop
based in $S$ assignments may wrap around the end, so the number of marks,
counting repeated visits, is at most the sum of all arrival weights
(`LandingBalance.cycle_marks`).
-/

namespace Collatz.LandingBalance

open Excursion SlotCount

private theorem arm {x r w : Nat} (e : x+1 = 2^r*w)
    (phase : 2 ≤ r ∧ (3^r*w)%4 = 3 ∨ 4 ≤ r ∧ (3^r*w)%4 = 1) :
    ∃ d < weight (walk (r+2) x),
      (walk (r+1) x % 2 = 1 ∧ r = d+2) ∨
      (walk (r+1) x % 2 = 0 ∧ r = d+3) := by
  have endpt := odd_run_shift e
  have first : walk (r+1) x = walk r x / 2 := by
    rw [show walk (r+1) x = T (walk r x) from orbit_succ T r x,T]
    split <;> omega
  have next : walk (r+2) x = T (walk (r+1) x) := orbit_succ T (r+1) x
  rcases phase with ⟨lo,h⟩|⟨lo,h⟩
  · have a : 4*walk (r+2) x+1 = 3^(r+1)*w := by
      rw [next,T,Nat.pow_succ',Nat.mul_assoc]; split <;> omega
    have v := (threes_ge (x := 4*walk (r+2) x+1) (d := r+1) (by omega)).mpr ⟨w,a⟩
    exact ⟨r-2,by unfold weight; omega,.inl (by omega)⟩
  · have a : 4*walk (r+2) x+1 = 3^r*w := by
      rw [next,T]; split <;> omega
    have v := (threes_ge (x := 4*walk (r+2) x+1) (d := r) (by omega)).mpr ⟨w,a⟩
    exact ⟨r-3,by unfold weight; omega,.inr (by omega)⟩

/-- Slot d of the landing at j+2. The last input fixes the offset. -/
def Slot (x i j d : Nat) : Prop :=
  (walk (j+1) x % 2 = 1 ∧ j = i+d+2) ∨
  (walk (j+1) x % 2 = 0 ∧ j = i+d+3)

theorem unique {x i i' j d : Nat} (a : Slot x i j d) (b : Slot x i' j d) : i = i' := by
  unfold Slot at *
  omega

theorem cover {x t i : Nat} (endpt : InS (walk (t+1) x))
    (lt : i < t) (mark : Exceptional (walk i x)) :
    ∃ j < t, ∃ d < weight (walk (j+2) x), Slot x i j d := by
  obtain ⟨r,w,e,odd,two,phase⟩ := mark_run mark
  have within : i+r < t := by
    apply Nat.lt_of_not_ge
    intro bad
    have blocked := run_clear e odd two (t+1-i) (by omega) (by omega)
    rw [show walk (t+1-i) (walk i x) = walk (i+(t+1-i)) x from (orbit_add T _ _ _).symm,
        Nat.add_sub_of_le (by omega)] at blocked
    exact blocked endpt
  obtain ⟨d,bound,offset⟩ := arm e phase
  have join (s : Nat) : walk (r+s) (walk i x) = walk (i+r+s) x := by
    rw [Nat.add_assoc i r s]; exact (orbit_add T _ _ _).symm
  rw [join 2] at bound
  rw [join 1] at offset
  exact ⟨i+r,within,d,bound,by unfold Slot; omega⟩

theorem count_visits (t x : Nat) :
    visits t x = count (fun i => Exceptional (walk i x)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [visits_add, ih, count_succ, visits, visits, Nat.add_zero]

theorem total_weights (t x : Nat) :
    weights t (T x) = total (fun j => weight (walk (j+2) x)) t := by
  have last (t y : Nat) : weights (t+1) y = weights t y + weight (walk (t+1) y) := by
    induction t generalizing y with
    | zero => simp [weights,walk,orbit]
    | succ t ih =>
      rw [weights,ih (T y),weights,Nat.add_assoc]
      rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [last,ih,total]; rfl

/-- The shifted interval of input dates [0,t) is charged to
landings in [2,t+1]. Only the final landing is required. -/
theorem marks_le_weights {x t : Nat} (endpt : InS (walk (t+1) x)) :
    visits t x ≤ weights t (T x) := by
  rw [count_visits,total_weights]
  exact count_le (R := Slot x) (fun _ h => cover endpt h) unique

/-- When T x belongs to the section and its landing is point k,
charge the whole gap shifted one step to the left to this k. -/
theorem shifted_gap {x k : Nat} (start : InS (T x)) (hit : landing (T x) = point k) :
    visits (gap (T x)) x ≤ threes (4*k+3)+1 := by
  have endpt : InS (walk (gap (T x) + 1) x) := by
    change InS (landing (T x))
    rw [hit]
    exact point_mem k
  have b := marks_le_weights endpt
  rw [weights_gap (by unfold InS at start; omega),hit,weight_point] at b
  exact b

/-- The unshifted interval may include an extra mark at the very
last input. There need not be an actual predecessor of the start. -/
theorem ordinary_gap {x k : Nat} (start : InS x) (hit : landing x = point k) :
    visits (gap x) x ≤ threes (4*k+3)+2 := by
  have h := shifted_gap (x := 2*x) (k := k)
  rw [show T (2*x) = x by rw [T]; split <;> omega] at h
  have b := h start hit
  have a := visits_add 1 (gap x) (2*x)
  rw [show walk 1 (2*x) = x by change T (2*x) = x; rw [T]; split <;> omega,
      Nat.add_comm 1,visits_add] at a
  have one : visits 1 (walk (gap x) (2*x)) ≤ 1 := by
    rw [visits,visits]; split <;> omega
  omega

/-- The shift costs nothing on a closed lap based at a landing. -/
theorem cycle_marks {x t : Nat} (start : InS x) (pos : 0 < t) (loop : walk t x = x) :
    visits t x ≤ weights t x := by
  let y := walk (t-1) x
  have step : T y = x := by
    unfold y
    rw [← show walk (t-1+1) x = T (walk (t-1) x) from orbit_succ T _ _,
        Nat.sub_add_cancel pos,loop]
  have lap : walk t y = y := by
    have e := orbit_add T t (t-1) x
    change walk (t+(t-1)) x = walk (t-1) (walk t x) at e
    rw [loop,Nat.add_comm,show walk (t-1+t) x = walk t y from orbit_add T _ _ _] at e
    exact e
  have last : InS (walk (t+1) y) := by
    rw [show walk (t+1) y = T (walk t y) from orbit_succ T _ _,lap,step]
    exact start
  have charge := marks_le_weights last
  have a := visits_add t 1 y
  rw [Nat.add_comm t 1,visits_add,show walk 1 y = x from step,lap] at a
  rw [step] at charge
  omega

end Collatz.LandingBalance

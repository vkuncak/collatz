import Collatz.QuarterStep

/-!
# The maximum always exists

The number of possible targets is infinite. [Chapter
25](Chapter25.html) proved that reducing a target modulo
$3^n$ can only increase its error. Thus there is a worst
case in the first $3^n$ targets. We can use the same
search for a first maximum that we used for heights in
[Chapter 4](Chapter04.html). It defines an actual function
`Multiplier.worstError`. Searching this way is impractical
even at modest deadlines.

Write $F_n$ for this largest error. The subscript is the
deadline of the shortcut map. This quantity is independent
of the landing map on indices from Chapter 2. A statement
about $F_n$ allows a new target and a new start at every
deadline.
-/

namespace Collatz.Multiplier

open FirstRows WordShape ResidueProduct

def worstTarget (n : Nat) := firstMax (fun y => (excess n y:Int)) (3^n-1)
def worstError (n : Nat) := excess n (worstTarget n)

theorem worst_spec (n : Nat) :
    worstTarget n<3^n ∧ (∀ y, excess n y≤worstError n) ∧
      ∀ y, y<worstTarget n → excess n y<worstError n := by
  obtain ⟨l,a,h⟩ := firstMax_spec (fun y => (excess n y:Int)) (3^n-1)
  have p := Nat.pow_pos (n:=n) (by decide : 0<3)
  unfold worstError worstTarget
  refine ⟨by omega,fun y => ?_,fun y d => ?_⟩
  · have t := a (y%3^n) (by have := Nat.mod_lt y p;omega)
    have b := excess_mod n y
    omega
  have b := h y d
  omega

theorem worst_five_eq : worstError 5=1 := by
  have b := worst_five (worstTarget 5)
  have c := (worst_spec 5).2.1 71
  rw [← show worstError 5=excess 5 (worstTarget 5) from rfl] at b
  have := error71.2.2.2.2.2
  omega

theorem worst_upper (n : Nat) : 4*worstError n≤n := excess_quarter ..

theorem tag_le_worst {w : Word} (l : Live w) :
    tag w≤worstError w.length := by
  obtain ⟨y,_,h,_⟩ := late_error l 0
  rw [← h]
  exact (worst_spec _).2.1 _

/-!
# Can one small starting value account for the growth?

No. If $x$ reaches $y$ by time $n$, even the uncorrected
estimate is bounded independently of $n$ by the
[fixed bound on rivals](Chapter24.html) (`Multiplier.fixedCap`).
The same holds for the error. For large minimum start
$a$ we have the stronger uniform estimate $E=o(a)$.
Combining these facts gives a useful inequality at every
deadline. For any positive integer $q$ there is a
constant $K_q$ such that
$$
                  qE\le a+K_q.
$$
Thus to see errors proportional to $n$ we have to allow
the start to grow faster than $n$.
-/

theorem cap_prediction {n i x y : Nat} (l : i≤n) (e : walk i x=y) :
    profileStart n y≤fixedCap x := by
  have g := uniform_cost i x
  rw [e] at g
  have f : profileStart i y≤fixedCap x := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<9)).mpr
    apply Nat.le_of_mul_le_mul_left _ (profile_pos' i y)
    rw [← Nat.mul_assoc,Nat.mul_comm _ 9,Nat.mul_left_comm (profile i y) 10]
    exact Nat.le_trans (Nat.mul_le_mul_left 9 (estimate_start i y)) g
  exact Nat.le_of_lt_succ (predicted_start.mp (predicted_later
    (predicted_start.mpr (Nat.lt_succ_of_le f)) l))

theorem cap_error {n i x y : Nat} (l : i≤n) (e : walk i x=y) :
    excess n y≤fixedCap x :=
  Nat.le_trans (Nat.sub_le ..) (cap_prediction l e)

theorem error_source (q : Nat) : ∃ K, ∀ n y, q*excess n y≤leastInput n y+K := by
  obtain ⟨L,h⟩ := relative_approx q
  refine ⟨q*fixedCap L,fun n y => ?_⟩
  rcases Nat.le_total L (leastInput n y) with b|b
  · exact Nat.le_trans (h b (least_spec n y)).2 (Nat.le_add_right ..)
  obtain ⟨i,l,e⟩ := (least_spec n y).1
  have g := cap_error l e
  have f : fixedCap (leastInput n y)≤fixedCap L := by unfold fixedCap;omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans g f)) (Nat.le_add_left ..)

end Collatz.Multiplier

import Collatz.SameRate
import Collatz.Index

/-!
# The landing index changes the starting set

One cannot compare $K$ indices with the same $K$ integers and
assume all the same components have been sampled. An index
$j$ represents $27j+20$ (`point`). Two orbits from section
points meet under $T$ exactly when their indices meet under
$F$ (`indexStep`). Escape agrees too.

Write $a_T(N)$ and $a_F(K)$ for the eventual increases in the
numbers of distinct states from starts below the given cutoffs.
We will obtain
$$
 a_F(K)\le a_T(27K),\qquad
 a_T(N)\le a_F(\lfloor 2^{18}N/27\rfloor+1).
$$
The cutoffs need to change only by constant factors. The
second comparison uses inverse doubling to find a small
section representative of each component. We are free to
change sources here because we are counting shared tails.
This does not transfer a height record in a prescribed band.
-/

namespace Collatz.FirstRows

variable {x y N K a b : Nat}

theorem index_escape (x : Nat) : Escapes indexStep x ↔ Escapes T (point x) := by
  rw [← landing_escape]
  constructor
  · intro h B
    obtain ⟨s,p⟩ := h B
    refine ⟨s,fun t le => ?_⟩
    have := p t le
    rw [index_orbit] at this
    omega
  intro h B
  obtain ⟨s,p⟩ := h (27*B+26)
  refine ⟨s,fun t le => ?_⟩
  have := p t le
  rw [index_orbit]
  omega

theorem section_stop (x t : Nat) : Stop (orbit landing t (point x)) := by
  cases t with
  | zero => exact .inr (point_mem x)
  | succ t => exact landing_stop (by unfold point; omega) (by omega)

theorem same_index {u v : Nat} (su : Stop u) (sv : Stop v)
    (e : u/27=v/27) : landing u=landing v := by
  rcases su with rfl|su <;> rcases sv with rfl|sv
  · rfl
  · rw [← point_index sv,← e]
    exact landing_one.trans landing_twenty.symm
  · rw [← point_index su,e]
    exact landing_twenty.trans landing_one.symm
  rw [← point_index su,← point_index sv,e]

theorem index_meet : Meet indexStep x y ↔ Meet T (point x) (point y) := by
  rw [← landing_meet]
  constructor
  · rintro ⟨i,j,e⟩
    rw [index_orbit,index_orbit] at e
    refine ⟨i+1,j+1,?_⟩
    rw [orbit_succ,orbit_succ]
    exact same_index (section_stop _ _) (section_stop _ _) e
  rintro ⟨i,j,e⟩
  exact ⟨i,j,by rw [index_orbit,index_orbit,e]⟩

theorem index_upper (f : Rate indexStep K b) (t : Rate T (27*K) a) : b ≤ a := by
  apply f.compare t (fun x y => point x=y)
  · intro x l e
    exact ⟨point x,by unfold point; omega,(index_escape _).mp e,rfl⟩
  intro x y z w p q h
  rw [p.symm,q.symm] at h
  exact index_meet.mpr h

/-!
## Finding a representative without waiting for the next landing

Starting from $x>0$, strip initial halvings. The next odd
step gives $y$ prime to three with $y\le 2x$. Among
$y,2y,\ldots,2^{17}y$ is a member of $20\bmod 27$.
This point reaches $y$ by halving. Thus two sources meet
even if neither is on the other's forward path.
-/

theorem unit_forward (p : 0<x) :
    ∃ y, y%3 ≠ 0 ∧ y ≤ 2*x ∧ Reaches T x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2=0
    · have e : T x = x/2 := by rw [T,ite_eq_left h]
      obtain ⟨z,unit,low,t,g⟩ := ih (T x) (by omega) (T_pos p)
      exact ⟨z,unit,by omega,t+1,g⟩
    have e : 2*T x=3*x+1 := by rw [T,ite_eq_right h]; omega
    exact ⟨T x,by omega,by omega,1,rfl⟩

theorem double_back (j y : Nat) : walk j (2^j*y)=y := by
  induction j with
  | zero => simp [walk,orbit]
  | succ j ih =>
    have e : T (2^(j+1)*y)=2^j*y := by
      rw [Nat.pow_succ',Nat.mul_assoc,T,ite_eq_left (by omega)]
      omega
    exact (congrArg (walk j) e).trans ih

theorem section_mate (p : 0<x) :
    ∃ j, point j ≤ 2^18*x ∧ Meet T x (point j) := by
  have table : ∀ z < 27, z%3≠0 → ∃ i < 18, (2^i*z)%27=20 := by decide +kernel
  obtain ⟨y,h,low,u,w⟩ := unit_forward p
  obtain ⟨i,l,e⟩ := table (y%27) (Nat.mod_lt _ (by decide)) (by omega)
  have s : InS (2^i*y) := by
    rw [InS,Nat.mul_mod]
    rwa [Nat.mul_mod (2^i) (y%27),Nat.mod_mod] at e
  refine ⟨(2^i*y)/27,?_⟩
  rw [point_index s]
  have a := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2)
    (show i ≤ 17 by omega)) low
  rw [← Nat.mul_assoc] at a
  exact ⟨a,u,i,w.trans (double_back i y).symm⟩

theorem index_lower (t : Rate T N a) (f : Rate indexStep (2^18*N/27+1) b) : a ≤ b := by
  apply t.compare f (fun x y => Meet T x (point y))
  · intro x l e
    have p : 0<x := by
      by_cases q : x=0
      · subst x
        exact False.elim ((escapes_iff_no_repeat _ _).mp e ⟨0,1,by decide,rfl⟩)
      omega
    obtain ⟨y,low,h⟩ := section_mate p
    refine ⟨y,?_,(index_escape _).mpr (h.symm.escapes e),h⟩
    unfold point at low
    omega
  intro x y z w p q m
  exact p.trans ((index_meet.mp m).trans q.symm)

end Collatz.FirstRows

import Collatz.BestSource
import Collatz.ScoreClocks

/-!
# How far away could a better source be?

Suppose $T^i(v)=T^j(x)$ and the multiplier from $v$ is
at least as large. If $x$ reaches this meeting with
correction below $b/a$, then $a v<b x$ (`Score.source`).
Only the path from $x$ needs an upper bound. The added
ones on the other path can only increase its endpoint.

Now suppose the trajectory of $x$ escapes to infinity.
It repeats no state and never enters the
[checked interval](results.html#r-drop32) through $2^{32}$.
Thus our first bound applies at **every meeting**
(`Score.Limit32`). Since $e<30/11$, all better
sources satisfy $11v<30x$ (`Score.bounded_rival`).
In particular the [unique best start](results.html#r-component-winner)
in this component lies in that interval relative to
**each** member of the component (`Score.representative`).

This last application uses the compiled 32-bit exact
check to get the floor. The high path estimates, the
score calculation and the record-time applications
have no native evaluation dependency.

**Open question.** Can the bound on the starting value
be combined with an effective bound on the first time
at which two such paths can meet? A finite list of
possible sources alone leaves this issue open.
-/

namespace Collatz.Score

open BandRecord Multiplier FirstRows

def Limit32 : Prop :=
  ∀ {x t : Nat}, 0 < x → (∀ i < t, 2^32 ≤ walk i x) → Simple t x →
    11*(2^t*walk t x) < 30*(3^oddCount t x*x)

theorem source {x v i j a b : Nat} (e : walk i v=walk j x)
    (w : 3^oddCount j x*2^i ≤ 3^oddCount i v*2^j)
    (c : a*(2^j*walk j x)<b*(3^oddCount j x*x)) : a*v<b*x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount j x * 2^i)
  calc
    _ ≤ 3^oddCount i v*2^j*(a*v) := Nat.mul_le_mul_right _ w
    _ = a*2^j*(3^oddCount i v*v) := by ac_rfl
    _ ≤ a*2^j*(2^i*walk i v) := Nat.mul_le_mul_left _ (TwoSided.backward i v)
    _ = 2^i*(a*(2^j*walk j x)) := by rw [e];ac_rfl
    _ < 2^i*(b*(3^oddCount j x*x)) := Nat.mul_lt_mul_of_pos_left c (Nat.two_pow_pos _)
    _ = _ := by ac_rfl

theorem escape_band {z : Nat} (esc : Escapes T z)
    (interval : ∀ y, 0<y → y ≤ 2^32 → Reaches T y 1) (i : Nat) :
    2^32 < walk i z := by
  have nr := (escapes_iff_no_repeat T z).mp esc
  by_cases e : walk i z=0
  · have h : walk i z = walk (i+1) z := by
      rw [show walk (i+1) z = T (walk i z) from orbit_succ _ _ _,e]
      rfl
    exact False.elim (nr ⟨_,_,Nat.lt_succ_self _,h⟩)
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨j,r⟩ := interval _ (by omega) small
  have a : walk (i+j) z = 1 := (orbit_add _ _ _ _).trans r
  have b : walk (i+j) z = walk (i+j+2) z := by
    rw [walk,orbit_add T (i+j),show orbit T (i+j) z = 1 from a]
    rfl
  exact nr ⟨_,_,by omega,b⟩

theorem bounded_rival (cap : Limit32) {z v : Nat} (esc : Escapes T z)
    (interval : ∀ y, 0<y → y ≤ 2^32 → Reaches T y 1) (p : Better v z) :
    11*v < 30*z := by
  obtain ⟨i,j,e,w⟩ := p
  have s : Simple j z := fun a b l _ r => (escapes_iff_no_repeat T z).mp esc ⟨a,b,l,r⟩
  have h : 2^32 < z := escape_band esc interval 0
  exact source e (by unfold Wins Prefer at w;omega)
    (cap (by omega) (fun i _ => Nat.le_of_lt (escape_band esc interval i)) s)

theorem representative (cap : Limit32)
    (interval : ∀ y, 0<y → y ≤ 2^32 → Reaches T y 1)
    {z : Nat} (esc : Escapes T z) :
    ∃ x, Meet T z x ∧ Best x ∧ 11*x < 30*z := by
  obtain ⟨x,p,q⟩ := finite_best esc (30*z)
  have h : Meet T z x ∧ 11*x < 30*z := by
    rcases p with rfl|p
    · have : 2^32 < x := escape_band esc interval 0
      exact ⟨Meet.refl _ _,by omega⟩
    exact ⟨p.meet.symm,bounded_rival cap esc interval p⟩
  refine ⟨x,h.1,?_,h.2⟩
  intro v r
  have a : Better v z := by
    rcases p with rfl|p
    · exact r
    exact r.trans p
  have := bounded_rival cap esc interval a
  exact q v (by omega) r

end Collatz.Score

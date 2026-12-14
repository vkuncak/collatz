import Collatz.WholePath

/-!
# The missing parity checks in an inverse calculation

A word $w$ is a list of bits in chronological order. A one
asks for an odd input, a zero for an even one. Its length,
rise count $q$ and shifted correction $C(w)$ are known
before we choose a start (see `Coordinated.correction`).
Fix a positive target $y$. The inverse calculation gives a
candidate $z$ by solving
$$
  3^q(z+1)+C(w)=2^{|w|}(y+1).
$$
The solution might initially be rational. If it is an integer,
is it positive? Does it really have all the prescribed parities?
Both answers are yes. We allow a **signed** candidate in the
hypothesis, so positivity is a conclusion.

Peel off one bit of the equation. Since $3^k$ is odd, an
integer multiplied by $3^k$ can only be even if it was already
even. This determines the first bit and supplies an integral
candidate for the rest of the word. Work back from the positive
target to see that all the intermediates are positive.
-/

namespace Collatz.IntegralWord

open Coordinated

/-- An integer solution of the shifted equation for the word. -/
def Solution (w : List Bool) (y : Nat) (z : Int) : Prop :=
  (3:Int)^rises w * (z+1) + correction w = 2^w.length * ((y:Int)+1)

theorem halve {k : Nat} {y c z : Int} (e : (3:Int)^k*z+2*c=2*y) :
    ∃ a:Int, z=2*a ∧ (3:Int)^k*a+c=y := by
  have odd : (3:Int)^k%2=1 := by
    clear e
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide
  have d : ((3:Int)^k*z)%2=0 := by omega
  rw [Int.mul_emod,odd,Int.one_mul,Int.emod_emod] at d
  obtain ⟨a,eq⟩ := Int.dvd_of_emod_eq_zero d
  rw [eq,Int.mul_left_comm (3^k) 2] at e
  exact ⟨a,eq,by omega⟩

theorem realize {w : List Bool} {y : Nat} {z : Int}
    (py : 0<y) (e : Solution w y z) :
    ∃ x : Nat, z=x ∧ 0<x ∧ matchesWord x w ∧ walk w.length x=y := by
  induction w generalizing z with
  | nil =>
    simp [Solution,rises,correction] at e
    exact ⟨y,by omega,py,trivial,rfl⟩
  | cons b w ih =>
    cases b with
    | false =>
      simp [Solution,rises,correction,Int.pow_succ'] at e
      have s : (3:Int)^rises w*(z+2)+2*correction w =
          2*(2^w.length*((y:Int)+1)) := by
        rw [Int.mul_add]
        rw [Int.mul_add (3^rises w),Int.mul_one,Int.mul_assoc 2] at e
        omega
      obtain ⟨a,eq,h⟩ := halve s
      have na : Solution w y (a-1) := by unfold Solution; rw [Int.sub_add_cancel]; exact h
      obtain ⟨k,ka,pk,wk,endpt⟩ := ih na
      have u : T (2*k)=k := by unfold T; split <;> omega
      refine ⟨2*k,by omega,by omega,⟨?_,u.symm ▸ wk⟩,?_⟩
      · simp
      · change walk w.length (T (2*k))=y
        rw [u,endpt]
    | true =>
      simp [Solution,rises,correction,Int.pow_succ',Int.pow_add] at e
      have s : (3:Int)^rises w*(3*(z+1))+2*correction w =
          2*(2^w.length*((y:Int)+1)) := by
        rw [← Int.mul_assoc,Int.mul_comm (3^rises w) 3,← Int.mul_assoc 2]
        exact e
      obtain ⟨a,eq,h⟩ := halve s
      have na : Solution w y (a-1) := by unfold Solution; rw [Int.sub_add_cancel]; exact h
      obtain ⟨k,ka,pk,wk,endpt⟩ := ih na
      have u : T z.toNat=k := by unfold T; split <;> omega
      refine ⟨z.toNat,by omega,by omega,⟨?_,u.symm ▸ wk⟩,?_⟩
      · change z.toNat%2=1; omega
      · change walk w.length (T z.toNat)=y
        rw [u,endpt]

theorem counts {w : List Bool} {x : Nat} (f : matchesWord x w) :
    oddCount w.length x=rises w ∧ ShiftBridge.C w.length x=correction w := by
  induction w generalizing x with
  | nil => simp [rises,oddCount,ShiftBridge.C,correction]
  | cons b w ih =>
    obtain ⟨a,g⟩ := f
    have ⟨l,c⟩ := ih g
    rw [List.length_cons,oddCount,ShiftBridge.C_succ,a,c,l,rises]
    cases b <;> simp [correction,Nat.add_comm]

/-!
## The single congruence

There is no need to construct the rational inverse. Check
$C(w)\equiv 2^{|w|}(y+1)\pmod{3^q}$ instead. If the two
sides agree, subtract the two quotients **as integers**.
The previous result turns the quotient difference minus one
into a positive realization.
-/

def Integral (w : List Bool) (y : Nat) : Prop :=
  correction w % 3^rises w = 2^w.length*(y+1) % 3^rises w

theorem witness {w : List Bool} {y : Nat} (d : Integral w y) :
    ∃ z, Solution w y z := by
  let m := 3^rises w
  let B := 2^w.length*(y+1)
  let C := correction w
  have b : B=C%m+m*(B/m) := by
    change C%m=B%m at d
    rw [d,Nat.mod_add_div]
  have c : C%m+m*(C/m)=C := Nat.mod_add_div _ _
  have sub : (m:Int)*(((B/m:Nat):Int)-((C/m:Nat):Int))+(C:Int)=B := by
    rw [Int.mul_sub]
    omega
  refine ⟨((B/m:Nat):Int)-((C/m:Nat):Int)-1,?_⟩
  unfold Solution
  rw [Int.sub_add_cancel]
  unfold m B C at sub
  push_cast at sub
  exact sub

theorem integral_iff {w : List Bool} {y : Nat} (py : 0<y) :
    Integral w y ↔ ∃ x, 0<x ∧ matchesWord x w ∧ walk w.length x=y := by
  constructor
  · intro d
    obtain ⟨z,s⟩ := witness d
    obtain ⟨x,_,px,a,b⟩ := realize py s
    exact ⟨x,px,a,b⟩
  · rintro ⟨x,_,f,rfl⟩
    obtain ⟨l,c⟩ := counts f
    unfold Integral
    rw [ShiftBridge.identity,l,c,Nat.add_comm,Nat.add_mul_mod_self_left]

end Collatz.IntegralWord

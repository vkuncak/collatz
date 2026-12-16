import Collatz.StreamExtremes

/-!
# Which equations can be merged?

Consider two rows accepting exactly the same continuations.
We know their remaining times $r$ and rise counts $h$ agree.
At a common minimum increase, all remaining steps are falls.
We can therefore read off $c-2^r y$ from the accepted pair.
At a common maximum, all remaining steps are rises and we can
read off $3^r c-2^r y$. Subtracting determines the carry $c$
as soon as $r>0$. This also fixes $y$. At $r=0$ only $c-y$
can be recovered. The two sides of the equality in the Lean
statement (`Pairs.identify`) keep all numbers nonnegative.
-/

namespace Collatz.Pairs

private theorem parameters {r h c d y a b : Nat}
    (valid : y<2^d)
    (same : (Row.mk r h c d y).accepts=(Row.mk r h a d b).accepts) :
    (r=0 ∧ c+b=a+y) ∨ (c=a ∧ y=b) := by
  have lo : c+2^r*b = a+2^r*y := by
    obtain ⟨u,v,e,g⟩ := minimum (s:=⟨r,h,c,d,y⟩) valid
    have f := e
    rw [same] at f
    have l := (gain_eq (s:=⟨r,h,c,d,y⟩) (t:=⟨r,h,a,d,b⟩) rfl same e).symm.trans g
    simp only [Row.gain,Nat.add_eq_left] at g l
    have p := falls _ _ g
    have q := falls _ _ l
    simp only [Row.accepts] at e f
    rw [e,Nat.mul_add] at p
    rw [f,Nat.mul_add] at q
    omega
  by_cases zero : r=0
  · left
    exact ⟨zero,by simpa [zero] using lo⟩
  have hi : 3^r*c+2^r*b = 3^r*a+2^r*y := by
    obtain ⟨u,v,e,g⟩ := maximum (s:=⟨r,h,c,d,y⟩) valid
    have f := e
    rw [same] at f
    have l := (gain_eq (s:=⟨r,h,c,d,y⟩) (t:=⟨r,h,a,d,b⟩) rfl same e).symm.trans g
    simp only [Row.gain,Nat.add_right_inj] at g l
    have p := rises _ _ g
    have q := rises _ _ l
    simp only [Row.accepts] at e f
    rw [e,Nat.mul_add,Nat.mul_add  _ y,Nat.mul_add (3^r),Nat.mul_add (3^r)] at p
    rw [f,Nat.mul_add,Nat.mul_add  _ b,Nat.mul_add (3^r),Nat.mul_add (3^r)] at q
    omega
  have pos : 1<3^r := by
    simpa using Nat.pow_lt_pow_right (by decide : 1<3) (Nat.pos_of_ne_zero zero)
  have prod : (3^r-1)*c=(3^r-1)*a := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul]
    omega
  have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<3^r-1) prod
  subst a
  right
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel lo)).symm⟩

theorem identify {s t : Row} (clock : s.r+s.d=t.r+t.d)
    (a : s.y<2^s.d) (b : t.y<2^t.d) :
    s.accepts=t.accepts ↔ s.r=t.r ∧ s.h=t.h ∧ s.d=t.d ∧
      ((s.r=0 ∧ s.c+t.y=t.c+s.y) ∨ (s.c=t.c ∧ s.y=t.y)) := by
  constructor
  · intro same
    have m := interval clock same a
    have n := interval clock.symm same.symm b
    have er : s.r=t.r := by omega
    have eh : s.h=t.h := by omega
    have ed : s.d=t.d := by omega
    refine ⟨er,eh,ed,?_⟩
    cases s; cases t
    simp only at er eh ed
    subst_vars
    exact parameters a same
  · rintro ⟨er,eh,ed,l⟩
    funext u v
    simp only [Row.accepts,← er,← eh,← ed]
    rcases l with ⟨zero,eq⟩|⟨ec,ey⟩
    · simp only [zero,walk,orbit]
      apply propext
      omega
    · rw [ec,ey]

end Collatz.Pairs

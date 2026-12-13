import Collatz.RiseLaw

/-!
# Reconstructing a rival from one equation

So far the calculation has run backwards. Now start with section
values $x,y$ that solve
$$
 3^r(y+1)=2^r(32x+35).
$$
The powers are coprime, so $2^r$ divides $y+1$. By the equality
case of the original exponential bound (`PeakTail.climb`), the
first $r$ steps from $y$ are rises, ending at $32x+34$.

What happens next does not depend on $r$. The five steps $01010$
from $32x+34$ give $9x+10$. Their residues after the steps are
13, 20, 10, 2 and 1. This adds just the one visit needed to compensate
for the visit lost in the next four steps (`Spread.nine_visits`).
The two-deficit test (`Spread.two_missing`) tells us exactly when
the remaining paths meet.
-/

namespace Collatz.Spread

open VisitPieces WordGrowth

theorem five_tail {x : Nat} (s : InS x) :
    walk 5 (32*x+34)=9*x+10 ∧ oddCount 5 (32*x+34)=2 ∧ arrivals 5 (32*x+34)=1 := by
  obtain ⟨i,rfl⟩ : ∃ i, point i=x := ⟨_,point_index s⟩
  have e : 32*point i+34=674+2^5*(27*i) := by unfold point; omega
  have base : walk 5 674=190 ∧ oddCount 5 674=2 ∧ arrivals 5 674=1 := by decide
  rw [e,(walk_lift _ _ _).1,(walk_lift _ _ _).2,arrivals_lift,base.1,base.2.1,base.2.2]
  unfold point
  omega

theorem five_prefix {x y r : Nat} (s : InS x) (a : InS y)
    (eq : 3^r*(y+1)=2^r*(32*x+35)) :
    walk (r+5) y=9*x+10 ∧ oddCount (r+5) y=r+2 ∧ arrivals (r+5) y=1 := by
  have cop : Nat.Coprime (2^r) (3^r) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have dvd : 2^r ∣ y+1 := cop.dvd_of_dvd_mul_left ⟨_,eq⟩
  have cut := (PeakTail.climb dvd).2
  have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (cut.trans eq)
  have state : walk r y=32*x+34 := by omega
  have h : oddCount r y=r := by
    have := (no_falls r y).mpr dvd
    have := split_count r y
    omega
  have visits := (run_visits (.inl (show y%27=20 from a)) h).1
  obtain ⟨ep,c,v⟩ := five_tail s
  rw [show walk (r+5) y=walk 5 (walk r y) from orbit_add _ _ _ _,
      oddCount_add,arrivals_add,state,h,visits,ep,c,v]
  exact ⟨rfl,rfl,rfl⟩

theorem make_five {x t y r : Nat} (p : Spaced t x) (s : InS x) (a : InS y)
    (eq : 3^r*(y+1)=2^r*(32*x+35))
    (b : block t x=3) (later : early (t-3) (walk 3 x)) :
    VisitPair x t y (t+(r+5)) ∧ oddCount (t+(r+5)) y=oddCount t x+r := by
  have len : 4≤t := by
    by_cases l : 4≤t
    · exact l
    unfold early at later
    rw [show t-3=0 by omega] at later
    simp [WordGrowth.falls,oddCount] at later
  obtain ⟨ep,c,v⟩ := five_prefix s a eq
  have miss : Missing t x (9*x+10) 2 :=
    (two_missing p).mpr (.inr (.inr (.inr ⟨.inr rfl,b,later⟩)))
  rw [Nat.add_comm t]
  refine ⟨⟨s,a,?_,?_⟩,?_⟩
  · rw [show walk (r+5+t) y=walk t (walk (r+5) y) from orbit_add _ _ _ _,ep]
    exact miss.1
  · rw [arrivals_add,v,ep,Nat.add_comm,nine_visits p s b len]
  · rw [oddCount_add,c,ep,miss.2]
    omega

theorem five_iff {x t y r : Nat} (p : Spaced t x) (s : InS x) (a : InS y) (hr : 3≤r) :
    (VisitPair x t y (t+(r+5)) ∧ oddCount (t+(r+5)) y=oddCount t x+r) ↔
      3^r*(y+1)=2^r*(32*x+35) ∧ block t x=3 ∧ early (t-3) (walk 3 x) :=
  ⟨fun ⟨v,h⟩ => (v.five_or_less p hr (Nat.le_refl _) h).2,
   fun ⟨e,b,l⟩ => make_five p s a e b l⟩

end Collatz.Spread

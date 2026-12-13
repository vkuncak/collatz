import Collatz.FixedBalance
import Collatz.Spacing
import Collatz.ShiftCost

/-!
# What if there is no limit on the rival's time?

Take the same hypotheses with $b=1$ and $x>26$. Even if we give the rival as
much time as it wants, $x$ remains the least source (`Padded.Least`). The
minimum at two extra steps, $(4x-2)/3$, is the **second-smallest source over
all durations** (`Padded.Second`). This ranking holds at every earlier
endpoint of the path as well.

Write $d$ for the original number of falls and $e$ for the
extra falls on the rival path. We need to handle $e\ge2$.
Two estimates complement one another. When $e\le d$, use the
sharp fixed-count envelope. When $e>d$, the envelope's allowance
$2^{d+e}$ can be too large. Instead note that an endpoint above
26 cannot be reached from the small closed set containing every
value up to 14. Shifted inputs therefore stay at least 16. Every
fall costs a definite factor even after accounting for its
additive term.
-/

namespace Collatz.Padded

open WordGrowth

private def low (x : Nat) : Prop :=
  x≤14 ∨ x=16 ∨ x=17 ∨ x=20 ∨ x=26

theorem floor {x t : Nat} (large : 26<walk t x) : 16≤x+1 := by
  have closed (a : Nat) (h : low a) : low (T a) := by
    have check : ∀ z : Fin 27, z.val≤14 ∨ z.val=16 ∨
        z.val=17 ∨ z.val=20 ∨ z.val=26 →
        T z.val≤14 ∨ T z.val=16 ∨
        T z.val=17 ∨ T z.val=20 ∨ T z.val=26 := by decide
    exact check ⟨a,by unfold low at h; omega⟩ h
  suffices ¬low x by unfold low at this; omega
  intro h
  induction t generalizing x with
  | zero => change 26<x at large; unfold low at h; omega
  | succ t ih => exact ih (x:=T x) large (closed x h)

private theorem contents {x t y e : Nat} (m : Meets x t y (t+2*e)) :
    falls (t+2*e) y=falls t x+e ∧ oddCount (t+2*e) y=oddCount t x+e := by
  have := m.diff
  have := split_count t x
  have := split_count (t+2*e) y
  omega

theorem rival_envelope {x t y e : Nat} (m : Meets x t y (t+2*e)) :
    4^e*(x+1) ≤ 3^e*(y+2^(falls t x+e)) := by
  have low : 3^(oddCount t x)*(x+1) ≤ 2^t*(walk t x+1) :=
    Nat.le_trans (Nat.le_add_right _ _) (shifted_lower t x)
  have high := envelope (t+2*e) y
  rw [m.1,(contents m).1,(contents m).2,Nat.pow_add 2 t,Nat.pow_mul,
    Nat.pow_add 3] at high
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=oddCount t x) (by decide))
  change 3^oddCount t x*(4^e*(x+1)) ≤ _
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ low) (by
    change 2^t*4^e*(walk t x+1) ≤ _ at high
    rw [Nat.mul_comm (2^t),Nat.mul_assoc,Nat.mul_assoc (3^oddCount t x)] at high
    exact high)

theorem rival_cost {x t y e : Nat} (m : Meets x t y (t+2*e))
    (large : 26<walk t x) :
    4^e*16^(falls t x+e)*(x+1) ≤ 3^e*17^(falls t x+e)*(y+1) := by
  have bound (i : Nat) (hi : i<t+2*e) : 16≤walk i y+1 := by
    apply floor (t:=t+2*e-i)
    unfold walk
    rw [← orbit_add,Nat.add_sub_of_le (by omega : i≤t+2*e)]
    exact Nat.lt_of_lt_of_eq large m.1.symm
  have cost : 2^(t+2*e)*16^(falls (t+2*e) y)*(walk (t+2*e) y+1) ≤
      3^(oddCount (t+2*e) y)*17^(falls (t+2*e) y)*(y+1) :=
    LandingBalance.shifted_cost bound
  rw [m.1,(contents m).1,(contents m).2,Nat.pow_add 2 t,Nat.pow_mul,
    Nat.pow_add 3] at cost
  have low : 3^(oddCount t x)*(x+1) ≤ 2^t*(walk t x+1) :=
    Nat.le_trans (Nat.le_add_right _ _) (shifted_lower t x)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=oddCount t x) (by decide))
  calc
    _ = 4^e*16^(falls t x+e)*(3^oddCount t x*(x+1)) := by ac_rfl
    _ ≤ 4^e*16^(falls t x+e)*(2^t*(walk t x+1)) := Nat.mul_le_mul_left _ low
    _ = 2^t*4^e*16^(falls t x+e)*(walk t x+1) := by ac_rfl
    _ ≤ 3^oddCount t x*3^e*17^(falls t x+e)*(y+1) := cost
    _ = _ := by ac_rfl

private theorem ratio {d e : Nat} (le : d≤e) (two : 2≤e) :
    4*(3^e*17^(d+e)) < 3*(4^e*16^(d+e)) := by
  have base : 4*(3^e*17^(2*e)) < 3*(4^e*16^(2*e)) := by
    rw [Nat.pow_mul,Nat.pow_mul 16,← Nat.mul_pow,← Nat.mul_pow]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le two
    rw [Nat.pow_add,Nat.pow_add (4*16^2),← Nat.mul_assoc,← Nat.mul_assoc 3]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (by decide : 4*(3*17^2)^2<3*(4*16^2)^2)
        (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  have add : 2*e=d+e+(e-d) := by omega
  rw [add,Nat.pow_add,Nat.pow_add 16,← Nat.mul_assoc (3^e),← Nat.mul_assoc (4^e),
    ← Nat.mul_assoc 4,← Nat.mul_assoc 3] at base
  apply Nat.lt_of_mul_lt_mul_right (a:=16^(e-d))
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) base

/-- Every rival with two or more extra falls is strictly outside
the shifted factor 4/3. There is no time limit. -/
theorem outside {x t y e : Nat} (m : Meets x t y (t+2*e)) (two : 2≤e)
    (large : 26<walk t x) (size : 2^(3*falls t x)≤x+1) :
    4*(x+1)<3*(y+1) := by
  by_cases le : falls t x ≤ e
  · have cost := rival_cost m large
    have r := Nat.mul_lt_mul_of_pos_right (ratio le two) (Nat.succ_pos x)
    rw [Nat.mul_assoc 4,Nat.mul_assoc 3] at r
    have lt := Nat.lt_of_lt_of_le r (Nat.mul_le_mul_left 3 cost)
    rw [Nat.mul_left_comm 4,Nat.mul_left_comm 3] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  have power : 4*2^(falls t x+e)≤x+1 := by
    change 2^2*2^_≤_
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) size
  have high := rival_envelope m
  let r := e-2
  have form : e=r+2 := by unfold r; omega
  rw [show 4^e=4^(r+2) by rw [← form],Nat.pow_add,
    show 3^e=3^(r+2) by rw [← form],Nat.pow_add 3] at high
  have lo := Nat.le_trans (Nat.mul_le_mul_right (x+1)
    (Nat.mul_le_mul_right (4^2) (Nat.pow_le_pow_left (by decide : 3≤4) r))) high
  rw [Nat.mul_assoc,Nat.mul_assoc (3^r) (3^2)] at lo
  have := Nat.le_of_mul_le_mul_left lo (Nat.pow_pos (by decide))
  omega

theorem Setup.large {x A l b : Nat} (s : Setup x A l b) (big : 26<x) :
    26<walk (A+l) x ∧ 2^(3*falls (A+l) x) ≤ x+1 := by
  have room := s.room
  have pos := s.pos
  exact ⟨Nat.lt_trans big (Spacing.positive (by omega) (by omega) (by omega)),
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 3*falls (A+l) x ≤ A))
      (Nat.le_of_dvd (Nat.succ_pos _) ((no_falls A x).mp s.initial))⟩

theorem Setup.extend {x A l b i y u : Nat} (_s : Setup x A l b)
    (hi : i≤A+l) (m : Meets x i y u) : Meets x (A+l) y (u+(A+l-i)) := by
  have := m.extend (A+l-i)
  rwa [Nat.add_sub_of_le hi] at this

theorem Setup.at_prefix {x A l b i y u : Nat} (s : Setup x A l b)
    (hi : i≤A+l) (m : Meets x i y u) (cap : u≤i+2*b) :
    ∃ e : Nat, e≤b ∧ u=i+2*e ∧ 4^e*(x+1) ≤ 3^e*(y+2^e) ∧ (e=0 → y=x) := by
  obtain ⟨e,le,time,_,low,eq⟩ := window s (s.extend hi m) (by omega)
  exact ⟨e,le,by omega,low,eq⟩

theorem Setup.far {x A l b i y u : Nat} (s : Setup x A l b) (big : 26<x)
    (hi : i≤A+l) (m : Meets x i y u) (late : i+2<u) : 4*(x+1)<3*(y+1) := by
  obtain ⟨large,size⟩ := s.large big
  have h := m.diff
  let e := falls u y-falls i x
  have time : u+(A+l-i)=A+l+2*e := by unfold e; omega
  have rival := s.extend hi m
  rw [time] at rival
  exact outside rival (by omega) large size

/-- Every prefix is the unique shortest path and has the unique
least source for its endpoint and balance, even allowing arbitrarily
long paths. -/
def Least (x t : Nat) : Prop :=
  ∀ i, i≤t → ∀ y u, Meets x i y u → (x=y ∧ i=u) ∨ (x<y ∧ i<u)

theorem Setup.least {x A l b : Nat} (s : Setup x A l b) (big : 26<x) : Least x (A+l) := by
  intro i hi y u m
  by_cases le : u≤i
  · obtain ⟨eq,time⟩ := unique_shortest s (s.extend hi m) (by omega)
    exact .inl ⟨eq.symm,by omega⟩
  right
  refine ⟨?_,by omega⟩
  by_cases late : i+2<u
  · have := s.far big hi m late
    omega
  have h := m.diff
  have rival := s.extend hi m
  rw [show u+(A+l-i)=A+l+2*1 by omega] at rival
  have price := rival_envelope rival
  have low : 3*2^(falls (A+l) x+1) ≤ x+1 := by
    by_cases few : falls (A+l) x ≤ 1
    · have := Nat.pow_le_pow_right (by decide : 0<2)
        (show falls (A+l) x+1 ≤ 2 by omega)
      omega
    have p := Nat.pow_le_pow_right (by decide : 0<2)
      (show 2+(falls (A+l) x+1)≤3*falls (A+l) x by omega)
    rw [Nat.pow_add] at p
    have := (s.large big).2
    omega
  omega

/-- A stronger certificate. The second-smallest source, over all
durations, is independent of the chosen prefix. It can occur only
at two extra steps. -/
def Second (x t : Nat) : Prop :=
  Least x t ∧ ∃ y, 3*y+2=4*x ∧ walk 2 y=x ∧
    ∀ i, i≤t → Meets x i y (i+2) ∧
      ∀ z u, Meets x i z u → x≠z → y≤z ∧ (y=z → u=i+2)

theorem Setup.second {x A l : Nat} (s : Setup x A l 1) (big : 26<x) :
    Second x (A+l) := by
  obtain ⟨y,_,form,pair,meet⟩ := attain (by omega : 0<x) s.powers 0
  refine ⟨s.least big,y,by omega,pair,?_⟩
  intro i hi
  have early := meet.extend i
  rw [Nat.zero_add,Nat.add_comm (0+2*1)] at early
  refine ⟨early,?_⟩
  intro z u m ne
  by_cases late : i+2<u
  · have := s.far big hi m late
    omega
  obtain ⟨e,le,time,low,eq⟩ := s.at_prefix hi m (by omega)
  rw [show e=1 by omega] at low
  omega

end Collatz.Padded

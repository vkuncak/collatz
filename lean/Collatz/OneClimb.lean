import Collatz.PeakPosition
import Collatz.Extremal
import Collatz.FixedBalance
import Collatz.LastTwoTicks

/-!
# Which paths to one attain equality?

Take a positive start, go up for $h$ steps and then halve $e$
times, arriving at one. The peak must be $2^e$. Since a rise
multiplies the state plus one by $3/2$, the start must satisfy
$$
               3^h(x+1)=2^h(2^e+1).
$$

If $h=0$ we just start at $2^e$. Suppose $h>0$. Then
$3^h$ divides $2^e+1$ exactly when $e$ is an odd multiple of
$3^{h-1}$. This is the elementary lifting calculation behind
`Extremal.order`. Here we want a power of two congruent to
**minus** one. Squaring makes the earlier calculation apply.

Each allowed pair specifies a single start. The word really
occurs, with first arrival at one unless it starts at one.
Thus arbitrarily long climbs occur in the equality case. The
subsequent descent has to be exponentially long in the climb.
-/

namespace Collatz.WordShape

open WordGrowth FallClock

theorem minus_one (d : Nat) : 3^(d+1) ∣ 2^(3^d)+1 := by
  induction d with
  | zero => exact ⟨1,rfl⟩
  | succ d ih =>
    obtain ⟨v,eq⟩ := ih
    let a := 2^(3^d)
    have p : 0 < v := Nat.pos_of_ne_zero fun z => by rw [z,Nat.mul_zero] at eq; exact Nat.succ_ne_zero _ eq
    have l : 0 < 3^d * v := Nat.mul_pos (Nat.pow_pos (by decide)) p
    have rel : a+1=3*(3^d*v) := by rw [Nat.pow_succ',Nat.mul_assoc] at eq; exact eq
    let b := 3^d*v-1
    have e : a=3*b+2 := by unfold b; omega
    refine ⟨v*(3*b*b+3*b+1),?_⟩
    rw [Nat.pow_succ 3 d,Nat.pow_mul,Nat.pow_succ 3 (d+1),Nat.mul_right_comm _ 3,
        ← Nat.mul_assoc (3^(d+1)),← eq]
    change a^3+1 = (a+1)*(3*b*b+3*b+1)*3
    rw [e]
    grind

theorem allowed (d e : Nat) :
    3^(d+1) ∣ 2^e+1 ↔ ∃ m, e=3^d*(2*m+1) := by
  constructor
  · rintro ⟨v,eq⟩
    have sq : 2^(2*e)=1+3^(d+1)*(v*(2^e-1)) := by
      rw [← Nat.mul_assoc,← eq,Nat.mul_comm 2 e,Nat.pow_mul]
      have p := Nat.two_pow_pos e
      have e1 : 2^e=(2^e-1)+1 := by omega
      generalize 2^e - 1 = a at *
      rw [e1]
      grind
    obtain ⟨j,h,_⟩ := Extremal.order sq
    rw [Nat.mul_assoc] at h
    have r : e=3^d*j := by omega
    refine ⟨j/2,?_⟩
    by_cases z : j%2=0
    · obtain ⟨w,c,_⟩ := Extremal.four_block d (j/2)
      rw [Nat.mul_comm 2,Nat.mul_assoc,show 2*(j/2)=j by omega,← r] at c
      rw [Nat.pow_succ',Nat.mul_assoc] at c eq
      omega
    rw [show 2*(j/2)+1=j by omega,r]
  rintro ⟨m,rfl⟩
  obtain ⟨v,eq⟩ := minus_one d
  obtain ⟨w,c,_⟩ := Extremal.four_block d m
  refine ⟨w*2^(3^d)+v,?_⟩
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm (3^d) 2,Nat.pow_add,c]
  grind

/-!
## From the equation back to a path

The equation forces $2^h$ to divide $x+1$ since $2$ and $3$
are coprime. This is exactly what we need for the first $h$
steps to rise. Starting at $2^e$ then gives $e$ consecutive
halvings. The count and the time are over the entire segment.
-/

theorem one_climb {x : Nat} (pos : 0 < x) (h e : Nat) :
    3^h*(x+1)=2^h*(2^e+1) ↔
      walk (h+e) x=1 ∧ oddCount (h+e) x=h ∧ distance x (h+e)=0 := by
  constructor
  · intro eq
    have cop : Nat.Coprime (2^h) (3^h) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
    have dvd : 2^h ∣ x+1 := cop.dvd_of_dvd_mul_left ⟨_,eq⟩
    have endpt : walk h x = 2^e := Nat.add_right_cancel
      (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) ((PeakTail.climb dvd).2.trans eq))
    have a := (no_falls h x).mpr dvd
    have b := split_count h x
    have c := Padded.halving e 1
    rw [Nat.mul_one] at c
    rw [show walk (h+e) x=walk e (walk h x) from orbit_add _ _ _ _,oddCount_add,endpt]
    refine ⟨c.1,by rw [c.2];omega,(sorted_iff _ _).mpr ⟨h,by omega,a,?_⟩⟩
    rw [Nat.add_sub_cancel_left,endpt,c.2]
  rintro ⟨hit,count,exactWord⟩
  have eq := ((peak_from_start pos (h+e)).exact_iff
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _))).mpr exactWord
  have endpt := ((peak_from_end pos (h+e)).exact_iff
    (walk_pos pos _)).mpr exactWord
  have f : falls (h+e) x=e := by have := split_count (h+e) x; omega
  rw [endpt,f,hit,Nat.mul_one,count] at eq
  exact eq.symm

theorem climb_time {x h e : Nat} (pos : 0 < x) (eq : 3^h*(x+1)=2^h*(2^e+1)) :
    peakTime x (h+e) = h ∧ height x (h+e) = 2^e := by
  obtain ⟨hit,count,w⟩ := (one_climb pos h e).mp eq
  have endpt := ((peak_from_end pos (h+e)).exact_iff (walk_pos pos _)).mpr w
  have f : falls (h+e) x=e := by have := split_count (h+e) x; omega
  rw [f,hit,Nat.mul_one] at endpt
  exact ⟨(exact_time pos w).trans count,endpt⟩

theorem climb_first {x h e : Nat} (start : 1 < x)
    (eq : 3^h*(x+1)=2^h*(2^e+1)) : FirstOne x (h+e) := by
  have pos : 0 < x := by omega
  have c := climb_time pos eq
  have endpt : walk h x = 2^e := by rw [← c.2,height,c.1]
  have a := ((one_climb pos h e).mp eq).2.2
  have flat : falls h x=0 := by
    obtain ⟨i,le,f,g⟩ := (sorted_iff _ _).mp a
    have k := ((one_climb pos h e).mp eq).2.1
    have z := oddCount_add i (h+e-i) x
    rw [Nat.add_sub_of_le le,g] at z
    have := split_count i x
    rwa [show h=i by omega]
  refine ⟨((one_climb pos h e).mp eq).1,?_⟩
  intro i lt
  by_cases l : i < h
  · have hi := Nat.le_add_right (falls i x) (falls (h-i) (walk i x))
    rw [← falls_add,Nat.add_sub_of_le (by omega),flat] at hi
    have rises : oddCount i x=i := by have := split_count i x; omega
    have rwrd := TwoSided.backward i x
    rw [rises] at rwrd
    have large := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)) rwrd)
      (Nat.two_pow_pos i)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have r : j < e := by omega
  have cut : 2^e=2^j*2^(e-j) := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  rw [show walk (h+j) x=walk j (walk h x) from orbit_add _ _ _ _,endpt,cut,
      (Padded.halving _ _).1]
  exact Nat.ne_of_gt (Nat.one_lt_two_pow (by omega))

theorem admissible_length {x d e : Nat}
    (eq : 3^(d+1)*(x+1)=2^(d+1)*(2^e+1)) : ∃ m, e=3^d*(2*m+1) := by
  have cop : Nat.Coprime (3^(d+1)) (2^(d+1)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  exact (allowed d e).mp (cop.dvd_of_dvd_mul_left ⟨_,eq.symm⟩)

theorem unique_climb (d m : Nat) :
    let h := d+1
    let e := 3^d*(2*m+1)
    ∃ x, 2^h ≤ x+1 ∧ 3^h*(x+1)=2^h*(2^e+1) ∧
      (∀ y, 3^h*(y+1)=2^h*(2^e+1) → y=x) ∧
      peakTime x (h+e)=h ∧ height x (h+e)=2^e ∧
      (1 < x → FirstOne x (h+e)) := by
  intro h e
  obtain ⟨v,eq⟩ := (allowed d e).mpr ⟨m,rfl⟩
  have p : 0 < v := Nat.pos_of_ne_zero fun z => by
    rw [z,Nat.mul_zero] at eq; exact Nat.succ_ne_zero _ eq
  have l := Nat.le_mul_of_pos_right (2^h) p
  have r : 1 < 2^h := Nat.one_lt_two_pow (by unfold h; omega)
  let x := 2^h*v-1
  have start : x+1 = 2^h*v := by unfold x; omega
  have pos : 0 < x := by omega
  have rel : 3^h*(x+1)=2^h*(2^e+1) := by rw [start,eq]; unfold h; ac_rfl
  have c := climb_time pos rel
  refine ⟨x,by omega,rel,?_,c.1,c.2,fun a => climb_first a rel⟩
  intro y k
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (by decide : 0 < 3)) (k.trans rel.symm))

/-!
For example $h=3$ permits $e=9$. The first three steps from
$151$ are $151,227,341,512$. Nine halvings take us to one.
-/

theorem example_151 :
    peakTime 151 12 = 3 ∧ height 151 12 = 512 ∧ FirstOne 151 12 ∧ distance 151 12 = 0 := by
  have eq : 3^3*(151+1)=2^3*(2^9+1) := by decide
  have c := climb_time (by decide) eq
  exact ⟨c.1,c.2,climb_first (by decide) eq,((one_climb (x:=151) (by decide) _ _).mp eq).2.2⟩

end Collatz.WordShape

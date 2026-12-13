import Collatz.BalanceGap

/-!
# A second and a third source, one unit apart

Keep $b=1$ and $x>26$ in `Padded.Setup`, and let the tail begin with `01`. We
can meet the path at the same balance in two extra steps in two ways. One path
begins with `01` and joins at $x$. The other begins with $1^{A+2}00$ and joins
just after the displayed `01` of the original $1^A01$.

These are **all the possibilities** at two extra steps. The second and third
sources differ by exactly one (`Padded.FirstThree`). We will also see why
neither starts in the landing section when the original path does.
-/

namespace Collatz.Padded

open WordGrowth Record ShiftBridge

private theorem one_change {i j : Nat} {v w : Int} (h : Shadow i j v w)
    (zero : v=0) (cap : j≤1) : w=-(j:Int) := by
  induction h with
  | refl => omega
  | odd h eq ih =>
    have := ih zero cap
    omega
  | even h eq ih =>
    have := ih zero (by omega)
    omega

private theorem top {x A l : Nat} (s : Setup x A l 1) :
    2^(falls (A+l) x)<3^A := by
  have room := s.room
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2≤3) _)
    (Nat.pow_lt_pow_right (by decide) (by omega))

theorem exact_two {x A l y : Nat} (s : Setup x A l 1)
    (m : Meets x (A+l) y (A+l+2)) :
    3*y+2=4*x ∨ 3*y=4*x+1 := by
  obtain ⟨w,src⟩ := s.factor
  let p := A+2
  obtain ⟨e,_,time,pay,low,_⟩ := window s m (by omega)
  rw [show e=1 by omega] at pay low
  change falls p y≤1 at pay
  have diff := m.diff
  have tt : A+l+2=p+l := by unfold p; omega
  have meet : walk (p+l) y=walk l (walk A x) := by
    rw [← tt,← show walk (A+l) x=walk l (walk A x) from orbit_add T _ _ _]
    exact m.1
  have eq : oddCount (p+l) y=oddCount (A+l) x+1 := by
    rw [tt] at diff
    have := split_count (p+l) y
    have := split_count (A+l) x
    unfold p at *
    omega
  have align : 3^(oddCount (p+l) y)*w=3^(oddCount l (walk A x))*(walk A x+1) := by
    rw [eq,s.count.1,odd_run_shift src,Nat.pow_one 3,Nat.add_comm A,
      Nat.add_assoc,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  have form : 3*(2^p*w)=4*(x+1) := by
    unfold p
    rw [src,Nat.pow_add,Nat.pow_one 3]
    change 3*(2^A*4*w)=4*(2^A*(3*w))
    ac_rfl
  have room := s.room
  have add := falls_add p l y
  have cp := split_count p y
  rw [tt] at diff
  by_cases zero : falls p y=0
  · right
    obtain ⟨v,hv⟩ := (no_falls p y).mp zero
    have min : w≤v := by
      apply Nat.le_of_not_gt
      intro hi
      have pos := Nat.one_lt_two_pow (show p≠0 by unfold p; omega)
      have lt := Nat.mul_le_mul_left (2^p) (show v+1≤w by omega)
      rw [Nat.mul_add_one] at lt
      omega
    have reach := identity l (walk p y)
    rw [show walk l (walk p y)=walk l (walk A x) by
      unfold walk at *
      rw [← orbit_add]; exact meet, identity l (walk A x),
      ← align, odd_run_shift hv,← Nat.mul_assoc,← Nat.pow_add,
      Nat.add_comm (oddCount l (walk p y)),← show oddCount (p+l) y=p+oddCount l (walk p y) by
        rw [oddCount_add, show oddCount p y=p by omega]] at reach
    have small : C l (walk A x)<3^oddCount (p+l) y := by
      refine Nat.lt_trans (correction_size l (walk A x)) ?_
      rw [← s.count.2,eq,s.count.1,Nat.add_comm A (oddCount l (walk A x)),Nat.add_assoc,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_trans (top s)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))) (Nat.pow_pos (by decide : 0<3))
    have upper : v≤w := by
      apply Nat.le_of_not_gt
      intro lt
      have add' := Nat.mul_le_mul_left (3^oddCount (p+l) y) (show w+1≤v by omega)
      rw [Nat.mul_add_one] at add'
      omega
    rw [show v=w by omega] at hv
    omega
  · left
    have pk : p=A+2 := rfl
    have counts := s.count.2
    have cutEq := ((cut meet align (by omega) (by omega)).2 (by omega)).1
    have step := rewind y p w
    rw [cutEq] at step
    have := one_change step (by unfold difference; omega) pay
    unfold difference at this
    omega

theorem swap {a z : Nat} (eq : z+1=3*(a+1)) (even : a%2=0) (odd : T a%2=1) :
    walk 2 z=walk 2 a ∧ oddCount 2 z=0 ∧ oddCount 2 a=1 := by
  have h : T a=a/2 := by rw [T,ite_eq_left even]
  have ze : z%2=0 := by omega
  have zh : T z=z/2 := by rw [T,ite_eq_left ze]
  have zz : T z%2=0 := by omega
  change T (T z)=T (T a) ∧ _ ∧ _
  rw [show T (T z)=T z/2 by rw [T,ite_eq_left zz],
    show T (T a)=(3*T a+1)/2 by rw [T,ite_eq_right (by omega)]]
  simp only [oddCount]
  omega

theorem third {x A l y : Nat} (s : Setup x A l 1)
    (even : walk A x%2=0) (odd : T (walk A x)%2=1)
    (form : 3*y=4*x+1) :
    Meets x (A+2) y (A+2+2) := by
  obtain ⟨w,src⟩ := s.factor
  have initial : y+1=2^(A+2)*w := by
    rw [Nat.pow_add,Nat.mul_right_comm _ (2^2)]
    rw [Nat.pow_one,Nat.mul_left_comm] at src
    omega
  have triple : walk (A+2) y+1=3*(walk A x+1) := by
    rw [odd_run_shift initial,odd_run_shift src,Nat.pow_add,Nat.pow_one,
      show 3^2=3*3 by rfl]
    ac_rfl
  obtain ⟨eq,a,b⟩ := swap triple even odd
  constructor
  · exact (orbit_add T (A+2) 2 y).trans (eq.trans (orbit_add T A 2 x).symm)
  · have aa := Coordinated.initial_count src
    have bb := Coordinated.initial_count initial
    unfold excess
    rw [oddCount_add,oddCount_add A 2 x,a,b,aa,bb]
    omega

theorem section_delay {x A l : Nat} (s : Setup x A l 1) (start : InS x)
    {i y u : Nat} (le : i≤A+l) (other : InS y) (m : Meets x i y u) (ne : x≠y) :
    i+4≤u := by
  have d := m.diff
  have rival := s.extend le m
  by_cases short : u≤i
  · have := unique_shortest s rival (by omega)
    omega
  by_cases long : i+4≤u
  · exact long
  rw [show u+(A+l-i)=A+l+2 by omega] at rival
  have := exact_two s rival
  unfold InS at start other
  omega

theorem third_time {x A l y : Nat} (s : Setup x A l 1)
    (even : walk A x%2=0) (odd : T (walk A x)%2=1)
    (form : 3*y=4*x+1) (i : Nat) :
    Meets x i y (i+2) ↔ A+2≤i := by
  constructor
  · intro m
    by_cases hi : A+2≤i
    · exact hi
    obtain ⟨w,src⟩ := s.factor
    have initial : y+1=2^(A+2)*w := by
      rw [Nat.pow_add,Nat.mul_right_comm _ (2^2)]
      rw [Nat.pow_one,Nat.mul_left_comm] at src
      omega
    have no := (no_falls _ _).mpr (show 2^(A+2)∣y+1 from ⟨w,initial⟩)
    have d := (m.extend (A+1-i)).diff
    rw [Nat.add_sub_of_le (by omega : i≤A+1),show i+2+(A+1-i)=A+2+1 by omega,
      falls_add A 1,falls_add (A+2) 1, no,s.initial,
      show falls 1 (walk A x)=1 by simp [falls,oddCount,even]] at d
    have := split_count 1 (walk (A+2) y)
    omega
  intro hi
  have m := (third s even odd form).extend (i-(A+2))
  rwa [Nat.add_sub_of_le hi,show A+2+2+(i-(A+2))=i+2 by omega] at m

/-- List the entire meeting set inside a time **or** size bound.
The start y is the second source, and y+1 becomes available
from time a onwards. -/
def FirstThree (x t : Nat) : Prop :=
  Second x t ∧ ∃ y a, a≤t ∧ 3*y+2=4*x ∧
    ∀ i, i≤t → ∀ z u, (u≤i+2 ∨ 3*(z+1)≤4*(x+1)) →
      (Meets x i z u ↔ (z=x ∧ u=i) ∨ (z=y ∧ u=i+2) ∨ (z=y+1 ∧ u=i+2 ∧ a≤i))

theorem Setup.first_three {x A l : Nat} (s : Setup x A l 1) (big : 26<x)
    (len : 2≤l) (even : walk A x%2=0) (odd : T (walk A x)%2=1) :
    FirstThree x (A+l) := by
  have b := s.second big
  obtain ⟨y,form,_,pay⟩ := b.2
  refine ⟨b,y,A+2,by omega,form,?_⟩
  intro i hi z u bound
  have next := third_time s even odd (show 3*(y+1)=4*x+1 by omega) i
  constructor
  · intro m
    by_cases short : u≤i
    · obtain ⟨eq,tim⟩ := unique_shortest s (s.extend hi m) (by omega)
      exact .inl ⟨eq,by omega⟩
    have d := m.diff
    have tim : u=i+2 := by
      by_cases time : u≤i+2
      · omega
      have := s.far big hi m (by omega)
      omega
    have rival := s.extend hi m
    rw [show u+(A+l-i)=A+l+2 by omega] at rival
    rcases exact_two s rival with h|h
    · exact .inr (.inl ⟨by omega,tim⟩)
    have : z=y+1 := by omega
    rw [this,tim] at m
    exact .inr (.inr ⟨this,tim,next.mp m⟩)
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,ge⟩)
  · exact ⟨rfl,rfl⟩
  · exact (pay i hi).1
  · exact next.mpr ge

/-!
## Applying the theorem to the counted words

The shared prefix supplies all needed information. For $d$ falls
we need at least $3d+1$ initial rises, then one fall and at least
$2(d-1)$ rises, including at least one for the third source.
The remaining suffix can be arbitrary.
-/

open SharedPrefix Coordinated

theorem lead_setup {x m P L d b : Nat} {w : List Bool}
    (init : falls m x=0) (start : 3^b ∣ x+1)
    (room : 3*d+b ≤ m) (long : 2*d≤P+1) (pos : 2≤P)
    (hit : matchesWord (walk m x) (lead P ++ w))
    (num : falls (m+(L+P)) x=d) :
    Setup x m (L+P) b ∧ walk m x%2=0 ∧ T (walk m x)%2=1 := by
  rw [lead,List.cons_append,matchesWord] at hit
  have even : walk m x%2=0 := hit.1
  have rise := (Spacing.ones hit.2).1
  have odd : T (walk m x)%2=1 := by
    have := Spacing.monotone (show 1≤P-1 by omega) (T (walk m x))
    simp only [falls,oddCount] at this rise
    omega
  rw [falls_add,init,Nat.zero_add,show L+P=1+(L+P-1) by omega,
    falls_add,show falls 1 (walk m x)=1 by simp [falls,oddCount,even]] at num
  change 1+falls (L+P-1) (T (walk m x))=d at num
  refine ⟨⟨by omega,init,?_,start,?_⟩,even,odd⟩
  · rw [falls_add,init,Nat.zero_add,show L+P=1+(L+P-1) by omega,
      falls_add,show falls 1 (walk m x)=1 by simp [falls,oddCount,even]]
    change 3*(1+falls (L+P-1) (T (walk m x)))+b ≤ m
    omega
  · rw [show L+P=L+P-1+1 by omega]
    exact second_run even rise (by omega) (by omega)

theorem lead_three {x m P L d : Nat} {w : List Bool}
    (init : falls m x=0) (start : 3 ∣ x+1) (big : 26<x)
    (room : 3*d+1 ≤ m) (long : 2*d≤P+1) (pos : 2≤P)
    (hit : matchesWord (walk m x) (lead P ++ w))
    (num : falls (m+(L+P)) x=d) : FirstThree x (m+(L+P)) := by
  obtain ⟨s,even,odd⟩ := lead_setup (b:=1) init start room long pos hit num
  exact s.first_three big (by omega) even odd

theorem lead_least {x m P L d : Nat} {w : List Bool}
    (init : falls m x=0) (big : 26<x)
    (room : 3*d ≤ m) (long : 2*d≤P+1) (pos : 2≤P)
    (hit : matchesWord (walk m x) (lead P ++ w))
    (num : falls (m+(L+P)) x=d) : Least x (m+(L+P)) :=
  (lead_setup (b:=0) init (Nat.one_dvd _) room long pos hit num).1.least big

/-!
## A small example

Take $x=47$. Its path to 182 has word $111101$ and takes six
steps. The paths from 62 and 63 take eight. Each has balance four.

* From 62 the first two steps are $62\to31\to47$.
* From 63 the first six steps are rises, reaching 728. Two falls
  then give $728\to364\to182$. One step earlier the original
  path is at 121, so this rival has only just appeared.
-/

theorem forty_seven : FirstThree 47 6 ∧ Meets 47 6 62 8 ∧ Meets 47 6 63 8 ∧
    ¬ Meets 47 5 63 7 ∧ walk 6 47=182 := by
  have res := lead_three (x:=47) (m:=4) (P:=2) (L:=0) (d:=1) (w:=[])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ((word_iff _ _).mpr (by decide)) (by decide)
  refine ⟨res,?_,?_,?_,by decide⟩ <;> unfold Meets <;> decide

end Collatz.Padded

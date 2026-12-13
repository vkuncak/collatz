import Collatz.VisitPieces
import Collatz.PeakReturns

/-!
# How large can a single landing be?

Let $x\in S$ and write $\kappa=\log_2 3$. For the family $x=3\cdot2^{6n+4}-1$
(`peak`) we have $4L(x)+1=3^{2-\kappa}(x+1)^\kappa$. This gives the sharp
upper bound with that normalization (`CollatzAnalysis.top_power`). Removing
this family leaves a second bound (`CollatzAnalysis.next_power`).

$$
  4L(x)+1\le(x+2)^\kappa.
$$

Equality holds exactly at $x=2^{18n+14}-2$. The first such jump
goes from 16382 to 1195742. We prove the integer facts here. The
separate Mathlib project then compares the real powers.

## Up to the first visit to 26

Use the four grades from the visit count again, this time giving
successive grades weights $8,12,18,27$. Rising multiplies the
shifted value by $3/2$ and drops the weight by that factor.
Falling multiplies the shifted value by at most $2/3$ on positive
even inputs and increases the weight by at most $3/2$. On arrival
in the section we may discard the weight down to eight.
-/

namespace Collatz.FirstHeights
open VisitPieces (grade levelOf)

/-- The multiplier attached to a residue level in the upper bound before the final climb. -/
def factorOf : Nat → Nat
  | 0 => 8
  | 1 => 12
  | 2 => 18
  | _ => 27

/-- The multiplier for this state's residue, taking values 8, 12, 18 or 27. -/
def factor (x : Nat) := factorOf (grade x)

/-- The endpoint multiplier. Use 8 on returning to the section. -/
def terminal (x : Nat) := if x%27 = 20 then 8 else factor x

private theorem table : ∀ i : Fin 54, i.val%27 ≠ 26 →
    (i.val%2 = 0 → 2*terminal (T i.val) ≤ 3*factor i.val) ∧
    (i.val%2 ≠ 0 → 3*terminal (T i.val) ≤ 2*factor i.val) := by decide +kernel

theorem edge {x : Nat} (pos : 0 < x) (outside : x%27 ≠ 26) :
    terminal (T x)*(T x+1) ≤ factor x*(x+1) := by
  have t : (x%2 = 0 → 2*terminal (T x) ≤ 3*factor x) ∧
      (x%2 ≠ 0 → 3*terminal (T x) ≤ 2*factor x) := by
    unfold terminal factor grade
    rw [step_mod x,show x%27=x%54%27 by omega,show x%2=x%54%2 by omega]
    exact table ⟨x%54,by omega⟩ (by dsimp; omega)
  by_cases e : x%2 = 0
  · have drop : 3*(T x+1) ≤ 2*(x+1) := by rw [T,ite_eq_left e]; omega
    have h := Nat.mul_le_mul (t.1 e) drop
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 3] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  · have rise : 2*(T x+1) = 3*(x+1) := by rw [T,ite_eq_right e]; omega
    have h := Nat.mul_le_mul_left (terminal (T x)) (Nat.le_of_eq rise)
    rw [Nat.mul_left_comm,Nat.mul_left_comm _ 3,← Nat.mul_assoc 3] at h
    have u := Nat.le_trans h (Nat.mul_le_mul_right _ (t.2 e))
    rw [Nat.mul_assoc 2] at u
    exact Nat.le_of_mul_le_mul_left u (by decide)

theorem low (x : Nat) : 8 ≤ terminal x := by
  unfold terminal factor factorOf
  split
  · decide
  · split <;> decide

/-- The prefix can end directly at the landing or at the beginning
of a stretch of steps from residue 26 to itself. -/
theorem approach (x : Nat) (pos : 0 < x) :
    ∃ z, (landing x = z ∨ (z%27 = 26 ∧ landing x = landing z)) ∧
      8*(z+1) ≤ factor x*(x+1) := by
  by_cases self : x%27 = 26
  · refine ⟨x,.inr ⟨self,rfl⟩,?_⟩
    rw [factor,grade,self]
    exact Nat.le_refl _
  have e := edge pos self
  by_cases hit : Stop (T x)
  · exact ⟨T x,.inl (gap_stop pos hit).2,
      Nat.le_trans (Nat.mul_le_mul_right _ (low _)) e⟩
  have step := gap_continue pos hit
  obtain ⟨z,h,cap⟩ := approach (T x) (T_pos pos)
  have no : T x%27 ≠ 20 := fun yes => hit (.inr yes)
  rw [terminal,ite_eq_right no] at e
  exact ⟨z,by rw [step.2]; exact h,Nat.le_trans cap e⟩
termination_by gap x
decreasing_by omega

theorem first_fall {x : Nat} (mem : InS x) (early : x%4 ≠ 3) :
    ∃ z, (landing x = z ∨ (z%27 = 26 ∧ landing x = landing z)) ∧
      16*(z+1) ≤ 27*(x+2) := by
  unfold InS at mem
  have pos : 0 < x := by omega
  by_cases even : x%2 = 0
  · have a : 2*T x = x := by rw [T,ite_eq_left even]; omega
    have st := gap_continue pos (by unfold Stop InS; omega)
    obtain ⟨z,h,cap⟩ := approach (T x) (T_pos pos)
    have f : factor (T x) = 27 := by rw [factor,grade,show T x%27 = 10 by omega]; rfl
    rw [f] at cap
    exact ⟨z,by rw [st.2]; exact h,by omega⟩
  · have a : 2*T x = 3*x+1 := by rw [T,ite_eq_right even]; omega
    have b : 2*T (T x) = T x := by rw [T]; split <;> omega
    have st := gap_continue pos (by unfold Stop InS; omega)
    have st' := gap_continue (T_pos pos) (by unfold Stop InS; omega)
    obtain ⟨z,h,cap⟩ := approach (T (T x)) (T_pos (T_pos pos))
    have f : factor (T (T x)) = 12 := by
      rw [factor,grade,show T (T x)%27 = 22 by omega]; rfl
    rw [f] at cap
    exact ⟨z,by rw [st.2,st'.2]; exact h,by omega⟩

/-!
## The final run

At residue 26 write $z+1=2^r q$ with $q$ odd. Then $27\mid q$.
After $r$ rises, a fall and one last step, $4L(z)+1$ is either
$3^r q$ or three times as large. Taking the larger possibility
leaves us just two inequalities to compare in logarithms,
$$
 16\cdot2^r q\le27(x+2),\qquad 4L(x)+1\le3^{r+1}q.
$$
Equality in the resulting power bound will require $q=27$ and
$16\cdot2^r=x+2$.
-/

theorem two_steps {v : Nat} (odd : v%2 = 1) :
    4*walk 2 (v-1)+1 ≤ 3*v := by
  change 4*T (T (v-1))+1 ≤ 3*v
  unfold T
  split <;> split <;> omega

theorem odd_mul {u : Nat} (odd : u%2 = 1) (n : Nat) : 3^n*u%2 = 1 := by
  rw [Nat.mul_mod,odd,Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]

theorem last_climb {z : Nat} (hit : z%27 = 26) :
    ∃ r q, z+1 = 2^r*q ∧ 27 ≤ q ∧ 4*landing z+1 ≤ 3^(r+1)*q := by
  obtain ⟨r,q,fac,odd⟩ := split_twos_odd (Nat.succ_pos z)
  have d : 27 ∣ 2^r*q := by rw [← fac]; omega
  have cop : Nat.Coprime 27 (2^r) := (show Nat.Coprime 27 2 by decide).pow_right _
  have low := Nat.le_of_dvd (by omega : 0 < q) (cop.dvd_of_dvd_mul_left d)
  refine ⟨r,q,fac,low,?_⟩
  rw [(run26 _ _ _ odd hit fac).2,Nat.pow_succ',Nat.mul_assoc]
  exact two_steps (odd_mul odd _)

theorem early_cases {x : Nat} (mem : InS x) (early : x%4 ≠ 3) :
    16*(landing x+1) ≤ 27*(x+2) ∨
    ∃ r q, 27 ≤ q ∧ 16*(2^r*q) ≤ 27*(x+2) ∧ 4*landing x+1 ≤ 3^(r+1)*q := by
  obtain ⟨z,stop|⟨hit,e⟩,cap⟩ := first_fall mem early
  · exact .inl (by rwa [stop])
  obtain ⟨r,q,fac,low,high⟩ := last_climb hit
  exact .inr ⟨r,q,low,by rwa [← fac],by rwa [e]⟩

private theorem reduce_power (n p d : Nat) (per : 2^p % d = 1) (gt : 1 < d) :
    2^n%d = 2^(n%p)%d := by
  have h : (2^p)^(n/p)%d = 1 := by rw [Nat.pow_mod,per,Nat.one_pow,Nat.mod_eq_of_lt gt]
  calc
    _ = 2^(n%p+p*(n/p))%d := by rw [Nat.mod_add_div]
    _ = _ := by rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod]

theorem peak_from_three {x a : Nat} (mem : InS x) (fac : x+1 = 2^a*3) :
    ∃ n, x = peak n := by
  have h : 2^a%9=7 := by unfold InS at mem; omega
  rw [reduce_power a 6 9 (by decide) (by decide)] at h
  have test : ∀ i : Fin 6, 2^i.val%9=7 → i.val=4 := by decide
  have rem := test ⟨a%6,by omega⟩ h
  change a%6=4 at rem
  refine ⟨a/6,?_⟩
  rw [show a = 6*(a/6)+4 by omega] at fac
  unfold peak
  omega

/-- The two initial rises put the orbit directly at residue 26.
Once the peak family is excluded, the odd cofactor must be large. -/
theorem late_case {x : Nat} (mem : InS x) (late : x%4 = 3)
    (other : ¬ ∃ n, x = peak n) :
    ∃ a u, x+1 = 2^a*u ∧ 8 ≤ u ∧ 4*landing x+1 ≤ 3^(a+1)*u := by
  obtain ⟨a,u,fac,odd⟩ := split_twos_odd (Nat.succ_pos x)
  have ha : 2 ≤ a := by
    cases a with
    | zero => simp at fac; omega
    | succ a =>
      cases a with
      | zero => simp at fac; omega
      | succ _ => omega
  have d : 3 ∣ 2^a*u := by rw [← fac]; unfold InS at mem; omega
  have cop : Nat.Coprime 3 (2^a) := (show Nat.Coprime 3 2 by decide).pow_right _
  have low : 8 ≤ u := by
    have := cop.dvd_of_dvd_mul_left d
    have ne : u ≠ 3 := fun eq => other (peak_from_three mem (a:=a) (by rwa [← eq]))
    omega
  refine ⟨a,u,fac,low,?_⟩
  have tail := (landing_burst mem (a-2) u odd (by rwa [Nat.sub_add_cancel ha])).2
  rw [Nat.sub_add_cancel ha] at tail
  rw [tail,Nat.pow_succ',Nat.mul_assoc]
  exact two_steps (odd_mul odd _)

/-- The second family of starts attaining equality in the height bound after the
top family is removed. -/
def RunnerUp (x : Nat) : Prop := ∃ n : Nat, x+2 = 2^(18*n+14)

theorem runner_of_power {x a : Nat} (mem : InS x) (eq : x+2 = 2^a) :
    RunnerUp x := by
  have g : 2^a%27 = 22 := by rw [← eq]; unfold InS at mem; omega
  rw [reduce_power a 18 27 (by decide) (by decide)] at g
  have test : ∀ i : Fin 18, 2^i.val%27=22 → i.val=14 := by decide
  have rem := test ⟨a%18,by omega⟩ g
  change a%18=14 at rem
  exact ⟨a/18,eq.trans (congrArg (fun t : Nat => 2^t) (by omega))⟩

/-!
## The exact second family

For $m=18n+14$ the first step from $2^m-2$ is a fall to
$2^{m-1}-1$. The next $m-1$ steps rise. Then the parity pair
`01` completes the return, so $4L(x)+1=3^m$ exactly.
-/

private theorem runner_end {v : Nat} (e : v%4=3) :
    4*walk 2 (v-1)+1 = 3*v := by
  change 4*T (T (v-1))+1 = _
  unfold T
  split <;> split <;> omega

private theorem runner_finish {x r : Nat} (eq : landing x = walk 2 (3^r*1-1))
    (odd : 3^r%4=3) : 4*landing x+1 = 3^(r+1) := by
  rw [eq,Nat.mul_one]
  exact (runner_end odd).trans Nat.pow_succ'.symm

theorem runner_formula {x n : Nat} (eq : x+2 = 2^(18*n+14)) :
    InS x ∧ gap x = 18*n+16 ∧ 4*landing x+1 = 3^(18*n+14) := by
  have mem : InS x := by
    have h : 2^(18*n+14)%27 = 22 := by
      rw [reduce_power _ 18 27 (by decide) (by decide),show (18*n+14)%18=14 by omega]
    rw [← eq] at h
    unfold InS
    omega
  let r := 18*n+13
  have size : x+2 = 2*2^r := by rw [← Nat.pow_succ']; exact eq
  have g := PeakTail.second_prefix mem (u:=x/2) (by omega)
    (show 3 ≤ r by unfold r; omega) (w:=1) (by rw [Nat.mul_one]; omega) rfl
  have odd : 3^r%4 = 3 := by
    rw [show r=2*(9*n+6)+1 by unfold r; omega,Nat.pow_succ,Nat.pow_mul,
      Nat.mul_mod,Nat.pow_mod,show 3^2%4=1 from rfl,Nat.one_pow]
  exact ⟨mem,g.1,runner_finish (r:=r) g.2 odd⟩

end Collatz.FirstHeights

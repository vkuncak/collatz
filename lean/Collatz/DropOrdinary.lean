import Collatz.DropTable
import Collatz.StepCounts

/-!
# Reading the same search on the ordinary clock

A shortcut step takes one ordinary step if its input is even
and two if odd. So $t$ shortcut steps expand to $t+h$
ordinary steps (`DropScan.expanded`). An unfinished odd
step rises to $3y+1$ and cannot give a first drop.
This explains the exact conversion for drops
(`DropScan.first_expands`).

At any drop $3^h<2^t$. For $t\le447$ this gives
$h\le282$. Thus the ordinary deadline is at most
$447+282=729$. Our witness takes all 729 ordinary
steps, the glide recorded by
[Roosendaal](related-work.html#lit-computation).

At a peak the intermediate step matters. The new ordinary
value $3y+1$ is twice the next shortcut value. So the
ordinary peak is at most $2H$. Our fastest final path
has 138 odd inputs and reaches $2H$ one ordinary step
before $H$, at $189+138-1=326$.
The common final path excludes an earlier occurrence
(`DropScan.Certified.ordinary_peak`).
-/

namespace Collatz.DropScan

variable {x t y D O N : Nat}

def expanded (x t : Nat) := t + oddCount t x

theorem expanded_mono {i j : Nat} (l : i ≤ j) : expanded x i ≤ expanded x j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold expanded
  rw [oddCount_add];omega

theorem ordinary_point (x n : Nat) :
    ∃ j, (expanded x j = n ∧ walk j x = orbit ordinary n x) ∨
      (expanded x j + 1 = n ∧ walk j x % 2 = 1 ∧
        3*walk j x+1 = orbit ordinary n x) := by
  induction n with
  | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨j,⟨a,b⟩|⟨a,g,b⟩⟩ := ih
    · by_cases h : walk j x%2 = 0
      · have e : expanded x (j+1) = n+1 := by
          unfold expanded at *
          rw [oddCount_add,show oddCount 1 (walk j x)=0 by rw [oddCount,h];rfl]
          omega
        exact ⟨j+1,Or.inl ⟨e,by rw [← e];exact (StepCounts.expand _ _).symm⟩⟩
      refine ⟨j,Or.inr ⟨by omega,by omega,?_⟩⟩
      rw [orbit_succ,← b,ordinary,ite_eq_right h]
    · have e : expanded x (j+1) = n+1 := by
        unfold expanded at *
        rw [oddCount_add,show oddCount 1 (walk j x)=1 by rw [oddCount,g];rfl]
        omega
      exact ⟨j+1,Or.inl ⟨e,by rw [← e];exact (StepCounts.expand _ _).symm⟩⟩

theorem first_expands (prior : ∀ i, i < t → x ≤ walk i x) (n : Nat)
    (l : n < expanded x t) : x ≤ orbit ordinary n x := by
  obtain ⟨j,g⟩ := ordinary_point x n
  have w : j < t := Nat.lt_of_not_ge fun f => by
    have u := expanded_mono (x:=x) f
    rcases g with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have := prior j w
  rcases g with ⟨_,e⟩|⟨_,_,e⟩ <;> omega

def OrdinaryDeadline (N D : Nat) : Prop :=
  ∀ x, 1 < x → x ≤ N → ∃ j ≤ D, orbit ordinary j x < x

theorem Deadline.ordinary (h : Deadline N D) (cap : 2^D ≤ 3^(O+1)) :
    OrdinaryDeadline N (D+O) := by
  intro x a l
  obtain ⟨j,b,u⟩ := h x a l
  have f := Nat.lt_of_lt_of_le (WordComparison.drops u)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) b) cap)
  have g : oddCount j x < O+1 :=
    Nat.lt_of_not_ge fun r => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) r) f
  exact ⟨j+oddCount j x,by omega,by rw [StepCounts.expand];exact u⟩

set_option maxRecDepth 5000 in
theorem ordinary_last32 :
    orbit ordinary 729 2788008987 = 2710690535 ∧
    ∀ n, n < 729 → 2788008987 ≤ orbit ordinary n 2788008987 := by
  have e : expanded 2788008987 447 = 729 := by decide +kernel
  rw [← e]
  exact ⟨(StepCounts.expand _ _).trans last32.1,first_expands last32.2⟩

set_option exponentiation.threshold 512 in
theorem Certified.glide (h : Certified goal32 (2^32)) (D : Nat) :
    OrdinaryDeadline (2^32) D ↔ 729 ≤ D := by
  constructor
  · intro g
    obtain ⟨j,b,u⟩ := g 2788008987 (by decide) (by decide)
    have := Nat.le_of_not_gt fun r => Nat.not_lt_of_ge (ordinary_last32.2 j r) u
    omega
  intro g x a l
  obtain ⟨j,b,u⟩ := h.deadline.ordinary (O:=282) (by decide) x a l
  exact ⟨j,Nat.le_trans b g,u⟩

set_option maxRecDepth 3000 in
theorem ordinary_witness32 :
    orbit ordinary 326 4015548263 = 7125885122794452160 ∧
    oddCount 189 4015548263 = 138 := by decide +kernel

theorem Certified.ordinary_peak (h : Certified goal32 (2^32)) (size : x ≤ 2^32) (n : Nat) :
    orbit ordinary n x ≤ 7125885122794452160 ∧
    (orbit ordinary n x = 7125885122794452160 → 326 ≤ n) := by
  have bound (j : Nat) : walk j x ≤ 3562942561397226080 := by
    have a := h.all_time (by decide) (by decide) size j
    rcases a with a|⟨a,_⟩
    · exact Nat.le_of_lt a
    · exact Nat.le_of_eq a
  obtain ⟨j,⟨_,e⟩|⟨a,g,e⟩⟩ := ordinary_point x n
  · have := bound j; omega
  have f : 2*walk (j+1) x = orbit ordinary n x := by
    rw [show walk (j+1) x = T (walk j x) from orbit_succ T _ _]
    unfold T
    split <;> omega
  refine ⟨by have := bound (j+1);omega, fun w => ?_⟩
  obtain ⟨s,m,r⟩ := (h.gate (t:=j+1) size).mp (by omega)
  have k : j+1+oddCount (j+1) x = n+1 := by
    unfold expanded at a
    rw [oddCount_add,show oddCount 1 (walk j x)=1 by rw [oddCount,g];rfl]
    omega
  rw [← r,oddCount_add,m,ordinary_witness32.2] at k
  omega

end Collatz.DropScan

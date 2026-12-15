import Collatz.InverseReal

/-!
# Comparing with the reference path

A reference path from $x$ to $y=T^t x$ has $h$ odd
inputs. Compare its score with $R_j(y)$ for $j\le h$.
If it scores at least as much, call it safe for this
test (`Competitor.Safe`). Otherwise a rival using at most
$j$ odd steps has **strictly fewer** steps. When $t<75235$
its multiplier $3^a/2^s$ is strictly larger, where $a$
and $s$ are the rival's counts (`Competitor.detected`).

The comparison uses the [pair of powers](Chapter48.html)
at the differences $h-a,t-s$. At a positive difference
of less than 75235 steps the scores cannot tie, because
75235 and 47468 are coprime. The distinction matters.
At difference $(47468,75235)$ the scores tie but the
corresponding powers are unequal.

With $j=h$ we recover **exactly** the old best multiplier
test (`Multiplier.passes`, `Competitor.full`). This test
allows ties. It need not identify the smallest start in
case of a tie.

Why does failing a score test save a convergence check?
If $x\ge2^{16}$ and $t\le447$, the [power gap](results.html#r-drop-through-447)
ensures that the least start reaching $y$ by $t$ cannot
lose (`Multiplier.least_wins`). Hence some positive $v<x$
also reaches $y$ by $t$ (`Competitor.smaller`). The start
supplied by the maximum and the least one need not coincide.
-/

namespace Collatz.Competitor

open FirstRows DropScan Multiplier WordGrowth

variable {x y s t j k h a v : Nat}

theorem compare (bound : t < 75235) (l : s ≤ t) (u : a ≤ h) :
    3^h*2^s < 3^a*2^t ↔ 75235*h+47468*s < 75235*a+47468*t := by
  have d : 3^h*2^s=3^a*2^s*3^(h-a) := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le u]
  have e : 3^a*2^t=3^a*2^s*2^(t-s) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l]
  have p : 0<3^a*2^s := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  rw [d,e,Nat.mul_lt_mul_left p]
  by_cases z : s=t
  · rw [z,Nat.sub_self,Nat.pow_zero]
    have r : 0<3^(h-a) := Nat.pow_pos (by decide)
    omega
  have long : t ≤ 125742 := by omega
  have pos : 0 < t-s := by omega
  have w : 75235*(h-a) ≠ 47468*(t-s) := by
    intro g
    have d : 75235 ∣ 47468*(t-s) := ⟨h-a,g.symm⟩
    have w := (show Nat.Coprime 75235 47468 by decide).dvd_of_dvd_mul_left d
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd pos w) (Nat.sub_le t s)) bound
  have r : 0 < 3^(h-a) := Nat.pow_pos (by decide)
  rcases local_pair (h:=h-a) (t:=t-s) pos (Nat.le_trans (Nat.sub_le t s) long) with q|q
  · clear w
    omega
  have h := Nat.lt_of_le_of_ne q.1 w
  clear w
  omega

def Safe (j t x : Nat) := reward j (walk t x)+47468*t ≤ 75235*oddCount t x

theorem detected (bound : t < 75235) (size : j ≤ oddCount t x) :
    ¬Safe j t x ↔ ∃ v s, s < t ∧ oddCount s v ≤ j ∧ walk s v=walk t x ∧
      3^oddCount t x*2^s < 3^oddCount s v*2^t := by
  unfold Safe
  constructor
  · intro h
    obtain ⟨v,s,e,l,r⟩ := realizes j (walk t x)
    have u : s < t := by omega
    exact ⟨v,s,u,l,e,(compare bound (by omega) (by omega)).mpr (by omega)⟩
  rintro ⟨v,s,u,l,e,g⟩
  have h := (compare bound (by omega) (Nat.le_trans l size)).mp g
  have d := dominates l
  rw [e] at d
  omega

theorem full (x : Nat) (bound : t < 75235) :
    Safe (oddCount t x) t x ↔ passes x t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro a
    obtain ⟨v,s,l,u,e,g⟩ := (strict_iff ..).mpr a
    have w := (compare bound l u).mp g
    exact (detected bound (Nat.le_refl _)).mpr ⟨v,s,by omega,u,e,g⟩ h
  intro p
  apply Classical.byContradiction
  intro a
  obtain ⟨v,s,l,u,e,g⟩ := (detected bound (Nat.le_refl _)).mp a
  exact (strict_iff ..).mp ⟨v,s,by omega,u,e,g⟩ p

theorem smaller (big : 2^16 ≤ x) (time : t ≤ 447) (cap : j ≤ oddCount t x)
    (fail : ¬Safe j t x) :
    ∃ v s, 0 < v ∧ v < x ∧ s ≤ t ∧ walk s v=walk t x := by
  obtain ⟨v,s,l,u,e,g⟩ := (detected (by omega) cap).mp fail
  have loss : Loss x t := ⟨v,s,by omega,by omega,e,.inl g⟩
  obtain ⟨z,f⟩ := least_by_exists t (walk t x)
  have m := f.2 x t (Nat.le_refl _) rfl
  have lt : z < x := by
    apply Classical.byContradiction
    intro a
    rw [show z=x by omega] at f
    exact least_wins (C:=400) (fun _ _ a b => through447 _ _ a (by omega)) (by omega) f loss
  obtain ⟨i,r,d⟩ := f.1
  have pos : 0 < z := by
    apply Classical.byContradiction
    intro a
    have z0 (i : Nat) : walk i 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact ih
    rw [show z=0 by omega,z0] at d
    have := walk_pos (show 0<x by omega) t
    omega
  exact ⟨z,i,pos,lt,r,d⟩

end Collatz.Competitor

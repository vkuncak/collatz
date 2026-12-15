import Collatz.SingleVisit

/-!
# Why a missed record must start on the last row

Write $2^k\le N<2^{k+1}$. At time $k+2$ a row with
two or more falls cannot beat the old peak $3^k-1$.
Indeed its shifted height is at most
$3^k(N+3)/2^{k+2}$, by charging two falls and using
$x\le N-1$. The same reasoning works at later dates
$t$ whenever a previous height $z$ satisfies
$$
                3^{t-2}(N+3)\le 2^t(z+1).
$$
This is the only information we need from the past
(`Multiplier.TwoFallCeiling`).

Consequently a new record must have **one** fall.
If it starts at $x<N-1$, charging that fall gives
$$
              2^t(y+1)\le 3^{t-1}(x+2)\le 3^{t-1}N .
$$
So the path itself predicts the record. Only $N-1$
can supply a missed record (`Multiplier.MissedPeak`).
In that case the shifted lower bound on the last row
gives the two-fall ceiling for the next date too,
as soon as $N\ge3$. We can repeat this comparison.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {k N t v y L : Nat}

def MissedPeak (N t : Nat) :=
  ∃ y, TableRecord N t y ∧ ¬Predicted N t y

def TwoFallCeiling (N t : Nat) :=
  ∃ z ∈ seen T N (t-1), 3^(t-2)*(N+3)≤2^t*(z+1)

theorem first_ceiling (l : 2^k≤N) (h : N<2^(k+1)) :
    TwoFallCeiling N (k+2) := by
  have e := (first_incomplete l h).1
  have b := (complete_peak l).1
  obtain ⟨x,i,u,p,q⟩ := all_seen.mp b
  refine ⟨climbPeak N k,all_seen.mpr ⟨x,i,u,by omega,q⟩,?_⟩
  rw [e,Nat.sub_add_cancel (Nat.pow_pos (by decide)),Nat.add_sub_cancel,
    Nat.mul_comm (2^(k+2))]
  apply Nat.mul_le_mul_left
  have := Nat.two_pow_pos k
  rw [Nat.pow_succ] at h
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

theorem next_ceiling (n : 3≤N) (p : falls t (N-1)=1) :
    TwoFallCeiling N (t+1) := by
  refine ⟨walk t (N-1),all_seen.mpr ⟨_,t,by omega,by omega,rfl⟩,?_⟩
  have a := shifted_lower t (N-1)
  have := split_count t (N-1)
  rw [show oddCount t (N-1)=t-1 by omega,Nat.sub_add_cancel (by omega)] at a
  have b := Nat.mul_le_mul_left (3^(t-1)) (show N+3≤2*N by omega)
  rw [Nat.mul_left_comm] at b
  rw [show t+1-2=t-1 by omega,Nat.pow_succ',Nat.mul_assoc]
  omega

theorem edge_fall (d : k+2≤t) (h : N<2^(k+1)) (c : TwoFallCeiling N t)
    (p : TableRecord N t (walk t v)) (b : v<N) : falls t v=1 := by
  have pos := compulsory (Nat.lt_trans b h) (show k+1<t by omega)
  by_cases q : 2≤falls t v
  · obtain ⟨z,u,l⟩ := c
    have e := p.2.2 _ (show t-1<t by omega) z u
    have g := charged_upper q
    have j := Nat.mul_le_mul_left (3^(t-2)) (show v+2^2≤N+3 by omega)
    have := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ e) (Nat.two_pow_pos t)
    exact (Nat.not_lt_of_ge (Nat.le_trans g (Nat.le_trans j l)) this).elim
  omega

theorem edge_visit (d : k+2≤t) (h : N<2^(k+1)) (c : TwoFallCeiling N t)
    (p : TableRecord N t y) (u : ¬Predicted N t y) :
    walk t (N-1)=y ∧ falls t (N-1)=1 := by
  obtain ⟨v,s,l,r,e⟩ := all_seen.mp p.1
  have eq : s=t := Nat.le_antisymm r (Nat.le_of_not_gt fun z =>
    Nat.lt_irrefl _ (p.2.2 s z y (all_seen.mpr ⟨v,s,l,Nat.le_refl _,e⟩)))
  subst s
  change walk t v=y at e
  subst y
  have a := edge_fall d h c p l
  have last : N-1=v := by
    by_cases w : v+2≤N
    · have g := charged_upper (b:=1) (Nat.le_of_eq a.symm)
      have r := profile_ge v t
      have := split_count t v
      rw [show oddCount t v=t-1 by omega] at r
      have j := Nat.mul_le_mul (show v+2^1≤N by omega) r
      rw [Nat.mul_comm (v+2^1)] at j
      have := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (walk t v)) (Nat.two_pow_pos t)
      exact (u (Nat.lt_of_lt_of_le this (Nat.le_trans g j))).elim
    omega
  rw [last]
  exact ⟨rfl,a⟩

def MissedRun (N t L : Nat) := ∀ j≤L, MissedPeak N (t+j)

theorem run_edge (l : 2^k≤N) (h : N<2^(k+1)) (n : 3≤N)
    (p : MissedRun N (k+2) L) :
    falls (k+2+L) (N-1)=1 ∧ TableRecord N (k+2+L) (walk (k+2+L) (N-1)) := by
  induction L with
  | zero =>
    obtain ⟨y,r,u⟩ := p 0 (Nat.le_refl _)
    obtain ⟨e,f⟩ := edge_visit (Nat.le_refl _) h (first_ceiling l h) r u
    subst y
    exact ⟨f,r⟩
  | succ L ih =>
    have q := ih (fun j b => p j (by omega))
    obtain ⟨y,r,u⟩ := p (L+1) (Nat.le_refl _)
    obtain ⟨e,f⟩ := edge_visit (by omega) h (next_ceiling n q.1) r u
    subst y
    exact ⟨f,r⟩

/-!
# Recognizing a record without searching the rest of the column

Conversely, once every row must have a fall, a single
fall on the final row guarantees a unique column winner
(`WordGrowth.one_leader`). It remains only to compare
its height with the previous running maximum.
-/

theorem edge_record (l : 2^k≤N) (h : N<2^(k+1)) (d : k+2≤t)
    (p : falls t (N-1)=1) (e : ∀ z ∈ seen T N (t-1), z<walk t (N-1)) :
    TableRecord N t (walk t (N-1)) := by
  have := Nat.two_pow_pos k
  refine ⟨all_seen.mpr ⟨N-1,_,by omega,Nat.le_refl _,rfl⟩,?_,?_⟩
  · intro z c
    obtain ⟨v,s,b,i,rfl⟩ := all_seen.mp c
    by_cases j : s<t
    · exact Nat.le_of_lt (e _ (all_seen.mpr ⟨v,s,b,by omega,rfl⟩))
    have : s=t := by omega
    subst s
    by_cases q : v=N-1
    · subst v;exact Nat.le_refl _
    exact Nat.le_of_lt (one_leader (show k+1<t by omega) (by omega) (by omega) p)
  intro i u z j
  obtain ⟨v,s,b,g,r⟩ := all_seen.mp j
  exact e z (all_seen.mpr ⟨v,s,b,by omega,r⟩)

end Collatz.Multiplier

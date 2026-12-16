import Collatz.StreamCompile
import Collatz.WinningColumn

/-!
# Chapter overview

How much can the more powerful [meeting
test](Chapter88.html) save? There are two costs.
Describing a test can be cheap while listing every
survivor is expensive. To study the second cost we
first look at a complete period of the test. We will
allow a rival **arbitrarily many** extra rises, always
using the corresponding period to measure proportions.

We count parity words (`Multiplier.Live`) with the same
weights as in [Chapter 19](Chapter19.html). At each word
we average over the necessary extra ternary digits.
There is a conservation rule when a new rival replaces
a winner. It gives a quantitative lower bound even
after arbitrarily many such replacements (`Credit.backup`).
-/

/-!
# A winner for the leftover allowance

Take a path that already wins at date $d$. It has $h$
rises. Give rivals as many as $h+R$ rises, with no time
restriction. If a new rival wins, replace it by an
ordinary winner using no more steps or rises. That
path still beats the original one. Its time must now
be $d+i$ with $i>0$, and it must have $h+j$ rises
with $j>0$. It reaches the same height. It also has
$2^i<3^j$, by the strict gain in multiplier.

Repeat with allowance $R-j$. At the end we have some
winner with the **same absolute rise budget** as at the
start of the procedure. This termination argument is
on a finite allowance and says nothing about termination
of a Collatz orbit.
-/

namespace Collatz.Credit

open Multiplier

variable {d r x y s v i j : Nat}

theorem zero_budget (d x : Nat) : byRises d 0 x ↔ Loss x d := by
  rw [← clocks (show Matched 0 0 by decide),loss_iff_deadline]
  rfl

theorem restrict (p : ¬byRises d r x) (b : i≤d) (q : j≤r) : ¬byRises i j x := by
  rintro ⟨v,s,a,e,w⟩
  have step := w.extend e (d-i)
  have m := (orbit_add T s (d-i) v).trans ((congrArg (walk (d-i)) e).trans
    (orbit_add T i (d-i) x).symm)
  rw [Nat.add_sub_of_le b] at m step
  refine p ⟨v,_,?_,m,step⟩
  have z := oddCount_add i (d-i) x
  rw [Nat.add_sub_of_le b] at z
  rw [oddCount_add,e,z]
  omega

theorem ordinary (p : ¬byRises d r x) : ¬Loss x d :=
  fun a => restrict p (Nat.le_refl _) (Nat.zero_le _) ((zero_budget ..).mpr a)

theorem improved (p : ¬Loss x d) (l : byRises d r x) :
    ∃ v s, walk s v=walk d x ∧ Wins v s x d ∧ ¬Loss v s ∧
      oddCount d x<oddCount s v ∧ oddCount s v≤oddCount d x+r ∧ d<s := by
  obtain ⟨y,t,b,e,w⟩ := l
  obtain ⟨v,s,_,a,m,h,f⟩ := choose_path y t
  have g : Wins v s x d := by
    rcases h with ⟨rfl,rfl⟩|u
    · exact w
    exact u.trans w
  have q : d<s := Nat.lt_of_not_ge fun z => p ((loss_iff_deadline ..).mpr
    ⟨v,s,z,m.trans e,g⟩)
  exact ⟨v,s,m.trans e,g,f,later_rises q f (m.trans e).symm,Nat.le_trans a b,q⟩

theorem backup (p : ¬Loss x d) (r : Nat) :
    ∃ v s, walk s v=walk d x ∧ (v=x ∧ s=d ∨ Wins v s x d) ∧
    d≤s ∧ oddCount d x≤oddCount s v ∧ oddCount s v≤oddCount d x+r ∧
    ¬byRises s (oddCount d x+r-oddCount s v) v := by
  induction r using Nat.strongRecOn generalizing x d with
  | ind r ih =>
    by_cases l : byRises d r x
    · obtain ⟨v,s,e,w,f,a,b,q⟩ := improved p l
      obtain ⟨u,t,m,g,i,j,k,h⟩ := ih (oddCount d x+r-oddCount s v) (by omega) f
      refine ⟨u,t,m.trans e,Or.inr ?_,by omega,by omega,by omega,?_⟩
      · rcases g with ⟨rfl,rfl⟩|g
        · exact w
        exact g.trans w
      rwa [Nat.add_sub_of_le b] at h
    exact ⟨x,d,rfl,Or.inl ⟨rfl,rfl⟩,Nat.le_refl _,Nat.le_refl _,by omega,
      by simpa using l⟩

end Collatz.Credit

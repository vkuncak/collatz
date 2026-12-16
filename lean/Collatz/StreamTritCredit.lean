import Collatz.StreamAllowance

/-!
# A period for every allowance

Take $r=\lfloor(c+1)\log_3 2\rfloor$. The integer
computation (`Survival.top`) avoids rounding. Its two
inequalities give `Credit.Matched`. Sometimes a smaller $r$
works too. For example $c=3$ and $c=4$ both allow $r=2$.
Similarly $c=4$ and $c=5$ both allow $r=3$. All three
deadlines therefore define exactly the same test.

Changing $x$ by $2^d 3^r$ adds $3^{h+r}$ to the height
at $d$. An arrival at $s$ with $a\le h+r$ rises can be
translated by changing its start by $2^s3^{h+r-a}$.
This also works backwards. Equal multipliers mean equal
increments, so even the tie rule is preserved.
-/

namespace Collatz.Credit

open Multiplier

instance (c r : Nat) : Decidable (Matched c r) := by unfold Matched;infer_instance

def trits (c : Nat) := Survival.top (c+1)

def stride (d r : Nat) := 2^d*3^r

def shift (d r x s v : Nat) := 2^s*3^(oddCount d x+r-oddCount s v)

variable {d c r x v s : Nat}

theorem standard (c : Nat) : Matched c (trits c) := by
  have ⟨l,g⟩ := Survival.top_spec (Nat.succ_pos c)
  rw [Nat.pow_succ 2,Nat.pow_succ 3] at g
  exact ⟨by change 2^c<2*3^Survival.top c.succ;omega,l⟩

theorem by_trits (d c x : Nat) : byTime d c x ↔ byRises d (trits c) x :=
  clocks (standard c) d x

theorem three_four_five (d x : Nat) :
    (byTime d 3 x ↔ byTime d 4 x) ∧ (byTime d 4 x ↔ byTime d 5 x) := by
  have a := clocks (show Matched 3 2 from by decide +kernel) d x
  have b := clocks (show Matched 4 2 from by decide +kernel) d x
  have u := clocks (show Matched 4 3 from by decide +kernel) d x
  have v := clocks (show Matched 5 3 from by decide +kernel) d x
  exact ⟨a.trans b.symm,u.trans v.symm⟩

theorem move_target (x d r : Nat) :
    walk d (x+stride d r)=walk d x+3^(oddCount d x+r) ∧
      oddCount d (x+stride d r)=oddCount d x := by
  rw [Nat.pow_add]
  exact walk_lift ..

theorem shift_tie (p : oddCount s v≤oddCount d x+r)
    (e : 3^oddCount d x*2^s=3^oddCount s v*2^d) :
    shift d r x s v=stride d r := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=oddCount s v) (by decide : 0<3))
  rw [shift,stride,Nat.mul_comm (2^s),← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le p,
      Nat.pow_add,Nat.mul_right_comm (3^oddCount d x),e,Nat.mul_assoc]

theorem translate (p : oddCount s v≤oddCount d x+r) :
    Wins (v+shift d r x s v) s (x+stride d r) d ↔ Wins v s x d := by
  have e : oddCount s (v+shift d r x s v)=oddCount s v := (walk_lift s v _).2
  rw [Wins,Wins,e,(move_target ..).2,Prefer,Prefer]
  by_cases q : 3^oddCount d x*2^s=3^oddCount s v*2^d
  · rw [shift_tie p q];omega
  omega

theorem rise_period (d r x : Nat) : byRises d r (x+stride d r) ↔ byRises d r x := by
  obtain ⟨a,b⟩ := move_target x d r
  constructor
  · rintro ⟨v,s,p,e,w⟩
    rw [a] at e
    rw [b] at p
    obtain ⟨u,z,m,t⟩ := rival_down p e
    have q : oddCount s u≤oddCount d x+r := t.symm ▸ p
    have h : v=u+shift d r x s u := by rw [shift,t];exact z
    rw [h,translate q] at w
    exact ⟨u,s,q,m,w⟩
  rintro ⟨v,s,p,e,w⟩
  obtain ⟨f,g⟩ := rival_lift p e
  exact ⟨_,s,by rw [b,g];exact p,f.trans a.symm,(translate p).mpr w⟩

theorem period (l : Matched c r) (d x : Nat) :
    byTime d c (x+stride d r) ↔ byTime d c x := by
  rw [clocks l,clocks l,rise_period]

theorem copies (l : Matched c r) (d x u : Nat) :
    byTime d c (x+stride d r*u) ↔ byTime d c x := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.mul_succ,← Nat.add_assoc,period l,ih]

end Collatz.Credit

import Collatz.AgreementLimit
import Collatz.RationalDigits

/-!
# Which cases can survive two jumps?

Suppose that the rival uses $r$ extra rises and $f$ extra falls,
with $f\le7$. Write $d=r+f$. The initial $d$ steps from the rival
contain $r+s$ rises and $f-s$ falls (`Spread.VisitPair.cut`).
Since the rival is smaller, $d\ge14$. The last ten steps of this
piece contain at least $s+3$ rises. By the [digit rule](results.html#r-rational-digits)
the last ten parity choices determine the final $s+3$ digits. This
is enough to recover the offset $a$ because $x$ is known modulo 27.

Use the input $w$ modulo $2^{10}$, so we need just 1024 rows.
After excluding impossible states, any row outside the following
two has a bound of at most two falls.

| $w$ | Last ten steps | $s$ | $a$ | Rises in these ten steps |
| --- | --- | --- | --- | --- |
| 807 | $1110110011$ | 4 | 42 | 7 |
| 815 | $1111010100$ | 3 | 22 | 6 |

Each exception has exactly $s+3$ rises. Thus $f$ must be seven,
all preceding steps in the initial piece are rises, and the
remaining bound is three falls.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces Padded

def byTwo (q : State) : Bool :=
  limits.any (fun row => decide (row.1=q ∧ row.2≤2))

def checkTen (w s : Nat) : Bool :=
  if s+3≤oddCount 10 w then
    let a := (walk 10 w + 2^s + 6*3^s) % (27*3^s)
    let q : State := ⟨s,a⟩
    if q.Valid then
      decide (q ∈ blocked) || byTwo q ||
        decide ((w=807 ∧ s=4 ∧ a=42) ∨ (w=815 ∧ s=3 ∧ a=22))
    else true
  else true

set_option maxRecDepth 16384 in
theorem ten_checked : ∀ w : Fin 1024, ∀ i : Fin 7, checkTen w.val (i.val+1)=true := by
  decide +kernel

/-- A parity word fixes the last $k$ digits as soon as it contains $k$ rises. -/
theorem fixed_suffix {n w k : Nat} (h : k≤oddCount n w) (u : Nat) :
    RationalDigits.digits k (walk n (w+2^n*u)) = RationalDigits.digits k (walk n w) := by
  rw [(walk_lift n w u).1, RationalDigits.digits_add_iff]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 3 h) (Nat.dvd_mul_right _ _)

theorem ten_cases {x t w u s a : Nat} (p : Spaced t x) (mem : InS x)
    (sw : w<1024) (ps : 0<s) (h : s+3≤oddCount 10 (w+1024*u))
    (m : State.Fits ⟨s,a⟩ t x (walk 10 (w+1024*u))) :
    within ⟨s,a⟩ 2 ∨ (w=807 ∧ s=4 ∧ a=42) ∨ (w=815 ∧ s=3 ∧ a=22) := by
  have v := State.valid p m
  have live : (⟨s,a⟩ : State) ∉ blocked := fun bad => State.reject blocked_closed bad p m
  have high : s+3≤oddCount 10 w := (walk_lift 10 w u).2 ▸ h
  have eq : walk 10 (w+2^10*u)+2^s=3^s*(x+1)+a := m.2.2
  have val := offset_mod mem v eq
  have md := (RationalDigits.digits_iff _ _ _).mp (fixed_suffix high u)
  rw [Nat.pow_add,Nat.mul_comm (3^s) (3^3),show 3^3=27 by decide] at md
  have suff : (walk 10 w + 2^s + 6*3^s) % (27*3^s)=a := by
    rw [Nat.add_assoc,Nat.add_mod,← md,← Nat.add_mod,← Nat.add_assoc]
    exact val
  have lim : s≤7 := by have := split_count 10 w; omega
  have tab : checkTen w s=true := by
    have row := ten_checked ⟨w,sw⟩ ⟨s-1,by omega⟩
    change checkTen w (s-1+1)=true at row
    rwa [Nat.sub_add_cancel ps] at row
  simp only [checkTen,high,↓reduceIte,suff,v,live,decide_false,Bool.false_or,
    Bool.or_eq_true,decide_eq_true_eq] at tab
  refine tab.imp_left ?_
  intro test
  obtain ⟨⟨q,c⟩,hs,hc⟩ := List.any_eq_true.mp test
  obtain ⟨rfl,lo⟩ := (of_decide_eq_true hc : q=⟨s,a⟩ ∧ c≤2)
  exact ⟨c,hs,lo⟩

end Collatz.Spread

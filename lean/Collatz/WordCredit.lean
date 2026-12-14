import Collatz.ResidueProduct

/-!
# A score that keeps roots apart

The inverse tree may allow different words at the same root.
For a lower bound we want a family in which this cannot happen.
Treat an odd step as earning one point and an even step as
spending two. The score must stay nonnegative, starting from
$s$ points (`ResidueProduct.Credit`). For instance, $110$ and
$1110$ are allowed from zero, while $101$ is not.

Write $t$ for the length, $h$ for the number of odd steps and
$C$ for the correction in $2^t y=3^h x+C$ (`ResidueProduct.C`).
We will bound $C+2^t$ between $3^h$ and $5\cdot3^h$ from a
zero score. The extra $2^t$ makes it easy to handle **both**
initial letters. A fall doubles the expression. A rise also
adds the power of three from the remaining word.
-/

namespace Collatz.ResidueProduct

def Credit : Nat → Word → Prop
  | _, [] => True
  | s, true::w => Credit (s+1) w
  | s, false::w => 2 ≤ s ∧ Credit (s-2) w

def allowance : Nat → Nat
  | 0 => 5
  | 1 => 7
  | s+2 => 2 * allowance s

theorem allowance_step (s : Nat) :
    1 + 2 * allowance (s+1) ≤ 3 * allowance s := by
  match s with
  | 0 | 1 => decide
  | s+2 =>
    have := allowance_step s
    change 1 + 2 * (2 * allowance (s+1)) ≤ 3 * (2 * allowance s)
    omega

theorem allowance_min (s : Nat) : 5 ≤ allowance s := by
  match s with
  | 0 | 1 => decide
  | s+2 =>
    rw [allowance]
    have := allowance_min s
    omega

theorem ones_rise (w : Word) : ones (true::w) = ones w + 1 := by
  simp [ones]

theorem ones_fall (w : Word) : ones (false::w) = ones w := by
  simp [ones]

theorem Credit.length {s : Nat} {w : Word} (h : Credit s w) :
    2*w.length ≤ 3*ones w+s := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [Credit] at h
      rw [List.length_cons,ones_fall]
      have := ih h.2
      omega
    rw [Credit] at h
    rw [List.length_cons,ones_rise]
    have := ih h
    omega

theorem Credit.correction {s : Nat} {w : Word} (h : Credit s w) :
    3^ones w ≤ C w + 2^w.length ∧ C w + 2^w.length < allowance s * 3^ones w := by
  induction w generalizing s with
  | nil =>
    have p := allowance_min s
    simp [C,ones]
    omega
  | cons b w ih =>
    cases b
    · rw [Credit] at h
      have := ih h.2
      have eq : allowance s=2*allowance (s-2) := by
        conv => lhs; rw [show s=s-2+2 by omega, allowance]
      simp only [C,Bool.false_eq_true,ite_false,Nat.zero_add,ones_fall,List.length_cons,
        Nat.pow_succ,eq,Nat.mul_assoc]
      omega
    rw [Credit] at h
    have := ih h
    have le := Nat.mul_le_mul_right (3^ones w) (allowance_step s)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at le
    simp only [C,ite_true,ones_rise,List.length_cons,Nat.pow_succ,
      ← Nat.mul_assoc]
    omega

/-!
## Exact separation

At fixed length and rise count the integer $C$ remembers
the whole word. Its parity gives the first letter. A root
only remembers $C$ modulo $3^h$. But our first two letters
are forced to be rises, so two competing values of $C$
also agree modulo four. The interval just proved has length
$4\cdot3^h$, leaving only one possible value.
-/

theorem C_inj {v w : Word} (l : v.length = w.length) (h : ones v = ones w)
    (e : C v = C w) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at l
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      have ev : (3^ones v)%2 = 1 := by rw [Nat.pow_mod]; simp
      have ew : (3^ones w)%2 = 1 := by rw [Nat.pow_mod]; simp
      cases a <;> cases b <;> simp only [C,Bool.false_eq_true,ite_false,ite_true,
        ones_fall,ones_rise,Nat.succ.injEq] at e h
      · exact congrArg (false :: ·) (ih l h (by omega))
      · omega
      · omega
      rw [h] at e
      exact congrArg (true :: ·) (ih l h (by omega))

theorem mod_dvd {x y M : Nat} (e : x%M=y%M) : M ∣ x-y := by
  refine ⟨x/M-y/M, ?_⟩
  rw [Nat.mul_sub]
  have := Nat.mod_add_div x M
  have := Nat.mod_add_div y M
  omega

theorem Credit.four {w : Word} (a : Credit 0 w) (l : 2 ≤ w.length) :
    C w % 4 = (5 * 3^(ones w - 2)) % 4 := by
  match w with
  | [] | [_] => simp at l
  | false::_::_ | true::false::_ => simp [Credit] at a
  | true::true::w =>
    simp only [C,ite_true,ones_rise,Nat.pow_succ]
    rw [show ones w + 1 + 1 - 2 = ones w by omega]
    omega

private theorem credit_le {v w : Word} (a : Credit 0 v) (b : Credit 0 w)
    (l : v.length = w.length) (h : ones v = ones w)
    (e : C v % 3^ones v = C w % 3^ones v) : C v ≤ C w := by
  by_cases long : 2 ≤ v.length
  · have d4 : 4 ∣ C v - C w := mod_dvd (by rw [a.four long,b.four (by omega),h])
    have dv := (Nat.Coprime.pow_right (ones v) (by decide : Nat.Coprime 4 3)).mul_dvd_of_dvd_of_dvd
      d4 (mod_dvd e)
    have hi := a.correction
    have lo := b.correction
    rw [← l,← h] at lo
    rw [allowance] at hi
    have := Nat.eq_zero_of_dvd_of_lt dv (by omega)
    omega
  match v,w with
  | [],[] | [true],[true] => exact Nat.le_refl _
  | _:: _::_,_ | _,_::_::_ | [],_::_ | _::_,[] => simp at l long <;> omega
  | [false],_ | _,[false] => simp [Credit] at *

theorem Credit.separate {v w : Word} (a : Credit 0 v) (b : Credit 0 w)
    (l : v.length = w.length) (h : ones v = ones w)
    (e : C v % 3^ones v = C w % 3^ones v) : v = w := by
  exact C_inj l h (Nat.le_antisymm (credit_le a b l h e)
    (credit_le b a l.symm h.symm (by rw [← h,e])))

end Collatz.ResidueProduct

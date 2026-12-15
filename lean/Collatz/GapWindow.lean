import Collatz.GapGraph

/-!
# From a machine trajectory to a graph walk

Set $a=b-3$. Removing the lowest $a$ bits and
reducing the resulting row modulo $2^{j+3}$ gives
the same result as reducing the full output modulo
$2^{a+j+3}$ and then dropping $a$ bits (`Gap.upper`).

Consequently $n$ unsigned steps in the desired band
(`Gap.Stays`) require a walk of $n$ edges from the
initial row (`Gap.path`). This is a one-way test.
We can rule out a machine run when no graph walk
of that length exists.
-/

namespace Collatz.Gap

open Digit Wrap

abbrev program (a j : Nat) := step (a+3+j+1)

def High (a j x : Nat) : Prop :=
  2^(a+3)≤x ∧ x<2^(a+3+j) ∧ bit (a+3) x=0

def Stays (a j n x : Nat) : Prop :=
  ∀ i≤n, High a j (orbit (program a j) i x)

variable {j a x y n : Nat}

theorem row_iff : High a j x ↔ active j (row a x)=true := by
  have p := Nat.two_pow_pos a
  rw [High,active_iff,Digit.bit,Nat.add_assoc a 3 j,Nat.pow_add 2 a 3,Nat.pow_add 2 a (3+j)]
  have v : x/(2^a*2^3)=row a x/8 := (Nat.div_div_eq_div_mul x _ _).symm
  rw [v,row,Nat.div_lt_iff_lt_mul p,Nat.mul_comm _ (2^a)]
  rw [Nat.mul_comm (2^a) (2^3),← Nat.le_div_iff_mul_le p]
  omega

theorem upper (a j x : Nat) :
    row a (program a j x) = row a (T x) % 2^(3+j) := by
  change T x%2^(a+3+j)/2^a=_
  rw [Nat.add_assoc,Nat.pow_add,Nat.mod_mul_right_div_self]
  rfl

theorem even_row (s : x<2^(a+3+j)) (par : x%2=0) :
    row a (program a j x)=row a x/2 := by
  rw [upper,half par]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_)
  rw [row,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,← Nat.pow_add,← Nat.add_assoc]
  exact s

theorem path (h : Stays a j n x) : live j n (row a x)=true := by
  induction n generalizing x with
  | zero => exact row_iff.mp (h 0 (by omega))
  | succ n ih =>
    have r : High a j x := h 0 (by omega)
    have d := ih (x:=program a j x) (fun i l => h (i+1) (by omega))
    apply View.extend (row_iff.mp r) d
    by_cases p : x%2=0
    · exact .inl (even_row r.2.1 p)
    rw [upper]
    rcases triple (a:=a) p with e|e
    · rw [e]
      exact .inr (.inl rfl)
    rw [e]
    exact .inr (.inr rfl)

end Collatz.Gap

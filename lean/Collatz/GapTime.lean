import Collatz.GapPhase
import Collatz.GapSolid

/-!
# The error must contain a large power of three

When eight further steps are available, both
current and next rows are in the table of pairs.
The step is odd. The actual shifted value and its
reference fraction wrap on exactly the same step.
Hence $2E'=3E$ (`Gap.distortion`).

If $m+7$ steps are possible, iteration gives
$2^mE_m=3^mE_0$. Coprimality gives $3^m\mid E_m$.
Since $E_m$ is a **positive integer** at most
$4L$, we get $3^m\le4L$ (`Gap.time_limit`).
Simply watching the error grow by $3/2$ would
give a weaker bound.
-/

namespace Collatz.Gap

open Digit Wrap

variable {a n x : Nat}

theorem absolute {A B C D : Nat} (h : 2*A+3*D=3*C+2*B) :
    2*((A-B)+(B-A))=3*((C-D)+(D-C)) := by omega

theorem distortion (ok : good=true) (h : Stays a 6 8 x) :
    2*error a (program a 6 x)=3*error a x := by
  have odd := forced ok (x:=x) (a:=a) fun j l => h j (by omega)
  have e : 2*(T x+1)=3*(x+1) := by unfold T; split <;> omega
  have old := cluster_spec (x:=x) (a:=a) fun i u => h i (by omega)
  have new := cluster_spec (x:=program a 6 x) (a:=a) fun i u => h (i+1) (by omega)
  have v : 0<2^a := Nat.two_pow_pos _
  have width : 2^(a+3+6)=512*2^a := by
    rw [Nat.add_assoc,Nat.pow_add,Nat.mul_comm]
  have t : T x < 2*(512*2^a) := by omega
  have c : program a 6 x=T x ∨ program a 6 x+512*2^a=T x := by
    change T x%2^(a+3+6)=T x ∨ T x%2^(a+3+6)+512*2^a=T x
    rw [width]
    by_cases r : T x<512*2^a
    · exact .inl (Nat.mod_eq_of_lt r)
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt r),Nat.mod_eq_of_lt (by omega)]
    omega
  refine absolute ?_
  rcases old with ⟨_,_,o⟩|⟨_,_,o⟩|⟨_,_,o⟩ <;>
    rcases new with ⟨_,_,q⟩|⟨_,_,q⟩|⟨_,_,q⟩ <;> rw [o,q] <;> omega

theorem exact_rate (ok : good=true) (h : Stays a 6 (n+7) x) :
    2^n*error a (orbit (program a 6) n x) = 3^n*error a x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have d := distortion ok (x:=x) (a:=a) fun i u => h i (by omega)
    have c := ih (x:=program a 6 x) fun i u => h (i+1) (by omega)
    rw [Nat.pow_succ',orbit,Nat.mul_assoc,c,Nat.mul_left_comm,d,
      ← Nat.mul_assoc,← Nat.pow_succ]

theorem time_limit (ok : good=true) (h : Stays a 6 (n+7) x) :
    3^n ≤ 4*2^(a+3) := by
  have c := exact_rate ok h
  have cop : Nat.Coprime (3^n) (2^n) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
  have dv := cop.dvd_of_dvd_mul_left (show 3^n ∣ 2^n * error a (orbit (program a 6) n x)
    from ⟨_,c⟩)
  have low := Nat.le_of_dvd (nonzero _ _) dv
  have up := small_dist (x:=orbit (program a 6) n x) (a:=a) (h.tail (Nat.le_refl _))
  rw [Nat.pow_add]
  omega

end Collatz.Gap

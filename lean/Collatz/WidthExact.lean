import Collatz.WidthSeven
import Collatz.TwoSided

/-!
# Turning the fraction into an exact climb

Let $c_i$ run around the seven corrections in
the same order (`Width.phase`). Choose an ordinary
$x$ with $2^N\mid601x+665$. At time $i\le N$ we
have
$$
       2^{N-i}\mid601T^i(x)+c_i.
$$
Indeed the congruence fixes the next parity while
precision remains. Each step divides the expression
by two and multiplies it by three on an odd step
(`Width.one_exact`).

The first $i$ steps include $i-\lfloor i/7\rfloor$
odd inputs (`Width.through`). Discarding the positive
additions gives the **exact** lower bound
$$
             (T^i(x))^7\ge(729/128)^i x^7
$$
(`Width.gain`). We have also determined every
bit in position $b<N-i$ of this iterate
(`Width.record`).
-/

namespace Collatz.Width

open Wrap ResidueProduct Digit

def phase (i : Nat) :=
  match i%7 with
  | 0 => 665
  | 1 => 697
  | 2 => 745
  | 3 => 817
  | 4 => 925
  | 5 => 1087
  | _ => 1330

variable {b i x n : Nat}

theorem phase_mem (i : Nat) : phase i∈costs seven := by
  rw [data.2]
  unfold phase
  split <;> decide

theorem phase_mod (i : Nat) : phase i=phase (i%7) := by
  unfold phase
  rw [Nat.mod_mod]

theorem update (i : Nat) :
    ((i%7=6 ∧ phase i%2=0 ∧ 2*phase (i+1)=phase i) ∨
     (i%7≠6 ∧ phase i%2=1 ∧ 2*phase (i+1)+601=3*phase i)) := by
  have t : ∀ k<7, (k=6 ∧ phase k%2=0 ∧ 2*phase (k+1)=phase k) ∨
      (k≠6 ∧ phase k%2=1 ∧ 2*phase (k+1)+601=3*phase k) := by decide +kernel
  have e : phase (i+1)=phase (i%7+1) := by
    rw [phase_mod (i+1),← Nat.mod_add_mod,← phase_mod]
  rw [e,phase_mod i]
  exact t _ (Nat.mod_lt _ (by decide))

theorem one_exact (e : 2∣601*x+phase i) :
    (i+1)/7+x%2=i/7+1 ∧
    2*(601*T x+phase (i+1))=3^(x%2)*(601*x+phase i) := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,show 601%2=1 by decide,Nat.one_mul] at e
  rcases update i with ⟨u,v,w⟩|⟨u,v,w⟩
  · have h : x%2=0 := by omega
    rw [T,h,ite_eq_left rfl,Nat.pow_zero]
    omega
  have h : x%2=1 := by omega
  rw [T,h,ite_eq_right (by decide),Nat.pow_one]
  omega

theorem through (h : 2^n∣601*x+665) (l : i≤n) :
    oddCount i x+i/7=i ∧ 2^(n-i)∣601*walk i x+phase i := by
  induction i with
  | zero => exact ⟨rfl,h⟩
  | succ i ih =>
    obtain ⟨v,a⟩ := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega,Nat.pow_succ'] at a
    have w : 2∣601*walk i x+phase i := Nat.dvd_trans (Nat.dvd_mul_right _ _) a
    obtain ⟨r,e⟩ := one_exact w
    constructor
    · rw [oddCount_add,oddCount,oddCount]
      omega
    rw [walk,orbit_succ]
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [e]
    exact Nat.dvd_mul_left_of_dvd a _

theorem record (h : 2^n∣601*x+665) (l : b+i<n) :
    bit b (walk i x) = digit 601 (phase i) b := by
  apply reads (by decide)
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : b+1≤n-i)) (through h (by omega)).2

theorem gain (h : 2^n∣601*x+665) (l : i≤n) :
    128^i*(walk i x)^7 ≥ 729^i*x^7 := by
  have a := (through h l).1
  have v := Nat.pow_le_pow_left (TwoSided.backward i x) 7
  have q : (729:Nat)^i ≤ (3^(oddCount i x))^7 := by
    rw [show (729:Nat)=3^6 by decide,← Nat.pow_mul,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul (a:=2),Nat.mul_comm i 7,Nat.pow_mul] at v
  exact Nat.le_trans (Nat.mul_le_mul_right _ q) v

end Collatz.Width

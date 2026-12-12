import Collatz.Branches

/-! # An explicit family of arbitrarily large relative jumps -/
namespace Collatz

def peak (n : Nat) : Nat := 3 * 2^(6*n+4) - 1

private theorem peak_add (n : Nat) : peak n + 1 = 3 * 2^(6*n+4) := by
  have : 0 < 2^(6*n+4) := Nat.pow_pos (by decide)
  unfold peak
  omega

theorem peak_formula (n : Nat) : peak n + 1 = 48 * 64^n := by
  rw [peak_add,Nat.pow_add,Nat.pow_mul,Nat.mul_comm _ (2^4),← Nat.mul_assoc]

theorem peak_mem (n : Nat) : InS (peak n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := peak_formula (n+1)
    have b := peak_formula n
    rw [Nat.pow_succ] at a
    unfold InS at *
    omega

private theorem mod_four (n : Nat) : 3^(6*n+4)*3%4 = 3 := by
  rw [Nat.pow_add,Nat.pow_mul]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem landing_peak (n : Nat) :
    gap (peak n) = 6*n+6 ∧ 4 * landing (peak n) + 1 = 3^(6*n+6) := by
  have b := landing_burst (peak_mem n) (6*n+2) 3 (by decide)
    (by rw [peak_add,Nat.mul_comm])
  refine ⟨b.1,?_⟩
  rw [b.2,show 6*n+6=6*n+4+2 by omega,Nat.pow_add 3 (6*n+4) 2]
  change 4*T (T (3^(6*n+4)*3-1))+1 = 3^(6*n+4)*3^2
  have h := mod_four n
  unfold T
  split <;> split <;> omega

private theorem growth (n : Nat) : (n+1)*64^n ≤ 729^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ 729]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 729 ih)
    rw [Nat.add_mul (n+1), Nat.one_mul, ← Nat.mul_assoc (n+1)]
    have a : 64^n ≤ (n+1)*64^n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

theorem landing_peak_large (n : Nat) : n * peak n < landing (peak n) := by
  have h := (landing_peak n).2
  rw [Nat.pow_add,Nat.pow_mul] at h
  have g := growth n
  change 4 * landing (peak n) + 1 = 729^n * 729 at h
  have e := congrArg (fun a => n*a) (peak_formula n)
  change n*(peak n+1) = n*(48*64^n) at e
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm n 48] at e
  rw [Nat.add_mul, Nat.one_mul] at g
  have pos : 0 < 64^n := Nat.pow_pos (by decide)
  omega

end Collatz

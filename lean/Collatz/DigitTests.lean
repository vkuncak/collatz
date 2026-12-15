import DigitScan
import Collatz.WrapDrop
import Collatz.WrapCut

/-!
# Why one residue class suffices

The auxiliary machine always stays below $2^{31}$ after
its first step. Suppose it starts below this threshold
with score zero. If the input is even the score becomes
negative at once. If the input ends in binary 01,
$3x+1$ is a multiple of four. This remains true on
subtracting a multiple of $2^{32}$. The first two
scores are then 2 and $-1$ (`Wrap.easy`).

The only remaining starts end in 11. A successful run
of `Wrap.tally` supplies the required test at every one
of them (`Wrap.tally_step`). This proves a successful test
at **all** lower-half inputs (`Wrap.scan_all`), assuming
the one Boolean computation succeeds.
-/

namespace Collatz.Wrap

theorem tally_step {x : UInt32} {n i : Nat} (yes : tally x n = true)
    (fit : x.toNat + 4*n ≤ 2^32) (small : i < n) :
    ∃ y : UInt32, y.toNat = x.toNat + 4*i ∧ audit y 0 720 = true := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [tally, Bool.and_eq_true] at yes
    cases i with
    | zero => exact ⟨x,rfl,yes.1⟩
    | succ i =>
      have eq : (x+4).toNat = x.toNat + 4 := by
        rw [UInt32.toNat_add]
        change (x.toNat + 4) % 2^32 = _
        omega
      obtain ⟨y,b,a⟩ := ih (i:=i) yes.2 (by omega) (by omega)
      exact ⟨y,by omega,a⟩

theorem add_score (x s : UInt32) (bound : s.toNat ≤ 104) :
    (s+5*(x%2)).toNat = s.toNat + 5*(x.toNat%2) := by
  rw [UInt32.toNat_add,UInt32.toNat_mul,UInt32.toNat_mod]
  change (s.toNat+(5*(x.toNat%2))%2^32)%2^32 = _
  omega

theorem easy {x : Nat} (lo : x < 2^31) (three : x%4≠3) (k : Nat) :
    ∃ y : UInt32, y.toNat = x ∧ audit y 0 (k+2) = true := by
  let y := UInt32.ofNat x
  have e : y.toNat = x := Nat.mod_eq_of_lt (by omega)
  refine ⟨y,e,?_⟩
  rw [audit]
  have p := add_score y 0 (by decide)
  change _ = 0+_ at p
  dsimp only
  by_cases even : x%2=0
  · rw [ite_eq_left (UInt32.le_iff_toNat_le.mpr (by change _ ≤ 3; omega))]
  have a : 0+5*(y%2) = (5:UInt32) := by
    rw [← UInt32.toNat_inj]
    change _ = 5
    omega
  rw [a]
  simp only [show ¬ (5:UInt32) ≤ 3 by decide,ite_false,show (5:UInt32) ≤ 107 by decide,
    decide_true,Bool.true_and,show (5:UInt32)-3=2 by decide]
  have b := add_score (step32 y) 2 (by decide)
  rw [step32_eq,e,step,T,ite_eq_right even] at b
  change _ = 2+5*((3*x+1)/2%2^31%2) at b
  have a : 2+5*(step32 y%2) ≤ (3:UInt32) :=
    UInt32.le_iff_toNat_le.mpr (by change _ ≤ 3;omega)
  rw [audit]
  simp only [a,ite_true]

theorem scan_all (yes : tally 3 (2^29) = true) {x : Nat} (lo : x < 2^31) :
    ∃ y : UInt32, y.toNat = x ∧ audit y 0 720 = true := by
  by_cases three : x % 4 = 3
  · obtain ⟨y,h,a⟩ := tally_step (i:=x/4) yes (by decide) (by omega)
    change y.toNat = 3 + _ at h
    exact ⟨y,by omega,a⟩
  exact easy lo three 718

end Collatz.Wrap

import Collatz.DigitTests

/-!
# Why a short test controls arbitrarily many steps

So far the checker only knows how to run to the first
nonpositive score. Suppose it accepts. From a state with
current score $s$ and any successful remaining test, the
score at any future time is at most 104 (`Wrap.audit_prefix`).
Induct on that future time, independently of the fuel.
A positive score carries the remaining test with it.
A nonpositive score permits restarting at zero by
`Wrap.scan_all`. Restarting can only increase the final score.

This proves $5h\le3t+104$ on the 32-bit machine for every
length $t$ from any lower-half input (`Wrap.machine_bound`).
The constant 104 cannot be reduced **for this slope**.
At $x=1\,346\,327\,551$ the first 152 inputs include 112 odd
ones, and $5\cdot112-3\cdot152=104$. Lean checks this single
trajectory in its kernel (`Wrap.exact_score`).
-/

namespace Collatz.Wrap

theorem audit_prefix (accept : tally 3 (2^29) = true) (t : Nat)
    {x s : UInt32} {k : Nat} (lo : x.toNat < 2^31) (cap : s.toNat ≤ 104)
    (yes : audit x s k = true) :
    s.toNat + 5 * odds 32 t x.toNat ≤ 3*t + 104 := by
  induction t generalizing x s k with
  | zero =>
    change s.toNat + 5*0 ≤ 3*0+104
    omega
  | succ t ih =>
    cases k with
    | zero => simp [audit] at yes
    | succ k =>
      rw [odds_succ]
      have sz : (step32 x).toNat < 2^31 := by rw [step32_eq];exact lower
      have a := add_score x s cap
      rw [audit] at yes
      dsimp only at yes
      split at yes
      · rename_i small
        rw [UInt32.le_iff_toNat_le] at small
        change _ ≤ 3 at small
        obtain ⟨y,r,p⟩ := scan_all accept sz
        have q := ih (x:=y) (by omega) (by decide) p
        rw [r,step32_eq] at q
        change 0 + _ ≤ _ at q
        omega
      · rename_i large
        rw [UInt32.le_iff_toNat_le] at large
        change ¬ _ ≤ 3 at large
        rw [Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le] at yes
        have c : (s+5*(x%2)).toNat ≤ 107 := yes.1
        have eq : (s+5*(x%2)-3).toNat = (s+5*(x%2)).toNat-3 := by
          rw [UInt32.toNat_sub]
          rw [show (3:UInt32).toNat=3 by rfl]
          omega
        have q := ih sz (by rw [eq];omega) yes.2
        rw [eq,step32_eq] at q
        omega

theorem machine_bound (accept : tally 3 (2^29) = true)
    {x : Nat} (lo : x < 2^31) (t : Nat) :
    5*odds 32 t x ≤ 3*t + 104 := by
  obtain ⟨y,e,a⟩ := scan_all accept lo
  have b := audit_prefix accept t (by omega) (by decide) a
  rw [e] at b
  change 0+_ ≤ _ at b
  omega

set_option maxRecDepth 3000 in
theorem exact_score : 5*odds 32 152 1346327551 = 3*152 + 104 := by decide +kernel

end Collatz.Wrap

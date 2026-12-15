import Collatz.Wrapped
import WrapScan

/-!
# Why a search of one eighth of the inputs suffices

Look for a strict drop below each start greater than 1.
That suffices by strong induction (`Wrap.terminates32_of`).
If the loop encounters a stopping value before a planned
drop, it has already finished.

1. A start in the upper half drops on its first step.
2. An even start drops by halving.
3. For $x\equiv1\pmod4$ the numerator is divisible by 4
   even after wrapping. Two steps give at most $(3x+1)/4<x$.
4. This leaves just $x=3+4i<2^{31}$, or $0\le i<2^{29}$.

The proof connects the executable arithmetic with the mathematical
map (`Wrap.step32_eq`). It also checks that advancing the scan
counter by four cannot wrap in the part being tested
(`Wrap.scan_sound`).
-/

namespace Collatz.Wrap

theorem step32_eq (x : UInt32) : (step32 x).toNat = step 32 x.toNat := by
  rw [numerator _ _ (by decide)]
  have parity : (x % 2 == 0) = true ↔ x.toNat % 2 = 0 := by
    rw [beq_iff_eq, ← UInt32.toNat_inj, UInt32.toNat_mod]
    rfl
  simp only [step32, parity]
  split
  · rw [UInt32.toNat_div, Nat.mod_eq_of_lt (UInt32.toNat_lt x)]
    rfl
  · rw [UInt32.toNat_div, UInt32.toNat_add, UInt32.toNat_mul, Nat.mod_add_mod]
    rfl

theorem drops_sound {x y : UInt32} {n : Nat} (yes : drops x y n = true) :
    ∃ t ≤ n, orbit (step 32) t y.toNat < x.toNat := by
  induction n generalizing y with
  | zero => contradiction
  | succ n ih =>
    simp only [drops] at yes
    split at yes
    · rename_i lt
      refine ⟨1,by omega,?_⟩
      rw [UInt32.lt_iff_toNat_lt,step32_eq] at lt
      exact lt
    · obtain ⟨t,b,a⟩ := ih yes
      rw [step32_eq] at a
      exact ⟨t+1,by omega,a⟩

theorem scan_sound {x : UInt32} {n i : Nat} (yes : scan x n = true)
    (fit : x.toNat + 4*n ≤ 2^32) (small : i < n) :
    ∃ t ≤ 214, orbit (step 32) t (x.toNat + 4*i) < x.toNat + 4*i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at yes
    cases i with
    | zero => exact drops_sound yes.1
    | succ i =>
      have eq : (x+4).toNat = x.toNat + 4 := by
        rw [UInt32.toNat_add]
        change (x.toNat + 4) % 2^32 = _
        omega
      have a := ih (i:=i) yes.2 (by omega) (by omega)
      rwa [show x.toNat + 4*(i+1) = (x+4).toNat + 4*i by omega]

theorem descent32 (checked : scan 3 (2^29) = true) {x : Nat} (pos : 1 < x) :
    ∃ t ≤ 214, orbit (step 32) t x < x := by
  by_cases hi : 2^31 ≤ x
  · exact ⟨1,by decide, Nat.lt_of_lt_of_le lower hi⟩
  by_cases even : x%2=0
  · refine ⟨1,by decide,?_⟩
    change step 32 x < x
    simp only [step,T,even,ite_true]
    omega
  by_cases one : x%4=1
  · refine ⟨2,by decide,?_⟩
    change T (T x % 2^31) % 2^31 < x
    rw [show T x = (3*x+1)/2 by simp [T,even]]
    have e : (3*x+1)/2 % 2^31 % 2 = 0 := by omega
    rw [T, ite_eq_left e]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    have b := Nat.mod_le ((3*x+1)/2) (2^31)
    omega
  have a := scan_sound (i:=x/4) checked (by decide) (by omega)
  rwa [show (3:UInt32).toNat + 4*(x/4) = x by change 3 + _ = x; omega] at a

theorem terminates32_of (checked : scan 3 (2^29) = true) (x : Nat) : Stops 32 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x ≤ 1
    · exact ⟨0,small⟩
    obtain ⟨t,_,lt⟩ := descent32 checked (Nat.lt_of_not_ge small)
    obtain ⟨m,b⟩ := ih _ lt
    exact ⟨t+m, by rwa [orbit_add]⟩

/-!
## Why 214?

Start at $1\,394\,431$. No earlier step goes below the
start (`Wrap.late32`). Lean can check this individual trace
in the kernel. The universal upper bound will need a larger
calculation.
-/

theorem no_drop {x y : UInt32} {n : Nat} (no : drops x y n = false) {t : Nat}
    (pos : 0 < t) (lim : t ≤ n) : x.toNat ≤ orbit (step 32) t y.toNat := by
  induction n generalizing y t with
  | zero => omega
  | succ n ih =>
    simp only [drops] at no
    split at no
    · contradiction
    · rename_i ge
      rw [UInt32.lt_iff_toNat_lt, step32_eq] at ge
      cases t with
      | zero => omega
      | succ t =>
        rw [orbit, ← step32_eq]
        by_cases p : t = 0
        · subst t
          rw [orbit,step32_eq]
          omega
        · exact ih no (by omega) (by omega)

set_option maxRecDepth 4000 in
theorem late32 :
    orbit (step 32) 214 1394431 < 1394431 ∧
    ∀ t < 214, 1394431 ≤ orbit (step 32) t 1394431 := by
  refine ⟨by decide +kernel,?_⟩
  intro t lt
  by_cases p : t = 0
  · subst t
    exact Nat.le_refl _
  have h : drops 1394431 1394431 213 = false := by decide +kernel
  exact no_drop h (by omega) (by omega)

end Collatz.Wrap

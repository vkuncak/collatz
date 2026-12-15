import Collatz.BandTrace
import BandExactScan

/-!
# Proving the forward search complete

Write `Band.Stays` for remaining in the actual
interval through a specified time, with no reduction
of the values. When a group has only one start,
the Boolean exit test is exact (`Band.leaves_iff`).
For larger groups, each surviving integer belongs
to exactly one of the two parity parts and lies
between the computed cuts. Thus it cannot be lost
(`Band.restrict_ok`).

Induction on the remaining time shows that if the
test succeeds then every survivor equals the
designated exception (`Band.exact_complete`).
So a programming error that discarded even one
other survivor would have to violate the proof.
-/

namespace Collatz.Band

def Stays (t x : Nat) : Prop := ∀ i ≤ t, High (walk i x)

variable {x y p d i k n : Nat} {rest : Test}

theorem Stays.next (h : Stays (i+1) y) : Stays i (T y) :=
  fun j b => h (j+1) (by omega)

theorem leaves_iff (a : High y) : leaves y i=false ↔ Stays i y := by
  induction i generalizing y with
  | zero =>
    refine ⟨fun _ j h => ?_,fun _ => rfl⟩
    rw [Nat.eq_zero_of_le_zero h]
    exact a
  | succ i ih =>
    rw [leaves]
    change (if T y<H ∨ L≤T y then true else leaves (T y) i)=false ↔ _
    by_cases b : High (T y)
    · have p : ¬(T y<H ∨ L≤T y) := by unfold High at b;omega
      simp only [p,↓reduceIte,ih b]
      refine ⟨fun h j hj => ?_,Stays.next⟩
      cases j with
      | zero => exact a
      | succ j => exact h j (by omega)
    have p : T y<H ∨ L≤T y := by unfold High at b;omega
    simp only [p,↓reduceIte]
    exact iff_of_false (by decide) (fun h => b (h 1 (by omega)))

def Checks (i : Nat) (r : Test) :=
  ∀ {x y d p n k : Nat}, 0<p → k<n → Stays i (y+p*k) → r x y d p n=true →
    x+d*k=lateExact

theorem restrict_ok (a : Checks i rest) (pos : 0<p) (l : k<n)
    (dwell : Stays (i+1) (y+2*p*k)) (ok : restrict rest x y d p n=true) :
    x+d*k=lateExact := by
  let q := if y%2=0 then p else 3*p
  have v : 0<q := by unfold q;split <;> omega
  have h := dwell.next
  rw [affine] at h
  have u : High (T y+q*k) := h 0 (by omega)
  let lo := cut H (T y) q
  let hi := min n (cut L (T y) q)
  have b : lo≤k := (cut_iff v).mpr u.1
  have c : k<hi :=
    Nat.lt_min.mpr ⟨l,Nat.lt_of_not_ge (fun p' => Nat.not_le_of_lt u.2 ((cut_iff v).mp p'))⟩
  change (if lo<hi then rest (x+d*lo) (T y+q*lo) d q (hi-lo) else true)=true at ok
  simp only [Nat.lt_of_le_of_lt b c,↓reduceIte] at ok
  have eq (m r : Nat) : m+r*lo+r*(k-lo)=m+r*k := by
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le b]
  rw [← eq x d]
  apply a v (by omega : k-lo<hi-lo) _ ok
  rwa [eq]

theorem exact_complete (i : Nat) : Checks i (exactScan i) := by
  induction i with
  | zero =>
    intro x y d p n k _ b _ ok
    simp only [exactScan,Bool.and_eq_true,beq_iff_eq] at ok
    rw [show k=0 by omega,Nat.mul_zero,Nat.add_zero,ok.2]
  | succ i ih =>
    intro x y d p n k v b h ok
    rw [exactScan] at ok
    split at ok
    · have z : k=0 := by omega
      rw [z,Nat.mul_zero,Nat.add_zero] at h ⊢
      have f : High y := h 0 (by omega)
      simpa only [(leaves_iff f).mpr h,Bool.or_false,beq_iff_eq] using ok
    rw [Bool.and_eq_true] at ok
    by_cases e : k%2=0
    · rw [stride0 e p] at h
      rw [stride0 e d]
      exact restrict_ok ih v (by omega : k/2<(n+1)/2) h ok.1
    rw [stride1 e p,← Nat.add_assoc] at h
    rw [stride1 e d,← Nat.add_assoc]
    exact restrict_ok ih v (by omega : k/2<n/2) h ok.2

end Collatz.Band

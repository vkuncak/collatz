import Collatz.StreamRegular

/-!
# A forced false positive at bounded length

The argument gives more than a size bound. After $d$ ones,
choose $d+1$ bits forcing only falls. The final multiplier is
$3^d/2^{2d+1}<1$. A covering machine with at most $d+1$ states
therefore accepts a false positive of length $2d+1$.
The failure concerns finite-state descriptions of the **whole**
prefix language. It does not rule out rules using counters.
-/

namespace Collatz.Coverage

theorem falls_after (d x : Nat) :
    ∃ t, t<2^(d+1) ∧ Contracts (d+(d+1)) (x+2^d*t) := by
  obtain ⟨t,l,z,f⟩ := Pairs.solve (oddCount d x) (walk d x) (Nat.two_pow_pos (d+1))
  refine ⟨t,l,_,Nat.le_refl _,?_⟩
  rw [Bands.split,f,(walk_lift (d+1) 0 z).2,Pairs.zeros,Nat.add_zero]
  calc
    3^oddCount d x ≤ 3^d := Nat.pow_le_pow_right (by decide) (Pairs.count_bound _ _)
    _ ≤ 4^d := Nat.pow_le_pow_left (by decide) _
    _ = 2^(d+d) := by rw [← Nat.two_mul,Nat.pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

namespace Reader

variable {Q : Type} (m : Reader Q) (states : List Q)

theorem mistake (fin : ∀ i, m.state i ∈ states) (cover : m.Covers)
    {d : Nat} (late : states.length≤d+1) :
    ∃ x, x<2^(2*d+1) ∧ m.accept (m.run m.initial (2*d+1) x) ∧ Contracts (2*d+1) x := by
  obtain ⟨t,fit,c⟩ := falls_after d (mask d)
  rw [Nat.two_mul,Nat.add_assoc]
  have l : mask d<2^d := by unfold mask; have := Nat.two_pow_pos d; omega
  exact ⟨_,Pairs.extend l fit,m.cylinder states fin cover late fit,c⟩

theorem no_exact (fin : ∀ i, m.state i ∈ states)
    (eq : ∀ d x, x<2^d → (m.accept (m.run m.initial d x) ↔ ¬Contracts d x)) : False := by
  have c : m.Covers := fun d x p => (eq d x p).mpr
  obtain ⟨_,l,yes,no⟩ := m.mistake states fin c (Nat.le_succ _)
  exact (eq _ _ l).mp yes no

end Reader
end Collatz.Coverage

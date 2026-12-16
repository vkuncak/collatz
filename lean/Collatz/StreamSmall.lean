import Collatz.StreamSettle

/-!
# Checking the small side of the alternative

For a 100-bit record at time 10000 or later, the smaller
possible witnesses have $3r<10000$. We check all of them
by keeping the current value and the two powers. The first
contraction requires at most 81 steps. The start 703 needs
all 81. This eliminates one side of the alternative without
a large search or an analytic hypothesis. The large-start
side remains open.

The check uses the kernel. The powers in the computation
have ordinary arbitrary-precision natural-number arithmetic.
-/

namespace Collatz.Overshoot

open Coverage WordGrowth WordComparison

def scans : Nat → Nat → Nat → Nat → Bool
  | 0, _, q, p => decide (q<p)
  | j+1, y, q, p => decide (q<p) || scans j (T y) (q*3^(y%2)) (p*2)

theorem scans_spec (x j i : Nat) :
    scans j (walk i x) (3^oddCount i x) (2^i) = true ↔
      ∃ t, i≤t ∧ t≤i+j ∧ 3^oddCount t x<2^t := by
  induction j generalizing i with
  | zero =>
    rw [scans,decide_eq_true_eq,Nat.add_zero]
    constructor
    · exact fun p => ⟨i,Nat.le_refl _,Nat.le_refl _,p⟩
    · rintro ⟨t,h,l,p⟩
      rwa [Nat.le_antisymm l h] at p
  | succ j ih =>
    rw [scans,Bool.or_eq_true,decide_eq_true_eq]
    have z := ih (i+1)
    rw [oddCount_add,show oddCount 1 (walk i x)=walk i x%2 from rfl,Nat.pow_add,
      Nat.pow_succ,show walk (i+1) x=T (walk i x) from orbit_succ ..] at z
    rw [z]
    constructor
    · rintro (p|⟨t,a,b,p⟩)
      · exact ⟨i,by omega,by omega,p⟩
      · exact ⟨t,by omega,by omega,p⟩
    · rintro ⟨t,a,b,p⟩
      by_cases e : t=i
      · exact Or.inl (e ▸ p)
      exact Or.inr ⟨t,by omega,by omega,p⟩

theorem scan (x j : Nat) : scans j x 1 1=true ↔ Contracts j x := by
  simpa [walk,orbit,oddCount,Contracts] using scans_spec x j 0

def batch (j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => scans j n 1 1 && batch j n

theorem batch_spec (j n : Nat) : batch j n=true ↔ ∀ x, x<n → Contracts j x := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    rw [batch,Bool.and_eq_true,scan,ih]
    constructor
    · rintro ⟨p,q⟩ x fit
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ fit) with l|rfl
      · exact q x l
      · exact p
    · exact fun h => ⟨h n (by omega),fun x l => h x (by omega)⟩

theorem last_small : Contracts 81 703 ∧ ¬Contracts 80 703 := by
  rw [← scan,← scan]
  decide +kernel


set_option maxRecDepth 5000 in
theorem small10000 : Small 10000 81 := by
  have checked : batch 81 3334=true := by decide +kernel
  exact fun r fit => (batch_spec _ _).mp checked r (by omega)

theorem late100 {t x : Nat} (late : 10000≤t) (record : BandRecord.Fresh 100 t)
    (size : bits 100 x) (win : walk t x=M 100 t) : ¬Contracts 10000 x := by
  have live := alive (by decide) (by omega) record size win (by decide)
    (by decide) small10000
  rwa [Nat.min_eq_right late] at live

end Collatz.Overshoot

/-!
## Exercise 74.1

**Statement.** Suppose $k=100$, the first contraction of
a winning path happens by $L=10000$, and use the preceding
small-start check. Could the path set a new
band record at time 10000 or later?

<details class="proof" markdown="1">
<summary>Solution</summary>

No. We have $81<100$ and $10081<3\cdot2^{19}$. If the path
is still above the band at the contraction, its low part is
less than $10000/3$. The small-start test brings it below
$2^{100}$ in at most another 81 steps. In the meantime it
cannot beat the value $3^{100}-1$ already reached at time 100.
The kernel calculation checks the small side only.

</details>

**Open question.** Is there a linear deadline for the last
fresh band record, even if no linear bound on first coefficient
contraction is assumed?
-/

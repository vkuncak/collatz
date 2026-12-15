import Collatz.LeastScore

/-!
# One exact inequality decides the machine question

**Theorem.** For any $b>0$, the unsigned
$(b+1)$-bit program terminates on every input
if and only if there is a constant $B$ such that
every positive exact start and every $t$ satisfy
$$
             5h\le3t+B(H_b+1).
$$

Equivalently, require the bound $5h-3t\le B$
only when $H_b=0$ (`Digit.finite_iff`,
`Digit.missing_test`). The simpler excess $2h-t$
works as well, possibly with a different bound
(`Digit.balanced_iff`).

If termination fails, for each length $n$ there
is a whole class of starts modulo $2^{b+1+n}$
where bit $b$ stays clear through time $n$ and
$53h_i\ge32i$ at **every** prefix $i\le n$
(`Digit.FirstBad.progression`). There need not be
a single positive start working for every length.

## Exercise 57.1

**Statement.** Why does just one length $t$
with $53h<32t$ for every exact segment of that
length missing the bit settle termination? Must
such a length exist if all inputs stop?

<details class="proof" markdown="1">
<summary>Solution</summary>

The lifted least failure violates the proposed
inequality at that length. Conversely take any
$t>53B$ when $5h\le3t+B$ holds with the bit
clear. Then $265h\le159t+53B<160t$, giving
the desired strict inequality (`Digit.horizon`).

</details>
-/

namespace Collatz.Digit

open Wrap

def QuietLimit (b t : Nat) : Prop :=
  ∀ x > 0, hits b T t x=0 → 53*oddCount t x < 32*t

def Rising (b t x : Nat) : Prop :=
  ZeroRun b t x ∧ ∀ i ≤ t, 32*i ≤ 53*oddCount i x

variable {b B r t : Nat}

theorem FirstBad.progression (a : FirstBad b r) (t k : Nat) :
    Rising b t (seed b r t + 2^(b+1+t)*k) := by
  obtain ⟨z,h⟩ := copy_all a.word t k
  exact ⟨z,fun i l => by rw [h i l];exact a.excess i⟩

theorem unbounded (n : ¬Ends b) (t : Nat) :
    ∃ x > 0, ZeroRun b t x ∧ ∀ i ≤ t, 3*i+(i+52)/53 ≤ 5*oddCount i x ∧
      32*i ≤ 53*oddCount i x := by
  obtain ⟨r,a⟩ := least_exists n
  obtain ⟨z,h⟩ := a.progression t 1
  refine ⟨_,Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),z,?_⟩
  intro i l
  have := h i l
  omega

theorem finite_iff (p : 0<b) : Ends b ↔ ∃ B, ChargeBound b 5 3 B := by
  refine ⟨fun h => ⟨_,(h.score p).bound p⟩,?_⟩
  rintro ⟨B,g⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨r,a⟩ := least_exists no
  have price := g.missing.cap r a.word (53*B+1)
  have demand := a.excess (53*B+1)
  omega

theorem missing_test (p : 0<b) : Ends b ↔ ∃ B, Missing b 5 3 B := by
  simp only [missing_iff p,finite_iff p]

theorem balanced_iff (p : 0<b) : Ends b ↔ ∃ B, ChargeBound b 2 1 B := by
  refine ⟨fun h => ⟨_,(h.balanced p).bound p⟩,?_⟩
  rintro ⟨B,g⟩
  refine (finite_iff p).mpr ⟨3*B,?_⟩
  intro x q t
  have := g x q t
  rw [Nat.mul_assoc]
  omega

theorem Missing.test (h : Missing b 5 3 B) (l : 53*B < t) : QuietLimit b t := by
  intro x p q
  have := h x p t q
  omega

theorem horizon (p : 0<b) : Ends b ↔ ∃ t, QuietLimit b t := by
  constructor
  · intro z
    obtain ⟨B,h⟩ := (missing_test p).mp z
    exact ⟨53*B+1,h.test (Nat.lt_succ_self _)⟩
  rintro ⟨t,q⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨x,u,v,h⟩ := unbounded n t
  exact Nat.not_lt_of_ge (h t (Nat.le_refl _)).2 (q x u v.absent)

theorem horizon64 :
    (∀ x<2^64, Stops 64 x) ↔ ∃ B, ∀ x > 0, ∀ t,
      5*oddCount t x ≤ 3*t + B*(hits 63 T t x+1) :=
  finite_iff (b:=63) (by decide)

end Collatz.Digit

import Collatz.Landing
import Collatz.Compression
import Collatz.Branches

/-!
# Return dynamics on natural indices

## A map on ordinary indices

Every visit is uniquely $x=27k+20$. Its index is the quotient
$\lfloor x/27\rfloor$. Send $k$ to the quotient of $L(27k+20)$ and call
the resulting map $F$, written `indexStep`. The return from 47 to 182
reads simply $F(1)=6$.

Dividing both 1 and 20 by 27 gives zero. This deliberate identification
works because 20 goes to 1 and $F(0)=0$. Use `indexStep?` when the
distinction matters. It returns `none` exactly at indices 0 and 4
(`index_exit`), the two inputs corresponding to 20 and 128. In
contrast, $194180$ represents $2^{18}\cdot20$. Eighteen halvings
bring it to 20. Its output is `some 0` (`index_section`). The
total version gives zero in all three examples.

The universal assertion “every index reaches zero” is equivalent to
Collatz, and positive periodic indices correspond to nontrivial cycles.

## Exercise 2.1

**Statement.** The shortest branch sends $8m+7$ to $9m+8$. What raw
numbers and shortcut steps does the case $m=0$ represent?

<details class="proof" markdown="1">
<summary>Solution</summary>

The input is $27\cdot7+20=209$. We get
$209\to314\to157\to236$. The two intermediate remainders are 17 and
22, so this is a first return. The output is $27\cdot8+20$.

</details>

The exact map distinguishes a visit to 20 from termination at 1.
The natural self-map identifies those two states. They have identical
successors, so this identification commutes with every iterate.
-/
namespace Collatz

/-- The actual value $27k+20$ at section index $k$. For example, index 1 denotes 47. -/
def point (k : Nat) : Nat := 27*k + 20

theorem point_mem (k : Nat) : InS (point k) := by unfold point InS; omega

theorem point_index {x : Nat} (h : InS x) : point (x/27) = x := by
  unfold InS at h
  unfold point
  omega

/-- Exact next index, with `none` for a terminal landing. -/
def indexStep? (k : Nat) : Option Nat :=
  let y := landing (point k)
  if y = 1 then none else some (y/27)

/-- A total self-map. The indices of 20 and the terminal state are both 0. -/
def indexStep (k : Nat) : Nat := landing (point k) / 27

theorem index_exit (k : Nat) : indexStep? k = none ↔ k = 0 ∨ k = 4 := by
  have h := landing_exits (point_mem k)
  unfold point at *
  simp [indexStep?,point,h]
  omega

theorem index_exact (k j : Nat) : indexStep? k = some j ↔ landing (point k) = point j := by
  have stop := (gap_spec (x:=point k) (by unfold point; omega)).2.2.1
  unfold Stop InS at stop
  unfold indexStep?
  dsimp
  split
  · simp [point] at *
    omega
  · rw [Option.some.injEq]
    unfold point at *
    omega

theorem index_zero : indexStep 0 = 0 := by decide

theorem index_quotient {x : Nat} (h : Stop x) :
    indexStep (x/27) = landing x / 27 := by
  rcases h with rfl | h
  · rw [landing_one]; exact index_zero
  · unfold indexStep
    rw [point_index h]

theorem index_iterate {x : Nat} (h : Stop x) (i : Nat) :
    orbit indexStep i (x/27) = orbit landing i x / 27 := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have hx : 0 < x := by unfold Stop InS at h; omega
    rw [orbit,index_quotient h,orbit]
    exact ih (gap_spec hx).2.2.1

theorem index_orbit (k i : Nat) :
    orbit indexStep i k = orbit landing i (point k) / 27 := by
  have h := index_iterate (.inr (point_mem k)) i
  rw [show point k / 27 = k by unfold point; omega] at h
  exact h

theorem index_reaches_zero_iff (k : Nat) :
    Reaches indexStep k 0 ↔ Reaches T (point k) 1 := by
  have hp : 0 < point k := by unfold point; omega
  rw [← landing_reaches_one_iff hp]
  constructor
  · rintro ⟨i,e⟩
    rw [index_orbit] at e
    have s : Stop (orbit landing i (point k)) := by
      cases i with
      | zero => exact Or.inr (point_mem k)
      | succ i => exact landing_stop hp (Nat.succ_pos _)
    unfold Stop InS at s
    have h : orbit landing i (point k) = 1 ∨ orbit landing i (point k) = 20 := by omega
    rcases h with e | e
    · exact ⟨i,e⟩
    · exact ⟨i+1,by rw [orbit_succ,e,landing_twenty]⟩
  · rintro ⟨i,e⟩
    exact ⟨i,by rw [index_orbit,e]⟩

theorem index_conjecture_iff : (∀ k, Reaches indexStep k 0) ↔ CollatzConjecture := by
  rw [← landing_conjecture_iff]
  constructor
  · intro h x hx
    rcases (gap_spec hx).2.2.1 with e | s
    · exact ⟨1,e⟩
    · have a := (index_reaches_zero_iff _).mp (h (landing x / 27))
      rw [point_index s, ← landing_reaches_one_iff (landing_pos hx)] at a
      obtain ⟨i,hi⟩ := a
      exact ⟨i+1,hi⟩
  · intro h k
    have hp : 0 < point k := by unfold point; omega
    exact (index_reaches_zero_iff k).mpr ((landing_reaches_one_iff hp).mp (h _ hp))

theorem index_periodic_iff {k : Nat} (hk : 0 < k) :
    Periodic indexStep k ↔ NontrivialCycle (point k) := by
  have hp : 0 < point k := by unfold point; omega
  have hh := landing_periodic_iff hp
  have ne : point k ≠ 1 := by unfold point; omega
  rw [or_iff_right ne, and_iff_right (point_mem k)] at hh
  rw [← hh]
  constructor
  · rintro ⟨i,hi,e⟩
    rw [index_orbit] at e
    have s := landing_stop hp hi
    unfold Stop InS at s
    exact ⟨i,by unfold point at *; omega⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,by rw [index_orbit,e]; unfold point; omega⟩

/-- Every index has a preimage via 18 halvings, including 0 via a visit to 20. -/
theorem index_section (k : Nat) :
    indexStep? (262144*k + 194180) = some k ∧ indexStep (262144*k + 194180) = k := by
  have h := landing_section (point_mem k)
  have e : point (262144*k + 194180) = 2^18 * point k := by unfold point; omega
  rw [index_exact,indexStep,e,h]
  unfold point
  omega

theorem index_short (m : Nat) :
    gap (point (8*m+7)) = 3 ∧ indexStep (8*m+7) = 9*m+8 := by
  have h := short_branch (8*m+7)
  have a : (8*m+7)%8=7 := by omega
  refine ⟨h.1.mpr a,?_⟩
  unfold indexStep point
  rw [h.2 a]
  omega

end Collatz

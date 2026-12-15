import Collatz.ScoreSource
import Collatz.DigitExamples

/-!
# An exact piece before each overflow

We can go further by using the estimate from
[Chapter 54](Chapter54.html). The next three sections
are optional on a first reading. They prove a bound
that counts **every** overflow on a lap, even when the
lap goes round a shorter cycle more than once.

Write the word width as $w=b+1$ (`Overflow.machine`).
Every machine output is below $2^b$. Take such an output
$x$ and run exact $T$ until it would next leave this
interval. Suppose $x_0,\ldots,x_n$ are still below
$2^b$ and $x_{n+1}$ is the first value at least $2^b$
(`Overflow.Cross`). These states through $x_n$ must be
distinct. A repetition would trap the exact orbit before
the crossing (`Overflow.Cross.simple`).

We isolate one requirement (`Overflow.SmallError`).
On every such exact piece the multiplier up to $x_n$
must predict $x_n$ within a factor below $30/11$.
We exclude the last step, where the machine will wrap.

For $b\ge62$ this follows from two facts already proved.
The exact [height record](results.html#r-drop32) up to
$2^{32}$ is below $2^{62}$. Any visit to that initial
interval would prevent the crossing. Thus the piece has
[correction below $e$](results.html#r-score-arc), which
suffices since $e<30/11$ (`Overflow.calibrated`).
For other widths, [Chapter 55](Chapter55.html) proves
the same hypothesis using an additional computation
through $2^{20}$. Thus the following estimates hold for
**every** width.
-/

namespace Collatz.Overflow

open Wrap BandRecord

abbrev machine (b : Nat) := step (b+1)

def Cross (b n x : Nat) : Prop :=
  (∀ i ≤ n, walk i x < 2^b) ∧ 2^b ≤ walk (n+1) x

def SmallError (b : Nat) : Prop :=
  ∀ {x n}, Cross b n x → 11*(2^n*walk n x) < 30*(3^oddCount n x*x)

theorem Cross.simple {b n x : Nat} (c : Cross b n x) : Simple (n+1) x := by
  intro i j l u e
  obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ n+1)
  have h : walk (i+a) x = walk (n+1) x := by
    rw [r,walk,orbit_add,orbit_add T j,show orbit T i x=orbit T j x from e]
  exact Nat.not_lt_of_ge c.2 (h ▸ c.1 (i+a) (by omega))

theorem low {x : Nat} (small : x ≤ 2) (n : Nat) : walk n x ≤ 2 := by
  induction n generalizing x with
  | zero => exact small
  | succ n ih =>
    apply ih (x:=T x)
    unfold T
    split <;> omega

theorem Cross.large {b n x : Nat} (c : Cross b n x) :
    ∀ i < n, 1 < walk i x := by
  intro i l
  apply Nat.lt_of_not_ge
  intro a
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ n+1)
  have h : 2^b ≤ walk d (walk i x) := by rw [walk,← orbit_add,← v]; exact c.2
  by_cases z : walk i x = 0
  · have eq : walk d 0 = 0 := by
      clear h v
      induction d with
      | zero => rfl
      | succ d ih => exact ih
    rw [z,eq] at h
    exact Nat.not_lt_of_ge h (Nat.two_pow_pos _)
  have f := c.1 (i+1) (by omega)
  rw [walk,orbit_succ,show orbit T i x=1 by change walk i x = 1; omega] at f
  have t : 2 < 2^b := f
  exact Nat.not_lt_of_ge (Nat.le_trans h (low (by omega) _)) t

theorem Cross.pos {b n x : Nat} (c : Cross b n x) : 0 < x := by
  by_cases a : 0 < n
  · exact Nat.lt_trans (by decide : 0 < 1) (c.large 0 a)
  have z := c.2
  rw [show n = 0 by omega] at z
  change 2^b ≤ T x at z
  have p := Nat.two_pow_pos b
  unfold T at z
  split at z <;> omega

theorem at_width (cap : Score.Limit32) {b : Nat}
    (fits : ∀ y, y ≤ 2^32 → ∀ i, walk i y < 2^b) : SmallError b := by
  intro x n c
  refine cap c.pos ?_ (fun i j e h => c.simple i j e (by omega))
  intro i l
  apply Nat.le_of_not_lt
  intro lo
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ n+1)
  have t := fits _ (Nat.le_of_lt lo) d
  rw [walk,← orbit_add,← v] at t
  exact Nat.not_lt_of_ge c.2 t

theorem calibrated (cap : Score.Limit32) {b : Nat} (size : 62 ≤ b) :
    SmallError b := by
  apply at_width cap
  intro y h i
  have v := (DropScan.all_time32 h i).1
  exact Nat.lt_of_lt_of_le (by omega : walk i y < 2^62)
    (Nat.pow_le_pow_right (by decide) size)

end Collatz.Overflow

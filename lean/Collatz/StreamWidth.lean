import Collatz.StreamDescent

/-!
# A fixed number of wires suffices

The test can use narrower arithmetic than the circuit for the
full value. Choose $w$ with $3^{k-w}\le 2^w$. Maintain the
multiplier and the carry, both in just $w$ bits. Before the
last $w$ steps the exact values are still small. Near the end
we may lose high bits, but these cannot affect the parity choices
before the deadline. The number of odd inputs is therefore
still **exact** (`Bands.exact_count`).

One hardware cycle uses $z=qb+c$ on bit $b$. It reads the
parity, takes the new carry $T(z)$ and triples $q$ only on a
rise. Mask the two stored results to $w$ bits. Use the extra
bit of $z$ before discarding any high bits. We now have a way
to compare the output with the starting integer without ever
producing the full output word.
-/

namespace Collatz.Bands

def count (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | r+1, q, c, x =>
    let z := q*(x%2)+c
    z%2 + count w r ((3^(z%2)*q)%2^w) (T z%2^w) (x/2)

theorem bit_step (r q c x : Nat) :
    let z := q*(x%2)+c
    oddCount (r+1) (q*x+c) =
      z%2+oddCount r (3^(z%2)*q*(x/2)+T z) := by
  intro z
  have e : q*x+c=z+2^1*(q*(x/2)) := by
    calc
      _ = q*(x%2+2*(x/2))+c := by rw [Nat.mod_add_div]
      _ = _ := by unfold z; rw [Nat.mul_add,Nat.mul_left_comm q 2,Nat.pow_one]; omega
  rw [e,Nat.add_comm r,split]
  simp [oddCount,walk,orbit,Nat.mul_assoc]

theorem mask {r w : Nat} (fit : r≤w) (q c x : Nat) :
    oddCount r (q%2^w*x+c%2^w) = oddCount r (q*x+c) := by
  apply same_low
  have div := Nat.pow_dvd_pow 2 fit
  rw [← Nat.mod_mod_of_dvd _ div,← Nat.mod_mod_of_dvd (q*x+c) div]
  congr 1
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]

theorem late_count {r w : Nat} (l : r≤w+1) (q c x : Nat) :
    count w r q c x=oddCount r (q*x+c) := by
  induction r generalizing q c x with
  | zero => rfl
  | succ r ih =>
    have e := bit_step r q c x
    dsimp only at e
    rw [count,e]
    dsimp only
    rw [ih (by omega),mask (show r≤w by omega)]

theorem bounded_count {w k : Nat} (limit : 3^(k-w)≤2^w) {r h c : Nat}
    (time : h+r≤k) (fit : c<3^h) (x : Nat) :
    count w r (3^h) c x=oddCount r (3^h*x+c) := by
  induction r generalizing h c x with
  | zero => rfl
  | succ r ih =>
    by_cases l : r≤w
    · exact late_count (by omega) _ _ _
    let z := 3^h*(x%2)+c
    let i := z%2+h
    have less : i<k-w := by unfold i; omega
    have exactq : 3^i<2^w :=
      Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) less) limit
    have valid : T z<3^i := by
      have t : z<3^h*2 := by
        unfold z
        rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> simp <;> omega
      unfold T i
      rw [Nat.pow_add]
      split
      · rename_i p
        rw [p,Nat.pow_zero,Nat.one_mul]
        omega
      · rw [show z%2=1 by omega,Nat.pow_one]
        omega
    have e := bit_step r (3^h) c x
    dsimp only at e
    rw [count,e]
    dsimp only
    rw [← Nat.pow_add,Nat.mod_eq_of_lt exactq,
      Nat.mod_eq_of_lt (Nat.lt_trans valid exactq),ih (h:=i) (by unfold i; omega) valid]

theorem exact_count {w k : Nat} (limit : 3^(k-w)≤2^w) (x : Nat) :
    count w k 1 0 x=oddCount k x := by
  simpa using bounded_count limit (r:=k) (h:=0) (c:=0) (by omega) (by decide) x

theorem arithmetic_descent (sep : PowerGap.Separation) {w k x : Nat}
    (limit : 3^(k-w)≤2^w) (large : 2^k≤x) :
    walk k x<x ↔ 3^count w k 1 0 (x%2^k)<2^k := by
  rw [exact_count limit,reduce,descent sep large]

/-!
## Exercise 70.1

**Statement.** To decide a drop after 64 steps from any
$x\ge 2^{64}$, how many input bits, arithmetic bits in each
register, and rises for a negative answer suffice?

<details class="proof" markdown="1">
<summary>Solution</summary>

Use only the low 64 input bits. Each arithmetic register needs
just 40 bits in this construction because $3^{24}<2^{40}$.
Remember an extra bit in the temporary sum. The no-drop threshold
is 41 rises since $3^{40}<2^{64}<3^{41}$. This test handles one
given input. It makes no assertion that all inputs have dropped
by the deadline.

</details>

The [growth rates](results.html#r-band-rates) of the minimal
automata and counts for the
[generated circuits](results.html#r-band-circuit) are separate
written consequences [NoLean]. The unconditional Mathlib statements
are linked with the [descent result](results.html#r-band-descent).
-/

example : 3^(64-40)<2^40 ∧ 3^40<2^64 ∧ 2^64<3^41 := by decide

end Collatz.Bands

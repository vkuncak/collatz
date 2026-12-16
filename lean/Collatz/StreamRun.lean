import Collatz.StreamStep

/-!
# Running the machine

Read $d$ bits of $x$. They represent $x\bmod 2^d$, with zeros
allowed at the high end. Keep the bits already emitted and the
current state together as a single edge (`Stream.scan`). Appending a string
to the output multiplies its value by a power of two before adding
it to the bits already written.

The correctness theorem (`Stream.scan_value`) allows any high part $u$.
At $u=0$ we can finish the computation now. For $u>0$ we can use
the same result to compare states by trying every possible future.
-/

namespace Collatz.Stream

def Edge.thenEdge (e f : Edge) : Edge :=
  ⟨e.width+f.width,e.low+2^e.width*f.low,f.dest⟩

theorem then_valid {e f : Edge} (a : e.valid) (b : f.valid) :
    (e.thenEdge f).valid := by
  refine ⟨?_,b.2⟩
  simp only [Edge.thenEdge,Nat.pow_add]
  have e1 := a.1
  have e2 := Nat.mul_le_mul_left (2^e.width) b.1
  rw [Nat.mul_succ] at e2
  omega

theorem then_value (slow : Bool) (e f : Edge) (u : Nat) :
    (e.thenEdge f).value slow u = e.low + 2^e.width * f.value slow u := by
  simp [Edge.value,Edge.thenEdge,Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def scan (slow : Bool) (k x : Nat) : Nat → Edge
  | 0 => ⟨0,0,start k⟩
  | d+1 =>
    let e := scan slow k x d
    e.thenEdge (read slow e.dest (x/2^d%2))

theorem scan_valid (slow : Bool) (k x d : Nat) : (scan slow k x d).valid := by
  induction d with
  | zero => exact ⟨by simp [scan],by simp [scan,State.valid,start]⟩
  | succ d ih => exact then_valid ih (read_valid slow ih.2 (by omega))

theorem scan_value (slow : Bool) (k x d u : Nat) :
    (scan slow k x d).value slow u = orbit (rule slow) k (x%2^d+2^d*u) := by
  induction d generalizing u with
  | zero => simp [scan,Edge.value,start,State.value,Nat.mod_one]
  | succ d ih =>
    rw [scan]; dsimp only
    rw [then_value,← read_value]
    have decomp : x%2^(d+1) = x%2^d + 2^d*(x/2^d%2) := by
      let v := x%2^(d+1)
      have a : v%2^d = x%2^d := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))
      have b : v/2^d = x/2^d%2 := by
        unfold v
        rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
      exact (Nat.mod_add_div v (2^d)).symm.trans (by rw [a,b])
    rw [decomp, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
    exact ih _

/-- Stop after reading a word of the given width and write the final state output. -/
def compute (slow : Bool) (k x width : Nat) : Nat :=
  (scan slow k x width).value slow 0

theorem computes {width x : Nat} (slow : Bool) (k : Nat) (fits : x<2^width) :
    compute slow k x width = orbit (rule slow) k x := by
  simp [compute,scan_value,Nat.mod_eq_of_lt fits]

example : compute false 3 13 4 = 5 := by decide
example : compute true 3 13 4 = 10 := by decide

end Collatz.Stream

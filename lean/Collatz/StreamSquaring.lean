import Collatz.StreamDelay

/-!
# How small is the description?

Read $k>0$ in ordinary binary order, omitting its first 1.
Start with a one-step module. On each new digit, square the
module and, for a 1, append one more step. A square references
the previous definition **twice**. Thus each digit adds at most
two joins to the definition list. Each join can at most double
the largest power so far. In particular the count of joins is
optimal for powers of two.

A definition list of this kind is a program for constructing
a circuit. A Boolean gate in a circuit receives one particular
tuple of signals. Reusing its value is possible only where
that same value is needed. The calls to the two copies here
receive different signals, so the definition count alone says
little about the number of gates in the circuit.
-/

namespace Collatz.Fusion

def digit (g : Plan) (b : Bool) : Plan :=
  let sq := Plan.join g g
  if b then .join sq .bit else sq

def build (g : Plan) : List Bool → Plan
  | [] => g
  | b::bs => build (digit g b) bs

def binary (n : Nat) : List Bool → Nat
  | [] => n
  | b::bs => binary (2*n+b.toNat) bs

def joins : List Bool → Nat
  | [] => 0
  | b::bs => 1+b.toNat+joins bs

theorem cost (bs : List Bool) :
    bs.length≤joins bs ∧ joins bs≤2*bs.length := by
  induction bs with
  | nil => simp [joins]
  | cons b bs ih => cases b <;> simp [joins] <;> omega

theorem span (g : Plan) (bs : List Bool) : steps (build g bs)=binary (steps g) bs := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih =>
    rw [build,ih,binary]
    cases b <;> simp [digit,steps,Nat.two_mul]

theorem power (bs : List Bool) (x : Nat) :
    compute (build .bit bs) x=walk (binary 1 bs) x := by
  rw [all_inputs,span,steps]

/-- A relaxation containing all powers obtainable with at most $n$
joins. The two predecessors may have independent construction plans. -/
inductive Made : Nat → Nat → Prop where
  | one : Made 0 1
  | keep {n a} : Made n a → Made (n+1) a
  | add {n a b} : Made n a → Made n b → Made (n+1) (a+b)

theorem limit {n k : Nat} (m : Made n k) : k≤2^n := by
  induction m with
  | one => decide
  | keep _ h => rw [Nat.pow_succ]; omega
  | add _ _ h i => rw [Nat.pow_succ]; omega

theorem sharp (n : Nat) : Made n (2^n) := by
  induction n with
  | zero => exact Made.one
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact Made.add ih ih

/-!
## Exercise 71.1

**Statement.** How many joins suffice for 13 steps by this
method? How many copies of the one-step module occur when
the plan is expanded?

<details class="proof" markdown="1">
<summary>Solution</summary>

The powers are $1,2,3,6,12,13$. The digits after the leading
one are 1, 0 and 1. They cost two, one and two joins. Expansion
uses thirteen leaves. A circuit generated using the
[carry representation](Chapter68.html) can also discard
the intermediate module boundaries entirely.

</details>

The [comparison of gate counts and time](results.html#r-fusion-cost)
is a written analysis [NoLean]. The proofs above cover the
arithmetic, the prefix behavior and the construction plan.
-/

example : joins [true,false,true]=5 ∧ steps (build .bit [true,false,true])=13 := by decide

end Collatz.Fusion

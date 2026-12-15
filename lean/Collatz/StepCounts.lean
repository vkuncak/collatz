import Collatz.Compression

/-!
# How long was that path in ordinary steps?

One shortcut step from an odd value hides one forced halving.
So a path of $P$ shortcut steps with $O$ odd inputs takes
$P+O$ ordinary steps (`expand`). We count the input of each
step, excluding the endpoint (`oddCount`). For example
$7,11,17,26$ takes three shortcut steps. All three inputs are
odd, so there are six ordinary steps.

The converse needs a little care. An ordinary path can stop
halfway through a shortcut step. For example, from 7 the ordinary
map stops at 22 after one step. That is why `StepCounts.contract`
asks for an odd endpoint. A stop at an odd number is always a boundary
between completed steps.
-/

namespace Collatz.StepCounts

theorem expand (p x : Nat) :
    orbit ordinary (p+oddCount p x) x=walk p x := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    rw [oddCount]
    by_cases e : x%2=0
    · have t : ordinary x=T x := by simp [T,ordinary,e]
      rw [e,show p+1+(0+oddCount p (T x))=p+oddCount p (T x)+1 by omega,
        orbit,t,ih]
      rfl
    · have h : (3*x+1)%2=0 := by omega
      have t : ordinary (ordinary x)=T x := by simp [T,ordinary,e,h]
      rw [show x%2=1 by omega,
        show p+1+(1+oddCount p (T x))=p+oddCount p (T x)+1+1 by omega,
        orbit,orbit,t,ih]
      rfl

theorem contract {x y n : Nat} (odd : y%2=1) (endpt : orbit ordinary n x=y) :
    ∃ p, walk p x=y ∧ n=p+oddCount p x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero => exact ⟨0,endpt,rfl⟩
    | succ n =>
      by_cases e : x%2=0
      · have t : ordinary x=T x := by simp [T,ordinary,e]
        rw [orbit,t] at endpt
        obtain ⟨p,h,w⟩ := ih n (by omega) endpt
        exact ⟨p+1,h,by rw [oddCount,e]; omega⟩
      · have f : (3*x+1)%2=0 := by omega
        have t : ordinary (ordinary x)=T x := by simp [T,ordinary,e,f]
        cases n with
        | zero =>
          have k : 3*x+1=y := by simpa [orbit,ordinary,e] using endpt
          omega
        | succ n =>
          rw [orbit,orbit,t] at endpt
          obtain ⟨p,h,w⟩ := ih n (by omega) endpt
          exact ⟨p+1,h,by rw [oddCount]; omega⟩

/-!
## Closing a path

Every positive ordinary path reaches an odd input by halving
while even (`findOdd`). On a cycle we can begin the lap at that
input without changing its length. Contracting then gives a
closed shortcut path. A lower bound on either count applies
even if the original path began at an intermediate even value.

For a concrete application, the balanced-word estimate in
Chapter 11 and the verified interval through $2^{22}$ from
Chapter 4 together give $P\ge14187$ and $O\ge8951$. Hence a
nontrivial cycle needs at least **23,138 ordinary steps**.
The [proof in the optional Mathlib project](results.html#r-step-counts)
(`CollatzAnalysis.Grid.Local.ordinary_length`) uses only the
standard Lean axioms.

We can also use the [larger local check](results.html#r-drop32)
through $2^{32}$. Then $P\ge125743$ and $O\ge79335$,
hence at least **205,078 ordinary steps**
(`CollatzAnalysis.FromDrop32.ordinary_length`).
This version uses the one native evaluation axiom of Chapter 44.
Published results using large external verifications give
much larger bounds.
-/

theorem findOdd {x : Nat} (pos : 0<x) : ∃ i, orbit ordinary i x%2=1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x%2=0
    · have a : ordinary x=x/2 := by simp [ordinary,e]
      obtain ⟨i,h⟩ := ih (ordinary x) (by omega) (by omega)
      exact ⟨i+1,h⟩
    exact ⟨0,by rw [orbit]; omega⟩

theorem compress {x n : Nat} (c : NontrivialOrdinaryCycle x) (pos : 0<n)
    (lap : orbit ordinary n x=x) :
    ∃ y p, NontrivialCycle y ∧ 0<p ∧ walk p y=y ∧ n=p+oddCount p y := by
  obtain ⟨i,h⟩ := findOdd c.1
  let y := orbit ordinary i x
  have o : y%2=1 := h
  have loop : orbit ordinary n y=y := by
    unfold y
    rw [orbit_comm,lap]
  obtain ⟨p,back,steps⟩ := contract o loop
  have pp : 0<p := by
    cases p with
    | zero => simp [oddCount] at steps; omega
    | succ => omega
  have big : y≠1 := fun e => c.avoids_one ⟨i,e⟩
  exact ⟨y,p,⟨by omega,⟨p,pp,back⟩,big,by omega⟩,pp,back,steps⟩

theorem transfer {P O : Nat}
    (bound : ∀ {y p}, NontrivialCycle y → 0<p → walk p y=y →
      P≤p ∧ O≤oddCount p y)
    {x n : Nat} (c : NontrivialOrdinaryCycle x) (pos : 0<n) (lap : orbit ordinary n x=x) :
    P+O≤n := by
  obtain ⟨y,p,cycle,h,back,steps⟩ := compress c pos lap
  have k := bound cycle h back
  omega

end Collatz.StepCounts

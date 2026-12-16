import Collatz.StreamLength

/-!
# No bounded memory even for the length test

The integer $4F(k)+3$ is obtained by appending two ones to the
binary expansion of $F(k)$ when $F(k)>0$. This keeps the parity
of the length. Drop the exceptional first input with answer zero.

The number of copies of 10 in our experiment is now $n+1$.
The observation (`ReturnBits.observation`) is 0 for an even number
of output bits and 1 for an odd number. The previous section
applies with initial value 27 and base 9.
-/

namespace Collatz.ReturnBits

theorem append_ones {y : Nat} (pos : 0<y) : (4*y+3).log2=y.log2+2 := by
  have h := band pos
  have nz : 4*y+3≠0 := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt nz,show (y.log2+2).succ=y.log2+1+2 by omega,Nat.pow_add]
    omega
  · apply Nat.le_of_not_lt
    rw [Nat.log2_lt nz,Nat.pow_add]
    omega

def observation (n : Nat) : Nat := ((indexStep (source (n+1))).log2+1)%2

theorem observe (n : Nat) : observation n = ((27*9^n).log2+1)%2 := by
  have p : 0<indexStep (source (n+1)) := by rw [grows]; omega
  have e := image (n+1)
  rw [Nat.pow_succ',← Nat.mul_assoc] at e
  have h := append_ones p
  rw [e] at h
  change (27*9^n).log2 = _ at h
  unfold observation
  omega

theorem irregular (N p : Nat) (pp : 0<p) :
    ¬ ∀ n, N≤n → observation n=observation (n+p) := by
  intro e
  apply odd_powers (a:=9) (x:=27) (by decide) (by decide) (by decide) N p pp
  intro n hn
  have h := e n hn
  rw [observe,observe] at h
  omega

/-- Every two copy counts can be distinguished by adding the
same number of further copies of 10. -/
theorem separate {i j : Nat} (lt : i<j) :
    ∃ t, observation (i+t) ≠ observation (j+t) := by
  apply Classical.byContradiction
  intro miss
  apply irregular i (j-i) (by omega)
  intro n hn
  apply Classical.byContradiction
  intro ne
  exact miss ⟨n-i,by rwa [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega]⟩

/-!
## Counting possible memories

A state after reading $n$ copies must determine the answer after
any number of further copies. The function giving the answer may
also process the fixed suffix 1010011. The opposite reading order
starts with the reversed suffix, then repeats 01. The same argument
applies.

Even an observer with a different answer test at every continuation
length needs infinitely many states (`ReturnBits.no_observer`).
A nondeterministic reader can record its set of possible states.
To observe the output-length parity of a transducer it suffices to
record the possible pairs of a state and the parity already written,
including paths that consume no input. This is still a finite memory.
The reduction from word machines to the abstract observation test
is a written argument. The distinguishing continuations and memory
lower bound below are proved in Lean.
-/

theorem no_observer {Q : Type} (states : List Q) (memory : Nat → Q)
    (fin : ∀ i, memory i ∈ states)
    (answer : Q → Nat → Nat)
    (correct : ∀ i t, answer (memory i) t = observation (i+t)) : False := by
  let ns := List.range (states.length+1)
  have distinct : (ns.map memory).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i j lt eq
    obtain ⟨t,diff⟩ := separate lt
    apply diff
    rw [← correct,← correct,eq]
  have sub : ns.map memory ⊆ states := by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact fin i
  have l := distinct.length_le_of_subset sub
  simp [ns] at l
  omega

/-!
## Exercise 65.1

**Statement.** Does replacing the block 10 by a fixed positive
number $s$ of copies restore eventual periodicity of the answers?

<details class="proof" markdown="1">
<summary>Solution</summary>

No. At inputs with $sm+1$ copies the shifted values are
$27(9^s)^m$. The base $9^s$ is still odd and greater than one.
The same proof works on every infinite arithmetic progression of
copy counts after dropping the possible zero output.

</details>
-/

end Collatz.ReturnBits

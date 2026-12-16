import Collatz.StreamUniversal

/-!
# A single endpoint suffices to test the entire history

Check both clocks only at the last height. If there had been
an earlier meeting, the other path could continue along our
own tail, adding identical amounts to both clocks. It would
give a meeting at the last height with exactly the same
savings (`Obdd.last_only`).

We also record a uniform cutoff for using the [bound on
visitors](Chapter32.html). If $n\ge1024$ and we make at most
$2n$ steps, the number of falls $e$ is at most $2n$ and
$e2^{343+\lfloor e/8\rfloor}\le 2^n$. Thus every winning
start at or above $2^n$ is large enough for that theorem.
The value 1024 is a convenient sufficient cutoff.
-/

namespace Collatz.Obdd

open WordGrowth

def Alone (t x : Nat) := ∀ v s, v≤x → (s≤t ∨ oddCount s v≤oddCount t x) →
  walk s v=walk t x → v=x ∧ s=t

theorem last_only (t x : Nat) : Solo t x ↔ Alone t x := by
  constructor
  · intro a
    exact a t (Nat.le_refl _)
  intro a i l v s le cap e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have h : walk (s+u) v=walk (i+u) x := by
    simp only [walk, orbit_add]
    exact congrArg (orbit T u) e
  have g : s+u≤i+u ∨ oddCount (s+u) v≤oddCount (i+u) x := by
    rw [oddCount_add,oddCount_add,e]
    omega
  obtain ⟨p,q⟩ := a v (s+u) le g h
  exact ⟨p,by omega⟩

theorem quarter (q : Nat) (p : 8≤q) : 8*(q+1)≤2^q := by
  induction p with
  | refl => decide
  | @step q _ ih =>
    rw [Nat.pow_succ]
    omega

theorem visitor_room {n t : Nat} (g : 1024≤n) (l : t≤2*n) (x : Nat) :
    2^(343+falls t x/8)*falls t x≤2^n := by
  have e : falls t x≤2*n := Nat.le_trans (Nat.sub_le ..) l
  have b : falls t x≤2^(n/4) := Nat.le_trans (by omega) (quarter (n/4) (by omega))
  refine Nat.le_trans (Nat.mul_le_mul_left _ b) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Collatz.Obdd

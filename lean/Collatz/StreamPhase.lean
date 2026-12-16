import Collatz.StreamStrideRigidity

/-!
# Two nonregular languages whose union might be simple

Separate the exact-time languages $E_n$ into the two
increasing chains
$$
 E_0\subseteq E_2\subseteq\cdots,\qquad
 E_1\subseteq E_3\subseteq\cdots .
$$
Let $P_i$ be the union of chain $i$, with $i=0,1$.
Each question is unchanged by two steps. Each distinguishes
1 from 2. So **neither language is regular**, whether or not
the conjecture holds (`Basin.phases_irregular`).

They are disjoint. Once a start reaches 1 it is there precisely
every other step. On all convergent inputs $P_i$ tells us the
parity of the first arrival. The result is about the exact
languages, which must also reject any starts that never reach 1.
-/

namespace Collatz.Basin

def Phase (i : Nat) : Question := fun x => ∃ n, Exact (2*n+i) x

variable {x i n j : Nat}

theorem wait_even (p : Exact n x) (j : Nat) : Exact (2*j+n) x := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.mul_succ,show 2*j+2+n=2*j+n+2 by omega]
    exact (alternates ih).1

theorem Phase.later (p : Phase i x) (j : Nat) : ∃ t, j≤t ∧ Exact (2*t+i) x := by
  obtain ⟨n,h⟩ := p
  exact ⟨j+n,by omega,by rw [Nat.mul_add,Nat.add_assoc];exact wait_even h j⟩

theorem Phase.stride (i : Nat) : Stride (Phase i) 2 := by
  refine ⟨by decide,fun x => ?_⟩
  constructor
  · rintro ⟨n,e⟩
    refine ⟨n+1,?_⟩
    rw [show 2*(n+1)+i=2+(2*n+i) by omega,Exact,walk,orbit_add]
    exact e
  · intro a
    obtain ⟨t,l,v⟩ := a.later 1
    refine ⟨t-1,?_⟩
    rw [show 2*t+i=2+(2*(t-1)+i) by omega,Exact,walk,orbit_add] at v
    exact v

theorem split_phase (x : Nat) : reaches x ↔ Phase 0 x ∨ Phase 1 x := by
  constructor
  · rintro ⟨k,h⟩
    rcases (show k=2*(k/2)+0 ∨ k=2*(k/2)+1 by omega) with e|e
    · exact .inl ⟨k/2,by rw [← e];exact h⟩
    exact .inr ⟨k/2,by rw [← e];exact h⟩
  · rintro (⟨n,p⟩|⟨n,p⟩) <;> exact ⟨_,p⟩

theorem different (a : Phase 0 x) (b : Phase 1 x) : False := by
  obtain ⟨i,f⟩ := a
  obtain ⟨j,g⟩ := b
  exact (alternates (wait_even f j)).2
    (by rw [show 2*j+(2*i+0)+1=2*i+(2*j+1) by omega];exact wait_even g i)

theorem phases_irregular : ¬Regular (Phase 0) ∧ ¬Regular (Phase 1) := by
  have a : Phase 0 1 := ⟨0,rfl⟩
  have b : Phase 1 2 := ⟨0,rfl⟩
  exact ⟨fun r => different (((Phase.stride 0).rigid r 2 (by decide)).mpr a) b,
    fun r => different a (((Phase.stride 1).rigid r 2 (by decide)).mp b)⟩

end Collatz.Basin

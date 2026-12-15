import Collatz.BandWindow

/-!
# A table of possible keys

Divide the $3^{25}$ key values into $3^{13}$
consecutive groups of width $3^{12}$. Store only
the surviving keys in each group (`Band.Stored`).
A bucket can have several entries.

Why does coverage need a proof about the array?
Exploring a second or third alternative updates
the table produced by earlier choices. Each
update retains every earlier entry and preserves
the array size (`Band.build_keeps`). This keeps
one branch from silently erasing another.
-/

namespace Collatz.Band

def Stored (A : Table) (r : Nat) : Prop := r ∈ A.getD (r/G) []

structure Keeps (A B : Table) : Prop where
  size : B.size = A.size
  mem : ∀ {r}, Stored A r → Stored B r

variable {A B C : Table} {r s i j a b : Nat}

theorem Keeps.refl (A : Table) : Keeps A A := ⟨rfl,id⟩

theorem Keeps.trans (p : Keeps A B) (q : Keeps B C) : Keeps A C :=
  ⟨q.size.trans p.size,fun h => q.mem (p.mem h)⟩

theorem push_get (h : i<A.size) :
    (A.modify j (r :: ·)).getD i [] =
      if j=i then r :: A.getD i [] else A.getD i [] := by
  have e (T : Table) (b : i<T.size) : T.getD i [] = T[i] := by
    unfold Array.getD
    simp only [b,↓reduceDIte]
    rfl
  rw [e _ (by simpa using h),e _ h,Array.getElem_modify]

theorem push_keeps (A : Table) (r : Nat) : Keeps A (A.modify (r/G) (r :: ·)) := by
  refine ⟨Array.size_modify,?_⟩
  intro s m
  unfold Stored at *
  by_cases l : s/G<A.size
  · rw [push_get l]
    by_cases k : r/G=s/G
    · simpa [k] using (show s ∈ r :: A.getD (s/G) [] from List.mem_cons_of_mem _ m)
    simpa [k] using m
  simp [Array.getD,l] at m

theorem push_mem (l : r<P) (size : A.size=bins) :
    Stored (A.modify (r/G) (r :: ·)) r := by
  have b : r/G<A.size := by
    rw [size]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<G)).mpr l
  unfold Stored
  simp [push_get b]

theorem build_keeps (i a b r : Nat) (A : Table) : Keeps A (build i a b r A) := by
  induction i generalizing a b r A with
  | zero =>
    rw [build]
    split
    · exact Keeps.refl _
    exact push_keeps _ _
  | succ i ih =>
    rw [build]
    split
    · exact Keeps.refl _
    exact ((ih ..).trans (ih ..)).trans (ih ..)

def Hit (A : Table) (z : Nat) : Prop :=
  z%2=1 ∧ Tall 36 z ∧ back 25 z=false ∧ Stored A (z*unit%P)

theorem Keeps.hit (k : Keeps A B) {z : Nat} (h : Hit A z) : Hit B z :=
  ⟨h.1,h.2.1,h.2.2.1,k.mem h.2.2.2⟩

end Collatz.Band

import Collatz.StreamEvents

/-!
# Two marks per suffix suffice

Take two keys $p,q$ with the same code. For any suffix,
the two comparisons against its marks must agree, or all
marks lie between $p$ and $q$. In the latter case the
answer is again the same. This accounts for wraps, ties,
repeated keys and the extreme window lengths zero and $m$.
-/

namespace Collatz.Obdd

open DropScan

variable {m n s p q : Nat} {xs : List Nat}

theorem moves (a : s<m) (b : p<m) (r : n≤m) :
    (p+s)%m<n ↔
      if s≤n then p<exitAt m n s ∨ m-s≤p
      else m-s≤p ∧ p<exitAt m n s := by
  rw [Nat.add_comm,one_window a b r]
  unfold exitAt
  split <;> omega

theorem marks (u : s∈xs) (m n : Nat) :
    m-s∈events m n xs ∧ exitAt m n s∈events m n xs :=
  ⟨List.mem_flatMap.mpr ⟨s,u,by simp⟩,List.mem_flatMap.mpr ⟨s,u,by simp⟩⟩

theorem all_marks (a : s<m) (b : p<m) (c : q<m) (r : n≤m) (u : s∈xs)
    (ep : seen (events m n xs) p=0) (eq : seen (events m n xs) q=(events m n xs).length) :
    (p+s)%m<n ↔ (q+s)%m<n := by
  have ⟨i,j⟩ := marks u m n
  have := seen_zero ep i
  have := seen_zero ep j
  have := seen_all eq i
  have := seen_all eq j
  rw [moves a b r,moves a c r]
  split <;> omega

theorem sectors_agree (a : s<m) (b : p<m) (c : q<m) (r : n≤m) (u : s∈xs)
    (e : sector m n xs p=sector m n xs q) : (p+s)%m<n ↔ (q+s)%m<n := by
  by_cases h : seen (events m n xs) p=seen (events m n xs) q
  · have ⟨i,j⟩ := marks u m n
    have := seen_agree h i
    have := seen_agree h j
    rw [moves a b r,moves a c r]
    split <;> omega
  simp only [sector] at e
  split at e <;> split at e
  · omega
  · exact (all_marks a c b r u e.symm ‹_›).symm
  · exact all_marks a b c r u e ‹_›
  contradiction

end Collatz.Obdd

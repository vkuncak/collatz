import Collatz.StreamWindowLimit

/-!
# A criterion using only finite tables

Fix $d\ge2$ once and for all. Suppose there are tables with
**at most $d$ different rows** in which both the number of
high bits and the deadline are arbitrarily large together.
Then Collatz holds (`Basin.thin_tables`).

Indeed, if a counterexample exists, the limiting partition
has at least $d+1$ parts. Fix enough high bits to see the
distinctions and a deadline after which they persist for
these particular bits. Every larger table still contains
those columns. This argument needs no upper bound on the
growth of the chosen deadlines.

Conversely, if Collatz holds, every fixed number of high
bits eventually gives two different rows. Only the input
zero needs to be rejected. For instance at $d=2$ it
suffices to see two rows for arbitrarily large tables.
Seeing them in just one table says very little.
-/

namespace Collatz.Basin

variable {S : Question} {d k x y n w : Nat}

theorem Small.narrow (a : Small S d k w) {j : Nat} (l : j≤k) : Small S d j w := by
  obtain ⟨xs,c,e⟩ := a
  refine ⟨xs,c,fun x b => ?_⟩
  obtain ⟨y,m,p,h⟩ := e x b
  exact ⟨y,m,p,fun q t => h q (Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide) l))⟩

theorem collapse (a : CollatzConjecture) (p : 2≤d) (k : Nat) :
    ∃ N, ∀ n, N≤n → Small (Within n) d k 2 := by
  obtain ⟨N,u⟩ := preserves d k
  have high : 1<2^d := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<d by omega)
  refine ⟨N,fun n h => ⟨[0,1],by decide,fun x hx => ?_⟩⟩
  by_cases e : x=0
  · subst x
    exact ⟨0,by simp,hx,fun _ _ => Iff.rfl⟩
  refine ⟨1,by simp,high,(u n h x hx 1 high).mpr ?_⟩
  exact fun _ _ => ⟨fun _ => conjecture_iff.mp a _ (by omega),
    fun _ => conjecture_iff.mp a _ (by omega)⟩

theorem persistent (no : ¬CollatzConjecture) (d : Nat) :
    ∃ K N, ∀ k n, K≤k → N≤n → ¬Small (Within n) d k d := by
  obtain ⟨K,z⟩ := stable_rows d
  obtain ⟨N,t⟩ := z K (Nat.le_refl _)
  refine ⟨K,N,fun k n h l a => ?_⟩
  obtain ⟨xs,count,cover⟩ := a.narrow h
  apply no
  apply union_regular.mp
  refine short_layer (d:=d) (fs:=xs.map (sectionAt reaches 2 d)) reaches_invariant ?_
    (by simpa using count)
  intro x fit
  obtain ⟨y,m,p,e⟩ := cover x fit
  exact List.mem_map.mpr ⟨y,m,((t n l x fit y p).mp e).symm⟩

theorem thin_tables (p : 2≤d) :
    (∀ M, ∃ k n, M≤k ∧ M≤n ∧ Small (Within n) d k d) ↔ CollatzConjecture := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro no
    obtain ⟨K,N,h⟩ := persistent no d
    obtain ⟨k,n,l,b,s⟩ := a (K+N)
    exact h k n (by omega) (by omega) s
  · intro a M
    obtain ⟨N,h⟩ := collapse a p M
    obtain ⟨xs,r,left⟩ := h (N+M) (by omega)
    exact ⟨M,N+M,by omega,by omega,xs,by omega,left⟩

end Collatz.Basin

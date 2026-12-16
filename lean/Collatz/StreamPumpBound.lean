import Collatz.StreamPump

/-!
# A long path forces a repeated symbol

Assume a symbol can produce $n$ zeros but fails at $n+D$ for
the common increment. Walk down through a child contributing
a long run of zeros. Failure passes to this child, since any
longer yield there would give a longer yield at the root.
No symbol on our path can appear twice. Otherwise the part of
the derivation between its two occurrences could be repeated.

With $r$ nonterminals and at most $b$ children per production,
$n>(b+1)^r$ would force $r+1$ distinct symbols. This loose
bound also handles rules with no children.
-/

namespace Collatz.Separation.Grammar

variable {Q : Type} (g : Grammar Q) {D : Nat}

theorem chain (same : g.Common D) (r : Nat) {a : Q} {n : Nat} (z : g.yields a n)
    (bad : ¬g.yields a (n+D)) (long : (g.bound+1)^r<n) :
    ∃ L : List Q, L.length=r+1 ∧ L.Nodup ∧ ∀ b∈L, ∃ e, g.around a b e := by
  have self (c : Q) : g.around c c 0 := by intro i p; exact p
  induction r generalizing a n with
  | zero =>
    exact ⟨[a],rfl,by simp,by intro b h; simp at h; exact ⟨0,h ▸ self a⟩⟩
  | succ r ih =>
    have big : g.bound*(g.bound+1)^r+1<n := by
      rw [Nat.pow_succ',Nat.succ_mul] at long
      have : 0<(g.bound+1)^r := Nat.pow_pos (Nat.succ_pos _)
      omega
    obtain ⟨b,i,d,gt,y,e,pos,h⟩ := g.child z big
    have fail : ¬g.yields b (i+D) := by
      intro p
      apply bad
      rw [show n+D=i+D+d by omega]
      exact h _ p
    obtain ⟨L,len,fresh,u⟩ := ih y fail gt
    have outer (c : Q) (m : c∈L) : ∃ t, 0<t ∧ g.around a c t := by
      obtain ⟨s,v⟩ := u c m
      refine ⟨s+d,by omega,?_⟩
      intro j p
      rw [← Nat.add_assoc]
      exact h _ (v j p)
    have distinct : a∉L := fun m => bad (same a (outer a m) n z)
    refine ⟨a::L,by simp [len],List.nodup_cons.mpr ⟨distinct,fresh⟩,?_⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨0,self _⟩
    · obtain ⟨i,_,p⟩ := outer c t
      exact ⟨i,p⟩

def cutoff := (g.bound+1)^g.alphabet.length

theorem unary (same : g.Common D) {a : Q} {n : Nat}
    (z : g.yields a n) (long : g.cutoff<n) : g.yields a (n+D) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,len,fresh,_⟩ := g.chain same _ z bad long
  have h := fresh.length_le_of_subset (l₂:=g.alphabet) (fun _ _ => g.finite _)
  omega

theorem extend (same : g.Common D) {s : List Q} {n : Nat}
    (z : g.zeros s n) (long : s.length*g.cutoff<n) : g.zeros s (n+D) := by
  obtain ⟨a,i,d,l,p,e,f⟩ := g.long_piece z long
  rw [show n+D=i+D+d by omega]
  exact f _ (g.unary same p l)

/-!
# Putting the prefix back

After any run that accepts a nonempty prefix followed by
a long enough string of zeros, we can extend the zero part.
The length needed is at most a constant times the length of
the prefix. We can now apply the first argument of the chapter.
-/

theorem repeats : Repeats g.language := by
  obtain ⟨d,p,same⟩ := g.common
  refine ⟨(g.bound+1)*(g.cutoff+1),d,p,?_⟩
  intro n x pos fit j large hit
  rcases hit with impossible|run
  · omega
  obtain ⟨s,u,v⟩ := (g.append _ _ _ _ _).mp run
  have small : s.length≤(g.bound+1)*n := by
    have l := g.size u
    rw [List.length_singleton] at l
    rw [Nat.succ_mul]
    omega
  have l : s.length*g.cutoff<j := by
    have w := Nat.mul_le_mul_right g.cutoff small
    rw [Nat.mul_right_comm,Nat.mul_succ] at large
    have : 0<(g.bound+1)*n := Nat.mul_pos (Nat.succ_pos _) pos
    omega
  right
  rw [Nat.add_assoc,g.append]
  refine ⟨s,u,?_⟩
  rw [Nat.div_eq_of_lt fit] at v ⊢
  exact g.extend same v l

theorem separator (covers : Covers g.language) (blocks : Blocks g.language) : LogTime :=
  necessary covers blocks g.repeats

end Collatz.Separation.Grammar

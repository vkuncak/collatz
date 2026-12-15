import Collatz.BandTable

/-!
# Every failure supplies a key

Follow the trajectory from its first odd input to its
26th. Each transition uses at most two program steps.
The possible interval still contains the true value,
the ternary congruence gains one digit and reading the
last digit backwards recovers the same preceding odd
input (`Band.cover`).

Thus any missed start has an odd midpoint $z$
with all three properties (`Band.key_at_middle`).

1. Its key $zD^{-1}\bmod P$ is in the table.
2. Its next 36 steps stay high.
3. Reconstructing the 25 transitions from $z$
   would expose the missed start.

This implication is why a small computation can
certify the entire interval.
-/

namespace Collatz.Band

theorem cover (j i x r a b : Nat) (A : Table)
    (size : A.size=bins) (len : i+j=25)
    (d : Tall (2*j+36) x) (o : x%2=1)
    (u : Window a b x) (h : Key i x r) (e : back i x=false) :
    ∃ z, Hit (build j a b r A) z := by
  induction j generalizing i x r a b A with
  | zero =>
    have p : i=25 := by omega
    subst i
    have f : r=x*unit%P := by
      have k : r%P=x*unit%P := h.2
      rwa [Nat.mod_eq_of_lt h.1] at k
    refine ⟨x,o,d,e,?_⟩
    rw [build,← f]
    simp only [u.live,↓reduceIte]
    exact push_mem h.1 size
  | succ j ih =>
    have l : i<25 := by omega
    obtain ⟨y,v,odd,tall⟩ := next_odd (t:=2*j+36) (by omega) d o
    have f := back_next v d.start e
    let B := build j (3*a/2) (min Q ((3*b+1)/2)) (half ((3*r+unit)%P)) A
    let C := build j (max (Q/4) (3*a/4)) (min (Q/2) ((3*b+3)/4))
      (half (half ((3*r+unit)%P))) B
    have AB : Keeps A B := build_keeps ..
    have BC : Keeps B C := build_keeps ..
    rw [build]
    simp only [u.live,↓reduceIte]
    cases v with
    | rise eq =>
      obtain ⟨z,g⟩ := ih _ _ _ _ _ A size (by omega) tall odd
        (u.rise tall.start eq) (h.rise l eq) f
      exact ⟨z,((BC.trans (build_keeps ..)).hit g)⟩
    | pair eq small =>
      obtain ⟨z,g⟩ := ih _ _ _ _ _ B (AB.size.trans size) (by omega) tall odd
        (u.pair tall.start eq small) (h.pair l eq) f
      exact ⟨z,(build_keeps ..).hit g⟩
    | wrap eq small =>
      exact ih _ _ _ _ _ C ((AB.trans BC).size.trans size) (by omega) tall odd
        (u.wrap tall.start eq) (h.wrap l eq) f

theorem key_at_middle {x : Nat} (a : High x) (e : both x=false) :
    ∃ z, Hit (build 25 (Q/4) Q 0 (Array.replicate bins [])) z := by
  obtain ⟨y,o,d,p⟩ := initial a e
  exact cover 25 0 y 0 _ _ _ Array.size_replicate rfl d o (whole d.start)
    ⟨by decide,by simp [Nat.mod_one]⟩ p

end Collatz.Band

import Collatz.StreamSolo
import Collatz.WindowSpace

/-!
# Prefixes safe under every choice of the next bits

Fix a word $u$ of length $n$. Its low address $r$ determines
the first $n$ parities for *every* $x=r+2^n A$.
The next $m$ parities depend on $A$. In particular they are
not independent free bits when $A$ is fixed.

Here is how we handle that dependence. Ask for words $u$ for
which **every** continuation of length $m$ still wins
(`Obdd.WinsAll`). Then the actual forced continuation works,
even if a different high part is chosen for each word.
All corresponding starts win through time $n+m$. Next we
show there are many such words.
-/

namespace Collatz.Obdd

open ResidueProduct Multiplier DropScan Coordinated

def WinsAll (m : Nat) (u : Word) :=
  Live u ∧ ∀ v : Word, v.length=m → Live (u++v)

variable {n m x A : Nat} {u : Word}

theorem matches_lift (u : Word) (A : Nat) :
    matchesWord (address u+2^u.length*A) u := ((source_path u).periods A).matches

theorem win_forced (p : WinsAll m u) (h : matchesWord x u) :
    ¬Loss x (u.length+m) := by
  obtain ⟨v,l,e⟩ := path_word (walk u.length x) m
  have a := p.2 v l
  have full : matchesWord x (u++v) := CleanReturn.match_append.mpr ⟨h,e.matches⟩
  change ¬Loss (address (u++v)) (u++v).length at a
  rw [position_mod full,← loss_word,List.length_append,l] at a
  exact a

theorem all_lifts (p : WinsAll m u) (A : Nat) :
    ¬Loss (address u+2^u.length*A) (u.length+m) :=
  win_forced p (matches_lift u A)

theorem no_smaller (p : WinsAll m u) (A : Nat)
    (odd : OddPrefixes (address u+2^u.length*A) (u.length+m)) :
    Solo (u.length+m) (address u+2^u.length*A) :=
  both_clocks (all_lifts p A) odd

theorem one_per_residue (a : u.length=n) (A : Nat) :
    (address u+2^n*A)%2^n=address u := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [← a];exact address_lt _)]

theorem match_lower (a : u.length=n) (h : matchesWord x u)
    (big : 2^n≤x) (gap : PowerGap.Separation)
    (climb : ¬Coverage.Drops n x) : 2^u.length≤3^ones u := by
  have p := (not_congr (Survival.actual_drop gap big)).mp climb
  have c := prefix_count h (Nat.le_refl _)
  rw [List.take_length] at c
  rw [← c]
  exact Nat.le_of_not_gt fun g => p ⟨_,Nat.le_of_eq a,g⟩

end Collatz.Obdd

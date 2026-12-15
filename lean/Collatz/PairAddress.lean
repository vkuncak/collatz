import Collatz.WordGroups
import Collatz.CountWindow

/-!
# One rank computation per group

For this split we can simplify the two halves of the
modular sum. At fixed $h$ the prefix contributes
$-3^{-h}C(u)$. A suffix with $j$ odd inputs contributes
$-2^a3^{-(h+j)}C(v)$ (`DropScan.pair_address`).
In particular the prefix needs no information about $j$.

Use a circular interval for every prefix and add the
answers over $h$ (`DropScan.ranked`). This counts the
accepted words whose addresses are in the input range
(`DropScan.ranks_count`). Splitting each half once more,
as above, lets an implementation generate these two
lists of sums in small portions.
-/

namespace Collatz.DropScan

open ResidueProduct WordGrowth

variable {u v w : Word} {a b t h k : Nat}

def leftTerm (t : Nat) (u : Word) :=
  (factor t (ones u)*C u)%2^t

def rightTerm (t a h : Nat) (v : Word) :=
  (factor t (h+ones v)*(2^a*C v))%2^t

theorem cancel_tail (h j t : Nat) :
    factor t h=factor t (h+j)*3^j%2^t := by
  apply (binaryRoot_eq (odd_three_pow _) (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
    Nat.mul_comm (factor t _),← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mod_eq_zero_of_dvd (binaryRoot_dvd (odd_three_pow _) _ _)

theorem pair_address (u v : Word) (l : u.length=a) (z : v.length=b) (o : ones u=h) :
    address (u++v)=(leftTerm (a+b) u+rightTerm (a+b) a h v)%2^(a+b) := by
  rw [factor_eq,List.length_append,ones_append,C_append,l,z,o,leftTerm,o,rightTerm,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_add,← Nat.mul_assoc _ (3^ones v),
    ← Nat.mod_add_mod,← Nat.mod_mul_mod,← cancel_tail,Nat.mod_add_mod]

variable (P : Nat → Nat → Prop) [DecidableRel P]

def rankedGroup (a b n h : Nat) :=
  byRanks (2^(a+b)) n ((heads P a h).map (leftTerm (a+b)))
    ((tails P a h b).map (rightTerm (a+b) a h))

def ranked (a b n : Nat) := ((List.range (a+1)).map (rankedGroup P a b n)).sum

theorem ranked_group (l : k≤2^(a+b)) (h : Nat) :
    rankedGroup P a b k h =
      ((groupWords P a b h).filter fun w => decide (address w<k)).length := by
  unfold rankedGroup
  rw [pair_count l,groupWords,List.filter_flatMap,List.length_flatMap,List.map_map]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro u r
    change tested _ _ _ _ = _
    rw [tested,List.filter_map,List.filter_map,List.length_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro v s
    dsimp only [Function.comp]
    obtain ⟨m,o,_⟩ := (head_iff P).mp r
    rw [pair_address u v m ((tail_iff P).mp s).1 o]
  · intro p r
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp r
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  intro p r
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp r
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem ranks_count (l : k≤2^(a+b)) :
    ranked P a b k =
      ((together P a b).filter fun w => decide (address w<k)).length := by
  rw [ranked,together,List.filter_flatMap,List.length_flatMap]
  apply congrArg List.sum
  exact List.map_congr_left fun h _ => ranked_group P l h

end Collatz.DropScan

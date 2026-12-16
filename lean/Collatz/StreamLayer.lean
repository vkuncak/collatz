import Collatz.StreamCauchy

/-!
# The bound for a layer of the diagram

Write $B$ for the number of parity words of length $t$
passing the rule **before** the address test. At depth
$a$ each such word lies in one of the $a+1$ groups. Thus
if $W$ is the number of different nonempty remaining
questions, Cauchy–Schwarz and the rectangle bounds give
$$
             W^2\le (a+1)\sum_h W_h^2\le 2(a+1)B .
$$
In particular this bounds the number of actual internal
nodes at that layer, as these give distinct nonempty
questions. This proof does not assume random addresses.
-/

namespace Collatz.Obdd

open DropScan ResidueProduct

def byRise (us : List Word) (h : Nat) := us.filter fun u => decide (ones u=h)

variable {a b N : Nat} {us : List Word} {F : Word → Prop}

theorem Rows.by_count (g : Rows F a us) (h : Nat) : Rows F a (byRise us h) :=
  ⟨g.1.filter _, fun u d => g.2 u (List.mem_filter.mp d).1⟩

theorem count_cover (g : Rows F a us) :
    us.length≤((List.range (a+1)).map (fun h => (byRise us h).length)).sum := by
  have l : us ⊆ (List.range (a+1)).flatMap (byRise us) := by
    intro u p
    have f := (g.2 u p).1
    have r : ones u≤u.length := List.count_le_length
    exact List.mem_flatMap.mpr
      ⟨ones u,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨p,by simp⟩⟩
  exact Nat.le_trans (g.nodup.length_le_of_subset l) (Nat.le_of_eq (List.length_flatMap ..))

variable (P : Nat → Nat → Prop) [DecidableRel P]

theorem square_sum (r : N≤2^(a+b)) (g : Rows (windowTest P (a+b) N) a us)
    (hs : List Nat) :
    ((hs.map (fun h => (byRise us h).length)).map (fun x => x*x)).sum
      ≤2*(hs.flatMap (groupWords P a b)).length := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have l : byRise us h ⊆ heads P a h := by
      intro u j
      obtain ⟨p,q⟩ := List.mem_filter.mp j
      have e : ones u=h := of_decide_eq_true q
      obtain ⟨f,v,c⟩ := g.2 u p
      rw [← e]
      exact (in_group P f c).1
    rw [List.map_cons,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.mul_add]
    exact Nat.add_le_add (group_square P r (g.by_count h) l) ih

theorem layer_square (r : N≤2^(a+b)) (g : Rows (windowTest P (a+b) N) a us) :
    us.length*us.length≤(a+1)*(2*(together P a b).length) := by
  have e := count_cover g
  refine Nat.le_trans (Nat.mul_le_mul e e) (Nat.le_trans (list_cauchy _) ?_)
  rw [List.length_map,List.length_range]
  exact Nat.mul_le_mul_left _ (square_sum P r g _)

end Collatz.Obdd

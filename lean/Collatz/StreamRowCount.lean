import Collatz.StreamRectangle

/-!
# Two ways to bound one group

Keep one representative of each distinct nonempty row.
For $A$ prefixes and $S$ suffixes we can have at most $A$
representatives. By the sector argument there are at most
$2S$. Multiplying gives at most $2AS$ for the **square**
of the number of representatives (`Obdd.group_square`).
-/

namespace Collatz.Obdd

open DropScan ResidueProduct

variable (P : Nat → Nat → Prop) [DecidableRel P]
variable {a b h N : Nat} {us : List Word}

theorem group_product (a b h : Nat) :
    (groupWords P a b h).length=(heads P a h).length*(tails P a h b).length := by
  unfold groupWords
  induction heads P a h with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,ih,
      Nat.add_comm]

theorem few_regions (r : N≤2^(a+b)) (n : Rows (windowTest P (a+b) N) a us)
    (e : us ⊆ heads P a h) : us.length≤2*(tails P a h b).length := by
  by_cases t : us=[]
  · simp [t]
  have pos : 0<(rights P a h b).length := by
    obtain ⟨u,j⟩ := List.exists_mem_of_ne_nil us t
    obtain ⟨_,v,w⟩ := n.2 u j
    have l := ((rectangle P (e j)).mp w).1
    simp only [rights,List.length_map]
    exact List.length_pos_of_mem l
  have nd : (us.map (region P a h b N)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ n.1
    rintro u w x y ⟨v,d⟩ f
    exact d (same_region P r (e x) (e y) f v)
  have sub : us.map (region P a h b N) ⊆ List.range (2*(rights P a h b).length) := by
    intro i u
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
    exact List.mem_range.mpr (sector_lt pos _ _ _)
  simpa [rights] using nd.length_le_of_subset sub

theorem group_square (r : N≤2^(a+b)) (n : Rows (windowTest P (a+b) N) a us)
    (e : us ⊆ heads P a h) : us.length*us.length≤2*(groupWords P a b h).length := by
  have l := Nat.mul_le_mul (n.nodup.length_le_of_subset e) (few_regions P r n e)
  rw [group_product,Nat.mul_left_comm]
  exact l

end Collatz.Obdd

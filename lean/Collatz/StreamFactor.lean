import Collatz.StreamMinimumWord

/-!
# A multiplication rule for counting

When a condition on the whole word is the conjunction of two
independent conditions at a fixed split, its count is a product.
Here we use that simple rule with our convention of writing the
second piece in reverse order. This lets us use the same notion
of a positive suffix on either side of the split.

The lemma `OrderWalk.product` is independent of the choice of
conditions. It counts words, without assigning weight to the size
of their binary addresses.
-/

namespace Collatz.OrderWalk

open ResidueProduct DropScan

def joined (i n : Nat) :=
  (fullWords i).flatMap fun L => (fullWords n).map (path L)

theorem match_path {L R U V : Word} (a : L.length=U.length) (e : path L R=path U V) :
    L=U ∧ R=V := by
  have v := congrArg (List.take L.length) e
  rw [path,path,List.take_left,List.take_left' a.symm] at v
  subst U
  simp [path] at e
  exact ⟨rfl,e⟩

theorem joined_perm (i n : Nat) : (joined i n).Perm (fullWords (i+n)) := by
  have nd : (joined i n).Nodup := by
    apply nodup_bind (all_nodup i)
    · intro L _
      unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp _ (all_nodup n)
      exact fun {_ _} ne e => ne (match_path rfl e).2
    · intro L a U b w p q
      obtain ⟨R,_,rfl⟩ := List.mem_map.mp p
      obtain ⟨V,_,e⟩ := List.mem_map.mp q
      exact (match_path (((full_iff ..).mp a).trans ((full_iff ..).mp b).symm) e.symm).1
  apply (List.perm_ext_iff_of_nodup nd (all_nodup _)).mpr
  intro w
  rw [joined,List.mem_flatMap,full_iff]
  constructor
  · rintro ⟨L,l,a⟩
    obtain ⟨R,r,rfl⟩ := List.mem_map.mp a
    rw [size,(full_iff ..).mp l,(full_iff ..).mp r]
  · intro head
    refine ⟨w.take i,(full_iff ..).mpr (List.length_take_of_le (by omega)),?_⟩
    exact List.mem_map.mpr ⟨(w.drop i).reverse,(full_iff ..).mpr (by simp [head]),by simp [path]⟩

theorem product (i n : Nat) (test left right : Word → Bool)
    (cuts : ∀ L R, L.length=i → R.length=n → (test (path L R)=true ↔
      left L=true ∧ right R=true)) :
    (fullWords (i+n)).countP test =
      (fullWords i).countP left * (fullWords n).countP right := by
  rw [← (joined_perm i n).countP_eq,joined]
  have h : ∀ L ∈ fullWords i, L.length=i := fun _ g => (full_iff ..).mp g
  generalize fullWords i=xs at h ⊢
  induction xs with
  | nil => simp
  | cons L ls ih =>
    have e := h L (List.mem_cons_self ..)
    rw [List.flatMap_cons,List.countP_append,List.countP_map,ih (fun _ g => h _ (.tail _ g)),
      List.countP_cons,Nat.add_mul,Nat.add_comm]
    congr 1
    split
    · next p =>
      rw [Nat.one_mul]
      apply List.countP_congr
      exact fun R a => (cuts L R e ((full_iff ..).mp a)).trans (and_iff_right p)
    · next p =>
      rw [Nat.zero_mul,List.countP_eq_zero]
      exact fun R a g => p (((cuts L R e ((full_iff ..).mp a))).mp g).1

end Collatz.OrderWalk

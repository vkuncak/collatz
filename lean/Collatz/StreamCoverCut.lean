import Collatz.StreamCross

/-!
# What can a machine remember across a cut?

Split each input into a low word and a high word. A state
$q$ can connect some low words to some high words. If it
connects two successful pairs, it also connects both
crossed pairs. In a table indexed by low and high words,
the pairs using this state form a rectangle of ones.

We even allow the machine to have **many** possible states
at the cut, accepting if some state works. This is a
nondeterministic choice. A rectangle cover (`Basin.Cover`)
is enough to model all such choices. In particular this
bound charges only for the states available **at the cut**.
It costs nothing to know the length of the input or the
current position.

Consider a set of successful pairs in which for any two
different pairs at least one crossed combination fails.
Each rectangle covers at most one of them. We will reuse
this counting argument with another clock.
-/

namespace Collatz.Basin

structure Cover {A B Q : Type} (test : A → B → Prop) (states : List Q) where
  left : A → Q → Prop
  right : B → Q → Prop
  spec : ∀ a b, test a b ↔ ∃ q ∈ states, left a q ∧ right b q

variable {A B Q I : Type} {test : A → B → Prop} {states : List Q}

theorem distinct_choices {good : I → Q → Prop} {is : List I} (nd : is.Nodup)
    (choose : ∀ i ∈ is, ∃ q ∈ states, good i q)
    (unique : ∀ i ∈ is, ∀ j ∈ is, ∀ q, good i q → good j q → i=j) :
    is.length≤states.length := by
  cases states with
  | nil =>
    cases is with
    | nil => omega
    | cons i rest =>
      obtain ⟨_,e,_⟩ := choose i (List.mem_cons_self ..)
      contradiction
  | cons q qs =>
    have picks (i : I) : ∃ r, i∈is → r∈q::qs ∧ good i r := by
      by_cases a : i∈is
      · obtain ⟨r,t,e⟩ := choose i a
        exact ⟨r,fun _ => ⟨t,e⟩⟩
      · exact ⟨q,fun p => False.elim (a p)⟩
    let f (i : I) := Classical.choose (picks i)
    have h (i : I) (a : i∈is) : f i∈q::qs ∧ good i (f i) := Classical.choose_spec (picks i) a
    have n : (is.map f).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ nd
      intro i j a b ne e
      exact ne (unique i a j b _ (h i a).2 (e.symm ▸ (h j b).2))
    have sub : is.map f ⊆ q::qs := by
      intro x m
      obtain ⟨i,e,rfl⟩ := List.mem_map.mp m
      exact (h i e).1
    simpa using n.length_le_of_subset sub

theorem Cover.lower (c : Cover test states) {is : List I} (nd : is.Nodup)
    (a : I → A) (b : I → B)
    (yes : ∀ i ∈ is, test (a i) (b i))
    (cross : ∀ i ∈ is, ∀ j ∈ is, test (a i) (b j) → test (a j) (b i) → i=j) :
    is.length≤states.length := by
  apply distinct_choices (good:=fun i q => q∈states ∧ c.left (a i) q ∧ c.right (b i) q) nd
  · intro i m
    obtain ⟨q,t,h⟩ := (c.spec ..).mp (yes i m)
    exact ⟨q,t,t,h⟩
  · rintro i u j v q ⟨s,l,r⟩ ⟨_,l',r'⟩
    exact cross i u j v ((c.spec ..).mpr ⟨q,s,l,r'⟩) ((c.spec ..).mpr ⟨q,s,l',r⟩)

def cut (S : Question) (d t x y : Nat) := x<2^d ∧ y<2^t ∧ S (x+2^d*y)

theorem Matrix.lower {S : Question} {d t m : Nat} (a : Matrix S d t m)
    (c : Cover (cut S d t) states) : m≤states.length := by
  obtain ⟨lo,hi,fit,ok⟩ := a
  rw [← List.length_range (n:=m)]
  apply c.lower List.nodup_range lo hi
  · intro i u
    have l := List.mem_range.mp u
    exact ⟨(fit _ l).1,(fit _ l).2,(ok i i l l).mpr rfl⟩
  · exact fun i u j v h _ => (ok i j (List.mem_range.mp u) (List.mem_range.mp v)).mp h.2.2

end Collatz.Basin

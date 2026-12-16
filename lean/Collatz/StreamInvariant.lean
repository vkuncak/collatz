import Collatz.StreamAncestors

/-!
# An exact tradeoff between depth and clauses

Take the first $b$ entries in the list of ancestors. For each one
write a clause requiring at least one bit of disagreement. Ignore
entries that are too large (`Clauses.point` has an empty excluded set
for those entries at every positive width). If the next ancestor
no longer fits, these clauses suffice.

A word survives (`Clauses.survives`) if **each** allowed invariant
accepts it. We may use a different invariant to exclude each bad word.
We do not demand that the intersection itself have a small formula.
-/

namespace Collatz.Clauses

variable {x y z w k b : Nat} {cs : List Cube}

def point (w x : Nat) : Cube := fun i v => x<2^w ∧ x.testBit i=v

theorem inside_point (p : 0<w) :
    Inside w (point w x) z ↔ z<2^w ∧ x=z := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,Nat.eq_of_testBit_eq fun i => ?_⟩
    by_cases lt : i<w
    · exact (h i lt).2
    · have ge := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt lt)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h 0 p).1 ge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f ge)]
  · rintro ⟨f,rfl⟩
    exact ⟨f,fun _ _ => ⟨f,rfl⟩⟩

def block (w k b y : Nat) := (List.range b).map (fun i => point w (ancestor k y i))

theorem blocked (p : 0<w) : Excluded w (block w k b y) z ↔
    z<2^w ∧ ∃ i<b, ancestor k y i=z := by
  constructor
  · rintro ⟨c,h,a⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have eq := (inside_point p).mp a
    exact ⟨eq.1,i,List.mem_range.mp hi,eq.2⟩
  · rintro ⟨l,i,hi,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,(inside_point p).mpr ⟨l,rfl⟩⟩

theorem sound_block (p : 0<w) (m : y%3=0) (last : 2^w≤2^(k*b)*y) :
    Sound w k (block w k b y) := by
  constructor
  · intro z hz
    obtain ⟨_,i,_,rfl⟩ := (blocked p).mp hz
    rw [ancestor,Nat.mul_mod,m]
    simp
  · intro x z e hz
    obtain ⟨_,i,lt,rfl⟩ := (blocked p).mp hz
    have mult : ancestor k y i % 3 = 0 := by rw [ancestor,Nat.mul_mod,m]; simp
    have eq := (unique_source mult).mp e.2.2
    rw [← next_source] at eq
    refine (blocked p).mpr ⟨e.1,i+1,?_,eq.symm⟩
    apply Classical.byContradiction
    intro ge
    have endpt : i+1=b := by omega
    rw [endpt,ancestor] at eq
    have := e.1
    omega

theorem exact_survivors (p : 0<k) (q : 0<b) (a : 0<y) (fits : y<2^w) :
    survives w k b y ↔ y%3≠0 ∨ 2^(k*b)*y<2^w := by
  constructor
  · intro h
    by_cases m : y%3=0
    · right
      apply Classical.byContradiction
      intro no
      have pos : 0<w := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.pow_zero] at fits; omega)
      exact h _ (by simp [block]) (sound_block pos m (Nat.le_of_not_gt no))
        ((blocked pos).mpr ⟨fits,0,q,origin k y⟩)
    · exact Or.inl m
  · rintro (unit|l)
    · exact fun _ _ s bad => unit (s.1 y bad)
    · exact too_few p a l

theorem excludes_zero (q : 0<b) : ¬ survives w k b 0 := by
  intro h
  cases w with
  | zero =>
    refine h [point 0 0] q ⟨?_,?_⟩ ⟨_,List.mem_cons_self,⟨by decide,fun _ hi => by omega⟩⟩
    · rintro z ⟨_,_,l,_⟩
      simp at l
      omega
    · intro u v e _
      exact ⟨_,List.mem_cons_self,e.1,fun i l => by omega⟩
  | succ w =>
    let cs := [point (w+1) 0]
    have eq : ∀ x, Excluded (w+1) cs x ↔ x=0 := by
      intro x
      simp [Excluded,cs,inside_point (Nat.succ_pos w)]
      constructor
      · exact fun h => h.2.symm
      · intro e
        subst x
        exact ⟨Nat.two_pow_pos _,rfl⟩
    refine h cs q ⟨?_,?_⟩ ((eq 0).mpr rfl)
    · intro z hz
      rw [(eq z).mp hz]
    · intro u v e hv
      apply (eq u).mpr
      have hit := e.2.2
      rw [(eq v).mp hv,unique_source (by decide : 0%3=0),Nat.mul_zero] at hit
      exact hit

/-- The smallest positive multiple already tests the entire width. -/
theorem threshold (p : 0<k) (q : 0<b) :
    (∀ y, y<2^w → survives w k b y → y%3≠0) ↔ w≤k*b+1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have l : 2^(k*b+2)≤2^w := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_add] at l
    have a := Nat.two_pow_pos (k*b)
    exact h 3 (by omega) (too_few p (by decide) (by omega)) rfl
  · intro l y f kept m
    have nz : y≠0 := by
      intro e
      subst y
      exact excludes_zero q kept
    have bad := ((exact_survivors p q (Nat.pos_of_ne_zero nz) f).mp kept).resolve_left
      (fun ne => ne m)
    have high := Nat.pow_le_pow_right (by decide : 0<2) l
    rw [Nat.pow_succ] at high
    have low := Nat.mul_le_mul_left (2^(k*b)) (show 2≤y by omega)
    omega

theorem equal_budget {k' b' : Nat} (p : 0<k) (q : 0<b)
    (r : 0<k') (s : 0<b') (same : k*b=k'*b') (f : y<2^w) :
    survives w k b y ↔ survives w k' b' y := by
  cases y with
  | zero => exact iff_of_false (excludes_zero q) (excludes_zero s)
  | succ y =>
    rw [exact_survivors p q (Nat.succ_pos _) f,
      exact_survivors r s (Nat.succ_pos _) f,same]

theorem misses_three (p : 0<k) (b : Nat) : survives (k*b+2) k b 3 := by
  apply too_few p (by decide)
  rw [Nat.pow_add]
  have := Nat.two_pow_pos (k*b)
  omega

/-!
## A change of alphabet

If we attach a flag for membership in the initial set, the invariant
is one test of the flag at **every** width. This is a regular change
of encoding. A finite automaton can track the residue modulo three
because successive binary place values alternate between 1 and 2
modulo three. Only consistent encodings enter our initial set or
participate in transitions. The arithmetic justification is
`Clauses.source_multiple`.

The large gap comes from expressing a global property in individual
bit tests. A small recognizer for the property and small clauses for
induction are different resources.

## Exercise 66.1

**Statement.** If $w=8$ and $k=2$, we need four clauses in the
intersection method. How many clauses would a **single** invariant
need to exclude all the multiples of 3 including 0?

<details class="proof" markdown="1">
<summary>Solution</summary>

There are 86 multiples in the interval from 0 through 255. Each
clause can exclude at most one, and excluding those 86 singletons
is inductive by the unique predecessor formula.

</details>
-/

end Collatz.Clauses

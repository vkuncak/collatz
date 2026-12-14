import Collatz.Direct
import Collatz.ClassImage
import Collatz.OddSection

/-!
# Executable landing maps on odd indices or on a single binary class

We can retain zero and just the odd indices, or zero and the single class
$83\bmod128$. For the single class, the map on retained indices
(`SingleClass.R`) still uses the old coordinates. Number the positive
representatives $83,211,339,\ldots$ consecutively from 1
(`SingleClass.encode`). The map on those labels (`SingleClass.G`) decodes a
label, takes one compressed step and encodes the answer.

The more selective test (`Selected.H`) keeps a representative only if its
image $f$ has some source between 1 and $f$ (`Selected.Target`). That bounded
condition recognizes targets of nondecreasing edges of the original map.
-/

namespace Collatz.ClassImage

/-- Use only the target f, avoiding a second trajectory evaluation. -/
def representative (f : Nat) := 128*inverse f+83

theorem recovers {j : Nat} (r : j%128 = 83) :
    representative (indexStep j) = j := by
  have a : 128*(j/128)+83 = j := by omega
  have e := left (j/128)
  rw [a] at e
  unfold representative
  rwa [e]

theorem chosen {k : Nat} (p : 0 < k) (ge : k ≤ indexStep k) :
    representative (indexStep k) = OddSource.choose k := by
  obtain ⟨r,_,e⟩ := OddSource.choose_spec p ge
  exact (congrArg representative e.symm).trans (recovers r)

theorem even {k : Nat} (p : 0 < k) (e : k%2 = 0) (ge : k ≤ indexStep k) :
    representative (indexStep k) = OddSource.pick k := by
  rw [chosen p ge]
  unfold OddSource.choose OddSource.universal OddSource.pick
  rw [ite_eq_left (show point k%2 = 0 by unfold point; omega)]

end Collatz.ClassImage

namespace Collatz.OddSource

/-- Choose the replacement for an even omitted index from its image alone. -/
def direct : Deletion.Direct rule where
  pick _ f := ClassImage.representative f
  valid := by
    intro k h ge
    rw [ClassImage.even h.2 h.1 ge]
    obtain ⟨a,_,b⟩ := pick_spec h.1 h.2 ge
    exact ⟨fun g => by have := g.1; omega,b⟩

/-- Alternative implementation using only the already known image.
The 25-step bound concerns the representative's next first return.
This alternative need not satisfy the linear bound in the original k. -/
def viaImage : Deletion.Direct rule where
  pick _ f := OddSection.preimage f
  valid := by
    intro k _ _
    have := OddSection.odd (indexStep k)
    exact ⟨fun g => by have := g.1; omega,OddSection.right _⟩

theorem same_time (k t : Nat) :
    orbit direct.retainedStep t k = 0 ↔ orbit viaImage.retainedStep t k = 0 :=
  (direct.orbit_zero_iff k t).trans (viaImage.orbit_zero_iff k t).symm

theorem odd_map (k : Nat) : direct.retainedStep k = 0 ∨ direct.retainedStep k%2 = 1 := by
  have h : ¬ (direct.retainedStep k%2 = 0 ∧ 0 < direct.retainedStep k) :=
    direct.retainedStep_mem k
  omega

theorem bound (k : Nat) : direct.normalize k ≤ 144*k+115 :=
  direct.normalize_bound (by
    intro j h ge
    change ClassImage.representative (indexStep j) ≤ 144*j+115
    rw [ClassImage.even h.2 h.1 ge]
    exact (pick_spec h.1 h.2 ge).2.1) k

theorem odd_iff : (∀ k, k%2 = 1 → Reaches indexStep k 0) ↔ CollatzConjecture := by
  constructor
  · intro h
    apply index_conjecture_iff.mp
    intro k
    apply (direct.normalize_reaches_iff k).mp
    have hn : ¬ (direct.normalize k%2 = 0 ∧ 0 < direct.normalize k) :=
      (direct.normalize_spec k).1
    by_cases eq : direct.normalize k = 0
    · exact ⟨0,eq⟩
    exact h _ (by omega)
  · exact fun h k _ => index_conjecture_iff.mpr h k

end Collatz.OddSource

namespace Collatz.SingleClass

/-- Keep zero and exactly the positive indices congruent to 83 modulo 128. -/
def rule : Deletion where
  omitted k := k%128 ≠ 83 ∧ 0 < k
  test := fun _ => inferInstance
  bound k := 192*k+147
  zero := by decide
  large := by intro k; omega
  mono := by intro k j h; omega
  replace_index := by
    intro k h
    rcases OddSource.single_class h.2 with lt | ⟨j,o,b,t⟩
    · exact .inl lt
    exact .inr ⟨j,fun g => g.1 o,b,t⟩

/-- For a nondecreasing step from an omitted index, recover its replacement from the target. -/
def direct : Deletion.Direct rule where
  pick _ f := ClassImage.representative f
  valid := by
    intro k h ge
    rw [ClassImage.chosen h.2 ge]
    obtain ⟨a,_,b⟩ := OddSource.choose_spec h.2 ge
    exact ⟨fun g => g.1 a,b⟩

/-- Follow skipped decreases until the index is retained or has a replacement in
the single class. -/
abbrev normalize := direct.normalize
/-- The induced map on zero and the indices congruent to 83 modulo 128. Take one
$F$ step and normalize. -/
abbrev R := direct.retainedStep

theorem bound (k : Nat) : normalize k ≤ 192*k+147 :=
  direct.normalize_bound (by
    intro j h ge
    change ClassImage.representative (indexStep j) ≤ 192*j+147
    rw [ClassImage.chosen h.2 ge]
    exact (OddSource.choose_spec h.2 ge).2.1) k

theorem kept (k : Nat) : ¬ rule.omitted k ↔ k = 0 ∨ k%128 = 83 := by
  change (¬ (k%128 ≠ 83 ∧ 0 < k)) ↔ _
  omega

theorem closed (k : Nat) : R k = 0 ∨ R k%128 = 83 :=
  (kept _).mp (direct.retainedStep_mem k)

theorem reaches_iff (k : Nat) : Reaches R k 0 ↔ Reaches indexStep k 0 :=
  direct.reaches_iff k

theorem no_slower {k t : Nat} (h : orbit indexStep t k = 0) :
    ∃ j ≤ t, orbit R j k = 0 := direct.no_slower h

theorem positive_cycle_iff :
    (∃ k, 0 < k ∧ Periodic R k) ↔ ∃ k, 0 < k ∧ Periodic indexStep k :=
  direct.positive_cycle_iff

theorem through {K : Nat}
    (h : ∀ j, j%128 = 83 → j ≤ 192*K+147 → Reaches indexStep j 0) :
    ∀ k, k ≤ K → Reaches indexStep k 0 := by
  apply rule.through
  intro j mem le
  rcases (kept j).mp mem with eq | r
  · exact ⟨0,eq⟩
  exact h _ r le

theorem sufficient : (∀ j, j%128 = 83 → Reaches indexStep j 0) ↔ CollatzConjecture := by
  constructor
  · intro h
    exact index_conjecture_iff.mp (fun k => through (fun j r _ => h j r) k (Nat.le_refl _))
  · exact fun h k _ => index_conjecture_iff.mpr h k

/-!
## Renumbering the remaining inputs, keeping the terminal value zero

For example, label 2 means index $128+83=211$ (`SingleClass.decode`).
The corresponding visit is $27\cdot211+20=5717$. The label, the
index and the number on the shortcut trajectory are three
coordinates for the same state.

One step of $G$ decodes the label, applies $R$ and encodes the
result. After any number of steps, decoding gives exactly the
corresponding iterate of $R$ (`SingleClass.decode_orbit`). Zero
is fixed. Thus all labels reach zero exactly when the Collatz
conjecture holds (`SingleClass.G_conjecture`). The same change
of coordinates preserves the existence of a positive cycle
(`SingleClass.G_positive_cycle`).
-/

/-- Enumerate the retained indices in order, starting with $0,83,211,339,\ldots$. -/
def decode : Nat → Nat
  | 0 => 0
  | m+1 => 128*m+83

/-- The position of a retained index in that enumeration, with zero in position zero. -/
def encode (j : Nat) := if j = 0 then 0 else j/128+1

/-- The map $R$ in consecutive integer coordinates. Decode a position, take one
retained step, then encode again. -/
def G (m : Nat) := encode (R (decode m))

theorem decode_encode {j : Nat} (h : j = 0 ∨ j%128 = 83) : decode (encode j) = j := by
  unfold encode
  split
  · exact (show 0 = j by omega)
  rw [decode]; omega

theorem encode_decode (m : Nat) : encode (decode m) = m := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [decode,encode,ite_eq_right (by omega)]
    omega

theorem decode_orbit (t m : Nat) : decode (orbit G t m) = orbit R t (decode m) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit_succ,orbit_succ,G,decode_encode (closed _),ih]

theorem G_zero : G 0 = 0 := by
  change encode (direct.retainedStep 0) = 0
  rw [direct.retainedStep_zero]
  rfl

theorem G_reaches (m : Nat) : Reaches G m 0 ↔ Reaches indexStep (decode m) 0 := by
  rw [← reaches_iff]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,by rw [← decode_orbit,e]; rfl⟩
  · rintro ⟨t,e⟩
    refine ⟨t,?_⟩
    have h := congrArg encode ((decode_orbit t m).trans e)
    rwa [encode_decode,show encode 0 = 0 by rfl] at h

theorem G_conjecture : (∀ m, Reaches G m 0) ↔ CollatzConjecture := by
  constructor
  · intro h
    apply sufficient.mp
    intro j r
    rw [← decode_encode (.inr r)]
    exact (G_reaches _).mp (h _)
  exact fun h m => (G_reaches m).mpr (index_conjecture_iff.mpr h _)

theorem G_positive_cycle :
    (∃ m, 0 < m ∧ Periodic G m) ↔ ∃ k, 0 < k ∧ Periodic indexStep k := by
  rw [← positive_cycle_iff]
  constructor
  · rintro ⟨m,p,t,h,e⟩
    refine ⟨decode m,?_,t,h,by rw [← decode_orbit,e]⟩
    cases m <;> simp only [decode] <;> omega
  · rintro ⟨j,p,t,h,e⟩
    have a : j = 0 ∨ j%128 = 83 := by
      cases t with
      | zero => omega
      | succ t => rw [orbit_succ] at e; exact e ▸ closed _
    refine ⟨encode j,by unfold encode; split <;> omega,t,h,?_⟩
    have b := decode_orbit t (encode j)
    rw [decode_encode a,e] at b
    have w := congrArg encode b
    rwa [encode_decode] at w

end Collatz.SingleClass

namespace Collatz.Selected

/-- Positive targets actually reached by a nondecreasing step. -/
def Target (f : Nat) : Prop :=
  ∃ k : Fin (f+1), 0 < k.val ∧ indexStep k.val = f

instance (f : Nat) : Decidable (Target f) := by unfold Target; infer_instance

/-- Keep an index $j$ in the single class if its image has a positive preimage no
greater than that image. -/
def H (j : Nat) := j%128 = 83 ∧ Target (indexStep j)

instance (j : Nat) : Decidable (H j) := by unfold H; infer_instance

theorem pick {k : Nat} (p : 0 < k) (ge : k ≤ indexStep k) :
    H (OddSource.choose k) ∧ OddSource.choose k ≤ 192*k+147 ∧
    indexStep (OddSource.choose k) = indexStep k := by
  obtain ⟨a,b,c⟩ := OddSource.choose_spec p ge
  refine ⟨⟨a,?_⟩,b,c⟩
  rw [c]
  exact ⟨⟨k,by omega⟩,p,rfl⟩

/-- Keep zero and only the indices passing the extra image test $H$. -/
def rule : Deletion where
  omitted k := 0 < k ∧ ¬ H k
  test := fun _ => inferInstance
  bound k := 192*k+147
  zero := fun h => Nat.lt_irrefl _ h.1
  large := by intro k; omega
  mono := by intro k j h; omega
  replace_index := by
    intro k h
    by_cases lt : indexStep k < k
    · exact .inl lt
    obtain ⟨a,b,c⟩ := pick h.1 (by omega)
    exact .inr ⟨_,fun g => g.2 a,b,c⟩

/-- Reconstruct the retained replacement from the image of a nondecreasing step. -/
def direct : Deletion.Direct rule where
  pick _ f := ClassImage.representative f
  valid := by
    intro k h ge
    rw [ClassImage.chosen h.1 ge]
    obtain ⟨a,_,b⟩ := pick h.1 ge
    exact ⟨fun g => g.2 a,b⟩

theorem closed (k : Nat) : direct.retainedStep k = 0 ∨ H (direct.retainedStep k) := by
  have h := direct.retainedStep_mem k
  by_cases e : direct.retainedStep k = 0
  · exact .inl e
  exact .inr (Decidable.byContradiction (fun g => h ⟨Nat.pos_of_ne_zero e,g⟩))

theorem through {K : Nat}
    (h : ∀ j, H j → j ≤ 192*K+147 → Reaches indexStep j 0) :
    ∀ k, k ≤ K → Reaches indexStep k 0 := by
  apply rule.through
  intro j mem le
  by_cases e : j = 0
  · exact ⟨0,e⟩
  exact h j (Decidable.byContradiction (fun g => mem ⟨Nat.pos_of_ne_zero e,g⟩)) le

theorem sufficient : (∀ j, H j → Reaches indexStep j 0) ↔ CollatzConjecture := by
  constructor
  · intro h
    exact index_conjecture_iff.mp (fun k => through (fun j r _ => h j r) k (Nat.le_refl _))
  · exact fun h k _ => index_conjecture_iff.mpr h k

theorem unique_source {f : Nat} (h : Target f) :
    H (ClassImage.representative f) ∧ indexStep (ClassImage.representative f) = f ∧
    ∀ j, H j → indexStep j = f → j = ClassImage.representative f := by
  obtain ⟨⟨k,l⟩,p,e⟩ := h
  change indexStep k = f at e
  have ge : k ≤ indexStep k := by omega
  obtain ⟨a,b,c⟩ := pick p ge
  rw [← e,ClassImage.chosen p ge]
  refine ⟨a,c,?_⟩
  intro j hj eq
  rw [← ClassImage.chosen p ge,← eq,ClassImage.recovers hj.1]

end Collatz.Selected

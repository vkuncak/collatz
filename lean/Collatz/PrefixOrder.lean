import Collatz.ThreeHigh

/-!
# Count one representative per value

The [bound on the sum of squares](results.html#r-square-sum)
kept a special set of words. We now want **all** the
values, once each. If a value occurs on several paths,
let the word with fewer rises win. Break ties by shorter
length and then by smaller affine constant $C$
(`ResidueProduct.Precedes`). At equal length and rise
count, $C$ determines the word (`ResidueProduct.C_inj`).

This is a device for adding weights. A winning word can
reach the value later than its first appearance. For example,
a rise takes 5 to 8, but two falls take 32 to 8. Between these
two paths the falls win. If 8 itself is available at time
zero, its empty word beats both.

Why compare the number of rises first? A word $w$ with
$h$ rises has one residue of endpoints modulo $3^h$
(`ResidueProduct.residue`). A preferred word $v$ tests
a divisor of this modulus. As soon as it admits one of
these endpoints, it admits them all. We still have to
test whether its starting point is below $N$.
-/

namespace Collatz.ResidueProduct

def Precedes (v w : Word) : Prop :=
  ones v < ones w ∨ (ones v = ones w ∧
    (v.length < w.length ∨ (v.length = w.length ∧ C v < C w)))

theorem Precedes.le {v w : Word} (p : Precedes v w) : ones v≤ones w := by
  unfold Precedes at p
  omega

theorem Precedes.trans {v w u : Word} (a : Precedes v w) (b : Precedes w u) :
    Precedes v u := by unfold Precedes at *; omega

theorem Precedes.irrefl (w : Word) : ¬ Precedes w w := by unfold Precedes; omega

theorem priority (v w : Word) : Precedes v w ∨ v=w ∨ Precedes w v := by
  by_cases h : v.length=w.length ∧ ones v=ones w ∧ C v=C w
  · exact .inr (.inl (C_inj h.1 h.2.1 h.2.2))
  unfold Precedes
  omega

theorem Precedes.append {v w : Word} (p : Precedes v w) (a : Word) :
    Precedes (v++a) (w++a) := by
  unfold Precedes at *
  rw [ones_append,ones_append,List.length_append,List.length_append,C_append,C_append]
  rcases p with f|⟨e,g|⟨l,k⟩⟩
  · omega
  · omega
  rw [l,e]
  exact .inr ⟨rfl,.inr ⟨rfl,Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left k (Nat.pow_pos (by decide))) _⟩⟩

def Covers (v w : Word) : Prop := ∀ ⦃y⦄, Root w y → Root v y

theorem covers_iff {v w : Word} (h : ones v≤ones w) :
    Covers v w ↔ Root v (residue w) := by
  refine ⟨fun f => f (root_residue w),?_⟩
  intro e y r
  rw [root_iff,← (root_iff w y).mp r,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)] at e
  exact (root_iff v y).mpr e

theorem Line.append {v w : Word} {x y z : Nat} (p : Line v x y) (q : Line w y z) :
    Line (v++w) x z := by
  unfold Line at *
  rw [ones_append,List.length_append,C_append,Nat.pow_add,Nat.pow_add,
    Nat.mul_assoc,q,Nat.mul_add, Nat.mul_left_comm _ (3^ones w) y,p]
  grind

theorem Line.split {v w : Word} {x z : Nat} (p : Line (v++w) x z) :
    ∃ y, Line v x y ∧ Line w y z := by
  obtain ⟨y,q⟩ := p.root.suffix.line
  refine ⟨y,?_,q⟩
  unfold Line at *
  rw [ones_append,List.length_append,C_append,Nat.pow_add,Nat.pow_add,
    Nat.mul_assoc,q,Nat.mul_add,Nat.mul_left_comm _ (3^ones w) y,
    Nat.mul_comm (3^ones v) (3^ones w),Nat.mul_assoc (3^ones w),
    ← Nat.add_assoc,← Nat.mul_add] at p
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_right_cancel p)

theorem Covers.append {v w : Word} (e : Covers v w) (a : Word) :
    Covers (v++a) (w++a) := by
  intro z r
  obtain ⟨_,l⟩ := r.line
  obtain ⟨_,j,k⟩ := l.split
  obtain ⟨_,f⟩ := (e j.root).line
  exact (f.append k).root

/-!
## Why a comparison lasts

Append the same bits to both words. Their priority is unchanged
and all the endpoint tests still hold
(`ResidueProduct.Covers.append`). Their slopes
$3^h/2^i$ are both multiplied by the slope of the appended
bits. So the **ratio** stays the same. A competitor found
in a short initial segment continues to impose the same
relative height threshold. This gives a monotone sequence
of thresholds as the prefixes grow.
-/

/-!
## Controlling the additive ones

The actual endpoint is $3^h x/2^i+C/2^i$. The additive
term is largest when the $h$ rises come last. The inequality
below (`ResidueProduct.shift_ceiling`) reads
$$
 1 + C/2^i \le (3/2)^h.
$$
For example the words $110$ and $011$ both have two rises.
Their additive terms are $5/8$ and $10/8$, respectively.
The second attains the bound.

For $N\ge2^i$ the scale $N3^h/2^i$ is at least $3^h$.
Relative to this scale the error is at most $2^{-h}$.
This holds **for every preceding word at once** since it has
at most $h$ rises.
-/

theorem shift_ceiling (w : Word) :
    2^ones w*(C w+2^w.length) ≤ 3^ones w*2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · rw [ones_fall,C,List.length_cons,Nat.pow_succ]
      simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
      grind
    have g : 2^ones w ≤ 2^w.length :=
      Nat.pow_le_pow_right (by decide) List.count_le_length
    have f := Nat.mul_le_mul_right (3^ones w) g
    rw [ones_rise,C,List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    simp only [ite_true]
    grind

end Collatz.ResidueProduct

import Collatz.StreamPhase

/-!
# Changing finitely many answers

A finite change of a language of **integers** can change
infinitely many padded words. It still preserves regularity.
If the original and the new question agree from $L$ on,
every pair of corresponding residuals agrees on every
continuation of value at least $L$.

More generally, suppose a finite list suffices to describe
a family of questions only on $q\ge L$. We can include all
possible choices on the $L$ smaller inputs as well. We will
also use this observation for first visits.
-/

namespace Collatz.Basin

def AgreeFrom (S R : Question) (L : Nat) := ∀ x, L≤x → (S x ↔ R x)

def patch (f : Question) (i : Nat) (p : Prop) : Question :=
  fun q => if q=i then p else f q

def patches (fs : List Question) (i : Nat) : List Question :=
  fs.flatMap fun f => [patch f i False,patch f i True]

def variants (fs : List Question) : Nat → List Question
  | 0 => fs
  | L+1 => variants (patches fs L) L

variable {S R : Question} {L b : Nat} {fs : List Question}

theorem variants_mem (m : R∈fs) (a : AgreeFrom S R L) : S∈variants fs L := by
  induction L generalizing fs R with
  | zero =>
    have e : S=R := funext fun x => propext (a x (Nat.zero_le _))
    rwa [e,variants]
  | succ L ih =>
    rw [variants]
    apply ih (R:=patch R L (S L))
    · refine List.mem_flatMap.mpr ⟨R,m,?_⟩
      by_cases k : S L <;> simp [k]
    intro x l
    by_cases c : x=L
    · simp [patch,c]
    simpa [patch,c] using a x (by omega)

theorem tail_stores
    (a : ∀ d x, x<b^d → ∃ R∈fs, AgreeFrom (sectionAt S b d x) R L) :
    Stores b S (variants fs L) := by
  intro d x l
  obtain ⟨R,q,h⟩ := a d x l
  exact variants_mem q h

theorem AgreeFrom.automatic (a : AgreeFrom S R L) (p : 0<b) (k : Automatic b R) :
    Automatic b S := by
  obtain ⟨fs,h⟩ := k
  refine ⟨_,tail_stores (L:=L) (fs:=fs) (fun d x fit =>
    ⟨_,h d x fit,fun q u => a _ ?_⟩)⟩
  have v := Nat.le_mul_of_pos_left q (Nat.pow_pos p (n:=d))
  omega

theorem AgreeFrom.regular (a : AgreeFrom S R L) (k : Regular R) : Regular S :=
  criterion.mpr (a.automatic (by decide) (criterion.mp k))

end Collatz.Basin

import Collatz.StreamStride
import Collatz.WordGroups

/-!
# Return to the table of successful continuations

The signs also resolve a counting question from
[Chapter 75](Chapter75.html). Use a starting multiplier
$A/B$. At time $j$ the multiplier is at least one exactly if
$$
                  B2^j\le A3^{h_j}.
$$
Check every prefix, including the empty one. Let the threshold
be $A/B=2^i/3^m$. A word enters the count at exactly this
threshold if all comparisons pass weakly (`OrderWalk.Closed`),
yet at least one fails strictly (`OrderWalk.Above`).

Equality is possible only at step $i$, with $m$ rises so far,
since powers of two and three have no nontrivial common factor.
Write the word as $L$ followed by $R$ reversed, with the split
after $i$ steps. This time we ask for a **minimum**. All
nonempty suffixes of $L$ must be negative, all nonempty
suffixes of $R$ positive. No actual starting value or power
gap estimate is needed.
-/

namespace Collatz.OrderWalk

open ResidueProduct WordGrowth

def Closed (A B : Nat) (w : Word) := ∀ j≤w.length, B*2^j≤A*3^ones (w.take j)
def Above (A B : Nat) (w : Word) := ∀ j≤w.length, B*2^j<A*3^ones (w.take j)

instance (A B : Nat) (w : Word) : Decidable (Closed A B w) := by
  unfold Closed; infer_instance
instance (A B : Nat) (w : Word) : Decidable (Above A B w) := by
  unfold Above; infer_instance

variable {A B i j m h : Nat} {L R w : Word} {sign : Bool}

theorem factor_time (eq : 3^m*2^j=2^i*3^h) : j≤i := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [Nat.pow_add,Nat.pow_succ,Nat.mul_assoc (2^i),Nat.mul_left_comm,Nat.mul_comm 2 (2^d),← Nat.mul_assoc _ _ 2] at eq
  have odd := odd_three_pow h
  have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) eq
  omega

theorem factors (eq : 3^m*2^j=2^i*3^h) : j=i ∧ h=m := by
  have a := factor_time eq
  have b := factor_time (i:=j) (j:=i) (h:=m) (m:=h) (by rwa [Nat.mul_comm,Nat.mul_comm (2^j),eq_comm])
  have l := Nat.le_antisymm a b
  rw [l,Nat.mul_comm] at eq
  exact ⟨l,(Nat.pow_right_inj (by decide : 1<3)).mp
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq.symm)⟩

theorem pure_iff (w : Word) : Pure sign w ↔ ∀ j, j<w.length → up (w.drop j)=sign := by
  induction w with
  | nil => simp [Pure]
  | cons b w ih =>
    rw [Pure,ih]
    constructor
    · rintro ⟨e,p⟩ (_|i) l
      · exact e
      · exact p i (by simpa using l)
    · intro t
      exact ⟨t 0 (by simp),fun i l => t (i+1) (by simpa using l)⟩

theorem past (L R : Word) (l : j<L.length) :
    3^ones L*2^j≤2^L.length*3^ones ((path L R).take j) ↔ up (L.drop j)=false := by
  have e : ones L=ones (L.take j)+ones (L.drop j) := by
    rw [← ones_append,List.take_append_drop]
  have f : L.length=j+(L.drop j).length := by rw [List.length_drop];omega
  rw [path,List.take_append_of_le_length (Nat.le_of_lt l),e,f,Nat.pow_add,Nat.pow_add,
    Nat.mul_comm _ (2^j),Nat.mul_comm (3^ones _),← Nat.mul_assoc]
  simp only [up,decide_eq_false_iff_not,Nat.not_lt]
  constructor
  · intro p
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right p (Nat.pow_pos (by decide)))
      (Nat.two_pow_pos _)
  · intro p
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)

theorem future (L R : Word) (p : 0<j) (l : j≤R.length) :
    3^ones L*2^(L.length+j)≤2^L.length*3^ones ((path L R).take (L.length+j)) ↔
      up (R.drop (R.length-j))=true := by
  rw [path,List.take_add,List.take_left,List.drop_left,List.take_reverse,ones_append,ones_reverse,
    Nat.pow_add,Nat.pow_add,Nat.mul_left_comm,← Nat.mul_assoc,← Nat.mul_assoc]
  have ne := no_tie (w:=R.drop (R.length-j)) (by intro e
                                                 have := congrArg List.length e
                                                 simp only [List.length_drop,List.length_nil] at this
                                                 omega)
  rw [List.length_drop,Nat.sub_sub_self l] at ne
  rw [up,List.length_drop,Nat.sub_sub_self l,decide_eq_true_eq]
  constructor
  · intro q
    exact Nat.lt_of_le_of_ne (Nat.le_of_mul_le_mul_left q
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))) ne
  · exact fun t => Nat.mul_le_mul_left _ (Nat.le_of_lt t)

end Collatz.OrderWalk

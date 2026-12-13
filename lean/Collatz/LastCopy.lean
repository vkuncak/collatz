import Std

/-!
# Parsing up to the last repeated factor

For $\ell>0$, label each length-$\ell$ substring of a word of length $N$ by its contents.
Suppose a label occurs twice. Choose the last position $j$ whose label has
already occurred (`LastCopy.Last`). Every later substring of that length now
has a new label.

Read the earlier part of the word by taking one new symbol at a time or
copying a segment from an earlier position (`LastCopy.Parse`). A copy can
overlap its source. Stop any copy that would cross $j$ exactly at $j$
(`LastCopy.resume`), leaving the final repeated substring available for a full
copy. With $D$ distinct labels, at most $D-(N-j-\ell)$ single symbols and
$1+\lfloor j/\ell\rfloor$ copies are needed before the final copy
(`LastCopy.last_copy`). Only equality of labels enters the argument.
-/

namespace Collatz.LastCopy

universe u
variable {α : Type u} {w : Nat → α} {N ℓ i j : Nat}

/-- There is an earlier occurrence of the factor starting at `i`. -/
def Repeated (w : Nat → α) (i : Nat) : Prop :=
  ∃ k, k < i ∧ w k = w i

instance [DecidableEq α] (w : Nat → α) (i : Nat) : Decidable (Repeated w i) :=
  inferInstanceAs (Decidable (∃ k, k < i ∧ w k = w i))

/-- The last repeated start and its fresh suffix. -/
structure Last (w : Nat → α) (N ℓ j : Nat) : Prop where
  fit : j + ℓ ≤ N
  repeated : Repeated w j
  fresh : ∀ k, j < k → k + ℓ ≤ N → ¬ Repeated w k

/-- Where to resume after a copy at `i`. Copies at or beyond the cut
have the full length, in particular the final copy at `j`. -/
def resume (ℓ j i : Nat) : Nat := if i < j then min (i+ℓ) j else i+ℓ

/-- A certificate for parsing the half-open interval [start, stop).
The last two indices count fresh singletons and copies, respectively.
Each copy records the earlier source through the constructor's index `k`. -/
inductive Parse (w : Nat → α) (ℓ j : Nat) : Nat → Nat → Nat → Nat → Prop where
  | done (i : Nat) : Parse w ℓ j i i 0 0
  | single {i stop a b : Nat} (fresh : ¬ Repeated w i)
      (rest : Parse w ℓ j (i+1) stop a b) : Parse w ℓ j i stop (a+1) b
  | copy {i k stop a b : Nat} (earlier : k < i) (same : w k = w i)
      (rest : Parse w ℓ j (resume ℓ j i) stop a b) : Parse w ℓ j i stop a (b+1)

theorem Parse.append {k stop a b c d : Nat} (p : Parse w ℓ j i k a b)
    (q : Parse w ℓ j k stop c d) : Parse w ℓ j i stop (a+c) (b+d) := by
  induction p with
  | done => simpa using q
  | single fresh _ ih =>
    rw [Nat.succ_add]
    exact .single fresh (ih q)
  | copy earlier same _ ih =>
    rw [Nat.succ_add]
    exact .copy earlier same (ih q)

theorem Last.final_copy (h : Last w N ℓ j) : Parse w ℓ j j (j+ℓ) 0 1 := by
  obtain ⟨k,lt,eq⟩ := h.repeated
  exact .copy lt eq (by rw [resume,ite_eq_right (Nat.lt_irrefl _)]; exact .done _)

variable [DecidableEq α]

/-- Count first occurrences among starts strictly below `b`. -/
def count (w : Nat → α) : Nat → Nat
  | 0 => 0
  | b+1 => if Repeated w b then count w b else count w b + 1

/-- Count the distinct labels among starts 0 through `N-ℓ`, inclusive. -/
def distinct (w : Nat → α) (N ℓ : Nat) : Nat := count w (N+1-ℓ)

theorem count_mono (w : Nat → α) (le : i ≤ j) : count w i ≤ count w j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [count]
    split <;> omega

theorem no_repeat (h : ∀ i, i+ℓ ≤ N → ¬ Repeated w i) :
    distinct w N ℓ = N+1-ℓ := by
  have aux (k : Nat) (le : k ≤ N+1-ℓ) : count w k = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [count,ite_eq_right (h k (by omega)),ih (by omega)]
  exact aux _ (Nat.le_refl _)

private theorem last_upto {b : Nat} (h : ∃ i, i ≤ b ∧ Repeated w i) :
    ∃ j, j ≤ b ∧ Repeated w j ∧ ∀ k, j < k → k ≤ b → ¬ Repeated w k := by
  induction b with
  | zero =>
    obtain ⟨i,le,r⟩ := h
    exact ⟨i,le,r,by intros; omega⟩
  | succ b ih =>
    by_cases r : Repeated w (b+1)
    · exact ⟨b+1,Nat.le_refl _,r,by intros; omega⟩
    obtain ⟨i,le,e⟩ := h
    have ne : i ≠ b+1 := fun eq => r (eq ▸ e)
    obtain ⟨j,fit,rep,fresh⟩ := ih ⟨i,by omega,e⟩
    refine ⟨j,by omega,rep,?_⟩
    intro k lt hi
    by_cases top : k = b+1
    · exact top ▸ r
    · exact fresh k lt (by omega)

theorem last_exists (h : ∃ i, i+ℓ ≤ N ∧ Repeated w i) : ∃ j, Last w N ℓ j := by
  obtain ⟨i,le,rep⟩ := h
  obtain ⟨j,fit,r,fresh⟩ := last_upto (w := w) (b := N-ℓ) ⟨i,by omega,rep⟩
  exact ⟨j,by omega,r,fun k lt hi => fresh k lt (by omega)⟩

/-- The fresh suffix contributes exactly its length to the factor
count. The repeated start itself contributes nothing. -/
theorem Last.count_eq (h : Last w N ℓ j) :
    distinct w N ℓ = count w j + (N - (j+ℓ)) := by
  have fit := h.fit
  have aux (k : Nat) (lo : j ≤ k) (hi : k+ℓ ≤ N) :
      count w (k+1) = count w j + (k-j) := by
    induction lo with
    | refl => rw [count,ite_eq_left h.repeated,Nat.sub_self,Nat.add_zero]
    | @step k lo ih =>
      have lt : j < k+1 := Nat.lt_succ_of_le lo
      rw [count,ite_eq_right (h.fresh (k+1) lt hi),ih (by omega)]
      omega
  rw [distinct,show N+1-ℓ = N-ℓ+1 by omega,aux _ (by omega) (by omega)]
  omega

theorem Last.suffix_le (h : Last w N ℓ j) : N - (j+ℓ) ≤ distinct w N ℓ := by
  rw [h.count_eq]
  omega

/-- Greedily take a full copy where possible. The last copy alone may
be truncated. Consequently the sum of nominal copy lengths plus the
singletons overshoots the prefix by strictly less than `ℓ`. -/
theorem parse_from (w : Nat → α) {i j : Nat} (hl : 0 < ℓ) (le : i ≤ j) :
    ∃ a b, Parse w ℓ j i j a b ∧ count w i + a ≤ count w j ∧
      j-i ≤ a + b*ℓ ∧ a + b*ℓ < j-i+ℓ := by
  by_cases done : i = j
  · subst i
    exact ⟨0,0,.done _,by omega,by simp,by simpa using hl⟩
  by_cases rep : Repeated w i
  · obtain ⟨k,lt,eq⟩ := rep
    by_cases full : i+ℓ < j
    · obtain ⟨a,b,p,c,lo,hi⟩ := parse_from w hl (i := i+ℓ) (j := j) (by omega)
      refine ⟨a,b+1,.copy lt eq ?_,?_,?_,?_⟩
      · rw [resume,ite_eq_left (by omega),Nat.min_eq_left (by omega)]
        exact p
      · have := count_mono w (show i ≤ i+ℓ by omega)
        omega
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul]
        omega
    · refine ⟨0,1,.copy lt eq ?_,count_mono w le,?_,?_⟩
      · rw [resume,ite_eq_left (by omega),Nat.min_eq_right (by omega)]
        exact .done _
      · rw [Nat.one_mul]
        omega
      · rw [Nat.one_mul]
        omega
  · obtain ⟨a,b,p,c,lo,hi⟩ := parse_from w hl (i := i+1) (j := j) (by omega)
    rw [count,ite_eq_right rep] at c
    exact ⟨a+1,b,.single rep p,by omega,by omega,by omega⟩
termination_by j-i
decreasing_by all_goals omega

theorem parse_prefix (w : Nat → α) (hl : 0 < ℓ) (j : Nat) :
    ∃ a b, Parse w ℓ j 0 j a b ∧ a ≤ count w j ∧ b ≤ 1+j/ℓ := by
  obtain ⟨a,b,p,c,_,hi⟩ := parse_from w hl (Nat.zero_le j)
  refine ⟨a,b,p,by omega,?_⟩
  cases b with
  | zero => exact Nat.zero_le _
  | succ b =>
    rw [Nat.succ_mul] at hi
    have := (Nat.le_div_iff_mul_le hl).mpr (show b*ℓ ≤ j by omega)
    omega

/-- Parse the prefix, then append the reserved final copy. Each later
fresh label has already been deducted from the singleton budget. -/
theorem Last.parse (h : Last w N ℓ j) (hl : 0 < ℓ) :
    ∃ a b, Parse w ℓ j 0 j a b ∧ Parse w ℓ j 0 (j+ℓ) a (b+1) ∧
      a ≤ distinct w N ℓ - (N - (j+ℓ)) ∧ b ≤ 1 + j/ℓ := by
  obtain ⟨a,b,p,c,d⟩ := parse_prefix w hl j
  exact ⟨a,b,p,p.append h.final_copy,by rw [h.count_eq]; omega,d⟩

theorem last_copy (hl : 0 < ℓ) (h : ∃ i, i+ℓ ≤ N ∧ Repeated w i) :
    ∃ j a b, Last w N ℓ j ∧ Parse w ℓ j 0 j a b ∧ Parse w ℓ j 0 (j+ℓ) a (b+1) ∧
      a ≤ distinct w N ℓ - (N - (j+ℓ)) ∧ b ≤ 1 + j/ℓ := by
  obtain ⟨j,last⟩ := last_exists h
  obtain ⟨a,b,p,q,c,d⟩ := last.parse hl
  exact ⟨j,a,b,last,p,q,c,d⟩

/-- Clear denominators in the estimate with coefficient `K/D ≥ 1`.
Here `L` is the initial length allowance and `E` is the error measured
in units of `1/D`. Each unit of the suffix costs D and recovers K. -/
theorem transfer {p D K L E : Nat} (fit : j+ℓ ≤ N) (budget : N-(j+ℓ) ≤ p) (ratio : D ≤ K)
    (estimate : D*(j+ℓ) ≤ D*L + K*(p-(N-(j+ℓ))) + E) :
    D*N ≤ D*L + K*p + E := by
  have len : D*N = D*(j+ℓ) + D*(N-(j+ℓ)) := by rw [← Nat.mul_add,Nat.add_sub_of_le fit]
  have cost : K*p = K*(p-(N-(j+ℓ))) + K*(N-(j+ℓ)) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel budget]
  have recovered := Nat.mul_le_mul_right (N-(j+ℓ)) ratio
  omega

theorem Last.transfer {D K L E : Nat} (h : Last w N ℓ j) (ratio : D ≤ K)
    (estimate : D*(j+ℓ) ≤ D*L + K*(distinct w N ℓ-(N-(j+ℓ))) + E) :
    D*N ≤ D*L + K*distinct w N ℓ + E :=
  LastCopy.transfer h.fit h.suffix_le ratio estimate

/-- It suffices to prove the length estimate for parsings ending at
the final copy. The suffix needs no further parsing or error term. -/
theorem window {D K L E : Nat} (hl : 0 < ℓ) (ratio : D ≤ K)
    (rep : ∃ i, i+ℓ ≤ N ∧ Repeated w i)
    (estimate : ∀ j a b, Last w N ℓ j → Parse w ℓ j 0 j a b →
      Parse w ℓ j 0 (j+ℓ) a (b+1) → b ≤ 1 + j/ℓ →
      D*(j+ℓ) ≤ D*L + K*a + E) :
    D*N ≤ D*L + K*distinct w N ℓ + E := by
  obtain ⟨j,a,b,h,p,q,c,d⟩ := last_copy hl rep
  apply h.transfer ratio
  have := estimate j a b h p q d
  have := Nat.mul_le_mul_left K c
  omega

end Collatz.LastCopy

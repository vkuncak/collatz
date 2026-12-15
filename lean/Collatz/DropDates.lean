import Collatz.DropClasses

/-!
# On which exact dates can a first drop occur?

Keep the first $d$ parity choices and ask whether first
drops at $t>d$, $t>1$ occur arbitrarily high in the
progression (`DropScan.CanFirst`). Require a growing
prefix and look for an integer $H\ge h$ with
$$
                    2^{t-1}<3^H<2^t.
$$
These conditions are necessary and sufficient
(`DropScan.possible_dates`). The gap contains at most
one power of three.

At a sufficiently large witness every earlier
multiplier exceeds one. The final drop requires
a multiplier below one. Conversely, append
$H-h$ rises, then use falls for the remaining
steps. After the rises the multiplier decreases
to its first value below one at exactly $t$.
[Prescribing this word](Chapter48.html) on large
lifts gives real first drops at the requested date.
-/

namespace Collatz.DropScan

open WordGrowth BandRecord Modification

variable {x v d i t h B : Nat}

def CanFirst (d x t : Nat) := ∀ B, ∃ v, B≤v ∧ Lifted d x v ∧ FirstAt t v

theorem date_necessary (p : 1<t) (l : d<t) (w : CanFirst d x t) :
    Growing d x ∧ ∃ h, oddCount d x≤h ∧ 2^(t-1)<3^h ∧ 3^h<2^t := by
  obtain ⟨v,b,e,f,q⟩ := w (3^t+1)
  have g : Growing (t-1) v := above_power
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : t-1≤t)) b)
    (fun i z => f i (by omega))
  have c := WordComparison.drops q
  have mono : ∀ j≤t, oddCount j v≤oddCount t v := by
    intro j p
    have a := oddCount_add j (t-j) v
    rw [Nat.add_sub_of_le p] at a
    omega
  refine ⟨?_,oddCount t v,by rw [← e.counts (Nat.le_refl _)];exact mono d (by omega),?_,c⟩
  · intro i z p
    rw [← e.counts z]
    exact g _ (by omega) p
  have z : 0<t-1 := by omega
  exact Nat.lt_of_lt_of_le (g _ (Nat.le_refl _) z)
    (Nat.pow_le_pow_right (by decide) (mono (t-1) (by omega)))

theorem date_sufficient (l : d<t) (g : Growing d x)
    (u : oddCount d x≤h) (a : 2^(t-1)<3^h) (b : 3^h<2^t) : CanFirst d x t := by
  have ht : h<t := Nat.lt_of_not_ge fun z => Nat.not_le_of_gt b
    (Nat.le_trans (Nat.pow_le_pow_left (by decide) t) (Nat.pow_le_pow_right (by decide) z))
  have len : h-oddCount d x≤t-d := by
    have c : 2^d≤3^oddCount d x := by
      rcases Nat.eq_zero_or_pos d with rfl|p
      · exact Nat.le_refl _
      exact Nat.le_of_lt (g d (Nat.le_refl _) p)
    apply Nat.le_of_not_gt
    intro too
    have e := Nat.mul_le_mul c (Nat.pow_le_pow_left (by decide : 2≤3) (t-d))
    rw [← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt l)] at e
    exact Nat.not_le_of_gt b (Nat.le_trans e (Nat.pow_le_pow_right (by decide) (by omega)))
  intro B
  obtain ⟨v,c,r,e⟩ := extend d x (t-d) (h-oddCount d x) (max B (3^t+1))
  have y := e (t-d) (Nat.le_refl _)
  rw [Nat.add_sub_of_le (Nat.le_of_lt l),Nat.min_eq_right len,Nat.add_sub_of_le u] at y
  refine ⟨v,by omega,r,?_,large_drop (by omega) (by rwa [y])⟩
  intro i p
  rcases Nat.eq_zero_or_pos i with rfl|z
  · exact Nat.le_refl _
  have f : 2^i<3^oddCount i v := by
    rcases Nat.le_total i d with j|j
    · rw [r.counts j]
      exact g _ j z
    have q := e (i-d) (by omega)
    rw [Nat.add_sub_of_le j] at q
    rw [q]
    rcases Nat.le_total (h-oddCount d x) (i-d) with m|m
    · rw [Nat.min_eq_right m,Nat.add_sub_of_le u]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) a
    rw [Nat.min_eq_left m,Nat.pow_add]
    have q : 2^i=2^d*2^(i-d) := by rw [← Nat.pow_add,Nat.add_sub_of_le j]
    rw [q]
    rcases Nat.eq_zero_or_pos d with rfl|s
    · simpa [oddCount] using Nat.pow_lt_pow_left (by decide : 2<3) (Nat.ne_of_gt z)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (g d (Nat.le_refl _) s) (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _))
  exact Nat.le_of_not_gt fun t => Nat.not_lt_of_ge (Nat.le_of_lt f) (WordComparison.drops t)

theorem possible_dates (p : 1<t) (l : d<t) :
    CanFirst d x t ↔ Growing d x ∧ ∃ h, oddCount d x≤h ∧ 2^(t-1)<3^h ∧ 3^h<2^t :=
  ⟨date_necessary p l,fun ⟨g,_,u,a,b⟩ => date_sufficient l g u a b⟩

theorem no_wait (p : 2≤d) (l : d≤447) (w : ¬Growing d x)
    (r : Lifted d x v) (a : 2≤v) : ∃ i≤d, walk i v<v := by
  apply Classical.byContradiction
  intro h
  have q : Waiting d v := ⟨a,fun i u => Nat.le_of_not_gt fun k => h ⟨i,u,k⟩⟩
  have g := (waiting_iff p (fun y j i m => timely447 y j i (by omega))).mp q
  apply w
  intro i u z
  rw [← r.counts u]
  exact g _ u z

end Collatz.DropScan

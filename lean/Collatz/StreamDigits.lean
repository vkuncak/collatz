import Collatz.StreamFlip

/-!
# From periods to the smallest state on ordinary digits

After reading $d$ ordinary bits, a surviving prefix leaves
a test on $u$ starting from $3^h u+c$. Equal tests imply
equal counts, so by [Chapter 75](Chapter75.html) either
both have already won or they have the same $h$.

Fix $h$ in the second case. As $u$ varies, $3^h u+c$ visits
every residue modulo $2^{s-d}$, since $3^h$ is odd. If another
carry $c'$ gives identical answers, the difference of the
carries is therefore a period of the survival test. By the
preceding argument the difference must be a multiple of
$2^{s-d}$. Conversely that many low carry bits suffice.
-/

namespace Collatz.Survival

open Coverage

def reads (k d h c u : Nat) := Safe (k-d) d h (3^h*u+c)

variable {d h k g H s x y t u : Nat}

theorem translate (a : Date k H s) (l : d≤k)
    (same : reads k d h x=reads k d h (x+t)) : Period (s-d) d h t := by
  intro z
  obtain ⟨v,_,q,e⟩ := Pairs.solve h x (Nat.mod_lt z (Nat.two_pow_pos (s-d)))
  have p := Iff.of_eq (congrFun same v)
  unfold reads at p
  rw [cut a l,cut a l,← Nat.add_assoc,e] at p
  have first : (z%2^(s-d)+2^(s-d)*q)%2^(s-d)=z%2^(s-d) := by simp
  have next : (z%2^(s-d)+2^(s-d)*q+t)%2^(s-d)=(z+t)%2^(s-d) := by
    rw [Nat.add_right_comm,Nat.add_mul_mod_self_left,Nat.mod_add_mod]
  exact (low first).symm.trans (p.trans (low next))

theorem need (a : Date k H s) (l : d≤k) (ok : Good d h) (wait : ¬Good k h)
    (le : x≤y) (same : reads k d h x=reads k d h y) : x%2^(s-d)=y%2^(s-d) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨v,rfl⟩ := minimal a ok wait (translate a l same)
  rw [Nat.add_mul_mod_self_left]

theorem remember (a : Date k H s) (l : d≤k) (ok : Good d h) (wait : ¬Good k h) :
    reads k d h x=reads k d h y ↔ x%2^(s-d)=y%2^(s-d) := by
  constructor
  · intro same
    rcases Nat.le_total x y with le|le
    · exact need a l ok wait le same
    · exact (need a l ok wait le same.symm).symm
  · intro e
    funext v
    apply propext
    rw [reads,reads,cut a l,cut a l]
    apply low
    rw [Nat.add_mod,e,← Nat.add_mod]

theorem equal_counts (same : reads k d h x=reads k d g y) :
    number (k-d) d h=number (k-d) d g := by
  rw [← count_eq _ _ _ _ x (WordGrowth.odd_three_pow h),
    ← count_eq _ _ _ _ y (WordGrowth.odd_three_pow g),count,count]
  apply List.countP_congr
  intro z _
  rw [spec,spec]
  exact Iff.of_eq (congrFun same z)

theorem accept (l : d≤k) (yes : Good k h) : reads k d h x=(fun _ => True) := by
  funext v
  apply propext
  apply iff_true_intro
  intro i le
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : d+i≤k))
    (Nat.le_trans yes (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))

theorem possible (k x : Nat) (ok : Good d h) : ∃ v, reads k d h x v := by
  have p := (positive (r:=k-d)).mpr ok
  rw [← count_eq _ _ _ _ x (WordGrowth.odd_three_pow h),count,List.countP_pos_iff] at p
  obtain ⟨v,_,hit⟩ := p
  exact ⟨v,(spec ..).mp hit⟩

def label (k s d h c : Nat) :=
  if 2^k≤3^h then Bands.Key.yes else Bands.Key.wait h (c%2^(s-d))

theorem reads_eq (a : Date k H s) (l : d≤k) (ok : Good d h) (valid : Good d g) :
    reads k d h x=reads k d g y ↔ label k s d h x=label k s d g y := by
  constructor
  · intro same
    have e := (count_key ok valid).mp (equal_counts same)
    rw [Nat.add_sub_of_le l] at e
    rcases e with rfl|⟨u,v⟩
    · by_cases done : Good k h
      · simp [label,show 2^k≤3^h from done]
      · rw [label,label,(remember a l ok done).mp same]
    · simp [label,show 2^k≤3^h from u,show 2^k≤3^g from v]
  · unfold label
    split <;> split
    · next f p => rw [accept l f,accept l p];simp
    · simp
    · simp
    · next f _ =>
      intro eq
      obtain ⟨rfl,e⟩ := Bands.Key.wait.inj eq
      exact (remember a l ok f).mpr e

end Collatz.Survival

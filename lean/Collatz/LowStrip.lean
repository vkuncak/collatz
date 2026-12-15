import Collatz.ShortRival

/-!
# A path in a narrow range

Start with multiplier one. Take a fall whenever halving
would keep it at least one. Otherwise rise. The word
formed by the first $n$ steps is $g_n$ (`Multiplier.lowWord`).
The multiplier stays in $[1,3)$. After any positive number
of steps it is strictly greater than one. A power of three
cannot equal a positive power of two.

To maximize the additions, the rule of
[the last rise](Chapter27.html) uses $g_{n-1}$ and
then a rise (`Multiplier.errorWord`). The range applies
to all its **proper** prefixes. In particular, a rival
has the restricted shape of the preceding lesson.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n m : Nat} {p q u v w : Word} {b : Bool} {y : Nat}

theorem low_strip (n : Nat) :
    (lowWord n).length=n ∧ 2^n≤3^ones (lowWord n) ∧ 3^ones (lowWord n)<3*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [lowWord]
    dsimp only
    rw [List.length_append,ih.1,ones_append,Nat.pow_succ]
    by_cases h : 3^ones (lowWord n)<2^n*2
    · simp only [decide_eq_true h,show ones [true]=1 by decide,Nat.pow_succ]
      exact ⟨rfl,by omega,by omega⟩
    simp only [decide_eq_false h,show ones [false]=0 by decide,Nat.add_zero]
    exact ⟨rfl,by omega,by omega⟩

theorem low_strict (h : 0<n) : 2^n<3^ones (lowWord n) := by
  apply Nat.lt_of_le_of_ne (low_strip _).2.1
  intro e
  have a := @tie_counts (ones (lowWord n)) 0 n 0 (by omega) (by simp [e])
  omega

theorem low_prefix (e : lowWord n=p++q) : p=lowWord p.length := by
  induction n generalizing p q with
  | zero =>
    have h : p=[] := (List.append_eq_nil_iff.mp e.symm).1
    rw [h];rfl
  | succ n ih =>
    by_cases h : q=[]
    · subst q
      rw [List.append_nil] at e
      rw [← e,(low_strip _).1]
    obtain ⟨u,b,rfl⟩ := unsnoc h
    rw [lowWord] at e
    dsimp only at e
    rw [← List.append_assoc] at e
    exact ih (List.append_inj e (by simpa [← Nat.add_assoc] using congrArg List.length e)).1

theorem after_low (n m : Nat) :
    errorWord (n+m+1)=lowWord n++lastRise (2^n) (3^ones (lowWord n)) (m+1) := by
  induction n generalizing m with
  | zero => simp [errorWord,lowWord,ones]
  | succ n ih =>
    rw [show n+1+m=n+(m+1) by omega,ih,lowWord]
    dsimp only
    rw [List.append_assoc,ones_append,Nat.pow_succ',lastRise]
    by_cases h : 2*2^n≤3^ones (lowWord n)
    · rw [ite_eq_left h,decide_eq_false (Nat.not_lt.mpr h),show ones [false]=0 by decide];rfl
    have a := Nat.lt_of_not_ge h
    rw [ite_eq_right h,decide_eq_true a,show ones [true]=1 by decide,Nat.pow_succ'];rfl

theorem last_low (n : Nat) : errorWord (n+1)=lowWord n++[true] :=
  after_low n 0

theorem low_before_end (e : lowWord n++[b]=p++u) (h : u≠[]) :
    p=lowWord p.length := by
  obtain ⟨r,i,rfl⟩ := unsnoc h
  rw [← List.append_assoc] at e
  exact low_prefix (List.append_inj e (by simpa [← Nat.add_assoc] using congrArg List.length e)).1

theorem low_ends_rise (h : 2*2^n≤3^ones (lowWord n)) :
    ∃ p, lowWord n=p++[true] := by
  cases n with
  | zero => exact False.elim ((by decide : ¬2*2^0≤3^ones (lowWord 0)) h)
  | succ n =>
    have a := (low_strip n).2.2
    rw [lowWord] at h ⊢
    dsimp only at h ⊢
    by_cases k : 3^ones (lowWord n)<2^(n+1)
    · exact ⟨_,by rw [decide_eq_true k]⟩
    rw [decide_eq_false k] at h
    simp only [ones_append,show ones [false]=0 by decide,
      Nat.add_zero,Nat.pow_succ] at h
    omega

theorem challenger_nonempty (b : Outruns v w y) (h : 2^w.length<3^ones w) : v≠[] := by
  intro e
  have z := b.score
  rw [e] at z
  simp [ones] at z h
  omega

theorem final_rise_high (n : Nat) :
    2^(lowWord n++[true]).length<3^ones (lowWord n++[true]) := by
  have a := (low_strip n).2.1
  have k := Nat.two_pow_pos n
  rw [List.length_append,(low_strip n).1,ones_append,show ones [true]=1 by decide,
    show [true].length=1 by decide,Nat.pow_succ,Nat.pow_succ]
  omega

/-!
# It suffices to test endings in a rise

A fall in $g_n$ always follows a rise. Its target is
1 modulo 3 and therefore has just one predecessor.
A first defeat there is impossible. It is enough to
test $g_i1$ for each $i<n$. If they all win, so does
$g_n$ (`Multiplier.low_live`).
-/

theorem fall_after_rise (a : Live (p++[true]))
    (h : 2^(p++[true]++[false]).length<3^ones (p++[true]++[false])) :
    Live (p++[true]++[false]) := by
  apply Classical.byContradiction
  intro f
  obtain ⟨v,b⟩ := winner_at f
  have e := challenger_nonempty b h
  obtain ⟨r,i,rfl⟩ := unsnoc e
  have l := last_parity ⟨f,p++[true],false,rfl,a⟩ b e
  cases i
  · simp at l
  obtain ⟨_,_,_,_,_,s,t,_⟩ := b
  have d := ((line_true ..).mp ((line_false ..).mp s)).1
  have u := ((line_true ..).mp t).1
  omega

theorem low_live (a : ∀ i, i<n → Live (errorWord (i+1))) : Live (lowWord n) := by
  induction n with
  | zero =>
    have h := all_ones 0
    exact fun p => h ((rejected_iff_loss ..).mpr (by exact p))
  | succ n ih =>
    have l := ih (fun i d => a i (by omega))
    have h := a n (by omega)
    rw [last_low] at h
    have s : 2^(lowWord (n+1)).length<3^ones (lowWord (n+1)) := by
      rw [(low_strip _).1]
      exact low_strict (by omega)
    rw [lowWord] at s ⊢
    dsimp only at s ⊢
    by_cases e : 3^ones (lowWord n)<2^(n+1)
    · rwa [decide_eq_true e]
    rw [decide_eq_false e] at s ⊢
    obtain ⟨p,j⟩ := low_ends_rise (n:=n) (by rwa [Nat.pow_succ',Nat.not_lt] at e)
    rw [j] at s l ⊢
    exact fall_after_rise l s

/-!
# Excluding the full length

At the same time and rise count, reaching the same
height from a smaller start requires a strictly larger
cost. The last rise rule maximizes this cost, so such a
rival is impossible. A rival of the same length with
more rises could be shortened. In the comparison from
`Multiplier.Outruns` it is already excluded.
-/

theorem cost_no_tie (b : Outruns v w y) (g : CostLe v w) : v.length<w.length := by
  have a := b.1
  apply Nat.lt_of_le_of_ne a
  intro f
  obtain ⟨_,k,_,x,z,s,t,l⟩ := b
  have h := l
  rw [Wins,path_count s,path_count t,f,Prefer] at h
  have e : ones v=ones w := by
    apply Nat.le_antisymm k
    apply Nat.le_of_not_gt
    intro m
    have u := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1<3) m) (Nat.two_pow_pos w.length)
    omega
  rw [e] at h
  have j : z<x := by omega
  have q := Nat.mul_lt_mul_of_pos_left j (Nat.pow_pos (n:=ones w) (by decide : 0<3))
  rw [CostLe,e] at g
  have d := Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))
  rw [Line,e,f] at t
  rw [Line] at s
  omega

theorem short_cut (b : ShortRival v (lowWord n++[true]) y)
    (e : lowWord n++[true]=p++u) (l : u.length=v.length) :
    p=lowWord p.length ∧ 2*2^p.length<3^ones p ∧ ones v=ones u+1 ∧
    ∃ r, p=r++[true] := by
  have c := b.1
  have d : CostLe v (errorWord (n+1)) :=
    max_cost c.2.2.1.ballot (by have := c.1;rw [List.length_append,(low_strip _).1] at this;exact this)
  rw [last_low] at d
  have z := cost_no_tie c d
  have v0 := challenger_nonempty c (final_rise_high n)
  have j : u≠[] := by intro h;rw [h] at l;apply v0;exact List.eq_nil_of_length_eq_zero l.symm
  have a := low_before_end e j
  have pos : 0<p.length := by rw [e,List.length_append] at z;omega
  have f := low_strict pos
  have g := (low_strip p.length).2.2
  rw [← a] at f g
  rw [e] at b
  obtain ⟨i,k⟩ := b.cut l v0 f g
  have r := low_ends_rise (n:=p.length) (by rw [← a];omega)
  rw [← a] at r
  exact ⟨a,k,i,r⟩

theorem first_low_loss (a : ∀ i, i<n → Live (errorWord (i+1)))
    (f : ¬Live (errorWord (n+1))) : Fresh (lowWord n++[true]) :=
  ⟨by rwa [last_low] at f,_,_,rfl,low_live a⟩

end Collatz.Multiplier

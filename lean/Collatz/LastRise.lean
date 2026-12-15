import Collatz.WinnerWord

/-!
# Which order makes the additions matter most?

Write $A(w)=C(w)/3^{h(w)}$. This is how much we
would have to **add at the start** to make multiplication
alone give the correct endpoint. Compare the unrounded
values by cross multiplication (`Multiplier.CostLe`).
This keeps fractions out of the proof.

Prepending a step to a word with cost $A$ gives

| First step | Cost of the whole word |
| --- | --- |
| Fall | $2A$ |
| Rise | $(1+2A)/3$ |

Both operations preserve the ordering of two continuations.
Let $Q/P$ be the multiplier already accumulated. Our
constraint (`Multiplier.AboveOne`) is that it stays at
least one after every prefix of the remaining word.
At $P=Q=1$ this is the ballot condition (`Multiplier.Ballot`).
-/

namespace Collatz.Multiplier

open ResidueProduct

variable {P Q n : Nat} {u v w : Word} {b : Bool}

def CostLe (u v : Word) : Prop := C u * 3^ones v ≤ C v * 3^ones u

theorem CostLe.refl (w : Word) : CostLe w w := Nat.le_refl _

theorem CostLe.trans (a : CostLe u v) (b : CostLe v w) : CostLe u w := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=ones v) (a:=3) (by decide))
  rw [Nat.mul_right_comm (C u), Nat.mul_right_comm (C w)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ a)
    (by rw [Nat.mul_right_comm (C v)]; exact Nat.mul_le_mul_right _ b)

theorem CostLe.round (a : CostLe u v) : tag u ≤ tag v := by
  unfold tag
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=ones u) (a:=3) (by decide))
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) a

theorem before_rise (u : Word) : ones (true::u)=ones u+1 := by simp [ones]

theorem before_fall (u : Word) : ones (false::u)=ones u := by simp [ones]

theorem CostLe.step (h : CostLe u v) (b : Bool) : CostLe (b::u) (b::v) := by
  unfold CostLe at *
  cases b
  · simp only [C,before_fall,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 h
  simp only [C,before_rise,ite_true,Nat.pow_succ,← Nat.mul_assoc,Nat.add_mul]
  rw [Nat.mul_comm (3^ones u) (3^ones v), Nat.mul_assoc 2 (C u),Nat.mul_assoc 2 (C v)]
  omega

def AboveOne (P Q : Nat) (w : Word) : Prop :=
  ∀ u v : Word, w=u++v → P*2^u.length≤Q*3^ones u

theorem above_ballot (w : Word) : AboveOne 1 1 w ↔ Ballot w := by
  simp [AboveOne,Ballot]

theorem AboveOne.start (h : AboveOne P Q w) : P≤Q := by
  simpa [ones] using h [] w rfl

theorem above_cons (P Q : Nat) (b : Bool) (w : Word) :
    AboveOne P Q (b::w) ↔ P≤Q ∧ AboveOne (2*P) (if b then 3*Q else Q) w := by
  have strip (u : Word) :
      P*2^(b::u).length≤Q*3^ones (b::u) ↔
      2*P*2^u.length≤(if b then 3*Q else Q)*3^ones u := by
    rw [List.length_cons,Nat.pow_succ',Nat.mul_left_comm,← Nat.mul_assoc]
    cases b <;> simp [before_rise,before_fall,Nat.pow_succ',Nat.mul_left_comm,Nat.mul_assoc]
  constructor
  · intro h
    exact ⟨h.start,fun u v e => (strip u).mp (h (b::u) v (by simp [e]))⟩
  rintro ⟨a,h⟩ (_|⟨b',u⟩) v e
  · simpa [ones] using a
  simp only [List.cons_append,List.cons.injEq] at e
  rw [← e.1]
  exact (strip u).mpr (h u v e.2)

/-!
# Bring a fall to the front

Suppose a fall is affordable now and we have at least
two steps left. We can start with that fall without
decreasing the cost.

Think of 1 as a rise and 0 as a fall. Switching 10
to 01 preserves both counts and increases the cost by
$1/3$ before the rest of the word has any effect. If
our path is all rises, changing its last pair 11 to
01 increases the cost from $5/9$ to $2/3$ there.
Every switch is legal. Affordability of a fall survives
a preceding rise. The induction below moves the chosen
fall to the left one place at a time.
-/

theorem raise_cost (w : Word) :
    CostLe (true::false::w) (false::true::w) := by
  unfold CostLe
  simp only [before_fall,before_rise]
  apply Nat.mul_le_mul_right
  simp [C,before_fall]
  have := Nat.pow_pos (n:=ones w) (by decide : 0<3)
  omega

theorem move_fall (a : AboveOne P Q w) (l : 2≤w.length) (ok : 2*P≤Q) :
    ∃ u : Word, u.length+1=w.length ∧ AboveOne (2*P) Q u ∧ CostLe w (false::u) := by
  induction w generalizing P Q with
  | nil => simp at l
  | cons b w ih =>
    rw [above_cons] at a
    cases b
    · exact ⟨w,rfl,a.2,CostLe.refl _⟩
    have m := a.2
    change AboveOne (2*P) (3*Q) w at m
    by_cases r : 2≤w.length
    · obtain ⟨u,k,h,t⟩ := ih m r (by omega)
      exact ⟨true::u,by simp [k],(above_cons ..).mpr ⟨ok,h⟩,
        (t.step true).trans (raise_cost _)⟩
    have z : ∃ d, w=[d] := by
      cases w with
      | nil => simp at l
      | cons d t =>
        cases t with
        | nil => exact ⟨d,rfl⟩
        | cons => simp at r
    obtain ⟨d,rfl⟩ := z
    refine ⟨[true],rfl,(above_cons ..).mpr ⟨ok,?_⟩,?_⟩
    · rintro (_|⟨b,u⟩) v e
      · simp [ones];omega
      simp at e
    cases d <;> unfold CostLe <;> decide

/-!
# The last step is special

When only one step remains we prefer the rise. Taking a
fall would leave nobody to benefit from its factor of two.
The algorithm `Multiplier.lastRise` uses exactly this rule.
At all earlier times take a fall as soon as it is legal.
-/

def lastRise (P Q : Nat) : Nat → Word
  | 0 => []
  | 1 => [true]
  | n+2 =>
    if 2*P≤Q then false::lastRise (2*P) Q (n+1)
    else true::lastRise (2*P) (3*Q) (n+1)

theorem lastRise_ok (p : P≤Q) (n : Nat) :
    (lastRise P Q n).length=n ∧ AboveOne P Q (lastRise P Q n) := by
  induction n generalizing P Q with
  | zero =>
    refine ⟨rfl,?_⟩
    rintro (_|⟨b,w⟩) v e
    · simpa [ones] using p
    simp [lastRise] at e
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨rfl,(above_cons ..).mpr ⟨p,?_⟩⟩
      exact (ih (by omega : 2*P≤3*Q)).2
    | succ n =>
      rw [lastRise]
      split
      · rename_i q
        exact ⟨by simp [(ih q).1],(above_cons ..).mpr ⟨p,(ih q).2⟩⟩
      have r := ih (by omega : 2*P≤3*Q)
      exact ⟨by simp [r.1],(above_cons ..).mpr ⟨p,r.2⟩⟩

theorem best_order (a : AboveOne P Q w) (h : w.length≤n) :
    CostLe w (lastRise P Q n) := by
  induction n generalizing P Q w with
  | zero =>
    have : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this,lastRise]
    exact CostLe.refl _
  | succ n ih =>
    by_cases short : w.length<2
    · have q : CostLe w [true] := by
        cases w with
        | nil => unfold CostLe;decide
        | cons b w =>
          have l : w=[] := by
            apply List.eq_nil_of_length_eq_zero
            simp at short;omega
          subst w
          cases b <;> unfold CostLe <;> decide
      cases n with
      | zero => exact q
      | succ n =>
        rw [lastRise]
        split
        · rename_i ok
          have c := ih (P:=2*P) (Q:=Q) (w:=[true])
            ((lastRise_ok ok 1).2) (by simp)
          exact q.trans ((by unfold CostLe;decide : CostLe [true] [false,true]).trans (c.step _))
        have g := a.start
        exact q.trans ((ih (P:=2*P) (Q:=3*Q) (w:=[])
          (lastRise_ok (by omega : 2*P≤3*Q) 0).2 (by simp)).step _)
    cases n with
    | zero => omega
    | succ n =>
      rw [lastRise]
      split
      · rename_i ok
        obtain ⟨v,g,k,m⟩ := move_fall a (by omega) ok
        exact m.trans ((ih k (by omega)).step _)
      rename_i no
      cases w with
      | nil => simp at short
      | cons b w =>
        rw [above_cons] at a
        cases b
        · exact False.elim (no a.2.start)
        exact (ih a.2 (by simp at h;omega)).step _

def errorWord (n : Nat) := lastRise 1 1 n

theorem errorWord_spec (n : Nat) :
    (errorWord n).length=n ∧ Ballot (errorWord n) :=
  ⟨(lastRise_ok (Nat.le_refl 1) n).1,
    (above_ballot _).mp (lastRise_ok (Nat.le_refl 1) n).2⟩

theorem max_cost (a : Ballot w) (h : w.length≤n) : CostLe w (errorWord n) :=
  best_order ((above_ballot _).mpr a) h

theorem max_tag (a : Ballot w) (h : w.length≤n) : tag w ≤ tag (errorWord n) :=
  (max_cost a h).round

/-!
## Exercise 27.2

**Statement.** Compare the two rules at deadline three.
Which gives the larger cost? Which gives the larger
integer error if the word wins and the start is large?

<details class="proof" markdown="1">
<summary>Solution</summary>

The first two steps must be rises. Taking the first
available fall gives 110, with cost $5/9$. Ending
with a rise gives 111, with cost $19/27$. Thus the
final rise helps before rounding, but both errors
round down to zero. In general the last rise can
change the integer answer.
</details>
-/

theorem at_three :
    errorWord 3=[true,true,true] ∧ C [true,true,false]=5 ∧
    C (errorWord 3)=19 ∧ tag [true,true,false]=0 ∧ tag (errorWord 3)=0 := by
  decide +kernel

end Collatz.Multiplier

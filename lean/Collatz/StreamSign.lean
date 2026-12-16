import Collatz.StreamHalves
import Collatz.WordAddress

/-!
# Chapter overview

How often is the value at time $i$ the $j$-th highest point
of a trajectory? Count both times and ranks from zero, so
rank 0 denotes the highest point (`OrderWalk.rank`). We will exchange **time and
rank**, even when the number of rises is fixed.

Take any complete block of starts $N2^k+x$, with $N\ge1$
and $0\le x<2^k$. Look at the $k+1$ heights from time 0 to
time $k$. The number of starts with rank $j$ at time $i$
equals the number with rank $i$ at time $j$. In particular,
the time of the peak has the same distribution as the number
of heights above the start. There are no ties on these blocks.

Our proof rearranges the steps of a path to compute a partner
(`OrderWalk.partner`) for a marked start. It uses the same
positive and negative paths as the count in
[Chapter 75](Chapter75.html). The signs come from the
coefficients $3^h/2^t$ of segments of the word. At the end
we check why every comparison of actual heights agrees
with its coefficient comparison in this range.
-/

/-!
# A word and the signs of its suffixes

Write 1 for a rise and 0 for a fall. A word $w$ is positive
(`OrderWalk.up`) if $3^h>2^t$, where $h$ counts its ones and
$t$ is its length. For a nonempty word the two powers cannot
tie. Only the empty word has multiplier one.

Partition the letters of a word, keeping their original order
in each part (`OrderWalk.sides`). Put a letter in the positive
part if the suffix **beginning with that letter** is positive,
and in the negative part otherwise. Thus we can construct the
partition starting at the right. For example, in $110$ the
suffixes are $110,10,0$. Only the first has positive sign,
so we get the pair $(1,10)$.

This is the Feller construction read backwards. The useful
property is that every nonempty suffix of the positive part
is positive, and every nonempty suffix of the negative part
is negative. The total length and rise count stay the same.
-/

namespace Collatz.OrderWalk

open ResidueProduct

def up (w : Word) := decide (2^w.length<3^ones w)

def Pure (sign : Bool) : Word → Prop
  | [] => True
  | b::w => up (b::w)=sign ∧ Pure sign w

def sides : Word → Word × Word
  | [] => ([],[])
  | b::w =>
    let (u,v) := sides w
    if up (b::w) then (b::u,v) else (u,b::v)

variable {u v w : Word} {b : Bool}

theorem full (w : Word) : w.Perm ((sides w).1++(sides w).2) := by
  induction w with
  | nil => simp [sides]
  | cons b w ih =>
    rw [sides]; dsimp only
    split
    · exact ih.cons b
    · exact (ih.cons b).trans List.perm_middle.symm

theorem sign_perm (e : u.Perm v) : up u=up v := by
  simp only [up,ones,e.length_eq,e.count_eq]
  rfl

theorem no_tie (e : w≠[]) : 2^w.length≠3^ones w := by
  have j := WordGrowth.odd_three_pow (ones w)
  have p : 2^w.length%2=0 := by
    cases w with
    | nil => contradiction
    | cons => rw [List.length_cons,Nat.pow_succ]; omega
  omega

theorem total_pos (g : Pure true u) : 2^u.length≤3^ones u := by
  cases u with
  | nil => decide
  | cons =>
    rw [Pure] at g
    exact Nat.le_of_lt (of_decide_eq_true g.1)

theorem total_neg (g : Pure false v) : 3^ones v≤2^v.length := by
  cases v with
  | nil => decide
  | cons =>
    rw [Pure] at g
    exact Nat.le_of_not_gt (of_decide_eq_false g.1)

theorem positive (g : Pure false v) (p : up (u++v)=true) : up u=true := by
  simp only [up,decide_eq_true_eq,List.length_append,ones_append,Nat.pow_add] at *
  exact Nat.lt_of_not_ge fun q => Nat.not_lt_of_ge (Nat.mul_le_mul q (total_neg g)) p

theorem negative (g : Pure true u) (p : up (u++v)=false) : up v=false := by
  simp only [up,decide_eq_false_iff_not,List.length_append,ones_append,Nat.pow_add] at *
  exact fun q => p (Nat.mul_lt_mul_of_le_of_lt (total_pos g) q (Nat.pow_pos (by decide)))

theorem pure_sides (w : Word) : Pure true (sides w).1 ∧ Pure false (sides w).2 := by
  induction w with
  | nil => simp [sides,Pure]
  | cons b w ih =>
    rw [sides]; dsimp only
    split
    · next h =>
      have e := sign_perm ((full w).cons b)
      exact ⟨⟨positive ih.2 (e.symm.trans h),ih.1⟩,ih.2⟩
    · next h =>
      have e := sign_perm (((full w).cons b).trans List.perm_middle.symm)
      exact ⟨ih.1,⟨negative ih.1 (e.symm.trans (Bool.eq_false_iff.mpr h)),ih.2⟩⟩

end Collatz.OrderWalk

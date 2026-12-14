import Collatz.CornerRule

/-!
# Chapter overview

How much of the sum of squares of the distinct heights in
a table comes from its last column? A large final value can
already have appeared in another row. So we need to count
**new** heights (`FirstRows.layer`) and to count each of
them only once. Use the shortcut map (`T`), starting one
row at each integer from zero through $N-1$.

In [Chapter 14](Chapter14.html) we asked for the limiting
share of the last column for $2^n$ starts through time $n$.
[Chapter 21](Chapter21.html) separated winning a comparison
from making a first appearance. Here we put them together.
First construct an exact list of the heights which pass the
inverse test for the first time (`Multiplier.Due`).
The error estimate in the last chapter tells us when to
transfer a statement back to the real discoveries.
-/

/-!
# A new prediction has a winning row today

Let $N$ be the number of starts and $n$ the deadline.
Write `Multiplier.Due` if $n$ is the first time that
the inverse profile predicts the height. Every path that
certifies this prediction has length exactly $n$.
If it lost to a better multiplier, that rival would also
certify the prediction. We can therefore choose a path
that wins the full comparison (`Multiplier.choose_score`).
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {N n i x y : Nat} {v w : Word}

theorem in_cut (a : 2^i*walk i x<N*3^oddCount i x) : x<N := by
  rw [Nat.mul_comm N] at a
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (TwoSided.backward i x) a)

theorem due_length (h : Due N n y) (l : i≤n) (e : walk i x=y)
    (g : 2^i*y<N*3^oddCount i x) : i=n := by
  subst y
  exact Nat.le_antisymm l (Nat.le_of_not_gt fun a => (due_first.mp h).2 i a
    (prediction_iff.mpr ⟨x,i,in_cut g,Nat.le_refl _,rfl,g⟩))

theorem due_winner (h : Due N n y) :
    ∃ x, x<N ∧ walk n x=y ∧ ¬Loss x n ∧ 2^n*y<N*3^oddCount n x := by
  obtain ⟨x,i,_,l,e,g⟩ := prediction_iff.mp h.1
  obtain rfl := due_length h l e g
  obtain ⟨v,s,a,_,f,q,w⟩ := choose_score x i
  have b : 2^s*y<N*3^oddCount s v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    calc
      _ = 2^s*(2^i*y) := Nat.mul_left_comm ..
      _ < 2^s*(N*3^oddCount i x) := Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos _)
      _ = N*(3^oddCount i x*2^s) := by ac_rfl
      _ ≤ N*(3^oddCount s v*2^i) := Nat.mul_le_mul_left N q
      _ = _ := by ac_rfl
  have r := f.trans e
  obtain rfl := due_length h a r b
  exact ⟨v,in_cut (r.symm ▸ b),r,w,b⟩

/-!
## A word and an integer select a height

Take a word $w$ with $h$ rises. Let $Y$ be the endpoint
from its least source, $H=3^h$ and $B$ the previous profile
in units of $2^{-n}$. Copy $j$ of the word ends at $Y+Hj$
(`Multiplier.copyHeight`). If the word wins, $B$ is the
same for **all** copies. We keep exactly the pairs with
$$
    NB\le 2^n(Y+Hj)<NH.
$$
The upper inequality takes care of the cutoff on the source
as well. So it is safe to look only at $0\le j<N$.
-/

def copyHeight (w : Word) (j : Nat) := residue w+3^ones w*j

def Selected (N : Nat) (w : Word) (j : Nat) :=
  Live w ∧ N*earlier w≤2^w.length*copyHeight w j ∧
    2^w.length*copyHeight w j<N*3^ones w

variable {j k : Nat}

theorem copy_line (w : Word) (j : Nat) :
    Line w (firstSource w+2^w.length*j) (copyHeight w j) :=
  (source_path w).periods j

theorem Selected.due (a : Selected N w j) : Due N w.length (copyHeight w j) := by
  have e := copy_line w j
  have p := passes_of_survives ((live_iff e).mp a.1)
  unfold passes walk at p
  rw [e.orbit_eq,path_count e] at p
  rw [Due,Predicted,p,earlier_eq a.1 e]
  exact ⟨a.2.2,a.2.1⟩

theorem Selected.bound (a : Selected N w j) : j<N := by
  have e := copy_line w j
  have t : firstSource w+2^w.length*j<N := by
    apply in_cut (i:=w.length)
    rw [walk,e.orbit_eq,path_count e]
    exact a.2.2
  have : j≤2^w.length*j := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

theorem due_copies : Due N n y ↔
    ∃ w : Word, w.length=n ∧ ∃ j<N, Selected N w j ∧ copyHeight w j=y := by
  constructor
  case mpr =>
    rintro ⟨w,rfl,j,_,a,rfl⟩
    exact a.due
  intro h
  obtain ⟨x,_,rfl,b,c⟩ := due_winner h
  obtain ⟨w,rfl,q⟩ := path_word x n
  have l := (live_iff q).mpr b
  let j := x/2^w.length
  have e : copyHeight w j=walk w.length x := by
    have z := (copy_line w j).orbit_eq
    rw [q.source,show x%2^w.length+2^w.length*j=x from Nat.mod_add_div ..] at z
    exact z.symm
  have a : Selected N w j := by
    rw [Selected,e,← path_count q,← earlier_eq l q]
    exact ⟨l,h.2,c⟩
  exact ⟨w,rfl,j,a.bound,a,e⟩

/-!
## Why the sum has no duplicate heights

Two selected pairs ending at the same height have winning
paths of the same length. The earlier uniqueness lemma
`Multiplier.one_per_height` makes their sources equal.
Reducing modulo $2^n$ recovers the word. The heights on
that word grow strictly with the copy number.
-/

theorem copy_unique (l : v.length=w.length) (a : Live v) (b : Live w)
    (e : copyHeight v j=copyHeight w k) : v=w ∧ j=k := by
  have av := copy_line v j
  have bw := copy_line w k
  have p := (live_iff av).mp a
  have q := (live_iff bw).mp b
  have t : walk v.length (firstSource v+2^v.length*j)=
      walk w.length (firstSource w+2^w.length*k) :=
    av.orbit_eq.trans (e.trans bw.orbit_eq.symm)
  -- Rewrite only the time in the second path.
  have f := one_per_height p (v:=firstSource v+2^v.length*j)
    (w:=firstSource w+2^w.length*k) (l.symm ▸ q) (by
      conv => rhs; lhs; rw [l]
      exact t)
  have u : firstSource v=firstSource w := by
    calc
      firstSource v = _ := av.source
      _ = _ := by rw [f,l];exact bw.source.symm
  obtain rfl := source_inj l u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (Nat.add_left_cancel e)⟩

/-!
## Exercise 22.1

**Statement.** Use 40 rows through step four. Recall the three surviving
words from `Multiplier.winner_example`. Their least sources
are 7, 11 and 15. Here is the data for `Multiplier.Selected`.
$$
\begin{array}{c|rrr|l}
 x & Y & H & B & \text{condition on } y=Y+Hj \\\hline
 7 & 13 &27 &18 &45\le y<67.5\\
 11&20 &27 &24 &60\le y<67.5\\
 15&80 &81 &54 &135\le y<202.5
\end{array}
$$

Which copies survive? Check the true discoveries by
looking at `FirstRows.layer`. Is either of the new
values in the last, incomplete, period of starts?

<details class="proof" markdown="1">
<summary>Solution</summary>

For the word from 7 take $j=2$. The start $7+32=39$
reaches 67. For the word from 15 take $j=1$, so 31 reaches
161. The word from 11 jumps right over the permitted
interval, going from 47 to 74. The predictions agree
with the true layer in this example.

</details>
-/

theorem two_and_half :
    layer T 40 4=[161,67] ∧ Due 40 4 67 ∧ Due 40 4 161 ∧
      walk 4 39=67 ∧ walk 4 31=161 := by
  decide +kernel

end Collatz.Multiplier

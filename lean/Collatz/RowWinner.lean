import Collatz.LeastShift

/-!
# Move the start by one binary period

Call a visit from $x$ at time $n$ **first in its own table**
(`Multiplier.OwnRow`) if no start $v\le x$ gets there
sooner and no smaller start gets there at time $n$.
Equivalently, in the rectangle of rows $0,\ldots,x$
and times $0,\ldots,n$, this value occurs only in
the last cell. This includes row zero.

Compare this with winning the word test from
[Chapter 19](Chapter19.html) (`Multiplier.Loss` is its
failure). That test allows every nonnegative start
and considers the multiplier first, then the start.
Will the two rules ever agree on an entire column?

**First direction.** Suppose the word wins at $x$.
Then the entry at $x+2^n$ is first in its own table.
This is a different table from [Chapter 21](Chapter21.html),
which always filled out the last period to the end.

Let $h$ count odd steps on our path. Increasing the
start by $2^n$ adds $3^h$ to its endpoint. Every rival
in $s\le n$ steps has $a\le h$ odd inputs, since more
would beat the winning word. Thus we can move it back
by $L=2^s3^{h-a}$. If its multiplier ties, it has the
same length and was no smaller originally. Otherwise
$L>2^n$. Both strides are multiples of $2^s$, so the
margin is at least $2^s$. This is more than enough,
since before translation the rival could start at
most $\lfloor s/3\rfloor$ below $x$.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n s x v y : Nat}

def OwnRow (x n : Nat) := First T (x+1) n x

theorem OwnRow.least (h : OwnRow x n) :
    LeastBy n (walk n x) x := by
  refine ⟨⟨n,Nat.le_refl _,rfl⟩,?_⟩
  intro v s l e
  exact Nat.le_of_not_gt (fun b => Nat.not_lt_of_ge
    (h.2 s l v (by omega) e).2 b)

theorem winner_profile (p : ¬Loss x n) : AtProfile n (walk n x) x n :=
  ⟨Nat.le_refl _,rfl,by rw [passes_of_survives p]⟩

theorem lift_distance (p : ¬Loss x n) (l : s≤n) (e : walk s v=walk n x)
    (q : oddCount s v≤oddCount n x) :
    (s=n ∧ x≤v ∧ 2^s*3^(oddCount n x-oddCount s v)=2^n) ∨
    2^n+s/3 < 2^s*3^(oddCount n x-oddCount s v) := by
  have a : 3^oddCount s v*2^n ≤ 3^oddCount n x*2^s :=
    Nat.le_of_not_gt (fun g => p ⟨v,s,l,q,e,Or.inl g⟩)
  have f : 3^oddCount n x*2^s =
      3^oddCount s v*(2^s*3^(oddCount n x-oddCount s v)) := by
    rw [Nat.mul_comm (2^s),← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le q]
  rcases Nat.lt_or_eq_of_le a with b|b
  · right
    rw [f] at b
    have d := Nat.lt_of_mul_lt_mul_left b
    have j : 2^s∣2^s*3^(oddCount n x-oddCount s v)-2^n :=
      Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.pow_dvd_pow 2 l)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt d) j
    have u : s<2^s := Nat.lt_two_pow_self
    omega
  obtain ⟨rfl,k⟩ := tie_counts l b.symm
  exact Or.inl ⟨rfl,least_start p e k,by rw [k,Nat.sub_self,Nat.pow_zero,Nat.mul_one]⟩

theorem winner_lift (p : ¬Loss x n) : OwnRow (x+2^n) n := by
  have u := walk_lift n x 1
  simp only [Nat.mul_one] at u
  have h := mt (loss_step x n).mp p
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro s l v b e
  change walk s v=walk n (x+2^n) at e
  have q : oddCount s v≤oddCount n x :=
    Nat.le_of_not_gt (fun g => h (more_rises e l (u.2.symm ▸ g)).loss)
  rw [u.1] at e
  obtain ⟨w,f,g,k⟩ := rival_down q e
  rw [← k] at f q
  rcases lift_distance p l g q with ⟨r,d,j⟩|j
  · rw [j] at f
    exact ⟨r,by omega⟩
  have := (winner_profile p).le_start
  have := estimate_le l g
  omega

theorem winner_large (b : 2^n≤x) (p : ¬Loss x n) : OwnRow x n := by
  obtain ⟨v,h⟩ := Nat.exists_eq_add_of_le' b
  rw [h,loss_step] at p
  rw [h]
  exact winner_lift p

/-!
## The converse for a whole family

If **all** positive copies are first in their own
tables, take one so far out that its endpoint is
at least $3^n$. Apply the [one-shift theorem](results.html#r-one-shift).
A path from the smallest start now has the best
multiplier. No smaller start could break a tie
against it. Winning depends only on the low $n$ bits,
so the original word wins as well.

We will remove the need to look beyond the first
copy. For that we use a bound on gaps between powers
of two and three.
-/

theorem least_wins_of_profile (h : LeastBy n (walk n x) x)
    (a : AtProfile n (walk n x) x n) : ¬Loss x n := by
  have j := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) a.2.2
  rintro ⟨v,s,l,_,e,g|⟨_,g⟩⟩
  · have q := profile_dom (x:=v) l
    rw [e,← j] at q
    exact Nat.not_lt_of_ge q g
  exact Nat.not_lt_of_ge (h.2 v s l e) g

theorem least_wins_high (b : 3^n≤walk n x) (h : LeastBy n (walk n x) x) :
    ¬Loss x n := least_wins_of_profile h (one_shift b h (Nat.le_refl _) rfl)

theorem winner_copies (x n : Nat) :
    ¬Loss x n ↔ ∀ r, 0<r → OwnRow (x+2^n*r) n := by
  constructor
  · intro p r b
    apply winner_large _ (mt (loss_shift x n r).mp p)
    have := Nat.le_mul_of_pos_right (2^n) b
    omega
  intro p
  have b : 0<3^n := Nat.pow_pos (by decide)
  exact mt (loss_shift x n (3^n)).mpr (least_wins_high
    (by rw [(walk_lift n x _).1]
        have := Nat.le_mul_of_pos_left (3^n) (Nat.pow_pos
          (n:=oddCount n x) (by decide : 0<3))
        omega)
    (p _ b).least)

theorem least_prefix (h : LeastBy n (walk n x) x) (l : s≤n) :
    LeastBy s (walk s x) x := by
  refine ⟨⟨s,Nat.le_refl _,rfl⟩,?_⟩
  intro v t b e
  apply h.2 v (t+(n-s)) (by omega)
  unfold walk at *
  rw [orbit_add,e,← orbit_add,Nat.add_sub_of_le l]

end Collatz.Multiplier

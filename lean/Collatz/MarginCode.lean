import Collatz.RisingFloor

/-!
# Counting close rivals by two different cuts

A path $v$ attaining the earlier maximum of a winning
word $w$ (`Multiplier.Pursues`) has multiplier at least
two thirds of the winning one. For counting we only need
that it exceeds **half**. Even this relaxation seems to
allow twice as many offsets in the first-meeting proof
in [Chapter 19](Chapter19.html). Recover this factor by
counting the contributions of rises more carefully.
A rise adds at most $1/3$ to $C/3^h$ on any ballot path.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {w v p u : Word} {d g : Nat}

theorem Ballot.third (h : Ballot w) :
    3*C w≤w.length*3^ones w := by
  revert h
  rw [← List.reverse_reverse w]
  generalize w.reverse = u
  induction u with
  | nil => simp [C]
  | cons i p ih =>
    rw [List.reverse_cons]
    intro h
    have a := h.prefix
    have b := ih a
    cases i
    · simp [C_append,C,ones,Nat.succ_mul] at b ⊢
      exact Nat.le_trans b (Nat.le_add_right ..)
    rw [C_append,ones_append,List.length_append,show ones [true]=1 by decide,
      show C [true]=1 by decide,show [true].length=1 by decide,Nat.pow_one,
      Nat.pow_succ,Nat.succ_mul (p.reverse.length),Nat.mul_one,← Nat.mul_assoc (p.reverse.length)]
    have c := a.bound
    omega

theorem Pursues.power (a : Pursues v w) (l : w.length=v.length+d) :
    3^ones w < 3^ones v*2^(d+1) := by
  have j := a.close
  rw [l,Nat.pow_add] at j
  apply Nat.lt_of_mul_lt_mul_left
  rw [Nat.pow_succ]
  exact Nat.lt_of_lt_of_eq j (by ac_rfl)

theorem Pursues.rises (a : Pursues v w) (l : w.length=v.length+d) :
    ones w≤ones v+d := by
  have q : 3^ones w < 3^(ones v+d+1) := by
    rw [Nat.add_assoc,Nat.pow_add]
    exact Nat.lt_of_lt_of_le (a.power l)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp q)

theorem Pursues.suffix (a : Pursues v (p++u)) (l : (p++u).length=v.length+d) :
    2^p.length*C u ≤ (p++u).length*3^ones v*2^d := by
  have t : 3*(2^p.length*C u) ≤ (p++u).length*3^ones (p++u) := by
    apply Nat.le_trans _ a.1.ballot.third
    exact Nat.mul_le_mul_left _ (by rw [C_append];omega)
  have m := Nat.mul_le_mul_left (p++u).length (Nat.le_of_lt (a.power l))
  rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at m
  omega

/-!
## Align the clocks when the time saving is small

Drop $d$ steps if the earlier path saves $d$ steps.
For the resulting two paths the very same signed offset
range as in Chapter 19 suffices. It costs at most
$2n3^d+1$ choices for fixed rise counts.
-/

theorem Pursues.cap (a : Pursues v (p++u)) (l : u.length=v.length) :
    (offset u v).natAbs ≤ (p++u).length*3^ones v := by
  have t := a.suffix (d:=p.length) (by rw [List.length_append,l,Nat.add_comm])
  rw [Nat.mul_comm (2^p.length)] at t
  have k := Nat.le_of_mul_le_mul_right t (Nat.two_pow_pos _)
  have c := Nat.le_trans a.2.1.ballot.correction (Nat.mul_le_mul_right _ (Nat.le_of_lt a.2.2.1))
  unfold offset
  omega

theorem Pursues.codes (a : Pursues v (p++u)) (m : Encounter u v) :
    ∃ c : Int, c.natAbs≤(p++u).length*3^p.length ∧
      offset u v=3^min (ones u) (ones v)*c := by
  let k := min (ones u) (ones v)
  have f : (3:Int)^k ∣ offset u v :=
    Int.natAbs_dvd_natAbs.mp (by simpa [k] using m.divides)
  obtain ⟨c,q⟩ := f
  refine ⟨c,?_,q⟩
  have b := a.cap m.1
  rw [q,Int.natAbs_mul,Int.natAbs_pow,show (3:Int).natAbs=3 by rfl] at b
  have j := a.fewer
  rw [ones_append] at j
  have h : ones p≤p.length := List.count_le_length
  have n : ones v ≤ k+p.length := by unfold k;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (by decide : 0<3))
  refine Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<3) n)) ?_)
  rw [Nat.pow_add,Nat.mul_left_comm]; exact Nat.le_refl _

/-!
## Align the rise counts when the time saving is large

Cut $w=pu$ with $h(u)=h(v)$. The score of $p$
is below $g+1$ with $g=|u|-|v|$. The old test
was score at most $g$. This extra unit has a cost
independent of $n$ in the probability bound.
The quotient recording $u$ still needs fewer than
$(n+1)2^g$ choices. For decoding we can use the
old `Multiplier.Split` with an empty prefix.
-/

theorem Pursues.cut (a : Pursues v w) :
    ∃ p u g, w=p++u ∧ Ballot p ∧ Split [] u v g ∧
      3^ones p≤2^p.length*2^(g+1) ∧ tag u<(w.length+1)*2^g := by
  obtain ⟨p,u,rfl,j⟩ := cut_rises (Nat.le_of_lt a.fewer)
  let d := (p++u).length-v.length
  have l : (p++u).length=v.length+d := by have := a.2.2.1;unfold d;omega
  have b := a.power l
  rw [ones_append,j,Nat.pow_add,Nat.mul_comm (3^ones p)] at b
  have h := Nat.lt_of_mul_lt_mul_left b
  have m : p.length≤d := by
    have c := Nat.lt_of_le_of_lt a.1.prefix.bound h
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp c)
  obtain ⟨g,q⟩ := Nat.exists_eq_add_of_le m
  have z : u.length=v.length+g := by rw [List.length_append] at l;omega
  have o := (root_iff ..).mp (root_residue (p++u)).suffix
  rw [j] at o
  have r : Split [] u v g := by
    refine ⟨?_,a.2.1,j,o.symm.trans ((root_iff ..).mp a.2.2.2.1),z,?_⟩
    · rintro p u e
      simp at e
      rw [e.1]
      decide
    simpa [ones] using (show 1≤2^g from Nat.two_pow_pos g)
  refine ⟨p,u,g,rfl,a.1.prefix.ballot,r,?_,?_⟩
  · rw [q,Nat.add_assoc,Nat.pow_add] at h
    exact Nat.le_of_lt h
  have t := a.suffix l
  rw [q,Nat.pow_add,Nat.mul_left_comm _ (2^p.length)] at t
  have k := Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos _)
  rw [tag,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3)),j,Nat.mul_right_comm _ (2^g)]
  exact Nat.lt_of_le_of_lt k (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (by decide))) (Nat.two_pow_pos _))

/-!
## A ratio that eventually stops changing

Now give rises independent probability $p$ with
$0<p<1$. Set $b=B/H$ on a winning word, and $b=1$
on every losing word. We know that $b$ can only
increase. A bounded increasing sequence might change
at every step. Here it almost always becomes constant.

Here is the precise [finite statement](results.html#r-ratio-freezes).
Let $F_m$ be the limit, as $n\to\infty$, of the probability
that the ratios at $m$ and $n\ge m$ are equal. This equality
means there were no changes in between
(`CollatzAnalysis.Survival.frozen`).
For $p>\log_3 2$ there are $C>0$ and $0<a<1$ with
$$
    1-F_m\le Ca^{m+1}.
$$
The proof sums bounds for two events, a loss and an
improvement while still winning. For small savings the
aligned pair is unlikely to meet at the last step. For
large savings the discarded prefix and the missing falls
are expensive. The two cuts proved above make the same
division into cases as in Chapter 19 possible.

At and below the critical bias we still have $F_m\to1$.
In that case the probability of winning tends to zero,
and the first loss makes the ratio one forever.

## How many possible answers?

For a winning word of positive length, if the best
earlier arrival saves $d$ steps and uses $k$ fewer
rises, then
$$
 b=2^d/3^k,\qquad 2/3\le b<1.
$$
Consequently $2^d<3^k<2^{d+1}$, so $d$ determines $k$.
At most $m$ different winning ratios are possible at
depth $m$. Include one more for losses.

In the limit we can give each of these values a
probability, called its **atom** (`CollatzAnalysis.Survival.atom`).
Some atoms could have mass zero. The
[sum of all the atoms](results.html#r-ratio-atoms)
is one. Above the critical probability, at least one
value strictly below one has positive mass. Even a
question such as whether the limiting ratio is exactly
$64/81$ has [a finite approximation](results.html#r-ratio-tests)
with error at most $1-F_m$.
The list has linear size. Computing all its weights by
enumerating words can still take exponential time.
-/

end Collatz.Multiplier

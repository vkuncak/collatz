import Collatz.PairOffset
import Collatz.ErrorMaximum

/-!
# Chapter overview

We want the smallest start reaching height $y$ by a
given deadline (`Multiplier.leastInput`). Dividing $y$
by the best multiplier and rounding down sometimes
overshoots. How large can the error (`Multiplier.excess`)
be, if we may choose the target?

At step 19 consider the word `1101101101011011010`,
where one means odd and zero means even. Taking each
fall as soon as possible gives this word (`Multiplier.lowWord`).
Change the last bit to one (`Multiplier.errorWord`).
On large copies the first choice misses by two rows
and the second by **three**, the most possible at 19.

[The rule in Chapter 27](Chapter27.html) predicts this
answer by maximizing the effect of the added ones.
It leaves two checks. Can another path to the same
target spoil our example? And could a path whose
multiplier dips below one do even better? We will
rule out both possibilities for [all deadlines through
8,192](results.html#r-worst-range) with explicitly
identified native checks.
-/

/-!
# The shortest way to beat a word

[Chapter 27](Chapter27.html) gives an order of rises and
falls that maximizes the contribution of the added ones.
To see the full error at a large target, the word also has
to win. How could we check thousands of steps without
listing all shorter words?

Keep the target $y$ fixed. We compare the multiplier
$3^h/2^s$ for each path of $s$ steps and $h$ rises.
Larger wins. On a tie the smaller starting value wins.
[Chapter 19](Chapter19.html) supplies a winning rival
(`Multiplier.Outruns`) when our word $w$ loses.
We now ask for a **shortest** winning rival. If its
length is $s$, every visit to $y$ in fewer than $s$
steps must have strictly smaller multiplier than $w$
(`Multiplier.ShortRival`). Indeed a tie in multiplier
requires the same length. A path beating $w$ can always
be replaced by a winning one of at most its length without
increasing the number of rises.

This choice makes even one discarded step informative.
Delete the first step of the rival. Its multiplier must
fall below ours, so the original advantage was less than
a factor $3/2$. The next lesson applies this observation
to the particular words we want to test.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {w p u v r : Word} {x y z : Nat}

def ShortRival (v w : Word) (y : Nat) : Prop :=
  Outruns v w y ∧ ∀ r : Word, ∀ z, Line r z y → r.length<v.length →
    3^ones r*2^w.length<3^ones w*2^r.length

theorem improve_rival (b : Outruns v w y) (a : Line r z y) (l : r.length<v.length)
    (m : 3^ones w*2^r.length≤3^ones r*2^w.length) :
    ∃ q, Outruns q w y ∧ q.length<v.length := by
  obtain ⟨d,_,_,x,_,s,_,_⟩ := b
  have g := Nat.lt_of_lt_of_le l d
  have strict := Nat.lt_of_le_of_ne m (fun e => Nat.ne_of_lt g
    (tie_counts (Nat.le_of_lt g) e).1)
  have step : ∃ k t, t<v.length ∧ oddCount t k≤oddCount w.length x ∧
      walk t k=y ∧ Wins k t x w.length := by
    by_cases f : ones r≤ones w
    · exact ⟨z,r.length,l,by rwa [path_count a,path_count s],a.orbit_eq,
        Or.inl (by rwa [path_count s,path_count a])⟩
    obtain ⟨k,t,e,c,b⟩ := trim (x:=z) (t:=r.length) (h:=oddCount w.length x)
      (by rw [path_count s,path_count a];omega)
    refine ⟨k,t,by omega,Nat.le_of_eq c,b.trans a.orbit_eq,Or.inl ?_⟩
    rw [c]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega))
      (Nat.pow_pos (by decide))
  obtain ⟨k,t,e,c,b,f⟩ := step
  obtain ⟨i,j,jt,kj,ij,hj,nj⟩ := choose_path k t
  have win : Wins i j x w.length := by
    rcases hj with ⟨rfl,rfl⟩|q
    · exact f
    exact q.trans f
  obtain ⟨q,rfl,o⟩ := path_word i j
  have ioy : orbit T q.length i=y := ij.trans b
  rw [ioy] at o
  have count := Nat.le_trans kj c
  rw [path_count o,path_count s] at count
  exact ⟨q,⟨by omega,count,(live_iff o).mpr nj,x,i,s,o,win⟩,by omega⟩

theorem shorten {v : Word} (b : Outruns v w y) : ∃ q, ShortRival q w y := by
  by_cases f : ∃ q, Outruns q w y ∧ q.length<v.length
  · obtain ⟨q,h,l⟩ := f
    exact shorten h
  refine ⟨v,b,?_⟩
  intro r z a l
  exact Nat.lt_of_not_ge (fun m => f (improve_rival b a l m))
termination_by v.length

theorem short_rival (h : ¬Live w) : ∃ v, ShortRival v w (residue w) := by
  obtain ⟨v,b⟩ := winner_at h
  exact shorten b

theorem ShortRival.suffix {q : Word} (a : ShortRival (q++r) w y) (l : 0<q.length) :
    3^ones r*2^w.length<3^ones w*2^r.length := by
  have b := a.1
  obtain ⟨_,_,_,_,_,_,s,_⟩ := b
  obtain ⟨z,_,t⟩ := s.split
  exact a.2 r z t (by rw [List.length_append];omega)

theorem ShortRival.window (a : ShortRival v w y) (l : v≠[]) :
    2*(3^ones v*2^w.length)<3*(3^ones w*2^v.length) := by
  cases v with
  | nil => contradiction
  | cons i r =>
    have e := ShortRival.suffix (q:=[i]) (r:=r) a (by simp)
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc (3^ones w)]
    cases i
    · rw [before_fall];omega
    rw [before_rise,Nat.pow_succ,Nat.mul_right_comm (3^ones r)];omega

/-!
# What happens at the cut?

Cut $d$ steps off $w$ to align the remaining suffix $u$
with the rival $v$. Write $P$ for the cut prefix. If
$1<3^{h(P)}/2^d<3$, the rival can only have **one** more
rise than $u$. No extra rise would leave its multiplier
too small. Two would make its advantage exceed the
$3/2$ window. With one extra rise, the same window
forces the prefix multiplier above two.

Discard any further positive number of steps on both
sides. If the longer prefix still has multiplier below
three, the remaining rival can no longer have even one
extra rise. Otherwise it would beat $w$ all by itself.
-/

theorem align_score (b : Outruns v (p++u) y) (l : u.length=v.length) :
    3^ones p*3^ones u≤2^p.length*3^ones v := by
  have s := b.score
  rw [ones_append,Nat.pow_add,List.length_append,l,Nat.pow_add,
    ← Nat.mul_assoc (3^ones v), Nat.mul_comm (3^ones v)] at s
  exact Nat.le_of_mul_le_mul_right s (Nat.two_pow_pos _)

theorem ShortRival.cut (a : ShortRival v (p++u) y) (l : u.length=v.length)
    (r : v≠[]) (h : 2^p.length<3^ones p) (k : 3^ones p<3*2^p.length) :
    ones v=ones u+1 ∧ 2*2^p.length<3^ones p := by
  have score := align_score a.1 l
  have gap : ones u<ones v := by
    apply Nat.lt_of_not_ge
    intro f
    have g := Nat.mul_le_mul_left (2^p.length) (Nat.pow_le_pow_right (by decide : 0<3) f)
    have b := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n:=ones u) (by decide : 0<3))
    omega
  have z := a.window r
  rw [ones_append,Nat.pow_add,List.length_append,l,Nat.pow_add,
    ← Nat.mul_assoc (3^ones v),Nat.mul_comm (3^ones v),← Nat.mul_assoc 2,
    ← Nat.mul_assoc 3] at z
  have s := Nat.lt_of_mul_lt_mul_right z
  have e : ones v=ones u+1 := by
    apply Nat.le_antisymm _ gap
    apply Nat.le_of_not_gt
    intro f
    have g := Nat.mul_le_mul_left (2^p.length) (Nat.pow_le_pow_right (by decide : 0<3) f)
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at g
    have b := Nat.mul_lt_mul_of_pos_right k (Nat.pow_pos (n:=ones u) (by decide : 0<3))
    rw [Nat.mul_assoc 3] at b
    omega
  rw [e,Nat.pow_succ,← Nat.mul_assoc (2^_)] at s
  exact ⟨e,Nat.lt_of_mul_lt_mul_right (a:=3^ones u)
    (by rw [Nat.mul_assoc 2];omega)⟩

theorem ShortRival.interior {q : Word} (a : ShortRival (q++r) (p++u) y)
    (l : u.length=r.length) (d : 0<q.length) (k : 3^ones p<3*2^p.length) :
    ones r≤ones u := by
  have z := a.suffix d
  rw [List.length_append,l,Nat.pow_add,ones_append,Nat.pow_add,← Nat.mul_assoc] at z
  have t := Nat.lt_of_mul_lt_mul_right z
  apply Nat.le_of_not_gt
  intro f
  have g := Nat.mul_le_mul_right (2^p.length) (Nat.pow_le_pow_right (by decide : 0<3) f)
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (3^ones u)] at g
  have b := Nat.mul_lt_mul_of_pos_right k (Nat.pow_pos (n:=ones u) (by decide : 0<3))
  omega

/-!
## Exercise 28.1

**Statement.** Why can a first defeat at a final rise
require *two* final falls from the rival?

<details class="proof" markdown="1">
<summary>Solution</summary>

A common last bit can be cancelled, contradicting
survival of the shorter prefix. If the original ends
in a rise to $y$, then $y$ is 2 modulo 3, so the rival
arrives from $2y$, which is 1 modulo 3. No rise can
land there. Thus the penultimate rival bit must also
be a fall. A winning rival here has positive multiplier
above one and cannot consist of just one fall.
</details>
-/

theorem final_falls (f : Fresh (p++[true])) (b : Outruns v (p++[true]) y)
    (l : v≠[]) : ∃ r, v=r++[false,false] := by
  obtain ⟨q,i,rfl⟩ := unsnoc l
  have a := last_parity f b l
  cases i
  case true => simp at a
  have g := b.2.2.1.bound
  obtain ⟨_,_,_,_,_,s,t,_⟩ := b
  have e := ((line_true ..).mp s).1
  have d := (line_false ..).mp t
  have q0 : q≠[] := by intro h;subst q;revert g;decide
  obtain ⟨r,i,rfl⟩ := unsnoc q0
  cases i
  · exact ⟨r,by simp⟩
  have z := ((line_true ..).mp d).1
  omega

end Collatz.Multiplier

import Collatz.RecordEdge

/-!
# Two tests for a run of any given length

Write the cutoff as $N=2^a m$ with $m$ odd. Choose
$r$ with $2^r\le m<2^{r+1}$ and put $k=a+r$.
These are just the trailing zeros and the leading bit
of $N$.

**Theorem.** At each date $k+2,\ldots,k+2+L$ a
strict running record is set and missed by the estimate
(`Multiplier.MissedRun`) if and only if
$$
   a\ge2,\qquad 3m\ge 2^{r+2},\qquad
                   2^{r+2+L}\mid 3^a m+1 .
$$
For one record take $L=0$. For three take $L=2$.
The tests compare the size of the table with a threshold
and check a single divisibility. No inverse tree is needed.

Here is where the conditions come from.

* On row $N-1$ the first fall comes after $a$ rises.
  With fewer than two initial rises we would already
  land back inside the starting table. We could then
  start there and reach the record earlier.
* At the first date the shifted height on that row
  is $3^{r+1}(3^a m+1)/2^{r+2}$. Compare this with
  the previous shifted peak $3^{a+r}$. Since $3^a>3$,
  the small addition cannot make up for a missing
  unit of $3m$.
* The last date has to be reached with only one
  fall. This is precisely the divisibility condition.
  It guarantees all the intervening rises as well.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {a r m N x L : Nat}

theorem band_rows (f : N=2^a*m) (l : 2^r≤m) (h : m<2^(r+1)) :
    2^(a+r)≤N ∧ N<2^(a+r+1) := by
  rw [f,Nat.pow_add,Nat.add_assoc, Nat.pow_add]
  exact ⟨Nat.mul_le_mul_left _ l,Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)⟩

theorem early_return (f : x+1=2^a*m) (b : m%2=1)
    (p : TableRecord (x+1) (a+r+2) (walk (a+r+2) x)) : 2≤a := by
  have h := (after_first f b).2
  by_cases j : 2≤a
  · exact j
  have v : walk (a+1) x<x+1 := by
    have : a=0 ∨ a=1 := by omega
    rcases this with z | z <;> subst a <;> simp only [Nat.pow_zero,Nat.one_mul,
      Nat.pow_one] at h f <;> omega
  have g : walk (a+r+2) x ∈ seen T (x+1) (r+1) := by
    refine all_seen.mpr ⟨walk (a+1) x,r+1,v,Nat.le_refl _,?_⟩
    rw [show a+r+2=a+1+(r+1) by omega]
    exact (orbit_add T (a+1) (r+1) x).symm
  exact (Nat.lt_irrefl _ (p.2.2 _ (by omega : r+1<a+r+2) _ g)).elim

theorem beats_old_peak (f : x+1=2^a*m) (b : m%2=1) (l : 2≤a)
    (d : 2^(r+2) ∣ 3^a*m+1) :
    3^(a+r)≤walk (a+r+2) x ↔ 2^(r+2)≤3*m := by
  have e := single_value (u:=r+1) f b d
  rw [show a+1+(r+1)=a+r+2 by omega] at e
  have w : 2^(r+2)*3^(a+r)=3^r*(3^a*2^(r+2)) := by rw [Nat.pow_add 3];ac_rfl
  have u : 2^(r+2)*(walk (a+r+2) x+1)=3^r*(3^a*(3*m)+3) := by
    rw [e,Nat.pow_succ 3,Nat.mul_assoc,Nat.mul_add 3,Nat.mul_one,Nat.mul_left_comm 3]
  have g := Nat.pow_le_pow_right (by decide : 0<3) l
  constructor
  · intro p
    have j := Nat.mul_lt_mul_of_pos_left (show 3^(a+r)<walk (a+r+2) x+1 by omega)
      (Nat.two_pow_pos (r+2))
    rw [u,w] at j
    have := Nat.lt_of_mul_lt_mul_left j
    apply Nat.le_of_not_gt
    intro z
    have b := Nat.mul_le_mul_left (3^a) (show 3*m+1≤2^(r+2) from z)
    rw [Nat.mul_succ] at b
    omega
  intro p
  have j := Nat.mul_le_mul_left (3^a) p
  have e := Nat.mul_lt_mul_of_pos_left (show 3^a*2^(r+2)<3^a*(3*m)+3 by omega)
    (Nat.pow_pos (n:=r) (by decide : 0<3))
  rw [← w,← u] at e
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left e)

theorem tail_fall (f : x+1=2^a*m) (b : m%2=1) :
    falls (a+r+2+L) x=1 ↔ 2^(r+2+L) ∣ 3^a*m+1 := by
  rw [show a+r+2+L=a+1+(r+1+L) by omega,single_iff f b,
    show r+1+L+1=r+2+L by omega]

theorem run_necessary (f : x+1=2^a*m) (b : m%2=1) (l : 2^r≤m) (h : m<2^(r+1))
    (p : MissedRun (x+1) (a+r+2) L) :
    2≤a ∧ 2^(r+2)≤3*m ∧ 2^(r+2+L) ∣ 3^a*m+1 := by
  obtain ⟨i,j⟩ := band_rows f l h
  obtain ⟨y,u,g⟩ := p 0 (Nat.zero_le _)
  obtain ⟨v,q⟩ := edge_visit (Nat.le_refl _) j (first_ceiling i j) u g
  subst y
  have c := early_return f b (r:=r) u
  have n : 3≤x+1 := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤a+r by omega)
    omega
  have t := (run_edge i j n p).1
  have d := (tail_fall (L:=0) (r:=r) f b).mp q
  have z := (first_incomplete i j).1
  have a' := u.2.2 _ (show a+r<a+r+2+0 by omega) _ (complete_peak i).1
  rw [z] at a'
  refine ⟨c,(beats_old_peak f b c d).mp ?_,(tail_fall f b).mp t⟩
  change 3^(a+r)-1<walk (a+r+2) x at a'
  omega

theorem run_record (f : x+1=2^a*m) (b : m%2=1) (l : 2^r≤m) (h : m<2^(r+1))
    (c : 2≤a) (g : 2^(r+2)≤3*m) (d : 2^(r+2+L) ∣ 3^a*m+1) :
    TableRecord (x+1) (a+r+2+L) (walk (a+r+2+L) x) := by
  obtain ⟨i,j⟩ := band_rows f l h
  have q := (tail_fall f b).mpr d
  induction L with
  | zero =>
    have u := (beats_old_peak (r:=r) f b c d).mpr g
    obtain ⟨e,v⟩ := first_incomplete i j
    apply edge_record i j (Nat.le_refl _) q
    intro z w
    have s := v z w
    rw [e] at s
    change z<walk (a+r+2) x
    have := Nat.pow_pos (n:=a+r) (by decide : 0<3)
    omega
  | succ L ih =>
    have t := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show r+2+L≤r+2+(L+1) by omega)) d
    have y := (tail_fall f b).mpr t
    have s := ih t y
    have e : falls (a+r+2+L+1) x=1 := q
    rw [falls_add (a+r+2+L) 1,y] at e
    have z := (PeakTail.climb ((no_falls 1 (walk (a+r+2+L) x)).mp (by omega))).1
      0 (by decide)
    apply edge_record i j (by omega) q
    intro w v
    exact Nat.lt_of_le_of_lt (s.2.1 w v) (by
      change walk (a+r+2+L) x<walk (a+r+2+L+1) x
      rw [show walk (a+r+2+L+1) x=walk 1 (walk (a+r+2+L) x) from orbit_add ..]
      exact z)

/-!
## The exact run test

Here is the equivalence with the number of rows itself
as a parameter. The $L+1$ visits are unique in their
respective rectangles (`Multiplier.single_visit`).
In each case the estimated start is $N$ and the least
start is $N-1$. Thus one more row in the prediction
covers all of these records, however long the run is.

## Exercise 41.1

**Statement.** How many missed records start at time
six in the 28-row table?

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $a=2$, $m=7$, $r=2$ and $3^a m+1=64$.
So $2^{4+L}$ divides it for $L=0,1,2$ only.
The three heights are 107, 161 and 242. The test
does not rule out later missed records after a gap.

</details>
-/

theorem run_test (f : N=2^a*m) (b : m%2=1) (l : 2^r≤m) (h : m<2^(r+1)) :
    MissedRun N (a+r+2) L ↔ 2≤a ∧ 2^(r+2)≤3*m ∧ 2^(r+2+L) ∣ 3^a*m+1 := by
  cases N with
  | zero =>
    have := (band_rows f l h).1
    have := Nat.two_pow_pos (a+r)
    omega
  | succ x =>
    refine ⟨run_necessary f b l h,?_⟩
    rintro ⟨c,g,d⟩ j u
    have r' : 1≤r := by
      by_cases p : r=0
      · subst r
        omega
      omega
    have q := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show r+2+j≤r+2+L by omega)) d
    refine ⟨_,run_record f b l h c g q,?_⟩
    rw [show a+r+2+j=a+1+(r+1+j) by omega]
    exact (single_miss f c b (show 2≤r+1+j by omega) (by
      rw [show r+1+j+1=r+2+j by omega]
      exact q)).2

end Collatz.Multiplier

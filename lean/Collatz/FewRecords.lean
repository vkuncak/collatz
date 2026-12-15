import Collatz.ShortWinner
import Collatz.CornerRule

/-!
# Two falls still force the last row

For a first visit with at most two falls, $f\le2d$
always holds. Suppose the visit is missed. Then
$2d\le f+1$ forces $d=1$. The row is $N-1$,
$4$ divides $N$, and the inverse estimate is exactly
$N$. This is also the **only visit by that date**
(`Multiplier.few_unique`). A rival with at most two
falls is forced onto the same row. A rival with
three or more falls would end too low.

For a strict new running maximum the converse holds
as well. With one or two falls the record is missed
exactly when its row is the last one
(`Multiplier.short_record`). The best multiplier is
known. The [word test](results.html#r-simple-end)
then rules out an accurate last row. After any fall,
a single immediate rise cannot yet restore the old
height. Getting above it requires a pattern that
pushes the estimate outside the table.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y : Nat}

theorem three_below {z : Nat} (h : 4≤N) (vN : v<N)
    (l : 3≤falls t v)
    (p : 3^(t-2)*N≤2^t*(z+1)) : walk t v<z := by
  have a := charged_upper l
  have := split_count t v
  have d : v+2^3 < 3*N := by omega
  have b := Nat.mul_lt_mul_of_pos_left d (Nat.pow_pos (n:=t-3) (by decide : 0<3))
  rw [← Nat.mul_assoc,← Nat.pow_succ,show (t-3).succ=t-2 by omega] at b
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le b p)))

theorem few_unique (h : x<N) (p : UnseenBefore N t (walk t x))
    (u : falls t x≤2) (a : ¬Predicted N t (walk t x)) :
    x+1=N ∧ x%4=3 ∧ profileStart t (walk t x)=N ∧
      ∀ v<N, ∀ i≤t, walk i v=walk t x → v=x ∧ i=t := by
  obtain ⟨d,e,_⟩ := outside_miss p.stays h (Nat.le_refl _) a
  have c := short_estimate p.stays (by omega)
  have m := a
  rw [predicted_start] at m
  refine ⟨by omega,e,by omega,?_⟩
  intro v l i g r
  rcases Nat.lt_or_eq_of_le g with b | rfl
  · exact (p _ b v l r).elim
  have o : ¬Predicted N i (walk i v) := r.symm ▸ a
  have q : UnseenBefore N i (walk i v) := r.symm ▸ p
  by_cases j : falls i v≤2
  · have w := (outside_miss q.stays l (Nat.le_refl _) o).1
    omega
  have z := split_count i x
  have s := Nat.mul_le_mul_left N
    (Nat.pow_le_pow_right (by decide : 0<3) (show i-2≤oddCount i x by omega))
  have : 3^(i-2)*N≤2^i*(walk i x+1) := by
    rw [Nat.mul_comm]
    have eq := short_pass p (by omega)
    rw [Predicted,eq] at a
    exact Nat.le_trans s (Nat.le_trans (Nat.le_of_not_gt a)
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have f := split_count i v
  exact (Nat.ne_of_lt (three_below (by omega) l (by omega) this) r).elim

open ResidueProduct Neighbors

theorem short_record (h : x<N) (p : TableRecord N t (walk t x))
    (u : falls t x≤2) :
    ¬Predicted N t (walk t x) ↔ x+1=N ∧ 0<falls t x := by
  constructor
  · intro a
    have z := (outside_miss p.early.stays h (Nat.le_refl _) a).1
    omega
  rintro ⟨rfl,f⟩ a
  have r := short_pass p.early (by omega)
  rw [Predicted,r] at a
  obtain ⟨w,rfl,q⟩ := path_word x t
  have s : SimpleEnd w := by
    apply (simple_edge q).mp
    rw [← path_count q]
    exact a
  have k := simple_peak q s (fun j l =>
    p.2.2 _ l _ (all_seen.mpr ⟨x,j,h,Nat.le_refl _,rfl⟩))
  rw [falls,path_count q,k,Nat.sub_self] at f
  omega

/-!
## Exercise 43.2

**Statement.** At cutoff $N=112$, 111 reaches 1,079 in
eleven steps with two falls. If it sets a strict
record there, what does the inverse test say?

<details class="proof" markdown="1">
<summary>Solution</summary>

The new record is on the last row and has two falls.
Its only visit by step eleven gives multiplier
$3^9/2^{11}$. The estimate is
$\lfloor1079\cdot2^{11}/3^9\rfloor=112$.
This leaves the question of how to certify the
record without filling the table.

</details>
-/

end Collatz.Multiplier

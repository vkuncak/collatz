import Collatz.RunSearch

/-!
# Chapter overview

How sensitive is a prediction to the size of the
table? Hold the horizon $n$ fixed. Ask for just
one bit of information. Does the inverse estimate
miss **any** height at its discovery date in the
first $n$ steps from starts below $N$? Equivalently,
is the least extra allowance $Q_n(N)$ positive
(`Multiplier.extraRows`)?

We know [a period](results.html#r-cutoff-period)
in $N$ is $2^n$ from the second block onward.
We also know the first horizon at which any fixed
allowance fails arbitrarily far out needs this full
period. But the zero allowance first fails at time
five. Does its period stay large?

**Theorem.** For every $n\ge5$ even this single
bit has least eventual period **exactly $2^n$**.
For $n\le4$ all tables are covered. The proof
for $n\ge5$ uses the [one-fall estimate](results.html#r-single-miss)
and just three final steps. We will identify the
only possible missed height (`Multiplier.Miss`) for
every cutoff divisible by $2^{n-3}$.
-/

/-!
# Where can three more steps go wrong?

Take $N=2^r m$ rows, $r\ge2$. At time $r$ any row
with $k$ rises is at some $z<3^k m$. This is the
[block bound](results.html#r-partial-peak). Write
$A=3^k m$. In another $d$ steps with $h$ more rises
we reach $y$. The row itself predicts this endpoint
whenever
$$
                         2^d y < 3^h A .
$$

For $d\le2$ this always holds. For $d=3$ it can
fail only when $z=A-1$ and $z$ is 4 or 6 modulo 8.

| Representative $z$ | Remaining path | Rises $h$ | $8y-3^h(z+1)$ |
| ---: | :--- | ---: | ---: |
| 4 | $4\to2\to1\to2$ | 1 | 1 |
| 6 | $6\to3\to5\to8$ | 2 | 1 |

To check every $z$, reduce it modulo $2^d$. Adding
$2^d$ adds $3^h$ to the endpoint and leaves the
difference unchanged (`walk_lift`). The kernel checks
the $1+2+4+8$ short cases below.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {r m d x z A : Nat}

theorem last_digits : ∀ d : Fin 4, ∀ u : Fin (2^d.val),
    3^oddCount d.val u.val*(u.val+1) ≤ 2^d.val*walk d.val u.val →
    d.val=3 ∧ ((u.val=4 ∧ oddCount d.val u.val=1) ∨
      (u.val=6 ∧ oddCount d.val u.val=2)) ∧
    2^d.val*walk d.val u.val=3^oddCount d.val u.val*(u.val+1)+1 := by
  decide +kernel

theorem short_failure (l : d≤3) (v : z<A)
    (bad : 3^oddCount d z*A≤2^d*walk d z) :
    d=3 ∧ z+1=A ∧ (oddCount d z=1 ∨ oddCount d z=2) ∧
    8*walk d z=3^oddCount d z*A+1 := by
  obtain ⟨u,i,w,rfl⟩ : ∃ u i, u<2^d ∧ z=u+2^d*i :=
    ⟨_,_,Nat.mod_lt z (Nat.two_pow_pos d),(Nat.mod_add_div z (2^d)).symm⟩
  obtain ⟨g,e⟩ := walk_lift d u i
  rw [g,e] at bad ⊢
  have c : 3^oddCount d u*((u+2^d*i)+1)=3^oddCount d u*(u+1)+2^d*(3^oddCount d u*i) := by
    rw [Nat.add_right_comm u, Nat.mul_add,Nat.mul_left_comm]
  have q := Nat.mul_le_mul_left (3^oddCount d u)
    (show u+2^d*i+1≤A from v)
  rw [c] at q
  rw [Nat.mul_add (2^d)] at bad
  have a : 3^oddCount d u*(u+1)≤2^d*walk d u := by omega
  obtain ⟨p,h,j⟩ := last_digits ⟨d,by omega⟩ ⟨u,w⟩ a
  change d=3 at p
  change ((u=4 ∧ oddCount d u=1) ∨ (u=6 ∧ oddCount d u=2)) at h
  change 2^d*walk d u=3^oddCount d u*(u+1)+1 at j
  have t : 3≤3^oddCount d u := by rcases h with h|h <;> rw [h.2] <;> decide
  have eq : u+2^d*i+1=A := by
    by_cases r : u+2^d*i+1=A
    · exact r
    have b := Nat.mul_le_mul_left (3^oddCount d u)
      (show u+2^d*i+1+1≤A by omega)
    rw [Nat.mul_succ,c] at b
    omega
  refine ⟨p,eq,h.imp And.right And.right,?_⟩
  rw [← eq,c,← (show 2^d=8 by rw [p]),Nat.mul_add (2^d),j]
  omega

/-!
# Move the test back to the original table

For a visit at time $i\le r$, the cutoff $2^r m$
consists of complete blocks of $2^i$ rows. The row
itself predicts its endpoint. For $r+d$, $d\le3$,
use the previous short test after time $r$.
Any failure of prediction must have $d=3$ and
$$
              8y=3^H m+1,\qquad 1\le H\le r+2,
$$
where $H$ counts all the rises. We still need to
compare against the other paths to this height.
-/

theorem full_blocks (p : x<2^r*m) (l : d≤r) :
    Predicted (2^r*m) d (walk d x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.pow_add, Nat.mul_assoc] at p ⊢
  have z := Nat.mul_lt_mul_of_pos_left (block_ceiling p) (Nat.two_pow_pos d)
  rw [Nat.mul_comm (3^oddCount d x),← Nat.mul_assoc] at z
  exact Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left _ (profile_ge ..))

theorem late_suffix (p : x<2^r*m) (l : d≤3)
    (u : ¬Predicted (2^r*m) (r+d) (walk (r+d) x)) :
    d=3 ∧ ∃ H, 1≤H ∧ H≤r+2 ∧ 8*walk (r+d) x=3^H*m+1 := by
  have w : 3^oddCount d (walk r x)*(3^oddCount r x*m) ≤
      2^d*walk d (walk r x) := by
    apply Nat.le_of_not_gt
    intro j
    have b := Nat.mul_lt_mul_of_pos_left j (Nat.two_pow_pos r)
    have v : 2^(r+d)*walk (r+d) x < 2^r*m*3^oddCount (r+d) x := by
      rw [Nat.pow_add, Nat.mul_assoc,
        show walk (r+d) x=walk d (walk r x) from orbit_add ..,
        oddCount_add,Nat.pow_add 3]
      exact Nat.lt_of_lt_of_eq b (by ac_rfl)
    exact u (Nat.lt_of_lt_of_le v (Nat.mul_le_mul_left _ (profile_ge ..)))
  obtain ⟨e,_,c,g⟩ := short_failure l (block_ceiling p) w
  have := split_count r x
  refine ⟨e,oddCount r x+oddCount d (walk r x),by omega,by omega,?_⟩
  rw [show walk (r+d) x=walk d (walk r x) from orbit_add ..,g,Nat.pow_add]
  ac_rfl

theorem three_only (p : x<2^r*m) (l : d≤r+3)
    (u : ¬Predicted (2^r*m) d (walk d x)) :
    d=r+3 ∧ ∃ H, 1≤H ∧ H≤r+2 ∧ 8*walk d x=3^H*m+1 := by
  by_cases e : d≤r
  · exact (u (full_blocks p e)).elim
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge e)
  obtain ⟨q,v⟩ := late_suffix p (by omega) u
  exact ⟨by omega,v⟩

theorem two_more (r m : Nat) : extraRows (2^r*m) (r+2)=0 := by
  apply Nat.eq_zero_of_le_zero
  apply extra_cells.mpr
  intro v a i l
  rw [Nat.add_zero,← predicted_start]
  apply Classical.byContradiction
  intro u
  have := (three_only a (by omega) u).1
  omega

end Collatz.Multiplier

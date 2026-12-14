import Collatz.LastTwoTicks

/-!
# Recovering the longest stopping time

Let $n\ge2$ be the **first** column with compressed maximum
$M_D(k,n)=1$ (`FallClock.dMax`). Can we recover the longest
shortcut time to one from a single entry of the time table?
This section proves a conditional answer. We keep the numerical
premise visible (`FallClock.ResidueLimit`).

For a first arrival after $t$ steps, with $h$ rises and $e$
falls, put
$$
 R(x)=\frac{2^t}{3^h x}=\prod_{i<t,\ T^i x\ {\rm odd}}
            \left(1+\frac1{3 T^i x}\right).
$$
This is [Roosendaal's residue](https://www.ericr.nl/wondrous/#part3).
On his ordinary clock there are $t$ even inputs, since the halving
inside an odd shortcut step counts as a separate even step.
We use **$R(x)\le4/3$** for the starts in the band that reach
one. See the [numerical argument](statements.html#note-N101)
for its separate external input. The proof below does not
assume that any other band converges.

## Ordering the counts

Suppose two starts have first arrivals with counts $(h,e)$
and $(g,f)$. Compare the two quantities
$$
                x R(x) = 2^e (2/3)^h.
$$
Their ratio in either direction is strictly less than $8/3$,
since the starts differ by a factor less than two. This forces
three rules.

* More falls cannot go with fewer rises. One of each change would
  cost a factor of at least $2\cdot3/2=3$.
* At equal rise count the fall counts differ by at most one.
* More rises cannot go with a smaller excess of rises over falls.
  Write the quantity as $(4/3)^h 2^{e-h}$. Increasing $h$ by
  at least one and decreasing $h-e$ would cost at least $8/3$.

All these comparisons concern the first visit to 1. An extra lap
around $1,2$ would change the residue.
-/

namespace Collatz.FallClock

open WordGrowth

/-- The upper bound on the accumulated correction used in this section. -/
def ResidueLimit (k : Nat) : Prop :=
  ∀ x t, bits k x → FirstOne x t → 3*2^t ≤ 4*(3^oddCount t x*x)

theorem terminal_ratio {k x y t u : Nat} (cap : ResidueLimit k)
    (sx : bits k x) (sy : bits k y) (a : FirstOne x t) (c : FirstOne y u) :
    3*(2^u*3^oddCount t x) < 8*(2^t*3^oddCount u y) := by
  have p := TwoSided.backward t x
  rw [a.1,Nat.mul_one] at p
  have small : y < 2*x := by
    have h := sy.2
    have g := sx.1
    have e : 2^k ≤ 2*2^(k-1) := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h := Nat.mul_le_mul_right (3^oddCount t x) (cap _ _ sy c)
  calc
    _ = (3*2^u)*3^oddCount t x := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := h
    _ = (4*3^oddCount u y*3^oddCount t x)*y := by ac_rfl
    _ < (4*3^oddCount u y*3^oddCount t x)*(2*x) := Nat.mul_lt_mul_of_pos_left small
          (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
    _ = 8*((3^oddCount t x*x)*3^oddCount u y) := by
          rw [show (8:Nat)=4*2 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)

private theorem order {h g e f t u : Nat}
    (r : 3*(2^u*3^h) < 8*(2^t*3^g)) (x : h+e=t) (y : g+f=u) :
    (e < f → h ≤ g) ∧ (h = g → f ≤ e+1) ∧ (h < g → h+f ≤ g+e) := by
  refine ⟨?_,?_,?_⟩
  · intro ef
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le (show g+1 ≤ h by omega)
    have m := Nat.pow_le_pow_right (by decide : 0<2) (show t ≤ u+d by omega)
    rw [Nat.pow_add] at m
    have p := Nat.le_trans m (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) d))
    have b : 3*(2^t*3^g) ≤ 2^u*3^h := by
      refine Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (3^g) p)) ?_
      rw [q,Nat.pow_add 3, Nat.pow_succ]
      exact Nat.le_of_eq (by ac_rfl)
    omega
  · intro eq
    apply Nat.le_of_not_gt
    intro gt
    have m := Nat.pow_le_pow_right (by decide : 0<2) (show 2+t ≤ u by omega)
    rw [Nat.pow_add] at m
    have h := Nat.mul_le_mul_right (3^g) m
    rw [Nat.mul_assoc] at h
    rw [eq] at r
    omega
  · intro hg
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le (show h+1 ≤ g by omega)
    have m := Nat.pow_le_pow_right (by decide : 0<2) (show t+3+2*d ≤ u by omega)
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul] at m
    have p := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show 3 ≤ 2^2 by decide) d)) m
    have b : 8*(2^t*3^g) ≤ 3*(2^u*3^h) := by
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (3^h) p))
      rw [q,Nat.pow_add 3,Nat.pow_succ,show 2^3=8 by decide]
      exact Nat.le_of_eq (by ac_rfl)
    omega

theorem terminal_order {k x y t u : Nat} (cap : ResidueLimit k)
    (sx : bits k x) (sy : bits k y) (a : FirstOne x t) (c : FirstOne y u) :
    (falls t x < falls u y → oddCount t x ≤ oddCount u y) ∧
    (oddCount t x = oddCount u y → falls u y ≤ falls t x + 1) ∧
    (oddCount t x < oddCount u y → oddCount t x + falls u y ≤ oddCount u y + falls t x) :=
  order (terminal_ratio cap sx sy a c) (split_count _ _) (split_count _ _)

theorem clocks_ordered {k x y t u : Nat} (cap : ResidueLimit k)
    (sx : bits k x) (sy : bits k y) (a : FirstOne x t) (c : FirstOne y u) :
    t ≤ u ↔ falls t x ≤ falls u y ∧ oddCount t x ≤ oddCount u y := by
  have := terminal_order cap sy sx c a
  have := terminal_order cap sx sy a c
  have := split_count t x
  have := split_count u y
  omega

theorem offset_gap {k x y t u : Nat} (cap : ResidueLimit k)
    (sx : bits k x) (sy : bits k y) (a : FirstOne x t) (c : FirstOne y u)
    (fewer : falls t x < falls u y) : t+2*falls u y ≤ u+2*falls t x+1 := by
  have := terminal_order cap sx sy a c
  have := split_count t x
  have := split_count u y
  omega

/-!
## The longest time is exactly two steps beyond an earlier entry

Put $n=b+2$. Every start first arrives by $S_b+2$.
Indeed, at tick $b+1$ it is at 1 or 2. In the first case it
has already arrived. In the second it needs one further step.

Now take a start $x$ winning $S_b$. If its next tick leads to
2, it first arrives at $S_b+2$. Otherwise, let $y$ be a start
requiring all $n$ falls. The excess $a_x$ can exceed $a_y$
by at most one (`FallClock.offset_gap`). Start $x$ has used
some of its ticks on extra laps, so the time of $y$ is at
least $S_b+2$.

For example, at five bits $n=29$ and $S_{27}=68$. Thus the
longest stopping time is 70, attained by 27. The statement
(`FallClock.longest`) names a witness and gives a bound for
every start in that band.
-/

theorem two_more {k b x t : Nat} (hk : 0 < k) (done : dMax k (b+2) = 1)
    (sx : bits k x) (a : FirstOne x t) : t ≤ latest k b+2 := by
  have := (latest_spec hk b).2 _ sx
  rcases last_cases hk done sx with h|h
  · have := a.le (tick_one (arrived hk done sx))
    have e : time x (b+2) = lastTime x (b+1)+1 := time_eq _ _
    omega
  have := a.le (tick_one h.2)
  have := time_eq x b
  omega

theorem longest {k b : Nat} (hk : 0 < k) (cap : ResidueLimit k)
    (done : dMax k (b+2) = 1) (still : dMax k (b+1) ≠ 1) :
    (∃ x, bits k x ∧ FirstOne x (latest k b+2) ∧ falls (latest k b+2) x = b+2) ∧
    ∀ y t, bits k y → FirstOne y t → t ≤ latest k b+2 := by
  refine ⟨?_,fun _ _ sy a => two_more hk done sy a⟩
  have show_end {z : Nat} (sz : bits k z) (two : orbit step (b+1) z = 2)
      (le : latest k b+2 ≤ time z (b+2)) :
      ∃ x, bits k x ∧ FirstOne x (latest k b+2) ∧ falls (latest k b+2) x = b+2 := by
    have f : FirstOne z (time z (b+2)) := last_arrival (arrived hk done sz) two
    rw [Nat.le_antisymm le (two_more hk done sz f)]
    exact ⟨z,sz,f,(sample _ _).2⟩
  obtain ⟨x,sx,win⟩ := (latest_spec hk b).1
  rcases last_cases hk done sx with hx|hx
  · apply show_end sx hx.2
    have e : time x (b+2) = lastTime x (b+1)+1 := time_eq _ _
    omega
  obtain ⟨y,sy,m⟩ := (band_spec hk (orbit step (b+1))).1
  change dMax k (b+1) = _ at m
  obtain ⟨_,two⟩ := (last_cases hk done sy).resolve_right (fun h => still (m.trans h.2))
  apply show_end sy two
  have c : FirstOne y (time y (b+2)) := last_arrival (arrived hk done sy) two
  obtain ⟨t,a⟩ := first_exists ⟨_,tick_one hx.2⟩
  have f := (sample y (b+2)).2
  have lt : falls t x ≤ b+1 := by
    have l := a.le (tick_one hx.2)
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
    have v := (sample x (b+1)).2
    rw [e,falls_add] at v
    omega
  have := offset_gap cap sx sy a c (by omega)
  have := offset hk done sx a
  omega

end Collatz.FallClock

import Collatz.CostLevels
import Collatz.OneFall
import Collatz.StrideGap

/-!
# Chapter overview

A table has $N$ rows, starting at $0,\ldots,N-1$.
Take $k$ with $2^k\le N<2^{k+1}$. We now know
[the exact maximum](results.html#r-partial-peak)
through step $k+1$. Every new running record
(`Multiplier.TableRecord`) so far is predicted on
time. The estimate takes the target height, divides
it by the best path multiplier available by the
deadline and rounds down (`Multiplier.profileStart`).
It predicts the height if the result is below $N$.

What happens at the **first possible exception**,
step $k+2$? Return to 28 rows. Row 27 reaches
71 at time five. This is a miss, below the old
peak of 80. The very next step gives 107. This
time the miss is the new record.

We will build tables with any prescribed number
of consecutive missed records from step $k+2$ on.
For runs of three or more, a single height
comparison on the original map will detect the whole
run. This will take us back to the [fixed-time
maximum](results.html#r-fixed-time) (`WordGrowth.M`).
We will see why these special table sizes are rare
yet occur in almost every band.
-/

/-!
# What can beat a path with just one fall?

Consider $a$ rises, a single halving, then $u$
rises. Write $x+1=2^a m$, where $m$ is odd.
By the [one-fall formula](results.html#r-one-search)
(`WordGrowth.single_value`) the final height $y$ satisfies
$$
            2^{u+1}(y+1)=3^u(3^a m+1).
$$
When $a\ge2$, the factor in parentheses is not
divisible by three. Thus an all-rise path ending
at $y$ has at most $u$ steps.

At time $t=a+1+u$ our path has multiplier
$3^{t-1}/2^t$. Any other visit by $t$ with at
least one fall does no better. An all-rise rival
saves at least three steps, which costs it at
least $(3/2)^3>3$ compared with $t$ rises.
So our multiplier is optimal (`Multiplier.single_profile`).
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {a u m x s t y : Nat}

theorem profile_one_fall (p : falls t x=1)
    (h : ∀ v s, walk s v=walk t x → falls s v=0 → s+3≤t) :
    profile t (walk t x)=3^(t-1) := by
  have j := split_count t x
  have f := profile_ge x t
  rw [show oddCount t x=t-1 by omega] at f
  refine Nat.le_antisymm ?_ f
  obtain ⟨v,s,l,e,w⟩ := profile_attained t (walk t x)
  have g : 2^(t-s) * 3^oddCount s v = profile t (walk t x) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s)
    rw [← Nat.mul_assoc, ← Nat.pow_add,Nat.add_sub_of_le l,w]
  have r := split_count s v
  have d : t-s-(t-s)/3 + oddCount s v ≤ t-1 := by
    by_cases b : falls s v=0
    · have := h v s e b
      omega
    omega
  rw [← g]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (two_three (t-s)))
    (by rw [← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) d)

theorem single_short (f : x+1=2^a*m) (l : 2≤a) (b : m%2=1)
    (d : 2^(u+1) ∣ 3^a*m+1) :
    ∀ v s, walk s v=walk (a+1+u) x → falls s v=0 → s+3≤a+1+u := by
  have z := single_value f b d
  intro v s e r
  obtain ⟨q,h⟩ := (no_falls ..).mp r
  rw [← e,odd_run_shift h] at z
  suffices s≤u by omega
  apply Nat.le_of_not_gt
  intro lt
  have j : 3^(u+1) ∣ 3^u*(3^a*m+1) := by
    rw [← z]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 3 lt) q) _
  rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))] at j
  have k := Nat.dvd_mul_right_of_dvd (show 3 ∣ 3^a by simpa using Nat.pow_dvd_pow 3 (by omega : 1≤a)) m
  omega

theorem single_profile (f : x+1=2^a*m) (l : 2≤a) (b : m%2=1)
    (d : 2^(u+1) ∣ 3^a*m+1) :
    profile (a+1+u) (walk (a+1+u) x)=3^(a+u) := by
  rw [show a+u=a+1+u-1 by omega]
  exact profile_one_fall ((single_iff f b u).mpr d) (single_short f l b d)

/-!
# What does rounding do?

If $u\ge2$, the estimate is **exactly one too large**.
Use the best multiplier just proved and multiply out.
$$
  2^t y = 3^{a+u}(x+1)+2^a(3^u-2^{u+1}).
$$
The correction is nonnegative since $9>8$. It is smaller
than $3^{a+u}$. Thus the estimate is $x+1$, so a table
ending at row $x$ misses this visit at its date.
-/

theorem last_rises (h : 2≤u) : 2^(u+1)<3^u := by
  induction h with
  | refl => decide
  | step _ ih =>
    rw [Nat.pow_succ 2, Nat.pow_succ 3]
    omega

theorem single_scaled (f : x+1=2^a*m) (b : m%2=1)
    (d : 2^(u+1) ∣ 3^a*m+1) :
    2^(a+1+u)*(walk (a+1+u) x+1) = 3^(a+u)*(x+1)+2^a*3^u := by
  rw [show 2^(a+1+u)=2^a*2^(u+1) by rw [← Nat.pow_add];congr 1;omega,
    Nat.mul_assoc,single_value f b d, Nat.mul_add, Nat.mul_one,Nat.mul_add, f, Nat.pow_add]
  ac_rfl

theorem single_estimate (f : x+1=2^a*m) (l : 2≤a) (b : m%2=1)
    (h : 2≤u) (d : 2^(u+1) ∣ 3^a*m+1) :
    profileStart (a+1+u) (walk (a+1+u) x) = x+1 := by
  have e := single_scaled f b d
  rw [Nat.mul_add, Nat.mul_one] at e
  have p : 2^(a+1+u)<2^a*3^u := by
    rw [show a+1+u=a+(u+1) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left (last_rises h) (Nat.two_pow_pos _)
  have q : 2^a*3^u≤3^(a+u) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  rw [profileStart,single_profile f l b d]
  have g := Nat.pow_pos (n:=a+u) (by decide : 0<3)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul g, Nat.mul_comm _ (3^(a+u)), Nat.mul_succ]
    have := Nat.two_pow_pos (a+1+u)
    omega
  rw [Nat.le_div_iff_mul_le g, Nat.mul_comm]
  omega

theorem single_miss (f : x+1=2^a*m) (l : 2≤a) (b : m%2=1)
    (h : 2≤u) (d : 2^(u+1) ∣ 3^a*m+1) :
    Miss (a+1+u) (walk (a+1+u) x) (x+1) := by
  refine ⟨all_seen.mpr ⟨x,_,Nat.lt_succ_self x,Nat.le_refl _,rfl⟩,?_⟩
  rw [predicted_start,single_estimate f l b h d]
  omega

end Collatz.Multiplier

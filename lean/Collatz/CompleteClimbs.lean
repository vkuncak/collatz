import Collatz.PeakCertificate
import Collatz.RowMargin
import Collatz.ManyMisses
import Collatz.RowReturn

/-!
# Chapter overview

The table contains the rows $0\le x<N$. Read the
column at shortcut time $t$. If $N=2^k$ and $t\le k$,
the [early maximum](results.html#r-sharp) is
$3^t2^{k-t}-1$. What if we stop partway through a
block of $2^t$ rows?

**Theorem.** For $N\ge 2^t$, put $q=\lfloor N/2^t\rfloor$.
The largest entry at time $t$ is
$$
                            3^t q-1.
$$
Only $2^tq-1$ reaches it in this column. The very
same number $3^tq-1$ is the maximum of **all**
columns through $t$. The inverse estimate
(`Multiplier.profileStart`) recovers the least start
exactly. In particular the prediction (`Multiplier.Predicted`)
never misses a new record in these columns.

Now try to recover every height by its first date.
Even with all records correct, how many extra rows
would we need? We will answer this question in terms
of [winning words](Chapter27.html). Take $N$ through
one binary period and the answers repeat.
-/

/-!
# Which row wins a partial block?

At step five each complete block of 32 rows has
one path consisting entirely of rises. With 100
rows there are three such paths, from 31, 63 and
95. The last reaches $3^5\cdot3-1=728$.
The remaining four starts cannot win.

In general a path with a fall has at most $t-1$
rises. Fill out the unfinished block to have $q+1$
complete blocks. The bound by rise count
(`Multiplier.block_ceiling`) puts its endpoint
strictly below $3^{t-1}(q+1)$. Since $q\ge1$, this
falls short even after adding one to the endpoint.

An all-rise path starts immediately before a multiple
of $2^t$ (`WordGrowth.no_falls`). The largest such
multiple at most $N$ is $2^tq$.
-/

namespace Collatz.Multiplier

open WordGrowth FirstRows

variable {t N x i q y : Nat}

def climbStart (N t : Nat) := 2^t*(N/2^t)-1

def climbPeak (N t : Nat) := 3^t*(N/2^t)-1

theorem complete_block (h : 2^t≤N) :
    0<N/2^t ∧ climbStart N t<N ∧ climbStart N t+1=2^t*(N/2^t) ∧
      climbPeak N t+1=3^t*(N/2^t) := by
  have p := Nat.div_pos h (Nat.two_pow_pos _)
  have a := Nat.mul_pos (Nat.two_pow_pos t) p
  have b := Nat.mul_pos (Nat.pow_pos (n:=t) (by decide : 0<3)) p
  have := Nat.mul_div_le N (2^t)
  unfold climbStart climbPeak
  omega

theorem complete_height (h : 2^t≤N) : walk t (climbStart N t)=climbPeak N t := by
  obtain ⟨_,_,u,v⟩ := complete_block h
  have := odd_run_shift u
  omega

theorem incomplete_lower (h : 2^t≤N) (u : x<N) (g : oddCount t x<t) :
    walk t x<climbPeak N t := by
  obtain ⟨p,_,_,e⟩ := complete_block h
  have f : N<2^t*(N/2^t+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)
  have b := block_ceiling (Nat.lt_trans u f)
  have c : 3^oddCount t x*(N/2^t+1)<3^t*(N/2^t) := calc
    _ < 3^oddCount t x*(3*(N/2^t)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
    _ = 3^(oddCount t x+1)*(N/2^t) := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) g)
  omega

theorem column_winner (h : 2^t≤N) (u : x<N) :
    walk t x≤climbPeak N t ∧ (walk t x=climbPeak N t ↔ x=climbStart N t) := by
  by_cases g : oddCount t x<t
  · have b := incomplete_lower h u g
    exact ⟨Nat.le_of_lt b,⟨fun w => (Nat.ne_of_lt b w).elim,fun w => w ▸ complete_height h⟩⟩
  obtain ⟨d,r⟩ := (no_falls t x).mp (by unfold falls;omega)
  have p := odd_run_shift r
  have l := (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mpr
    (show d*2^t≤N by rw [Nat.mul_comm,← r];omega)
  have b := Nat.mul_le_mul_left (3^t) l
  obtain ⟨_,_,a,e⟩ := complete_block h
  refine ⟨by omega,⟨fun w => ?_,fun w => w ▸ complete_height h⟩⟩
  have c : d=N/2^t := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (show 3^t*d=3^t*(N/2^t) by omega)
  rw [c] at r
  omega

/-!
# When does a column repeat the previous maximum?

Write $q_i=\lfloor N/2^i\rfloor$. Then
$q_i=2q_{i+1}$ or $2q_{i+1}+1$. As long as
$q_{i+1}\ge1$ we have $q_i\le3q_{i+1}$.
This proves the formula for the running maximum
(`Multiplier.climbPeak`) as well. There is equality
between consecutive columns precisely when $q_i=3$.
In our example with 100 rows, going from five to
six steps gives $3^6-1=728$ again, this time from 63.
-/

theorem peak_step (h : 2^(t+1)≤N) :
    climbPeak N t≤climbPeak N (t+1) ∧
      (climbPeak N t=climbPeak N (t+1) ↔ N/2^t=3) := by
  have b : 2^t≤N := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) h
  have e := (complete_block b).2.2.2
  obtain ⟨l,_,_,f⟩ := complete_block h
  rw [Nat.pow_succ 2,← Nat.div_div_eq_div_mul] at l f
  rw [Nat.pow_succ 3,Nat.mul_assoc] at f
  have a := Nat.mul_le_mul_left (3^t) (show N/2^t≤3*(N/2^t/2) by omega)
  refine ⟨by omega,⟨fun g => ?_,fun g => ?_⟩⟩
  · have u := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=t) (by decide : 0<3))
      (show 3^t*(N/2^t)=3^t*(3*(N/2^t/2)) by omega)
    omega
  rw [g] at f e
  omega

theorem climb_mono (h : 2^t≤N) (l : i≤t) : climbPeak N i≤climbPeak N t := by
  induction l with
  | refl => exact Nat.le_refl _
  | step l ih =>
    exact Nat.le_trans (ih (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ _)) h)) (peak_step h).1

theorem complete_peak (h : 2^t≤N) :
    climbPeak N t ∈ seen T N t ∧ ∀ y ∈ seen T N t, y≤climbPeak N t := by
  refine ⟨all_seen.mpr ⟨_,t,(complete_block h).2.1,Nat.le_refl _,complete_height h⟩,?_⟩
  intro y g
  obtain ⟨x,i,u,l,rfl⟩ := all_seen.mp g
  have f := Nat.le_trans (Nat.pow_le_pow_right (by decide) l) h
  exact Nat.le_trans (column_winner f u).1 (climb_mono h l)

/-!
# An exact inverse at the maximum

Consider all visits to $3^t q-1$ by the deadline $t$.
The [growth bound](results.html#r-sharp) gives
$$
             3^tq\le (3/2)^i(x+1)\le (3/2)^t(x+1)
$$
for every visit from $x$ at time $i\le t$. Thus
$x\ge2^t q-1$. We have a visit from that start,
and an all-rise path has an exact inverse
(`Multiplier.ExactVisit`). This rules out even
a one-row overestimate at the maximum.
-/

theorem peak_inverse (h : 2^t≤N) :
    leastInput t (climbPeak N t)=climbStart N t ∧
      profileStart t (climbPeak N t)=climbStart N t := by
  obtain ⟨_,_,a,b⟩ := complete_block h
  have c := complete_height h
  have w : LeastBy t (climbPeak N t) (climbStart N t) := by
    refine ⟨⟨t,Nat.le_refl _,c⟩,fun v i l e => ?_⟩
    have f := PeakTail.envelope v i
    rw [e,b,← Nat.mul_assoc] at f
    have q := Nat.mul_le_mul_right (N/2^t) (half_scale (Nat.le_refl i) l)
    have g := Nat.le_trans q f
    rw [Nat.mul_assoc] at g
    have := Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide))
    omega
  have g := (least_spec ..).unique w
  have f := (after_run (Coordinated.initial_count a) (Nat.le_refl t) (by omega)).upper
    (Nat.le_refl t) c
  have u := (input_bounds t (climbPeak N t)).1
  exact ⟨g,by omega⟩

theorem predict_peak (h : 2^t≤N) : Predicted N t (climbPeak N t) :=
  predicted_start.mpr (by rw [(peak_inverse h).2];exact (complete_block h).2.1)

theorem records_right (h : 2^t≤N) (u : TableRecord N t y) :
    y=climbPeak N t ∧ excess t y=0 ∧ Predicted N t y := by
  have e := Nat.le_antisymm ((complete_peak h).2 y u.1) (u.2.1 _ (complete_peak h).1)
  subst y
  exact ⟨rfl,by rw [excess,(peak_inverse h).1,(peak_inverse h).2,Nat.sub_self],predict_peak h⟩

/-!
# One more step cannot set a record

At the last time $t$ with $2^t\le N$ we have $q=1$,
so the maximum is $3^t-1$. Every row has at least
one fall by the next step, since $x+1\le N<2^{t+1}$.
Thus at time $t+1$ we have at most $t$ rises in a
single incomplete block. The bound from the first
lesson again puts every value below $3^t$.

## Exercise 40.1

**Statement.** In the 100-row example, what is the
running maximum at time seven? Did row 63 beat row 95
to that height?

<details class="proof" markdown="1">
<summary>Solution</summary>

It is still 728. Row 95 wins at time five.
Row 63 reaches the same height at six, one step
later from a smaller start. At time seven no start
below 100 can set a new record.

</details>
-/

theorem first_incomplete (h : 2^t≤N) (l : N<2^(t+1)) :
    climbPeak N t=3^t-1 ∧ ∀ y ∈ seen T N (t+1), y≤climbPeak N t := by
  have e : N/2^t=1 := by
    have p := Nat.div_pos h (Nat.two_pow_pos _)
    have b : N/2^t<2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_succ'];exact l
    omega
  refine ⟨by simp [climbPeak,e],?_⟩
  intro y p
  obtain ⟨x,i,b,w,r⟩ := all_seen.mp p
  by_cases g : i≤t
  · exact (complete_peak h).2 _ (all_seen.mpr ⟨x,i,b,g,r⟩)
  have f := block_ceiling (n:=1) (by simpa using Nat.lt_trans b l : x<2^(t+1)*1)
  have c : 0<falls (t+1) x := by
    apply Nat.pos_of_ne_zero
    intro w
    have := Nat.le_of_dvd (Nat.succ_pos x) ((no_falls ..).mp w)
    omega
  have q : oddCount (t+1) x≤t := by unfold falls at c;omega
  have u := Nat.pow_le_pow_right (by decide : 0<3) q
  subst y
  rw [show i=t+1 by omega]
  simp only [Nat.mul_one] at f
  simp only [climbPeak,e,Nat.mul_one]
  change walk (t+1) x≤_
  omega

end Collatz.Multiplier

import Collatz.OneFall
import Collatz.DigitCost

/-!
# Compressing the long climbs

The maximum $M(k,t)$ (`WordGrowth.M`) compares endpoints at **exactly**
$t$ shortcut steps. The landing map in Chapter 4 takes us to the
next visit to a residue class. Here we use a different clock that
counts the scarce events on fast-growing walks. Each tick ends just
after one even input, which we call a **fall**.

Write $x+1=2^a d$ with $d$ odd. There are $a$ consecutive odd inputs
before the first even one. The first $a$ steps take $x$ to $3^a d-1$.
Halve once. This gives our map (`FallClock.step`) and its time cost
(`FallClock.cost`),
$$
 D(x)=\frac{3^a d-1}{2},\qquad c(x)=a+1.
$$
An even start has $a=0$ and costs one step. A string of a thousand
ones in binary costs 1001 steps in a single tick. In either case the
value we keep lies on the original walk (`FallClock.tick`).

With $x=239$, we have $240=2^4\cdot15$. One tick takes us over
the peak 1214 to 607 in five steps. The next tick would take six
steps since $608=2^5\cdot19$. If asked for step ten we use just
its five rises, reaching 4616. The formula must let us stop
**inside** a tick.
-/

namespace Collatz.FallClock

open WordGrowth

/-- Shortcut steps through the first fall, including it. -/
def cost (x : Nat) := twos (x+1) + 1

/-- Take a maximal run of odd steps and then halve once.
The division by two rounds down the odd product. -/
def step (x : Nat) :=
  let a := twos (x+1)
  3^a * ((x+1) / 2^a) / 2

theorem before (x t : Nat) : falls t x = 0 ↔ t < cost x := by
  rw [no_falls, ← DigitCost.twos_ge (show 0 < x+1 by omega), cost]
  omega

theorem tick (x : Nat) :
    walk (cost x) x = step x ∧ falls (cost x) x = 1 := by
  let a := twos (x+1)
  let d := (x+1) / 2^a
  have f : x+1 = 2^a*d :=
    (Nat.mul_div_cancel' ((DigitCost.twos_ge (show 0 < x+1 by omega)).mp (Nat.le_refl _))).symm
  have odd : d%2 = 1 := by
    by_cases e : 2 ∣ d
    · have h := (DigitCost.twos_ge (d:=a+1) (show 0 < x+1 by omega)).mpr (by
        rw [f,Nat.pow_succ]
        exact Nat.mul_dvd_mul_left _ e)
      unfold a at h
      omega
    · rw [Nat.dvd_iff_mod_eq_zero] at e
      omega
  obtain ⟨one,eq⟩ := after_first f odd
  change walk (a+1) x = 3^a*d/2 ∧ falls (a+1) x = 1
  exact ⟨by omega,one⟩

/-- Time immediately after $n$ falls. -/
def time (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost x + time (step x) n

theorem sample (x n : Nat) :
    walk (time x n) x = orbit step n x ∧ falls (time x n) x = n := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih (step x)
    rw [time, falls_add, show walk (cost x + time (step x) n) x =
        walk (time (step x) n) (walk (cost x) x) from orbit_add T _ _ _,
        (tick x).1, (tick x).2]
    exact ⟨w,by omega⟩

theorem time_succ (x n : Nat) :
    time x (n+1) = time x n + cost (orbit step n x) := by
  induction n generalizing x with
  | zero => simp [time,orbit]
  | succ n ih => rw [time.eq_2 x (n+1),ih,time.eq_2 x n,orbit,Nat.add_assoc]

/-- Cut immediately before fall number $n+1$. -/
theorem at_most (x t n : Nat) :
    falls t x ≤ n ↔ t < time x (n+1) := by
  induction n generalizing x t with
  | zero => simp only [time, Nat.add_zero, Nat.le_zero, before]
  | succ n ih =>
    rw [time.eq_2 x (n+1)]
    by_cases e : t < cost x
    · have := (before x t).mpr e
      omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [falls_add,(tick x).1,(tick x).2]
    have := ih (step x) s
    omega

/-!
## Asking for a particular column

Let $\tau_n(x)$ be the total time after $n$ ticks (`FallClock.time`).
At time $t$ we have used at most $n$ falls exactly when
$t<\tau_{n+1}(x)$ (`FallClock.at_most`). The strict sign matters.
At equality we have already used one fall too many.

The evaluator (`FallClock.readAt`) can refuse a path as soon as
the next halving would take it over the budget. Otherwise it
computes the value at the requested time (`FallClock.readAt_eq`).
On the unfinished tick $r$ steps cost one power of three and a
binary shift, since all $r$ inputs are odd. The count of ticks is
a count of blocks. Arithmetic on large integers still has a cost.
-/

/-- With a budget of $n$ complete ticks, finish a partial climb or report failure. -/
def readAt : Nat → Nat → Nat → Option Nat
  | 0, x, t =>
      if t < cost x then some (3^t * ((x+1) / 2^t) - 1) else none
  | n+1, x, t =>
      if t < cost x then some (3^t * ((x+1) / 2^t) - 1)
      else readAt n (step x) (t-cost x)

private theorem partial_climb {x t : Nat} (h : t < cost x) :
    3^t * ((x+1) / 2^t) - 1 = walk t x := by
  have d := (no_falls _ _).mp ((before x t).mpr h)
  have eq := odd_run_shift (u:=x) (Nat.mul_div_cancel' d).symm
  omega

theorem readAt_eq (n x t : Nat) :
    readAt n x t = if t < time x (n+1) then some (walk t x) else none := by
  induction n generalizing x t with
  | zero =>
    change readAt 0 x t = if t < cost x then some (walk t x) else none
    rw [readAt]
    split
    · exact congrArg some (partial_climb (by assumption))
    · rfl
  | succ n ih =>
    rw [readAt,time.eq_2 x (n+1)]
    split
    · rename_i h
      rw [ite_eq_left (by omega),partial_climb h]
    · rename_i h
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      simp only [Nat.add_sub_cancel_left, ih, Nat.add_lt_add_iff_left,
        show walk (cost x+u) x = walk u (walk (cost x) x) from orbit_add T _ _ _,
        (tick x).1]

theorem example239 :
    cost 239 = 5 ∧ step 239 = 607 ∧ time 239 2 = 11 ∧
    readAt 1 239 10 = some 4616 ∧ readAt 1 239 11 = none := by
  decide +kernel

/-!
## Testing growth without computing the final height

We can even discard the height of the unfinished climb. The
fixed-time test (`WordGrowth.maximum_iff`) becomes
$$
 2\cdot8^n M(k,k+3n)\ge 3^k 9^n
 \quad\Longleftrightarrow\quad
 \exists x\text{ with }k\text{ bits},\quad \tau_{n+1}(x)>k+3n
$$
for $n+2\le k$ (`FallClock.maximum_iff_time`).
How late can we postpone a given fall? This asks about a sum of
run lengths on iterates of a single map. We still need to find
a good start among the $k$-bit numbers.
-/

theorem maximum_iff_time {k n : Nat} (room : n+2 ≤ k) :
    3^k*9^n ≤ 2*8^n*M k (k+3*n) ↔
      ∃ x, bits k x ∧ k+3*n < time x (n+1) := by
  simp only [maximum_iff room, score_iff, at_most]

end Collatz.FallClock

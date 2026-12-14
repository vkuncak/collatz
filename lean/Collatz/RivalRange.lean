import Collatz.ScreenRivals
import Collatz.PartialPeriod

/-!
# Chapter overview

Suppose a trajectory from $x$ has reached $y$ in $n$
shortcut steps. We still want to know how high it can go,
and at what cost in time. A different trajectory to $y$
can help us answer a question about the whole table.
It may start elsewhere or take a different number of steps.
We will keep both numbers.

[Chapter 23](Chapter23.html) looked for earlier arrivals.
Here we ask how many **starting values** we must check to
find the best competitor, at any deadline. The multiplier
of a path of length $s$ is $3^h/2^s$, where $h$ counts
its odd inputs (`oddCount`). The best multiplier by
time $n$ is the inverse profile (`FirstRows.profile`)
divided by $2^n$. The starting values are unrestricted.

We will find a finite list depending only on $x$. It
works even on a path which eventually cycles. This does
not tell us when we can stop watching the list. We will
also get a much smaller test for use at a given time.
-/

/-!
# Replace the path by a first arrival

The obstacle to using the [high path estimate](results.html#r-arc-charge)
directly is that $x$ might be small or its path might repeat.
To estimate the **best** multiplier we can choose a different
path to the same target.

Allow all starts in $[0,N)$, including $x$. Take the earliest
arrival at $y$, breaking ties by the least start. Write $z$
for this start and $i$ for the arrival time (`FirstRows.First`).
We have $i\le n$. Each prefix is also first, since a competing
prefix could follow the same remaining steps.

* The path cannot repeat up to and including step $i$.
  Skipping the loop would be quicker.
* Every value after step zero through step $i$ is at least
  $N$. Otherwise we could start there and arrive sooner.

Choose $N$ so that every input below $H$ has its next value
below $N$. Then every input on this path is at least $H$,
even the first one. When $i=0$ there are no inputs.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord

variable {N H x z n i v s y : Nat}

theorem simple_first (h : First T N i z) : Simple (i+1) z := by
  intro a b l u e
  have := (h.prefix (by omega : a ≤ i)).unique (h.prefix (by omega : b ≤ i)) e
  omega

theorem high_first (h : First T N i z) (cut : ∀ u, u<H → T u<N) :
    ∀ a, a<i → H≤walk a z := by
  intro a l
  have w := (h.prefix (show a+1≤i from l)).outside (by omega)
  rw [orbit_succ] at w
  exact Nat.le_of_not_gt fun g => Nat.not_lt_of_ge w (cut _ g)

theorem first_arc (arc : ArcBound H) (cut : ∀ u, u<H → T u<N)
    (h : First T N i z) : 9*(2^i*walk i z) ≤ 10*(3^oddCount i z*z) :=
  arc z i (high_first h cut) (fun a b l u => simple_first h a b l (by omega))

theorem first_profile_cost (arc : ArcBound H) (cut : ∀ u, u<H → T u<N)
    (h : First T N i z) (l : i≤n) :
    9*(2^n*walk i z) ≤ 10*(profile n (walk i z)*z) := by
  have p := first_arc arc cut h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  calc
    _ = 2^n*(9*(2^i*walk i z)) := by ac_rfl
    _ ≤ 2^n*(10*(3^oddCount i z*z)) := Nat.mul_le_mul_left _ p
    _ = 10*(3^oddCount i z*2^n*z) := by ac_rfl
    _ ≤ 10*(profile n (walk i z)*2^i*z) :=
      Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right z (profile_dom l))
    _ = _ := by ac_rfl

/-!
## A bound that works for every deadline

Put $H=2^{500}$, the threshold in the high path lemma
(`BandRecord.arc_at_500`). For $u<H$ the value $T(u)$
is at most $3\cdot2^{499}$. So take
$$
 X=\max(x,3\cdot2^{499}),\qquad N=X+1.
$$
The first arrival from $z\le X$ satisfies
$9\cdot2^i y\le10\cdot 3^{h_i(z)}z$.
The profile $P=P_n(y)$ allows this arrival among others.
Dividing by the best multiplier can only decrease the
bound. Therefore
$$
          9\cdot 2^n y\le 10 P X.
$$
This argument is uniform in $n$. It never assumes the
trajectory from $x$ escapes.
-/

set_option exponentiation.threshold 512

def highStart := 3*2^499

theorem highStart_cut (a : highStart<N) : ∀ u, u<2^500 → T u<N := by
  intro u b
  unfold highStart at a
  rw [show 2^500=2^499*2 by rw [Nat.pow_succ]] at b
  unfold T
  split <;> omega

theorem uniform_cost (n x : Nat) :
    9*(2^n*walk n x) ≤ 10*(profile n (walk n x)*max x highStart) := by
  obtain ⟨i,z,l,h,e⟩ := first_of (Nat.lt_succ_of_le (Nat.le_max_left x highStart)) T n
  have a := first_profile_cost arc_at_500 (highStart_cut
    (Nat.lt_succ_of_le (Nat.le_max_right x highStart))) h l
  change walk i z=walk n x at e
  rw [e] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_of_lt_succ h.1)))

/-!
## Which starts attain the maximum?

A maximizing arrival (`Multiplier.AtProfile`) from $v$
at time $s\le n$ satisfies $Pv\le2^n y$. Indeed multiplying
the original start by the path multiplier ignores the
nonnegative additions of the odd steps. This gives
$v\le 10X/9$. It also gives $v\le y$ since the empty
path has multiplier one.

For small inputs use the [cost of the odd steps](results.html#r-last-rows)
as well. Each rise on the given path costs at most $1/3$
in profile units. Consequently every maximizing start
lies at or below the following bound (`Multiplier.rowCap`),
$$
 \min\left(y,\ x+\lfloor h_n(x)/3\rfloor,\
                  \lfloor10X/9\rfloor\right).
$$
This includes ties. For the strictly earlier arrivals
from Chapter 23 (`Multiplier.Attains`), start the comparison
one step later at $T(x)$ and lower the deadline by one.
-/

/-- All arrivals attaining the best multiplier by the deadline, including ties. -/
def AtProfile (n y v s : Nat) :=
  s≤n ∧ walk s v=y ∧ 2^n * 3^oddCount s v=2^s*profile n y

theorem AtProfile.source (a : AtProfile n y v s) :
    profile n y*v≤2^n*y := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  calc
    _ = 2^n*(3^oddCount s v*v) := by rw [← Nat.mul_assoc,← a.2.2,Nat.mul_assoc]
    _ ≤ 2^n*(2^s*walk s v) := Nat.mul_le_mul_left _ (TwoSided.backward s v)
    _ = _ := by rw [a.2.1];ac_rfl

theorem AtProfile.bounded (a : AtProfile n y v s) {c d : Nat}
    (b : c*(2^n*y) ≤ profile n y*d) : c*v ≤ d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_lt_of_le (Nat.two_pow_pos n)
    (profile_bounds n y).1)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ a.source) b

def fixedCap (x : Nat) := 10*max x highStart/9

def rowCap (x n : Nat) := min (walk n x) (min (x+oddCount n x/3) (fixedCap x))

theorem AtProfile.small (a : AtProfile n (walk n x) v s) : v≤rowCap x n := by
  have u := a.bounded (profile_cost n x)
  have f : 9*v ≤ 10*max x highStart :=
    a.bounded (Nat.le_trans (uniform_cost n x) (by rw [Nat.mul_left_comm];exact Nat.le_refl _))
  have g : v≤walk n x := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (profile_bounds n _).1) a.source) (Nat.two_pow_pos n)
  unfold rowCap fixedCap
  omega

theorem Attains.bound (h : Attains x (n+1) v s) :
    v≤rowCap (T x) n := by
  obtain ⟨l,e,r⟩ := h
  have a : AtProfile n (walk n (T x)) v s := by
    refine ⟨Nat.le_of_lt_succ l,e,?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc,previous,Nat.mul_left_comm (2^s)] at r
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) r
  exact a.small

end Collatz.Multiplier

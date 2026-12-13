import Collatz.EqualReturns

/-!
# Chapter overview

Can we recognize an unusually high climb by working backwards
from its endpoint? The smallest starting value reaching that height
is a natural candidate. But **which data should we hold fixed**?

Chapter 11 compared paths at equal balance (`Record.excess`), the
number of rises minus falls. Here we drop that condition. Both starts
still belong to $S=20+27\mathbb N$ (`InS`), end at the same point
and make the same number of visits (`VisitPieces.arrivals`). For an
endpoint in $S$ this means taking the same number of jumps of the
landing map (`landing`).

Call the first path the reference. Require at least two rises before
its first fall and between consecutive falls (`Spread.Spaced`).
These words give many record heights. A second path, which we call
the rival, may have any word. We will see why a smaller start forces
it to take many more steps and where the exact threshold comes from.
-/

/-!
# A smaller start with the same two returns

Here is the first example we will explain. Write $1$ for a rise
and $0$ for a fall. The bar separates the first return from the second.
$$
\begin{array}{rcl}
43598459&\xrightarrow{1101\mid101}&82768952,\\
36291071&\xrightarrow{1^9 01\mid0101001100}&82768952.
\end{array}
$$
The lower start has **nine extra rises and five extra falls**.
So it takes fourteen more shortcut steps. Its balance is four
higher. This is precisely how it escapes the comparison in Chapter 11.

We record the two starts, endpoints and visits (`Spread.VisitPair`).
A visit at the endpoint counts. The starting point itself does not.
-/

namespace Collatz.Spread

open VisitPieces Padded WordGrowth

/-- Two paths starting in the section agree on the endpoint and the
number of visits, with no constraint on the balance or duration. -/
structure VisitPair (x t y u : Nat) : Prop where
  left : InS x
  right : InS y
  endpoint : walk u y=walk t x
  visits : arrivals u y=arrivals t x

theorem lower_start :
    Spaced 7 43598459 ∧ VisitPair 43598459 7 36291071 21 ∧
    walk 7 43598459=82768952 ∧ arrivals 7 43598459=2 ∧
    oddCount 7 43598459=5 ∧ oddCount 21 36291071=14 := by
  refine ⟨(matched_family 0).1.lift 337527,⟨?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

/-!
## Cutting off the rival's extra time

Suppose the rival takes $m$ extra steps and uses $r$ extra rises
(`oddCount`). Cut off its first $m$ steps. In the remaining $t$
steps it has some deficit $s$ in rises compared to the reference
(`Spread.Missing`). The cut prefix must therefore have $r+s$ rises.

The deficit is **strictly positive**. At zero the suffix would
have to start at $x$ by uniqueness in the same time and rise count.
This inserts an extra visit to $S$, which we have forbidden. Thus
the extra time exceeds the rise surplus. Their difference is the
number of extra falls.
-/

theorem VisitPair.big {x t y u : Nat} (v : VisitPair x t y u)
    (p : Spaced t x) (d : 0<u) : 47≤x := by
  by_cases pos : 0<t
  · have := p.head.1 pos
    have : x%27=20 := v.left
    omega
  have e : t=0 := by omega
  subst t
  have ep : walk u y=x := v.endpoint
  have zero : arrivals u y=0 := v.visits
  have := positive_arrivals d (show InS (walk u y) by rw [ep]; exact v.left)
  omega

theorem VisitPair.cut {x t y m r : Nat} (v : VisitPair x t y (t+m))
    (p : Spaced t x) (long : 0<m) (h : oddCount (t+m) y=oddCount t x+r) :
    ∃ s, 0<s ∧ oddCount m y=r+s ∧ Missing t x (walk m y) s := by
  have ep := v.endpoint
  rw [Nat.add_comm t,walk,orbit_add] at ep
  obtain ⟨s,c,_⟩ := (optimal p.safe).1 (walk m y) ep
  rw [Nat.add_comm t,oddCount_add] at h
  have miss : Missing t x (walk m y) s := ⟨ep,c⟩
  refine ⟨s,?_,by omega,miss⟩
  cases s with
  | zero =>
    have eq := (zero_missing p).mp miss
    have := positive_arrivals long (show InS (walk m y) by rw [eq]; exact v.left)
    have a := v.visits
    rw [Nat.add_comm t,arrivals_add,eq] at a
    omega
  | succ => omega

theorem VisitPair.rise_surplus {x t y u : Nat} (v : VisitPair x t y u)
    (p : Spaced t x) (less : y<x) : t<u ∧ oddCount t x<oddCount u y := by
  have long : t<u := by
    by_cases h : t<u
    · exact h
    have c := (earlier p.safe (by omega) v.endpoint).2
    by_cases same : t=u
    · rw [same,Nat.sub_self] at c
      exact False.elim (Nat.not_le_of_gt less c)
    have := p.above (show 0<t-u by omega) (by omega)
    omega
  refine ⟨long,?_⟩
  by_cases gt : oddCount t x<oddCount u y
  · exact gt
  have := longer p.safe long v.endpoint (by omega)
  omega

/-!
## What each extra fall costs

Write $m=r+f$, so $f$ is the number of extra falls. The input at
the cut must be at least $3^s x$ (`Spread.Dominates`). Up to this
cut we may estimate each step separately. In the shifted coordinate
$x+1$ a rise multiplies by $3/2$. A fall multiplies by at most $29/56$.
Indeed $s\ge1$ and $x\ge47$, so the prefix must reach at least
$3\cdot47=141$. Every start at most 26 stays at most 80 forever
(`Spread.floor_28`). All shifted inputs are therefore at least 28.

The prefix contains $f-s$ falls. Multiplying the factors and using
$2\ge56/29$ for the remaining $s$ gives
$$
 \left(\frac{56}{29}\right)^f x\le
 \left(\frac32\right)^r (y+1).
$$
At six extra falls the factor on the left already exceeds 51. This
lets us concentrate on the cases with five extra falls or fewer.
-/

private def small_zone (x : Nat) : Prop :=
  x≤26 ∨ x=29 ∨ x=32 ∨ x=35 ∨ x=38 ∨ x=40 ∨ x=44 ∨ x=53 ∨ x=80

theorem floor_28 {t x : Nat} (far : 80<walk t x) : 28≤x+1 := by
  have closed (a : Nat) (h : small_zone a) : small_zone (T a) := by
    have by_case : ∀ i : Fin 81, i.val≤26 ∨ i.val=29 ∨ i.val=32 ∨ i.val=35 ∨
        i.val=38 ∨ i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=80 →
        T i.val≤26 ∨ T i.val=29 ∨ T i.val=32 ∨ T i.val=35 ∨ T i.val=38 ∨
        T i.val=40 ∨ T i.val=44 ∨ T i.val=53 ∨ T i.val=80 := by decide
    exact by_case ⟨a,by unfold small_zone at h; omega⟩ h
  suffices ¬small_zone x by unfold small_zone at this; omega
  intro h
  induction t generalizing x with
  | zero => change 80<x at far; unfold small_zone at h; omega
  | succ t ih => exact ih (x:=T x) far (closed x h)

theorem VisitPair.far {x t y m r : Nat} (v : VisitPair x t y (t+m))
    (p : Spaced t x) (long : 0<m) (h : oddCount (t+m) y=oddCount t x+r) :
    80<walk m y := by
  obtain ⟨s,ps,_,miss⟩ := v.cut p long h
  obtain ⟨d,c,g⟩ := (optimal p.safe).1 _ miss.1
  have eq := miss.2
  have big := v.big p (by omega)
  have a : 3≤3^d := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤d by omega)
  have := Nat.mul_le_mul a big
  omega

/-- Charge for extra falls when the rise count and duration may both vary. -/
theorem Safe.extra_cost {x t y f r : Nat} (p : Safe t x) (far : 80<walk (r+f) y)
    (ep : walk (t+(r+f)) y=walk t x)
    (h : oddCount (t+(r+f)) y=oddCount t x+r) :
    2^r*56^f*x ≤ 3^r*29^f*(y+1) := by
  rw [Nat.add_comm t,walk,orbit_add] at ep
  obtain ⟨s,c,g⟩ := (optimal p).1 (walk (r+f) y) ep
  rw [Nat.add_comm t,oddCount_add] at h
  have a : oddCount (r+f) y=r+s := by omega
  have b : falls (r+f) y+s=f := by have := split_count (r+f) y; omega
  have bound (i : Nat) (l : i<r+f) : 28≤walk i y+1 := by
    apply floor_28 (t:=r+f-i)
    unfold walk
    rw [← orbit_add,Nat.add_sub_of_le (by omega : i≤r+f)]
    exact far
  have cost : 2^(r+f)*28^(falls (r+f) y)*(walk (r+f) y+1) ≤
      3^(oddCount (r+f) y)*29^(falls (r+f) y)*(y+1) :=
    LandingBalance.shifted_cost bound
  rw [Nat.pow_add,a,Nat.pow_add] at cost
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^s from Nat.pow_pos (by decide))
  change 2^r*(2*28)^f*x*3^s ≤ 3^r*29^f*(y+1)*3^s
  have px (n : Nat) : n^f=n^(falls (r+f) y)*n^s := by rw [← Nat.pow_add,b]
  rw [Nat.mul_pow,px 28,px 29]
  calc
    _ = 2^r*2^f*28^(falls (r+f) y)*(3^s*x)*28^s := by ac_rfl
    _ ≤ 2^r*2^f*28^(falls (r+f) y)*(walk (r+f) y+1)*28^s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 3^r*3^s*29^(falls (r+f) y)*(y+1)*29^s :=
      Nat.mul_le_mul cost (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ac_rfl

theorem Safe.fall_cost {x t y f r b : Nat} (p : Safe t x) (far : 80<walk (r+f) y)
    (ep : walk (t+(r+f)) y=walk t x)
    (h : oddCount (t+(r+f)) y=oddCount t x+r) (l : b≤f) :
    56^b*(2^r*x) ≤ 29^b*(3^r*(y+1)) := by
  have a := p.extra_cost far ep h
  have pw (n : Nat) : n^f=n^b*n^(f-b) := by rw [← Nat.pow_add,Nat.add_sub_of_le l]
  rw [pw 56,pw 29] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0<56^(f-b) from Nat.pow_pos (by decide))
  calc
    _ = 2^r*(56^b*56^(f-b))*x := by ac_rfl
    _ ≤ 3^r*(29^b*29^(f-b))*(y+1) := a
    _ = 29^b*(3^r*(y+1))*29^(f-b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem Safe.six_falls {x t y f r : Nat} (p : Safe t x) (big : 26<x) (far : 80<walk (r+f) y)
    (ep : walk (t+(r+f)) y=walk t x)
    (h : oddCount (t+(r+f)) y=oddCount t x+r) (l : 6≤f) :
    2^r*(32*x+35)<3^r*(y+1) := by
  have a := p.fall_cost far ep h l
  have b := Nat.mul_le_mul_left (2^r) (show 27≤x by omega)
  have c : 0<2^r := Nat.two_pow_pos _
  rw [Nat.mul_add,Nat.mul_left_comm _ 32,Nat.mul_comm (2^r) 35]
  rw [Nat.mul_comm (2^r) 27] at b
  omega

/-!
## Why one or two extra rises cannot suffice

Suppose $y<x$. Two extra falls already cost more than two extra
rises can supply, since $(56/29)^2>(3/2)^2$. The only case that
needs checking is two extra rises and one extra fall. The three
steps we cut off would have to be three rises. That makes the
cut value 26 modulo 27. The only candidates with one missing rise
(`Spread.one_missing`) are $3x+1$ and $3x+2$, with residues 7 and 8.
-/

theorem VisitPair.at_least_three {x t y r f : Nat} (v : VisitPair x t y (t+(r+f)))
    (p : Spaced t x) (less : y<x) (h : oddCount (t+(r+f)) y=oddCount t x+r) :
    3≤r := by
  have long := (v.rise_surplus p less).1
  obtain ⟨s,ps,b,miss⟩ := v.cut p (by omega) h
  have := split_count (r+f) y
  have cost := p.safe.fall_cost (b:=1) (v.far p (by omega) h) v.endpoint h (by omega)
  by_cases hi : 3≤r
  · exact hi
  have cap : r=2 := by
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · omega
    · omega
    rfl
  subst r
  have one : f=1 := by
    by_cases l : 2≤f
    · have := p.safe.fall_cost (v.far p (by omega) h) v.endpoint h l
      omega
    omega
  subst f
  have e : s=1 := by omega
  subst s
  have z := (PeakTail.climb ((no_falls 3 y).mp
    (by change falls (2+1) y=0; omega))).2
  have sec : x%27=20 := v.left
  have set := (one_missing p).mp miss
  change 2^3*(walk (2+1) y+1)=3^3*(y+1) at z
  omega

end Collatz.Spread

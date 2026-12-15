import Collatz.SecondTest
import Collatz.SparseRepair

/-!
# Chapter overview

Can the [test for two falls](Chapter45.html) work
after more falls? In a table of $N$ starting rows,
suppose a path with $b$ falls reaches $y$ in $t$
steps of the shortcut (`T`). We want $y$ to beat
every earlier entry and be largest at $t$
(`Multiplier.TableRecord`). We also ask whether
the inverse test (`Multiplier.Predicted`) misses
$y$ by this date. Recall that a fall halves an even
input (`WordGrowth.falls`).

A rival with $a<b$ falls has a better multiplier
at the same time. We will show that it can give up
**strictly less than three dates per saved fall**.
Rivals with $b$ falls need only be tested close to the
end of the table. With explicit size conditions this
is an equivalence. It even gives a list of starting
rows we can reuse for different dates.

This concerns maximum height. To prove a complete
interval of convergence we need information on every
path that could avoid a drop, as in [Chapter 44](Chapter44.html).
A path can be too low to set a height record and
still take a long time to fall below its own start.
-/

/-!
# The price of a fall outside the table

Consider a path from $x<N$ that stays at least $N$
after the first step through step $i$
(`Multiplier.StaysOut`). If it has at least $a$ falls,
$a\le N+1$, then
$
  2^i(T^i x+1)\le 3^{i-a}(x+1+a).
$
The unrestricted [word estimate](Chapter04.html)
has $2^a$ in place of $1+a$. Here we can pay one
unit per fall (`Multiplier.linear_credit`).

To see why, consider the last of the $a$ falls.
Put $z=T^i x$ and $R=2^{i-1}$, $Q=3^{i-a}$.
Induction gives $R(2z+1)\le Q(x+a)$. But $x+a\le
2N\le 2z+1$, so $R\le Q$. Add $R$ on the left and
$Q$ on the right. This pays for the extra unit.
Whenever we already have enough falls, the inequality
$2(Tv+1)\le3(v+1)$ suffices for another step.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {D N x v t i a b y z k L : Nat}

theorem linear_credit (p : StaysOut N t x) (h : x<N) (c : a ≤ falls t x)
    (d : a≤N+1) : 2^t*(walk t x+1)≤3^(t-a)*(x+1+a) := by
  induction t generalizing a with
  | zero =>
    have := split_count 0 x
    simp [show a=0 by omega,walk,orbit]
  | succ t ih =>
    have f := split_count (t+1) x
    rw [InverseTime.last_count] at f
    have := split_count t x
    have g : StaysOut N t x := fun j u l => p j u (by omega)
    have e : walk (t+1) x=T (walk t x) := orbit_succ ..
    by_cases r : a ≤ falls t x
    · have s : 2*(walk (t+1) x+1)≤3*(walk t x+1) := by rw [e,T];split <;> omega
      rw [Nat.pow_succ,Nat.mul_assoc,show t+1-a=t-a+1 by omega,Nat.pow_succ',
        Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ s)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih g r d)
    have o : walk t x%2=0 := by omega
    have w : walk t x=2*walk (t+1) x := by rw [e,T,ite_eq_left o];omega
    cases a with
    | zero => omega
    | succ a =>
      have q := ih g (by omega : a≤falls t x) (by omega)
      rw [w] at q
      have upper : x+1+a ≤ 2*walk (t+1) x+1 := by
        have := p (t+1) (by omega) (by omega)
        omega
      have cut := Nat.le_trans q (Nat.mul_le_mul_left _ upper)
      have bound := Nat.le_of_mul_le_mul_right cut (by omega : 0<2*walk (t+1) x+1)
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(walk (t+1) x+1)=2*walk (t+1) x+1+1 by omega,
        Nat.mul_add,Nat.mul_one,Nat.add_sub_add_right,← Nat.add_assoc (x+1),
        Nat.mul_add (3^_),Nat.mul_one]
      exact Nat.add_le_add q bound

/-!
# How many columns can a rival give up?

Use a comparison value $D\le N$ with
$2^ty\ge3^{t-b}D$. Usually $D=N$. Allowing a smaller
$D$ will let us test a record against more starts.
For $a<b$ compare the ceiling above with this lower
bound on $y$. Three further dates for one less fall
give a factor $3^2/2^3=9/8$. It suffices that
$8(N+b-1)\le9D$ to exclude every rival with
$i+3(b-a)\le t$ (`Multiplier.few_lag`).
A rival with at least $b$ falls loses at every
earlier date if $2(N+b)\le3D$. One extra fall
rules it out even at $t$.
-/

theorem shift_bound (r : b≤i) (l : i≤t)
    (u : 2^i*(z+1)≤3^(i-b)*N) : 2^t*(z+1)≤3^(t-b)*N := by
  induction l with
  | refl => exact u
  | @step s h ih =>
    have qs : b≤s := Nat.le_trans r h
    rw [Nat.pow_succ',Nat.mul_assoc,show s+1-b=s-b+1 by omega,Nat.pow_succ',
      Nat.mul_assoc]
    omega

theorem three_per_fall {A r : Nat} (m : 0<r) (c : 8*A≤9*N) :
    2^(3*r)*A≤3^(2*r)*N := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=0
    · subst r;exact c
    have u := ih (by omega)
    rw [Nat.mul_succ,Nat.mul_succ 2 r,Nat.pow_add,Nat.pow_add 3]
    rw [Nat.mul_comm _ (2^3),Nat.mul_comm _ (3^2),Nat.mul_assoc,Nat.mul_assoc (3^2)]
    omega

theorem few_lag (p : StaysOut N i v) (h : v<N) (c : a=falls i v) (f : a<b)
    (w : D≤N) (d : 8*(N+(b-1))≤9*D) (l : i+3*(b-a)≤t) : 2^t*(walk i v+1)≤3^(t-b)*D := by
  have := split_count i v
  apply shift_bound (by omega : b≤i+3*(b-a)) l
  have e := three_per_fall (by omega : 0<b-a) (by omega : 8*(v+1+a)≤9*D)
  have z := linear_credit p h (Nat.le_of_eq c) (by omega)
  calc
    _ = 2^(3*(b-a))*(2^i*(walk i v+1)) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 2^(3*(b-a))*(3^(i-a)*(v+1+a)) := Nat.mul_le_mul_left _ z
    _ = 3^(i-a)*(2^(3*(b-a))*(v+1+a)) := by ac_rfl
    _ ≤ 3^(i-a)*(3^(2*(b-a))*D) := Nat.mul_le_mul_left _ e
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add,show i-a+2*(b-a)=i+3*(b-a)-b by omega]

theorem more_lag (p : StaysOut N i v) (h : v<N) (c : b≤falls i v) (w : D≤N) (d : 2*(N+b)≤3*D)
    (l : i<t) : 2^t*(walk i v+1)≤3^(t-b)*D := by
  have := split_count i v
  apply shift_bound (by omega : b≤i+1) l
  have e : 2*(v+1+b)≤3*D := by omega
  have z := linear_credit p h c (by omega)
  calc
    _ = 2*(2^i*(walk i v+1)) := by rw [Nat.pow_succ',Nat.mul_assoc]
    _ ≤ 2*(3^(i-b)*(v+1+b)) := Nat.mul_le_mul_left _ z
    _ = 3^(i-b)*(2*(v+1+b)) := by ac_rfl
    _ ≤ 3^(i-b)*(3*D) := Nat.mul_le_mul_left _ e
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_succ,show (i-b).succ=i+1-b by omega]

theorem lower_rate (p : StaysOut N t v) (h : v<N) (c : b<falls t v)
    (w : b≤N) (d : N+(b+1)≤3*D) : 2^t*(walk t v+1)≤3^(t-b)*D := by
  have := split_count t v
  have z := linear_credit p h c (by omega)
  have e : v+1+(b+1)≤3*D := by omega
  have a := Nat.le_trans z (Nat.mul_le_mul_left _ e)
  rwa [← Nat.mul_assoc,← Nat.pow_succ,show (t-(b+1)).succ=t-b by omega] at a

end Collatz.Multiplier

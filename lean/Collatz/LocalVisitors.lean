import Collatz.FallDuration

/-!
# Chapter overview

Fix a positive starting number $x$ and follow it to $y$
in $n$ shortcut steps with $h$ odd inputs. Each of the
following tests asks whether a different visit spoils
ours.

* **Multiplier.** Could anybody reach $y$ by time
  $n$ with a larger multiplier, or with an equal
  multiplier from a smaller start (`Multiplier.Loss`)?
* **Time.** Could a start at most $x$ reach $y$ another
  way by this deadline? Uniqueness is `Multiplier.OwnRow`.
* **Rises.** Could a start at most $x$ reach $y$ another
  way with at most $h$ odd inputs, no matter how late?
  Uniqueness is `Multiplier.OddMinimum`.

[Chapter 25](Chapter25.html) compares the first two
tests after adding a binary period to the start.
[Chapter 26](Chapter26.html) explains why the third
matters for the odd map. What about all three on
the **original row**?

We give an agreement theorem on three ranges. It
includes every start through time 1,024 and every
duration with at most 341 falls. The core proofs
reduce the problem to short tests on nearby starting
values. The last lesson identifies the computations
that use compiled Lean.
-/

/-!
# Where to look for a disagreement

Put $e=n-h$. Suppose a visit from $v$ uses $s$
steps and $a\le h$ rises. As in [Chapter 32](Chapter32.html)
put $P=3^h2^s$ and $Q=3^a2^n$. The visitor has the
lower multiplier when $Q<P$.

A winning word rules out a better multiplier. If
a different visit from $v\le x$ exists, it must have
$Q<P$ and satisfy
$$
               Px+2^s e\le Qv+Pe.
$$
By `Multiplier.lower_visit` this forces $x<v+e$.

Now reverse the question. Could a larger start
$v>x$ beat our word for the first time? This needs
$Q>P$. All proper prefixes win. Therefore before
each fall the multiplier is at least one, so adding
one in the shifted coordinate costs at most one
in input units. The last step can be the losing one
because we use the multiplier **before** the step.
The bound `Multiplier.winner_fall_cost` gives
$$
    Q(v+1)\le2^{s+n}(y+1)\le P(x+1+e).
$$
In particular $v<x+e$. In either direction the two
starting values are less than $e$ rows apart.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth LastSource

variable {x n v s h a M e k N : Nat}

theorem winner_fall_cost (p : ∀ i<n, ¬Loss x i) :
    2^n*(walk n x+1) ≤ 3^oddCount n x*(x+1+falls n x) := by
  induction n with
  | zero => simp [walk,orbit,oddCount,falls]
  | succ n ih =>
    have g := test_bound (p n (Nat.lt_succ_self _))
    have u := ih fun i a => p i (by omega)
    have j := split_count n x
    have k := split_count (n+1) x
    rw [InverseTime.last_count] at k
    rw [Nat.pow_succ,Nat.mul_assoc,show walk (n+1) x=T (walk n x) from orbit_succ ..,
      InverseTime.last_count,Nat.pow_add]
    rcases Nat.mod_two_eq_zero_or_one (walk n x) with f|f <;> rw [f] at k ⊢
    · have z : 2*(T (walk n x)+1)=walk n x+1+1 := by rw [T,ite_eq_left f];omega
      rw [z,Nat.pow_zero,Nat.mul_one,show falls (n+1) x=falls n x+1 by omega,
        ← Nat.add_assoc,Nat.mul_add (2^n),Nat.mul_one,Nat.mul_add (3^_),Nat.mul_one]
      exact Nat.add_le_add u g
    have z : 2*(T (walk n x)+1)=3*(walk n x+1) := by rw [T];split <;> omega
    rw [z,Nat.pow_one,show falls (n+1) x=falls n x by omega,
      Nat.mul_left_comm,Nat.mul_comm (3^_) 3,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ u

theorem larger_visit (p : ∀ i<n, ¬Loss x i) (t : walk s v=walk n x) :
    3^oddCount s v*2^n*(v+1) ≤ 3^oddCount n x*2^s*(x+1+falls n x) := by
  calc
    _ = 2^n*(3^oddCount s v*(v+1)) := by ac_rfl
    _ ≤ 2^n*(2^s*(walk s v+1)) := Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.le_add_right _ _) (shifted_lower ..))
    _ = 2^s*(2^n*(walk n x+1)) := by rw [t];ac_rfl
    _ ≤ 2^s*(3^oddCount n x*(x+1+falls n x)) := Nat.mul_le_mul_left _
      (winner_fall_cost p)
    _ = _ := by ac_rfl

theorem lower_limits {P Q b : Nat} (u : P*x+b*e≤Q*v+P*e)
    (l : Q<P) (c : P≤M*(P-Q)) (p : 0<x) (r : v≤x) (g : 0<b) :
    x<v+e ∧ x<M*e := by
  have a := Nat.mul_le_mul_right v (Nat.le_of_lt l)
  have t := Nat.mul_le_mul_left Q r
  have z : 0<e := by
    have i := Nat.mul_lt_mul_of_pos_right l p
    by_cases f : e=0
    · rw [f,Nat.mul_zero,Nat.mul_zero] at u
      omega
    omega
  have w := Nat.mul_pos g z
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=P)
    rw [Nat.mul_add]
    omega
  have j := Nat.mul_le_mul_right e c
  rw [Nat.mul_comm M,Nat.mul_assoc (_-_) M] at j
  apply Nat.lt_of_mul_lt_mul_left (a:=P-Q)
  apply Nat.lt_of_lt_of_le _ j
  have := Nat.mul_le_mul_right x (Nat.le_of_lt l)
  rw [Nat.sub_mul]
  omega

theorem larger_limits {P Q : Nat} (u : Q*(v+1)≤P*(x+1+e))
    (l : P<Q) (c : P<M*(Q-P)) (r : x<v) :
    v<x+e ∧ x<M*e := by
  have i := Nat.mul_lt_mul_of_pos_right l (Nat.succ_pos v)
  have k : v+1<x+1+e := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le i u)
  have z := Nat.mul_le_mul_left Q (show x+1≤v by omega)
  have a := Nat.mul_le_mul_right e (Nat.le_of_lt c)
  rw [Nat.mul_comm M,Nat.mul_assoc (_-_) M] at a
  have b : 0<Q := by omega
  rw [Nat.mul_add P,Nat.mul_add Q v,Nat.mul_one] at u
  rw [Nat.mul_add,Nat.mul_one] at z
  rw [Nat.mul_add P x,Nat.mul_one] at u
  refine ⟨by omega, Nat.lt_of_mul_lt_mul_left (a:=Q-P) (Nat.lt_of_lt_of_le ?_ a)⟩
  have := Nat.mul_le_mul_right x (Nat.le_of_lt l)
  rw [Nat.sub_mul]
  omega

/-!
# A bound on the first row to test

The two estimates also bound $x$ in terms of $e$
and a ratio of powers. We use an integer $M\ge2$
with the following properties.

* When $2^d<3^k$ we ask for $3^k\le M(3^k-2^d)$
  (`Multiplier.CoversGaps`).
* When $3^k<2^d$ we ask for $3^k<M(2^d-3^k)$
  (`LastSource.GapThrough`).

In the first case we can ignore ratios $P/Q\ge2$.
In both remaining comparisons $k=h-a$ and $d=n-s$
satisfy $d\le k+e$ and $k\le2e+1$. Thus it is enough
to test exponents through $\min(n,3e+1)$. Both kinds
of disagreement now imply $x<Me$.
-/

theorem larger_cover (g : GapThrough N M) (l : min n (3*e+1)≤N)
    (q : a≤h) (r : h+e=n) (j : a≤s) (f : s≤n)
    (u : 3^h*2^s<3^a*2^n) :
    3^h*2^s<M*(3^a*2^n-3^h*2^s) := by
  have i : 3^h*2^s=3^a*2^s*3^(h-a) := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le q]
  have z : 3^a*2^n=3^a*2^s*2^(n-s) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le f]
  rw [i,z] at u ⊢
  have p := Nat.lt_of_mul_lt_mul_left u
  have k : h-a≤2*e+1 := by
    apply Nat.le_of_not_gt
    intro v
    apply Nat.not_le_of_gt p
    refine Nat.le_trans ?_ (rise_surplus _ e (by omega))
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : n-s≤(h-a)+e))
      (Nat.le_mul_of_pos_left _ (by decide))
  have d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2≤3) _) p)
  rw [← Nat.mul_sub,Nat.mul_left_comm M]
  exact Nat.mul_lt_mul_of_pos_left (g _ _ (by omega) (by omega) (by omega) p)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))

/-!
# A common test with two budgets

Consider uniqueness among visitors from $v\le x$ with
**both** $s\le n$ and $a\le h$ (`Multiplier.BothMinimum`).
It passes to every prefix. Any competitor could follow
our remaining path.

For a possible disagreement we have $s<2n$.
On a first loss $s\le n$. In the other direction
we have a winning word, and a visitor from below
must arrive in fewer than $2a$ steps by the
[finite test](Chapter26.html).

Check the two inequalities of `Multiplier.NearCheck`
inside this small rectangle at each prefix. When the
current value has returned to or below $x$, the
empty path already spoils uniqueness. When $x\ge Me$
the power estimates suffice. These three ways to
proceed are combined in `Multiplier.ClearAt`.
-/

def NearCheck (x n : Nat) :=
  ∀ v s, x<v+falls n x → v<x+falls n x → s<2*n → oddCount s v≤oddCount n x →
    walk s v=walk n x →
    (v≤x → 3^oddCount n x*2^s≤3^oddCount s v*2^n) ∧
    (x<v → 3^oddCount s v*2^n≤3^oddCount n x*2^s)

def ClearAt (M x n : Nat) :=
  walk n x≤x ∨ M*falls n x≤x ∨ NearCheck x n

def BothMinimum (x n : Nat) :=
  ∀ v s, v≤x → s≤n → oddCount s v≤oddCount n x → walk s v=walk n x → v=x ∧ s=n

theorem BothMinimum.prefix (b : BothMinimum x n) {i : Nat} (l : i≤n) :
    BothMinimum x i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  intro v s r a g t
  have z := b v (s+j) r (by omega)
    (by rw [oddCount_add,oddCount_add,t];omega)
    (by rw [walk,orbit_add,orbit_add];exact congrArg (orbit T j) t)
  exact ⟨z.1,Nat.add_right_cancel z.2⟩

theorem BothMinimum.higher (b : BothMinimum x n) (a : 0<n) : x<walk n x := by
  apply Nat.lt_of_not_ge
  intro g
  have := (b _ 0 g (Nat.zero_le _) (Nat.zero_le _) rfl).2
  omega

theorem winner_minimum (p : ¬Loss x n) (pos : 0<x)
    (c : CoversGaps N M) (m : 2≤M)
    (l : min n (3*falls n x+1)≤N) (r : ClearAt M x n) : OddMinimum x n := by
  by_cases j : n=0
  · subst n
    exact odd_empty x pos
  intro v s b q t
  apply Classical.byContradiction
  intro d
  have k := visitor_strict p q t b d
  have h := split_count n x
  have u := split_count s v
  have g := fall_cover_at c m l q h (by omega : oddCount s v≤s) k
  have f := lower_limits (lower_visit p q t) k g pos b (Nat.two_pow_pos s)
  rcases r with y|z|w
  · have := odd_finite p pos (by omega) y (s:=0) rfl
    exact Nat.not_lt_zero _ this
  · exact Nat.not_le_of_gt f.2 z
  have a := odd_finite p pos (by omega) b t
  have he := f.1
  exact Nat.not_le_of_gt k ((w v s he (by omega) (by omega) q t).1 b)

theorem no_rival (b : BothMinimum x n) (g : GapThrough N M)
    (l : min n (3*falls n x+1)≤N) (r : ∀ i≤n, ClearAt M x i) :
    ¬Loss x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have f (i : Nat) (p : i<n) : ¬Loss x i := by
      have u := Spacing.monotone (Nat.le_of_lt p) x
      exact ih i p (b.prefix (by omega)) (by omega) (fun j a => r j (by omega))
    rintro ⟨v,s,t,q,u,z⟩
    have h : x<v := by
      apply Nat.lt_of_not_ge
      intro w
      obtain ⟨rfl,rfl⟩ := b v s w t q u
      rw [Wins,Prefer] at z
      omega
    have k := z.resolve_right (by rintro ⟨_,j⟩;omega)
    have a := split_count n x
    have i := split_count s v
    have w := larger_cover g l q a (by omega : oddCount s v≤s) t k
    have d := larger_limits (larger_visit f u) k w h
    have p : 0<n := by
      by_cases c : n=0
      · subst n
        have := (show v=x from by rwa [show s=0 by omega] at u)
        omega
      omega
    rcases r n (Nat.le_refl _) with j|j|j
    · exact Nat.not_le_of_gt (b.higher p) j
    · exact Nat.not_le_of_gt d.2 j
    exact Nat.not_le_of_gt k ((j v s (by omega) d.1 (by omega) q u).2 h)

/-!
# Why the two clocks give the same answer

Uniqueness with both budgets is the weakest of
the three uniqueness tests. Under the preceding
conditions it rules out losing. Otherwise at the
first loss a beating visitor has to start above
$x$, and the local test rules that out.

Conversely, winning implies uniqueness with
the rise budget alone. Every visitor arriving
by time $n$ must also meet that rise budget or
it would beat the winner. Thus uniqueness holds
for the time budget alone as well.

Here `Multiplier.AgreeTests` says that all four
Boolean answers agree, including the case when
all four fail. Uniqueness always allows our own
visit and excludes a second visit even from $x$.
-/

def AgreeTests (x n : Nat) :=
  (¬Loss x n ↔ BothMinimum x n) ∧
  (¬Loss x n ↔ OwnRow x n) ∧
  (¬Loss x n ↔ OddMinimum x n)

theorem tests_at (pos : 0<x) (c : CoversGaps N M) (g : GapThrough N M) (m : 2≤M)
    (l : min n (3*falls n x+1)≤N) (r : ∀ i≤n, ClearAt M x i) : AgreeTests x n := by
  have q (p : ¬Loss x n) := winner_minimum p pos c m l (r n (Nat.le_refl _))
  have b : OddMinimum x n → BothMinimum x n := fun a v s t _ => a v s t
  have f : OwnRow x n → BothMinimum x n := by
    intro a v s t u _ e
    have w := a.2 s u v (Nat.lt_succ_of_le t) e
    exact ⟨Nat.le_antisymm t w.2,w.1⟩
  have d (a : BothMinimum x n) := no_rival a g l r
  refine ⟨⟨fun p => b (q p),d⟩,⟨?_,fun a => d (f a)⟩,⟨q,fun a => d (b a)⟩⟩
  intro p
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro s t v h e
  have l := Nat.le_of_not_gt fun a => p (more_rises (show walk s v=walk n x from e) t a).loss
  have z := q p v s (Nat.le_of_lt_succ h) l e
  exact ⟨z.2,Nat.le_of_eq z.1.symm⟩

theorem closed_after {i : Nat} (pos : 0<x) (a : 0<i) (t : walk i x≤x) (l : i≤n) :
    AgreeTests x n := by
  have u : ¬¬Loss x n := fun p =>
    Nat.not_lt_zero _ (odd_finite (no_loss_prefix p l) pos a t (s:=0) rfl)
  have b : ¬BothMinimum x n := fun p => Nat.not_le_of_gt ((p.prefix l).higher a) t
  have r : ¬OwnRow x n := by
    intro p
    apply b
    intro v s h g _ e
    have w := p.2 s g v (Nat.lt_succ_of_le h) e
    exact ⟨Nat.le_antisymm h w.2,w.1⟩
  have o : ¬OddMinimum x n := fun p => b (fun v s h _ => p v s h)
  exact ⟨iff_of_false u b,iff_of_false u r,iff_of_false u o⟩

end Collatz.Multiplier

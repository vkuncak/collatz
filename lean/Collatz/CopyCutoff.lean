import Collatz.FixedRivals

/-!
# A cutoff for all copies at once

Recall the exact test for a [first appearance](results.html#r-first-wins).
Suppose $x$ has passed the word test through time $n$ and
$x<2^n$. The endpoint of copy $j$ is $T^n(x)+H_n j$, with
$H_n=3^{h_n(x)}$. This copy is first among all $M$ periods
(`Multiplier.FirstCopy`) exactly when
$$
      M B_n\le T^n(x)+H_n j .
$$
The earlier ratio $B_n/H_n$ is eventually $a/b$ on an escaping
path. After multiplying by $b$ and dividing by $H_n$ our
comparison becomes
$$
       M a\le b j+b T^n(x)/H_n.
$$
The last term is eventually smaller than one. Everything
else is integral. So the answer is exactly $M a\le b j$,
with the **same starting date** for every $M$ and $j<M$.
This is `Multiplier.CopyCutoff`. Even when $j/M=a/b$ we
know which way the decision goes.
-/

namespace Collatz.Multiplier

open FirstRows

/-- Test the j-th copy of x among M complete binary periods. -/
def FirstCopy (x n M j : Nat) :=
  First T (M*2^n) n (x+2^n*j)

/-- The same comparison after one date, for every period count. -/
def CopyCutoff (x a b : Nat) :=
  ∃ L, ∀ n, L≤n → x<2^n ∧ ∀ M j, j<M → (FirstCopy x n M j ↔ M*a≤b*j)

theorem grid_round {H D B y a M j : Nat} (q : 0<D)
    (u : D*y<H) (e : D*B=a*H) :
    M*B≤y+H*j ↔ M*a≤D*j := by
  have r : D*(M*B)=H*(M*a) := by
    calc
      _ = M*(D*B) := by ac_rfl
      _ = _ := by rw [e];ac_rfl
  have t : D*(y+H*j)=D*y+H*(D*j) := by rw [Nat.mul_add];ac_rfl
  constructor
  · intro f
    have l := Nat.mul_le_mul_left D f
    rw [r,t] at l
    apply Nat.le_of_not_gt
    intro g
    have w := Nat.mul_le_mul_left H (show D*j+1≤M*a from g)
    rw [Nat.mul_succ] at w
    omega
  intro g
  apply Nat.le_of_mul_le_mul_left _ q
  rw [r,t]
  exact Nat.le_trans (Nat.mul_le_mul_left H g) (Nat.le_add_left _ _)

/-!
## What if the trajectory is bounded?

For a positive $x$ there are just two cases. If the word
test never rejects $x$ (`Multiplier.AlwaysWins`), [Chapter 19](results.html#r-prefix-bounded)
forces escape. Hence we can use the constant ratio. Since this
path wins, the best strictly earlier multiplier is smaller,
and $a/b<1$.

If $x$ loses even once, all later words lose, including every
lift by a whole period. Take $a=b=1$. No $j<M$ reaches this
cutoff. This case can include escaping starts too. A single
losing comparison says little about the fate of an orbit.
-/

def AlwaysWins (x : Nat) := ∀ n, ¬Loss x n

variable {x a b : Nat}

theorem AlwaysWins.escapes (w : AlwaysWins x) (p : 0<x) : Escapes T x :=
  above_one_escape p (fun n => test_bound (w n))

theorem cutoff_at_winner (p : 0<x) (w : AlwaysWins x) :
    ∃ m, 0<m ∧ previous m (walk m x)<3^oddCount m x ∧
      CopyCutoff x (previous m (walk m x)) (3^oddCount m x) := by
  have h := w.escapes p
  obtain ⟨m,r,e⟩ := stable_ratio h
  obtain ⟨k,u⟩ := tiny_endpoint h (3^oddCount m x)
  refine ⟨m,r,previous_lt (w m),m+k+x,fun n l => ?_⟩
  have f : x<2^n := Nat.lt_of_le_of_lt (by omega : x≤n) Nat.lt_two_pow_self
  refine ⟨f,fun M j z => ?_⟩
  rw [FirstCopy,earlier_grid (w n) f z]
  exact grid_round (Nat.pow_pos (by decide : 0<3))
    (u n (by omega)) (e n (by omega))

theorem lost_copy {k n M j : Nat} (h : Loss x k) (l : k≤n) : ¬FirstCopy x n M j := by
  intro a
  exact first_wins a ((loss_shift ..).mpr (by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    exact h.persist d))

theorem cutoff_at_loss {k : Nat} (h : Loss x k) : CopyCutoff x 1 1 := by
  refine ⟨k+x,fun n l => ⟨Nat.lt_of_le_of_lt (by omega : x≤n)
    Nat.lt_two_pow_self,fun M j z => ?_⟩⟩
  rw [Nat.mul_one,Nat.one_mul]
  exact iff_of_false (lost_copy h (by omega)) (Nat.not_le_of_gt z)

/-!
## The range of the cutoff

Dropping the first step leaves the path from $T(x)$.
The multiplier removed is at most $3/2$. So the earlier
ratio is at least $2/3$. The denominator of the constant
ratio can be chosen to be $3^h$, using the rise count $h$
at the time when the ratio becomes constant. This time
can depend on $x$.
-/

theorem previous_lower (x : Nat) {m : Nat} (h : 0<m) :
    2*3^oddCount m x ≤ 3*previous m (walk m x) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤m from h)
  have e : walk d (walk 1 x)=walk (1+d) x := (orbit_add ..).symm
  have r := before_bound (show d<1+d by omega) e
  have z : 3^oddCount 1 x≤3 := by
    change 3^oddCount 1 x≤3^1
    apply Nat.pow_le_pow_right (by decide)
    simp [oddCount]
    omega
  rw [oddCount_add,Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  calc
    _ ≤ 2^d*(2*(3*3^oddCount d (walk 1 x))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z))
    _ = 3*((2^1*2^d)*3^oddCount d (walk 1 x)) := by rw [Nat.pow_one];ac_rfl
    _ ≤ 3*(2^d*previous (1+d) (walk (1+d) x)) := Nat.mul_le_mul_left _ (by
      rw [Nat.pow_add] at r;exact r)
    _ = _ := by ac_rfl

theorem copy_cutoff (p : 0<x) :
    ∃ a h, 2*3^h≤3*a ∧ a≤3^h ∧ (a<3^h ↔ AlwaysWins x) ∧ CopyCutoff x a (3^h) := by
  by_cases f : AlwaysWins x
  · obtain ⟨m,r,l,b⟩ := cutoff_at_winner p f
    exact ⟨_,_,previous_lower x r,Nat.le_of_lt l,iff_of_true l f,b⟩
  have e : ∃ k, Loss x k := Classical.byContradiction fun t => f fun i k => t ⟨i,k⟩
  obtain ⟨k,h⟩ := e
  exact ⟨1,0,by decide,by decide,iff_of_false (by decide) f,cutoff_at_loss h⟩

theorem CopyCutoff.persists {M j : Nat} (q : CopyCutoff x a b)
    (l : j<M) (h : M*a≤b*j) :
    ∃ k, ∀ n, k≤n → FirstCopy x n M j := by
  obtain ⟨k,f⟩ := q
  exact ⟨k,fun n u => ((f n u).2 M j l).mpr h⟩

/-!
## A fixed number of periods suffices

For $a<b$ take $M=b$ and $j=b-1$. Then $j/M\ge a/b$.
In particular, every escaping component has a fixed positive
representative $x$ and a **fixed** $M$ whose last copies
are first at every sufficiently late time. Conversely if
the last copies keep winning those races, the representative's
own prefixes always pass the word test, so it escapes.

Quantifiers matter. The starting points of the races are
$x+(M-1)2^n$, which grow with $n$. The $x$ itself is
fixed. We have no universal bound for $M$.
-/

theorem fixed_last_copy (p : 0<x) :
    AlwaysWins x ↔ ∃ M, 0<M ∧ ∃ k, ∀ n, k≤n → FirstCopy x n M (M-1) := by
  constructor
  · intro w
    obtain ⟨a,h,_,_,u,b⟩ := copy_cutoff p
    have l := u.mpr w
    refine ⟨3^h,Nat.pow_pos (by decide),b.persists (by omega : 3^h-1<3^h) ?_⟩
    exact Nat.mul_le_mul_left _ (by omega)
  rintro ⟨M,_,k,b⟩ n f
  exact lost_copy f (Nat.le_add_right n k) (b _ (Nat.le_add_left k n))

theorem bounded_fixed_copies :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
      ∀ x, 0<x → ∀ M, 0<M → ∃ k, ∀ n, k≤n → ¬FirstCopy x n M (M-1) := by
  rw [word_criterion]
  constructor
  · intro h x p M _
    obtain ⟨k,f⟩ := h x p
    exact ⟨k,fun n l => lost_copy ((rejected_iff_loss ..).mp f) l⟩
  intro h x p
  apply Classical.byContradiction
  intro t
  have a : AlwaysWins x := fun n f => t ⟨n,(rejected_iff_loss ..).mpr f⟩
  obtain ⟨M,q,k,b⟩ := (fixed_last_copy p).mp a
  obtain ⟨j,c⟩ := h x p M q
  exact c (k+j) (by omega) (b (k+j) (by omega))

theorem fixed_component (z : Nat) :
    Escapes T z ↔ ∃ x, Meet T z x ∧ 0<x ∧
      ∃ M, 0<M ∧ ∃ k, ∀ n, k≤n → FirstCopy x n M (M-1) := by
  rw [word_component]
  constructor
  · rintro ⟨x,e,p,w⟩
    exact ⟨x,e,p,(fixed_last_copy p).mp (fun i a => w i ((rejected_iff_loss ..).mpr a))⟩
  rintro ⟨x,e,p,h⟩
  exact ⟨x,e,p,fun n f => (fixed_last_copy p).mpr h n ((rejected_iff_loss ..).mp f)⟩

/-!
## Is the rational number unique?

Yes. The number $a/b$ itself is an allowed test fraction
when $a<b$. Comparing the two rules at that fraction gives
one inequality. Swap the rules for the other one. The endpoint
one requires only that neither fraction exceed one.
-/

theorem cut_compare {u v : Nat} (c : CopyCutoff x a b) (d : CopyCutoff x u v)
    (l : a≤b) (r : u≤v) : b*u≤v*a := by
  by_cases h : a=b
  · subst b
    rw [Nat.mul_comm v]
    exact Nat.mul_le_mul_left a r
  have t : a<b := by omega
  obtain ⟨i,p⟩ := c
  obtain ⟨j,q⟩ := d
  exact ((q (i+j) (by omega)).2 b a t).mp
    (((p (i+j) (by omega)).2 b a t).mpr (Nat.le_refl _))

theorem CopyCutoff.unique {u v : Nat} (c : CopyCutoff x a b) (d : CopyCutoff x u v)
    (l : a≤b) (r : u≤v) : b*u=v*a :=
  Nat.le_antisymm (cut_compare c d l r) (cut_compare d c r l)

end Collatz.Multiplier

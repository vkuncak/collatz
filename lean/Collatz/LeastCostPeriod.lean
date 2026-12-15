import Collatz.CutoffPeriod

/-!
# Why a new cost can require an entire binary period

Pick a number $b$ of extra rows. Let $n$ be the
first horizon at which **arbitrarily large** tables
need more than $b$ extra rows (`Multiplier.FirstExcess`).

**Theorem.** The yes or no answer to
$$
                         Q_n(N)>b
$$
has least eventual period **exactly** $2^n$ as a
function of the cutoff $N$. So does the full cost.

Here is the idea. Find a large enough cutoff $x$ at
which $b$ extra rows suffice, yet at $x+1$ they do
not. Such transitions occur arbitrarily far out
since the original table needs no extra rows at
powers of two. The new failure must come from the
very last cell, on row $x$ at time $n$.

This forces an odd input on the last step. Indeed,
any prediction of the previous height can be extended
by a halving without increasing its normalized cost.
-/

namespace Collatz.Multiplier

open FirstRows

variable {t n x b p m : Nat}

def OftenOver (n b : Nat) := ∀ B, ∃ N, B≤N ∧ b<extraRows N n

def FirstExcess (n b : Nat) := OftenOver n b ∧ ∀ i, i<n → ¬OftenOver i b

def LevelPeriod (n b p : Nat) :=
  ∃ L, ∀ N, L≤N → (b<extraRows (N+p) n ↔ b<extraRows N n)

theorem predicted_half (a : Predicted m t x) (e : x%2=0) : Predicted m (t+1) (T x) := by
  have f : 2*T x=x := by unfold T;split <;> omega
  have u : profile t x≤profile (t+1) (T x) := by
    rw [profile,f]
    exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  rw [Predicted,Nat.pow_succ,Nat.mul_assoc,f]
  exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ u)

theorem cost_boundary (a : extraRows x (t+1)≤b) (c : extraRows (x+1) t≤b)
    (d : b<extraRows (x+1) (t+1)) : walk t x%2=1 := by
  apply Classical.byContradiction
  intro g
  apply Nat.not_le_of_gt d
  apply extra_cells.mpr
  intro v l i r
  by_cases j : i≤t
  · exact extra_cells.mp c v l i j
  by_cases h : v<x
  · exact Nat.lt_of_lt_of_le (extra_cells.mp a v h i r) (by omega)
  have u := predicted_start.mpr (extra_cells.mp c x (Nat.lt_succ_self _) t (Nat.le_refl _))
  rw [show v=x by omega,show i=t+1 by omega,
    show walk (t+1) x=T (walk t x) from orbit_succ ..]
  exact predicted_start.mp (predicted_half u (by omega))

theorem OftenOver.transition (g : OftenOver n b) (A : Nat) :
    ∃ x, A≤x ∧ extraRows x n≤b ∧ b<extraRows (x+1) n := by
  let k := n+A
  have u : A≤2^k := Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))
  obtain ⟨N,⟨l,p⟩,f⟩ := least_nat
    (P:=fun N => 2^k≤N ∧ b<extraRows N n) (g (2^k))
  have v : 2^k<N := Nat.lt_of_le_of_ne l fun e => by
    rw [← e,extra_full (show n≤k from Nat.le_add_right ..)] at p
    omega
  refine ⟨N-1,by omega,Nat.le_of_not_gt (fun h => ?_),by rwa [Nat.sub_add_cancel (by omega)]⟩
  have := f (N-1) ⟨by omega,h⟩
  omega

/-!
# Flip exactly the last parity

Write $n=t+1$. Shifting $x$ by $2^t$ times an odd
number keeps the first $t$ parities and flips the
next one (`walk_lift`). The transition we just
found cannot repeat under such a shift.

If a proposed period $p$ is not divisible by $2^n$,
keep doubling it until it is $2^t$ times an odd
number. Any multiple of an eventual period is itself
an eventual period. We have a contradiction.
-/

theorem odd_multiple (t p : Nat) :
    2^(t+1) ∣ p ∨ ∃ r u, u%2=1 ∧ p*r=2^t*u := by
  induction t generalizing p with
  | zero =>
    by_cases h : p%2=0
    · exact .inl (Nat.dvd_of_mod_eq_zero h)
    exact .inr ⟨1,p,by omega,by simp⟩
  | succ t ih =>
    by_cases h : p%2=0
    · obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero h
      rcases ih v with a|⟨r,u,w,e⟩
      · rw [Nat.pow_succ']
        exact .inl (Nat.mul_dvd_mul_left _ a)
      exact .inr ⟨r,u,w,by rw [Nat.mul_assoc,e,← Nat.mul_assoc,Nat.pow_succ']⟩
    exact .inr ⟨2^(t+1),p,by omega,Nat.mul_comm ..⟩

theorem flip_final_input (u : m%2=1) (d : walk t x%2=1) :
    walk t (x+2^t*m)%2=0 := by
  rw [(walk_lift t x m).1,Nat.add_mod,d,Nat.mul_mod,u,Nat.pow_mod,
    show 3%2=1 from rfl,Nat.one_pow]

theorem LevelPeriod.multiple (g : LevelPeriod n b p) (r : Nat) :
    LevelPeriod n b (p*r) := by
  obtain ⟨L,h⟩ := g
  refine ⟨L,fun N l => ?_⟩
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega)]
    exact ih

theorem FirstExcess.rigid (f : FirstExcess (t+1) b)
    (g : LevelPeriod (t+1) b p) : 2^(t+1) ∣ p := by
  rcases odd_multiple t p with a|⟨r,u,w,e⟩
  · exact a
  obtain ⟨L,h⟩ := g.multiple r
  obtain ⟨B,v⟩ := Classical.not_forall.mp (f.2 t (Nat.lt_succ_self _))
  have old (N) (l : B≤N) : extraRows N t≤b := Nat.le_of_not_gt fun c => v ⟨N,l,c⟩
  obtain ⟨x,c,z,s⟩ := f.1.transition (L+B)
  have d := cost_boundary z (old _ (by omega)) s
  have a : extraRows (x+p*r) (t+1)≤b :=
    Nat.le_of_not_gt fun m => Nat.not_lt_of_ge z ((h x (by omega)).mp m)
  have j := (h (x+1) (by omega)).mpr s
  rw [Nat.add_right_comm x] at j
  have y := cost_boundary a (old _ (by omega)) j
  rw [e,flip_final_input w d] at y
  contradiction

theorem level_period (n b : Nat) : LevelPeriod n b (2^n) :=
  ⟨3^n,fun _ l => by rw [late_period l]⟩

theorem FirstExcess.least (f : FirstExcess n b) :
    LevelPeriod n b (2^n) ∧ ∀ p, LevelPeriod n b p → 2^n ∣ p := by
  refine ⟨level_period ..,?_⟩
  cases n with
  | zero => exact fun _ _ => Nat.one_dvd _
  | succ n => exact fun _ g => f.rigid g

/-!
# A single new date costs at most one row

An odd step also has a simple allowance. If $y$ was
predicted at size $N$, the same witness for $y$ may
be taken with multiplier at least one, since the
empty path is available. Making an odd step adds at
most $1/3$ to its normalized cost. Thus size $N+1$
covers $T(y)$ (`Multiplier.predicted_next`).

It follows that $Q_{n+1}(N)\le Q_n(N)+1$. The first
horizons at which arbitrarily large tables need one,
two, three and more extra rows must all be distinct,
as far as this sequence exists.
-/

theorem predicted_next (a : Predicted m t x) : Predicted (m+1) (t+1) (T x) := by
  rcases (preimages x (T x)).mp rfl with e|⟨p,q⟩
  · apply predicted_start.mpr
    have u := predicted_start.mp (predicted_half a (by omega))
    omega
  have f : 3*profile t x≤profile (t+1) (T x) := by
    rw [profile,ite_eq_left p,← q]
    exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have e : 2*T x=3*x+1 := by unfold prior at q;omega
  unfold Predicted at a ⊢
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (m+1) f)
  rw [Nat.pow_succ,Nat.mul_assoc,e,Nat.mul_add,Nat.mul_one,
      Nat.succ_mul m,Nat.mul_left_comm (2^t),Nat.mul_left_comm m]
  have := (profile_bounds t x).1
  omega

theorem extra_step (N n : Nat) : extraRows N (n+1)≤extraRows N n+1 := by
  apply extra_cells.mpr
  intro x l i u
  by_cases h : i≤n
  · have := extra_le l h
    omega
  have a := predicted_next (predicted_start.mpr (extra_le l (Nat.le_refl n)))
  rw [show i=n+1 by omega,show walk (n+1) x=T (walk n x) from orbit_succ ..]
  rw [Nat.add_assoc N] at a
  exact predicted_start.mp a

theorem OftenOver.prev (h : OftenOver (n+1) (b+1)) : OftenOver n b := by
  intro B
  obtain ⟨N,u,w⟩ := h B
  have := extra_step N n
  exact ⟨N,u,by omega⟩

theorem FirstExcess.smaller {d k : Nat} (u : FirstExcess k d)
    (v : FirstExcess n (b+1)) (g : d≤b) : k<n := by
  cases n with
  | zero =>
    obtain ⟨N,_,l⟩ := v.1 0
    have := extra_quarter N 0
    omega
  | succ n =>
    apply Nat.lt_succ_of_le
    apply Nat.le_of_not_gt
    intro e
    apply u.2 n e
    intro B
    obtain ⟨N,l,p⟩ := v.1.prev B
    exact ⟨_,l,by omega⟩

end Collatz.Multiplier

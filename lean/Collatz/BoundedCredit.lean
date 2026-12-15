import Collatz.RowMargin

/-!
# Chapter overview

What lower bound can we prove for the largest error in
estimating the least start? Through time 8,192 we have
[an exact answer](Chapter28.html). For arbitrary times
the [upper rate](Chapter29.html) is $1/(6\ln3)$. We do
not yet know if the order of steps used in those finite
examples works indefinitely.

We can ask for less. Can we get **any** positive
fraction of the deadline as an error, however small?
We will use a family of parity words, with a different
ordinary starting value allowed at each deadline.
[Chapter 30](Chapter30.html) tells us why sizes matter.

This chapter separates the argument into two parts.
Lean proves that a uniform bound (`Multiplier.CreditCap`)
on the multipliers of winning prefixes (`Multiplier.Live`)
suffices. It also checks the arithmetic
used to compare two paths. The existence argument
uses probability and is marked **[NoLean]**. It
concerns infinite binary sequences. Its witnesses
cannot be the parity sequences of fixed natural
numbers.
-/

/-!
# Keep every prefix below a fixed multiplier

Let $w$ be a word of length $n$ with $h$ rises.
We want it to win the [multiplier comparison](Chapter19.html)
(`Multiplier.Live`). In particular every prefix multiplier
$M_i=3^{h_i}/2^i$ is at least one. We also ask that
all these numbers stay below or equal to one fixed
integer $K$ (`Multiplier.CreditCap`).

Recall the coordinate $4x+1$. At each step add one,
then multiply by $3/2$ or $1/2$. Dividing the final
coordinate by the full multiplier gives one term
$1/M_i$ for each input time $i<n$. If $K$ works,
each term is at least $1/K$. In the old coordinate
the correction $A=C(w)/3^h$ therefore satisfies
$$
 4A=1-1/M_n+\sum_{i<n}1/M_i\ge n/K.
$$
The integer proof carries a numerator $Q$ for the
multiplier on entry, starting at one. Further
multiplication by $3/2$ replaces $Q$ by $3Q$
and the allowance $K$ by $2K$.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n x y K Q : Nat} {w : Word}

def CreditCap (K : Nat) (w : Word) :=
  ∀ p u : Word, w=p++u → 3^ones p≤K*2^p.length

theorem scaled_credit (w : Word) (Q K : Nat)
    (a : ∀ p u : Word, w=p++u → Q*3^ones p≤K*2^p.length) :
    Q*w.length*3^ones w≤K*wholeCost w := by
  induction w generalizing Q K with
  | nil => simp [wholeCost]
  | cons b w ih =>
    have e : Q≤K := by simpa [ones] using a [] (b::w) rfl
    have t := ih (Q*3^ones [b]) (K*2) (by
      rintro p u rfl
      have v := a ([b]++p) u rfl
      rw [ones_append,Nat.pow_add,List.length_append,show [b].length=1 from rfl,
        Nat.pow_add,Nat.pow_one] at v
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact v)
    have h : 3^ones (b::w)=3^ones [b]*3^ones w := by
      rw [← Nat.pow_add,← ones_append]
      rfl
    rw [wholeCost,List.length_cons,Nat.mul_succ,Nat.add_mul,Nat.mul_add,
      Nat.add_comm (Q*w.length*_) _,← Nat.mul_assoc K 2]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ e) (Nat.le_trans ?_ t)
    rw [h]
    exact Nat.le_of_eq (by ac_rfl)

theorem credit_tag (a : Live w) (b : CreditCap K w) :
    w.length < 4*K*(tag w+1) := by
  have p : 0<K := by
    have e := b [] w rfl
    change 1≤K
    simpa [ones] using e
  have q := scaled_credit w 1 K (by simpa [CreditCap] using b)
  rw [Nat.one_mul] at q
  have f : wholeCost w≤4*C w := by
    have := a.bound
    have := whole_eq w
    omega
  have g : C w<(tag w+1)*3^ones w :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<3))).mp (Nat.lt_succ_self _)
  apply Nat.lt_of_mul_lt_mul_right (a:=3^ones w)
  refine Nat.lt_of_le_of_lt (Nat.le_trans q (Nat.mul_le_mul_left _ f)) ?_
  rw [show K*(4*C w)=4*K*C w by ac_rfl,Nat.mul_assoc (4*K)]
  exact Nat.mul_lt_mul_of_pos_left g (by omega)

/-!
# A lower bound at every deadline

A winning word produces an actual error equal to its
tag $\lfloor A\rfloor$ on arbitrarily large copies
([Chapter 27](Chapter27.html)). A single $K$ valid at
every length would therefore give
$$
  \lfloor n/(4K)\rfloor \le F_n\le n/4,
$$
where $F_n$ (`Multiplier.worstError`) is the largest
error over all targets reached by time $n$.
The [upper rate](results.html#r-error-slope) improves
the right side asymptotically.

Read the next hypothesis carefully. The same $K$
has to work for **all** $n$. We may choose the
parity word and its starting number separately for
each $n$. Even the stronger option of a compatible
infinite sequence of words would still allow the
starting number to change.
-/

def BoundedWinners (K : Nat) :=
  ∀ n, ∃ w : Word, w.length=n ∧ Live w ∧ CreditCap K w

theorem cap_lower (a : Live w) (b : CreditCap K w) (B : Nat) :
    ∃ y, B<y ∧ w.length < 4*K*(excess w.length y+1) ∧
      AtProfile w.length y (leastInput w.length y) w.length := by
  obtain ⟨z,h,u,l⟩ := late_error a B
  exact ⟨z,h,u.symm ▸ credit_tag a b,l⟩

theorem linear_errors (p : BoundedWinners K) (n B : Nat) :
    ∃ y, B<y ∧ n < 4*K*(excess n y+1) ∧ AtProfile n y (leastInput n y) n := by
  obtain ⟨w,rfl,l,a⟩ := p n
  exact cap_lower l a B

theorem linear_worst (p : BoundedWinners K) (n : Nat) :
    n/(4*K) ≤ worstError n ∧ 4*worstError n≤n := by
  obtain ⟨y,_,h,_⟩ := linear_errors p n 0
  have q : 0<4*K := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le n) h)
  rw [Nat.mul_comm] at h
  exact ⟨Nat.le_trans (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul q).mpr h))
    ((worst_spec n).2.1 y), worst_upper n⟩

/-!
# Why this cannot describe a single integer

Suppose a fixed $x$ realizes a winning word of length
$n$ under the cap $K$. Then our estimate at its endpoint
is $x+\lfloor A\rfloor$. But
[the bound for a fixed row](results.html#r-worst-row)
limits the estimate by `Multiplier.fixedCap` applied to
$x$, independent of time. So there is an explicit limit
to $n$ at each $x,K$. We can have a different finite
representative for every prefix without a common
representative among the natural numbers.
-/

theorem capped_length (r : Line w x y) (a : Live w) (b : CreditCap K w) :
    w.length < 4*K*(fixedCap x-x+1) := by
  have h := cap_prediction (Nat.le_refl w.length) (show walk w.length x=y from r.orbit_eq)
  rw [estimate_tag r (passes_of_survives ((live_iff r).mp a))] at h
  exact Nat.lt_of_lt_of_le (credit_tag a b) (Nat.mul_le_mul_left _ (by omega))

theorem no_fixed_input (x K : Nat) :
    ¬∀ n, ∃ w : Word, w.length=n ∧ Live w ∧ CreditCap K w ∧ Line w x (walk n x) := by
  intro p
  obtain ⟨w,h,l,a,b⟩ := p (4*K*(fixedCap x-x+1))
  have := capped_length b l a
  omega

end Collatz.Multiplier

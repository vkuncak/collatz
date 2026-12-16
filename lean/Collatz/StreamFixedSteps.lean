import Collatz.StreamCutSize

/-!
# Chapter overview

The integers at 1 at time $n$ return there at $n+2$. Thus
two increasing sequences of languages are hiding inside the
exact-time experiment. They have limits of their own, the
starts that reach 1 at an even time and the starts that do
so at an odd time (`Basin.Phase`).

We will show that **neither of these two languages is
regular**, without any assumption about convergence.
Their union might still have a two-state machine.
Remembering even one bit of timing really matters.

We prove something more general. If a regular binary
question $S$ satisfies $S(T^m x)=S(x)$ for any fixed
$m>0$ (`Basin.Stride`), it is constant on positive
integers. This extends the [result for a single
step](Chapter80.html).
-/

/-!
# Taking whole blocks of steps

Look only at depths divisible by $m$. Each unit column
modulo $3^h$ can be realized at any depth from $4h$ on,
so the restriction to block boundaries loses none of them.
Thus we still get both kernels of $g(q)=S(3q+1)$ from the
binary kernel of $S$.

There is a second useful consequence of fixing a block.
Starts with the **same immediate successor** have the same
answer, since they also have the same successor after the
whole block. In particular $S(y)=S(3y+1)$ for odd $y$.
-/

namespace Collatz.Basin

structure Stride (S : Question) (m : Nat) : Prop where
  positive : 0<m
  step : ∀ x, S (walk m x) ↔ S x

variable {S : Question} {m h c x y : Nat} {fs : List Question}

theorem Stride.repeat (a : Stride S m) (i x : Nat) :
    S (walk (i*m) x) ↔ S x := by
  induction i with
  | zero => simp [walk,orbit]
  | succ i ih =>
    rw [Nat.succ_mul,show walk (i*m+m) x=walk m (walk (i*m) x) from orbit_add ..,a.step,ih]

theorem Stride.merge (a : Stride S m) (p : T x=T y) : S x ↔ S y := by
  rw [← a.step x,← a.step y]
  have k := a.positive
  rw [show m=(m-1)+1 by omega,walk,orbit,orbit,p]

theorem Stride.odd (a : Stride S m) (p : x%2≠0) : S x ↔ S (3*x+1) := by
  apply a.merge
  unfold T
  split <;> split <;> omega

theorem Stride.column (a : Stride S m) (v : Column h c) :
    Appears S (sectionAt S 3 h c) := by
  obtain ⟨x,fit,e⟩ := all_columns v (Nat.le_mul_of_pos_right _ a.positive)
  refine ⟨4*h*m,x,fit,?_⟩
  funext q
  exact propext ((a.repeat (4*h) (x+2^(4*h*m)*q)).symm.trans (by rw [(e q).1];rfl))

theorem Stride.both (a : Stride S m) (k : Stores 2 S fs) :
    Stores 2 (third S) fs ∧ Stores 3 (third S) fs := by
  have g : Appears S (third S) := a.column (.inr ⟨by decide,by decide,by decide⟩)
  constructor
  · exact fun d x fit => k.member (g.trans ⟨d,x,fit,rfl⟩)
  · intro d x fit
    apply k.member
    have v : Column (d+1) (1+3*x) := .inr ⟨by omega,by rw [Nat.pow_succ'];omega,by omega⟩
    have eq : sectionAt (third S) 3 d x=sectionAt S 3 (d+1) (1+3*x) := by
      funext q
      change S (1+3*(x+3^d*q))=S (1+3*x+3^(d+1)*q)
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]
    rw [eq]
    exact a.column v

end Collatz.Basin

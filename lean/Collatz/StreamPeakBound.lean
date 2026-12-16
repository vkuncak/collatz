import Collatz.StreamRestart

/-!
# Every later record needs a surviving prefix

A **fresh record** at $t$ means $M(k,t)>M(k,s)$ for every
$s<t$ (`BandRecord.Fresh`). By [Chapter 3](Chapter03.html),
a winning path stays at least $2^k$ from the first step
through $t$ (`BandRecord.outside`). Otherwise it could reenter
the original band and somebody would attain the height sooner.

Suppose we have tested the small starts $3r<L$ as above. For a
record at $t>k$ the winning start has **no** contraction through
$\min(t,L)$. Otherwise at its first contraction it would be
slightly above the band. Either its return is already visible,
contradicting the fresh record, or the walk ends during the brief
wait when it cannot beat the height at time $k$.

We do not need to assume that the first coefficient contraction
is an actual drop.
-/

namespace Collatz.Overshoot

open WordGrowth Coverage BandRecord WordComparison

variable {x i k L J u t : Nat}

theorem alive (hk : 0<k) (late : k<t) (record : Fresh k t)
    (size : bits k x) (win : walk t x=M k t)
    (short : J<k) (room : L+J≤3*2^(k-J)) (small : Small L J) :
    ¬Contracts (min t L) x := by
  intro bad
  obtain ⟨a,le,hit⟩ := first bad
  obtain ⟨early,l⟩ := Nat.le_min.mp le
  have high := outside hk record size win
  obtain ⟨s,p,q,low⟩ := below size.2 l hit (restart (Nat.le_of_lt short) room small)
  have len : t<s := Nat.lt_of_not_ge (fun z => Nat.not_lt_of_ge (high s p z) low)
  have start : walk a x<2*2^k := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le k J)
    have := hit.price
    have := size.2
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le early
  have low' := brief (u:=d) start (by omega)
  rw [show walk d (walk a x)=walk (a+d) x from (orbit_add _ _ _ _).symm,win] at low'
  have best := before_cut hk (Nat.le_refl k)
  simp only [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at best
  have := record k late
  omega

/-!
# Certifying an all-time peak with two finite tests

Write $R(k,u)=\max_{t\le u} M(k,t)$ (`WordComparison.runningMax`).
Suppose every $k$-bit start has a coefficient contraction by
$L>k$. If the small-start test also succeeds with the indicated
room, the all-time maximum is exactly $R(k,L-1)$. There is no
need to include the time spent on the smaller test in the peak
deadline. Each test just asks whether a word survives.

A late record therefore gives a useful alternative. Either a
$k$-bit word survives for a long time or a word of at most
about $\log_2 L$ bits does. The latter is an obstruction on a
different scale.
-/

def Band (k L : Nat) := ∀ x, bits k x → Contracts L x

def Final (k d : Nat) := ∀ u, d≤u → runningMax k u=runningMax k d

theorem final (hk : 0<k) (delay : k<L) (short : J<k)
    (room : L+J≤3*2^(k-J)) (small : Small L J) (all : Band k L) :
    Final k (L-1) := by
  intro u after
  apply Nat.le_antisymm _ (running_mono hk after)
  obtain ⟨t,x,_,rec',size,win,e⟩ := record_spec hk u
  have early : t<L := by
    apply Nat.lt_of_not_ge
    intro late
    have live := alive hk (by omega) rec' size win short room small
    rw [Nat.min_eq_right late] at live
    exact live (all _ size)
  rw [← e]
  exact (running_spec hk _).2 t (by omega)

theorem obstruction (hk : 0<k) (delay : k<L) (short : J<k)
    (room : L+J≤3*2^(k-J)) (later : runningMax k (L-1)<runningMax k u) :
    (∃ x, bits k x ∧ ¬Contracts L x) ∨ (∃ r, 3*r<L ∧ ¬Contracts J r) := by
  apply Classical.byContradiction
  intro no
  have small : Small L J := fun r fit => Classical.byContradiction
    (fun fail => no (Or.inr ⟨r,fit,fail⟩))
  have all : Band k L := fun x size => Classical.byContradiction
    (fun fail => no (Or.inl ⟨x,size,fail⟩))
  have late : L-1≤u := Nat.le_of_not_gt fun h =>
    Nat.not_lt_of_ge (running_mono hk (Nat.le_of_lt h)) later
  exact Nat.ne_of_lt later (final hk delay short room small all _ late).symm

end Collatz.Overshoot

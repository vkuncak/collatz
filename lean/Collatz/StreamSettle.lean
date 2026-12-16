import Collatz.StreamBandExit

/-!
# A conditional polynomial bound on time to repetition

Suppose again that the coefficient deadline is $L=Ck$ for
numbers with at most $k$ bits. For this section use the gap
certificate with $D=L^{14}+1$. Then $2DL$ grows polynomially
in $k$, so $2DL\le 2^{k-1}$ holds for all sufficiently large
$k$. Going down by one bit takes at most
$2(L^{14}+2)L$ steps. The starting band has at most $k$
levels to descend.

We conclude that the time to a fixed finite set is $O(k^{16})$.
Under our time hypothesis every member of this set eventually
repeats. We can add a constant to bound the time to a repeated
state for all starts. This also leaves only finitely many possible
cycles. If a check of the finite set establishes convergence,
we get a bound for reaching 1.

**Hypotheses.** Lean below takes the eventual gap and size
conditions explicitly. The [Mathlib proof](https://github.com/vkuncak/collatz/blob/main/lean-mathlib/CollatzAnalysis/StreamSettle.lean)
derives them from the external two-logarithm inequality
`RhinTwo` and elementary limits. Neither part proves the
coefficient deadline.
-/

namespace Collatz.Overshoot

open WordGrowth LastSource Coverage

def cost (C k : Nat) := 2*((C*k)^14+2)*(C*k)

def Sufficient (C N : Nat) := ∀ k, N<k →
  GapThrough (C*k) ((C*k)^14+1) ∧ 2*((C*k)^14+1)*(C*k)≤2^(k-1)

def Entry (C N : Nat) := ∀ k x, x<2^k → ∃ s, s≤k*cost C k ∧ walk s x<2^N

def RepeatsBy (C B : Nat) := ∀ k x, 0<x → x<2^k →
  ∃ i j, i<j ∧ j≤k*cost C k+B ∧ walk i x=walk j x

variable {C N B : Nat}

theorem cost_mono {i j : Nat} (le : i≤j) : cost C i≤cost C j := by
  have l := Nat.mul_le_mul_left C le
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.pow_le_pow_left l 14) 2)) l

theorem entry (byBits : ByBits C) (enough : Sufficient C N) : Entry C N := by
  intro k
  induction k with
  | zero =>
    exact fun x fit => ⟨0,Nat.zero_le _,Nat.lt_of_lt_of_le fit
      (Nat.pow_le_pow_right (by decide) (Nat.zero_le N))⟩
  | succ k ih =>
    intro x fit
    by_cases small : k+1≤N
    · exact ⟨0,Nat.zero_le _,Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) small)⟩
    obtain ⟨g,room⟩ := enough (k+1) (by omega)
    have all : Band (k+1) (C*(k+1)) :=
      fun a size => byBits _ _ (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) size.1) size.2
    obtain ⟨i,l,drop⟩ := band_exit (Nat.succ_pos k) g room all fit
    change i≤cost C (k+1) at l
    obtain ⟨j,s,low⟩ := ih _ drop
    refine ⟨i+j,?_,by rw [walk,orbit_add]; exact low⟩
    have := Nat.mul_le_mul_left k (cost_mono (C:=C) (show k≤k+1 from Nat.le_succ k))
    rw [Nat.succ_mul k]
    omega

theorem tail_bound (byBits : ByBits C) (n : Nat) :
    ∃ b, ∀ x, 0<x → x<n → ∃ i j, i<j ∧ j≤b ∧ walk i x=walk j x := by
  induction n with
  | zero => exact ⟨0,by intro x _ l; omega⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    by_cases zero : n=0
    · exact ⟨b,by intro x p l; omega⟩
    have rep : FallClock.Repeats n := by
      apply Classical.byContradiction
      intro no
      exact Separation.no_escape ⟨C,byBits⟩
        ⟨n,by omega,(escapes_iff_no_repeat T n).mpr no⟩
    obtain ⟨i,j,l,e⟩ := rep
    refine ⟨b+j,?_⟩
    intro x p fit
    by_cases last : x=n
    · subst x; exact ⟨i,j,l,by omega,e⟩
    obtain ⟨u,v,a,f,g⟩ := h x p (by omega)
    exact ⟨u,v,a,by omega,g⟩

theorem repeats (byBits : ByBits C) (enter : Entry C N) : ∃ B, RepeatsBy C B := by
  obtain ⟨b,h⟩ := tail_bound byBits (2^N)
  refine ⟨b,?_⟩
  intro k x p fit
  obtain ⟨s,l,d⟩ := enter k x fit
  obtain ⟨i,j,u,v,e⟩ := h _ (walk_pos p _) d
  exact ⟨s+i,s+j,by omega,by omega,by rw [walk,orbit_add,orbit_add]; exact e⟩

theorem to_one (enter : Entry C N) (check : ∀ x, 0<x → x<2^N → ∃ i, i≤B ∧ walk i x=1)
    {k x : Nat} (p : 0<x) (fit : x<2^k) :
    ∃ t, t≤k*cost C k+B ∧ walk t x=1 := by
  obtain ⟨s,l,d⟩ := enter k x fit
  obtain ⟨i,u,e⟩ := check _ (walk_pos p _) d
  exact ⟨s+i,by omega,by rw [walk,orbit_add]; exact e⟩

theorem small_cycle (enter : Entry C N) {x : Nat} (c : NontrivialCycle x) :
    ∃ t, walk t x<2^N ∧ NontrivialCycle (walk t x) := by
  obtain ⟨t,_,l⟩ := enter x x Nat.lt_two_pow_self
  obtain ⟨p,pos,e⟩ := c.2.1
  refine ⟨t,l,walk_pos c.1 t,⟨p,pos,?_⟩,fun h => c.avoids_one ⟨t,h⟩,?_⟩
  · rw [walk,← orbit_add,Nat.add_comm,orbit_add,e]
  · intro two
    exact c.avoids_one ⟨t+1,by rw [orbit_succ,show orbit T t x=2 from two];rfl⟩

end Collatz.Overshoot

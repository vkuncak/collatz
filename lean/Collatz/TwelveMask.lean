import Collatz.TwelveCopy
import Collatz.TwelveSupport

/-!
# Search the smallest machine first

Take the requested positions $S$ in $[0,B]$,
including $B$. A common word (`Twelve.Common`)
expands and is admitted at every width $b+1$
for $b\in S$. Unbounded gain with these bits
clear (`Twelve.Gains`) is equivalent to the
existence of a common word.

Now choose the smallest position $a$ in the list.
An admitted word might traverse a short cycle
many times. At width $a+1$ a repeat occurs within
$2^a$ steps. Cut to that shorter lap. The set
of widths stays the same, and so does the odd
fraction, as one sees by repeating both laps to
a common length (`Twelve.shorten`).

**Theorem.** It suffices to search among cycles
of $W_{a+1}$ of length at most $2^a$
(`Twelve.criterion`). For each expanding cycle,
test the other widths by its affine congruence.
There is no need to build the graph of the largest
machine.

For example, to test bit 8 together with bit
63, begin with 256 possible cyclic states. When
**only** bit 63 is specified we are left with
$2^{63}$ states. That is precisely the difficult
case for the unsigned 64-bit problem.
-/

namespace Collatz.Twelve

open Digit Wrap Overflow Width ResidueProduct

def Gains (B : Nat) (S : Nat → Prop) : Prop :=
  ∀ K, ∃ x>0, ∃ t, K*x<walk t x ∧ ∀ b≤B, S b → ZeroRun b t x

def Common (B : Nat) (S : Nat → Prop) (u : Word) : Prop :=
  scale u<mult u ∧ ∀ b≤B, S b → Lap b u

variable {a b B t x p n : Nat} {u : Word} {S : Nat → Prop}

theorem rate (h : orbit (machine b) p x=x) (l : 0<p) (g : 2^p<3^odds (b+1) p x)
    (r : orbit (machine b) n x=x) (e : 0<n) : 2^n<3^odds (b+1) n x := by
  have v (m k : Nat) (q : orbit (machine b) m x=x) :
      odds (b+1) (k*m) x=k*odds (b+1) m x := by
    rw [← wrap_count,← wrap_count]
    exact repeat_sum q _ k
  have a := v p n h
  rw [Nat.mul_comm n p,v n p r] at a
  have f := Nat.pow_lt_pow_left g (Nat.ne_of_gt e)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm p n,Nat.mul_comm (odds _ p _),
    ← a,Nat.mul_comm p,Nat.pow_mul 2,Nat.pow_mul 3] at f
  exact (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt l)).mp f

theorem shorten (g : scale u<mult u) (s : Lap b u) :
    ∃ v : Word, v.length≤2^b ∧ scale v<mult v ∧ ∀ d, Lap d u ↔ Lap d v := by
  obtain ⟨x,h,w⟩ := s
  obtain ⟨l,_⟩ := grows g h w
  have low : x<2^b := by
    obtain ⟨k,f⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [← h,f,orbit_succ]
    exact lower
  obtain ⟨i,_,n,e,j,r⟩ := Quiet.early_cycle low
  have f : 2^u.length<3^odds (b+1) u.length (orbit (machine b) i x) := by
    rw [(rotated h i).2.1,odds,w]
    exact g
  have q := rate (rotated h i).1 l f r e
  refine ⟨parities (b+1) n (orbit (machine b) i x),by rw [letters];omega,?_,fun d => ?_⟩
  · rwa [scale,letters]
  have z := exchange (D:=d) h l e r
  rwa [w] at z

theorem realize (top : S B) (h : Common B S u) (K : Nat) :
    ∃ x>0, ∃ t, K*x<walk t x ∧ ∀ b≤B, ZeroRun b t x ↔ Lap b u := by
  obtain ⟨x,q,w⟩ := h.2 B (Nat.le_refl _) top
  have l := (grows h.1 q w).1
  have g : 2^u.length<3^odds (B+1) u.length x := by rw [odds,w];exact h.1
  obtain ⟨y,s,t,d,m⟩ := duplicate l q g (K+1) (by omega)
  refine ⟨y,s,t,Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) s) d,
    fun b z => ?_⟩
  have e := Width.compare z l q
  rw [w] at e
  exact (m b z).trans e.symm

theorem criterion (top : S B) (le : a≤B) (low : S a) :
    Gains B S ↔ ∃ u : Word, u.length≤2^a ∧ Common B S u := by
  constructor
  · intro g
    obtain ⟨x,s,t,q,m⟩ := g (3^(2^B))
    obtain ⟨u,_,h,e⟩ := extract s (m _ (Nat.le_refl _) top) q
    obtain ⟨v,l,d,r⟩ := shorten h (e _ le (m _ le low))
    exact ⟨v,l,d,fun b z f => (r b).mp (e _ z (m _ z f))⟩
  rintro ⟨u,_,h⟩ K
  obtain ⟨x,s,t,g,m⟩ := realize top h K
  exact ⟨x,s,t,g,fun b z e => (m _ z).mpr (h.2 _ z e)⟩

end Collatz.Twelve

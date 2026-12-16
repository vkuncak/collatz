import Collatz.StreamOccupancy

/-!
# Which extra steps can change the test?

If $j$ first changes the answer on the rise clock,
its partner $i$ first changes the answer on the time
clock. This works in both directions. Indeed the
[clock comparison](Chapter88.html) applies to both
pairs $(i,j)$ and $(i-1,j-1)$.

There is a third description. Let $k=i-j$ count
the extra falls. The two inequalities become
$$
                (3/2)^{j-1}\le 2^k<(3/2)^j.
$$
Thus $j$ is the least exponent for which the corresponding
power of $3/2$ strictly exceeds $2^k$. There
is exactly one eligible time $i$ for each $k\ge0$.
The first possibilities are $1,3,6,9,11,14,17,19$.
Eligibility does not assert an actual change.
-/

namespace Collatz.Credit

open Multiplier

def NewTrit (d r x : Nat) := ¬byRises d r x ∧ byRises d (r+1) x

def NewStep (d c x : Nat) := ¬byTime d c x ∧ byTime d (c+1) x

variable {d c x r : Nat}

theorem Calendar.both (p : Calendar (c+1) (r+1)) :
    Matched c r ∧ Matched (c+1) (r+1) := by
  obtain ⟨_,a,b⟩ := p
  simp only [Nat.add_sub_cancel,Nat.pow_succ] at a b
  simp only [Matched,Nat.pow_succ]
  omega

theorem Calendar.same (p : Calendar (c+1) (r+1)) (d x : Nat) :
    NewTrit d r x ↔ NewStep d c x := by
  rw [NewStep,NewTrit,clocks p.both.1,clocks p.both.2]

theorem NewTrit.pick (p : NewTrit d r x) :
    ∃ c v, Calendar (c+1) (r+1) ∧
      Visit (walk d x) (oddCount d x+(r+1)) (d+(c+1)) v := by
  obtain ⟨v,s,e,w,f,_,b,g⟩ := improved (ordinary p.1) p.2
  have t : oddCount d x+r<oddCount s v :=
    Nat.lt_of_not_ge fun z => p.1 ⟨v,s,z,e,w⟩
  have h : oddCount s v=oddCount d x+(r+1) := by omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
  cases i with
  | zero => omega
  | succ c => exact ⟨c,v,must_fit p.1 e h w,e,h,f⟩

theorem NewTrit.step (p : NewTrit d r x) : ∃ c, Calendar (c+1) (r+1) ∧ NewStep d c x := by
  obtain ⟨c,_,a,_⟩ := p.pick
  exact ⟨c,a,(a.same d x).mp p⟩

theorem first_rise (p : ¬Loss x d) (b : byRises d r x) : ∃ j, NewTrit d j x := by
  induction r with
  | zero => exact False.elim (p ((zero_budget ..).mp b))
  | succ r ih =>
    by_cases a : byRises d r x
    · exact ih a
    exact ⟨r,a,b⟩

theorem NewStep.unique {i : Nat} (p : NewStep d c x) (q : NewStep d i x) : c=i := by
  have n (a b : Nat) (p : NewStep d a x) (q : NewStep d b x) : b≤a := by
    obtain ⟨v,s,l,e,w⟩ := p.2
    exact Nat.le_of_not_gt fun z => q.1 ⟨v,s,by omega,e,w⟩
  exact Nat.le_antisymm (n i c q p) (n c i p q)

theorem NewStep.trit (p : NewStep d c x) : ∃ r, Calendar (c+1) (r+1) ∧ NewTrit d r x := by
  have q : ¬Loss x d := by
    rintro ⟨v,s,b,_,e,w⟩
    exact p.1 ⟨v,s,by omega,e,w⟩
  obtain ⟨j,k⟩ := first_rise q ((by_trits ..).mp p.2)
  obtain ⟨i,l,g⟩ := k.step
  rw [p.unique g]
  exact ⟨j,l,k⟩

theorem no_third (d x : Nat) : byRises d 3 x ↔ byRises d 2 x := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro q
    obtain ⟨c,h,_⟩ := NewTrit.step (d:=d) (r:=2) (x:=x) ⟨q,p⟩
    have a : 18≤2^(c+1) := h.2.1
    have b : 2^(c+1)<27 := h.2.2
    rcases Nat.lt_or_ge c 4 with l|l
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show c+1≤4 by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤c+1 by omega)
    omega
  rintro ⟨v,s,b,e,w⟩
  exact ⟨v,s,by omega,e,w⟩

end Collatz.Credit

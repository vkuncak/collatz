import Collatz.PathOrder

/-!
# One representative for a whole escaping component

A component here consists of all starts whose trajectories
meet a given trajectory, with no requirement that the times
match (`FirstRows.Meet`). If one trajectory escapes, all of
them escape.

[Chapter 13](results.html#r-new-states) chose a representative
among starts below a given cutoff. How could we choose one
without a cutoff? A path with a large multiplier and given
endpoint has to start fairly low. We need a bound that
works for **every** meeting on one escaping path, however
far away.

For the odd map the charge of Alhawarat and
Schimmelpfennig orders starts by multiplying each
start by all the factors $1+1/(3u)$ at its future
odd inputs $u$. At a meeting the future factors
cancel. The remaining product times the start is
exactly the endpoint divided by the path multiplier.
We can make the same comparison by bounding that
**finite** part uniformly.

Move along that path to a value $z$ after which every state
is at least $2^{500}$. There are no repetitions. The
[high-path estimate](Chapter03.html)
(`BandRecord.arc_at_500`) gives, at every later
endpoint $y=T^j(z)$,
$$
 \frac{y}{q(z,j)}\le\frac{10}{9}z.
$$
Here $q$ is the multiplier from the previous lesson.
Every rival $v$ with $T^i(v)=y$ has $v q(v,i)\le y$
because all additive terms are nonnegative. If it matches
or beats the original multiplier then
$$
 v\le \frac{y}{q(v,i)}\le\frac{10}{9}z.
$$
The rival may come from well below the cutoff and may
take more steps. Only $z$ needed the high-path estimate.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord

theorem source_bound {x v i j : Nat} (e : walk i v=walk j x)
    (w : 3^oddCount j x*2^i ≤ 3^oddCount i v*2^j)
    (c : 9*(2^j*walk j x)≤10*(3^oddCount j x*x)) : 9*v≤10*x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.pow_pos (n:=oddCount j x) (by decide : 0<3)) (Nat.two_pow_pos i))
  calc
    _ ≤ 3^oddCount i v*2^j*(9*v) := Nat.mul_le_mul_right _ w
    _ = 9*2^j*(3^oddCount i v*v) := by ac_rfl
    _ ≤ 9*2^j*(2^i*walk i v) := Nat.mul_le_mul_left _ (TwoSided.backward i v)
    _ = 2^i*(9*(2^j*walk j x)) := by rw [e];ac_rfl
    _ ≤ 2^i*(10*(3^oddCount j x*x)) := Nat.mul_le_mul_left _ c
    _ = _ := by ac_rfl

theorem rivals_bounded {z v : Nat} (esc : Escapes T z)
    (floor : ∀ i, 2^500≤walk i z) (p : Better v z) : 9*v≤10*z := by
  obtain ⟨i,j,e,w⟩ := p
  have s : Simple j z := by
    intro a b l _ r
    exact (escapes_iff_no_repeat T z).mp esc ⟨a,b,l,r⟩
  exact source_bound e (by unfold Wins Prefer at w;omega)
    (arc_at_500 _ _ (fun i _ => floor i) s)

/-!
A finite range suffices for existence. Start at $z$ and
consider a rival at each number in the range. Use it if
it wins against the current choice. Transitivity ensures
we never need to revisit discarded candidates. This is a
proof of existence. It does not decide which infinite
trajectories will meet.
-/

theorem finite_best {z : Nat} (esc : Escapes T z) (n : Nat) :
    ∃ x, (x=z ∨ Better x z) ∧ ∀ v, v<n → ¬Better v x := by
  induction n with
  | zero => exact ⟨z,Or.inl rfl,by intro v h;omega⟩
  | succ n ih =>
    obtain ⟨x,p,q⟩ := ih
    by_cases b : Better n x
    · have a : Better n z := by
        rcases p with rfl|p
        · exact b
        exact b.trans p
      refine ⟨n,Or.inr a,?_⟩
      intro v l g
      by_cases f : v=n
      · subst v
        exact no_self (a.meet.escapes esc) g
      exact q v (by omega) (g.trans b)
    · refine ⟨x,p,?_⟩
      intro v l
      by_cases f : v=n
      · subst v
        exact b
      exact q v (by omega)

theorem high_best {z : Nat} (esc : Escapes T z) (floor : ∀ i, 2^500≤walk i z) :
    ∃ x, Meet T z x ∧ 9*x≤10*z ∧ Best x := by
  obtain ⟨x,p,q⟩ := finite_best esc (10*z+1)
  have h : Meet T z x ∧ 9*x≤10*z := by
    rcases p with rfl|p
    · exact ⟨Meet.refl _ _,by omega⟩
    exact ⟨p.meet.symm,rivals_bounded esc floor p⟩
  refine ⟨x,h.1,h.2,?_⟩
  intro v r
  have a : Better v z := by
    rcases p with rfl|p
    · exact r
    exact r.trans p
  have := rivals_bounded esc floor a
  exact q v (by omega) r

theorem best_source {z : Nat} (esc : Escapes T z) :
    ∃ x, Meet T z x ∧ Best x ∧ ∀ y, Meet T z y → Best y → y=x := by
  obtain ⟨i,b⟩ := esc (2^500)
  have m : Meet T z (walk i z) := ⟨i,0,rfl⟩
  have floor (t : Nat) : 2^500≤walk t (walk i z) := by
    rw [walk,← orbit_add]
    exact Nat.le_of_lt (b _ (by omega))
  obtain ⟨x,q,_,a⟩ := high_best (m.symm.escapes esc) floor
  have h := m.trans q
  exact ⟨x,h,a,fun y k p => p.unique a (k.symm.trans h)⟩

theorem escapes_iff_best (z : Nat) : Escapes T z ↔ ∃ x, Meet T z x ∧ Best x := by
  constructor
  · intro h
    obtain ⟨x,p,q,_⟩ := best_source h
    exact ⟨x,p,q⟩
  rintro ⟨x,p,q⟩
  exact p.escapes q.escapes

theorem escapes_exist_iff : (∃ x, Escapes T x) ↔ ∃ x, Best x := by
  constructor
  · rintro ⟨z,p⟩
    obtain ⟨x,_,q,_⟩ := best_source p
    exact ⟨x,q⟩
  rintro ⟨x,q⟩
  exact ⟨x,q.escapes⟩

/-!
## Exercise 19.1

**Statement.** Why is it legitimate to move to a high
tail when the conclusion compares **all** starts? What
if a path meets the original trajectory before the shift?

<details class="proof" markdown="1">
<summary>Solution</summary>

The shifted and unshifted trajectories share the
whole future of the shifted start. Any earlier meeting
extends to a meeting on that future. The finite selection
dominates every rival of the chosen start, even one that
joins it before it meets the high tail. If that rival
won, transitivity would make it a rival of the high
tail too, so the same finite bound would have included it.

</details>

**Open question.** Is there any such representative? The
uniqueness statement (`Multiplier.best_source`) applies
separately to each escaping component. It does not prove
there is even one.
-/

end Collatz.Multiplier

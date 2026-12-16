import Collatz.StreamWidth
import Collatz.RecordCount

/-!
# Chapter overview

An efficient circuit handles a single integer. For an induction
proof we would like one argument for **all** the integers in an
arithmetic progression. Here the goal is a strict drop below the
starting value by some fixed deadline (`Coverage.Drops`).

Take $x+2^b q u$ with $q$ odd. If some fixed deadline works
for all sufficiently large $u$ (`Coverage.Eventually`), then
the first $b$ steps already contain a contraction. Conversely a
contraction in those steps suffices. It is determined by the
$b$ low bits, regardless of $q$. Power separation strengthens
the conclusion to every positive $u$. This extends the dyadic
[three-way test](results.html#r-forced-lifts) to arbitrary
odd strides, gives bounded gaps between counterexamples and
isolates the check at $u=0$.

A second issue is whether a single finite automaton can recognize
or safely approximate the prefixes still waiting for that drop
(`BandRecord.Growing`). We will see why watching some finite
number of bits of the state cannot resolve every such prefix.
-/

/-!
# A common deadline for a progression

Write $X=x+2^b q u$. A **contraction** at time $i$ means
$3^{h_i}<2^i$ where $h_i$ is the number of odd inputs before
that time. A drop always implies a contraction. If $i\le b$,
all the members have the same $h_i$. Each unit increase in $u$
adds $2^{b-i}3^{h_i}q$ to $T^i(X)$ and $2^b q$ to $X$ itself.
Once the former slope is smaller, every sufficiently large member
drops at exactly this time, possibly also earlier.
-/

namespace Collatz.Coverage

def Drops (k x : Nat) := ∃ i, i≤k ∧ walk i x<x

def Contracts (k x : Nat) := ∃ i, i≤k ∧ 3^oddCount i x<2^i

def member (b q x u : Nat) := x+2^b*(q*u)

def Eventually (k b q x : Nat) :=
  ∃ a, ∀ u, a≤u → Drops k (member b q x u)

variable {i k b q x a u : Nat}

theorem necessary (hit : Drops k x) : Contracts k x := by
  obtain ⟨i,t,e⟩ := hit
  exact ⟨i,t,WordComparison.drops e⟩

theorem lift (le : i≤b) (x u : Nat) :
    oddCount i (x+2^b*u)=oddCount i x := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add,Nat.mul_assoc,(walk_lift i x _).2]

theorem contract_lift (le : k≤b) (x u : Nat) :
    Contracts k (x+2^b*u) ↔ Contracts k x := by
  constructor <;> rintro ⟨i,t,e⟩
  · rw [lift (Nat.le_trans t le)] at e
    exact ⟨i,t,e⟩
  · exact ⟨i,t,by rwa [lift (Nat.le_trans t le)]⟩

theorem lift_drop (le : i≤b) (pos : 0<q) (hit : 3^oddCount i x<2^i)
    (far : walk i x<u) : walk i (member b q x u)<member b q x u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold member
  rw [Nat.pow_add,Nat.mul_assoc,(walk_lift i x _).1]
  have m := Nat.mul_le_mul_right (2^t*(q*u)) hit
  rw [Nat.succ_mul] at m
  have hi := Nat.le_mul_of_pos_left u pos
  have hi' := Nat.le_mul_of_pos_left (q*u) (Nat.two_pow_pos t)
  omega

theorem sufficient (pos : 0<q) (hit : Contracts (min k b) x) : Eventually k b q x := by
  obtain ⟨i,l,h⟩ := hit
  obtain ⟨lk,lb⟩ := Nat.le_min.mp l
  exact ⟨walk i x+1,fun _ e => ⟨i,lk,lift_drop lb pos h e⟩⟩

theorem positive (sep : PowerGap.Separation) (pos : 0<q)
    (hit : Contracts (min k b) x) (high : 0<u) : Drops k (member b q x u) := by
  obtain ⟨i,l,h⟩ := hit
  obtain ⟨lk,lb⟩ := Nat.le_min.mp l
  have large : 2^i≤member b q x u :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) lb)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos pos high)) (Nat.le_add_left _ _))
  refine ⟨i,lk,(Bands.descent sep large).mpr ?_⟩
  unfold member
  rwa [lift lb]

end Collatz.Coverage

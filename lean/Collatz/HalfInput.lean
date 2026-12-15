import Collatz.ReplayList

/-!
# The use of an asymptotic result

If all we knew was that almost every start reaches a
smaller value, one exception could still spoil a proposed
deadline. A **count at a specified time** can help us
budget the work even without proving that every start
converges.

[Jha, Theorem 1](https://doi.org/10.5281/zenodo.25202943)
reports that among $N=2^k$ consecutive integers,
the number of positive $x$ still at or above $x/2$
at every step through $\lfloor 1.91k\rfloor$ is
$O(N^{0.9229})$. At $\lfloor1.5k\rfloor$ the reported
bound is $O(N^{0.9288})$.

We take just the special case for $[0,N)$ as an
**explicit assumption** (`DropScan.HalfInput`).
Lean writes the estimate with integer powers.
For example $Z=O(N^{0.9229})$ amounts to
$Z^{10000}\le C N^{9229}$ for a suitable constant.
Our selected list is a subset (`DropScan.inside_half`),
so the bound transfers (`DropScan.two_deadlines`).
The constant in the preprint is ineffective. These
powers cannot predict the actual count at 64 bits.
-/

namespace Collatz.DropScan

variable {i h x D F t n a b k c r : Nat} {P : Nat → Nat → Prop} [DecidableRel P]

def unhalved (n t : Nat) :=
  (List.range n).filter fun y => decide (0<y ∧ ∀ i≤t, 0<i → y≤2*walk i y)

theorem inside_half (size : n≤2^(a+b)) (l : 0<a+b) (c : Covers P F (a+b)) :
    joinedRows P a b n ⊆ unhalved n (a+b) := by
  intro y v
  rw [joined_exact P size,exactRows,List.mem_filter,List.mem_range,decide_eq_true_eq] at v
  have p : 0<y := by
    have g := c.2 1 _ l (by decide) (v.2 1 l (by decide))
    by_cases e : y=0
    · subst y
      revert g
      decide
    omega
  rw [unhalved,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨v.1,p,fun i m z => Nat.le_of_lt (half_value (c.2 i _ m z (v.2 i m z)) p)⟩

theorem between_counts (size : n≤2^(a+b)) (l : 0<a+b) (c : Covers P F (a+b)) :
    (lateRows n (a+b)).length ≤ F+(joinedRows P a b n).length ∧
    (joinedRows P a b n).length ≤ (unhalved n (a+b)).length := by
  refine ⟨?_,(joined_nodup ..).length_le_of_subset (inside_half size l c)⟩
  have d : (lateRows n (a+b)).Nodup := List.Pairwise.filter _ List.nodup_range
  have h : lateRows n (a+b) ⊆ List.range F ++ joinedRows P a b n := by
    intro y v
    rw [lateRows,List.mem_filter,List.mem_range,decide_eq_true_eq] at v
    rw [List.mem_append,List.mem_range,joined_exact P size,exactRows,List.mem_filter,
      List.mem_range,decide_eq_true_eq]
    by_cases g : y<F
    · exact Or.inl g
    exact Or.inr ⟨v.1,c.1 y v.2 (Nat.le_of_not_gt g)⟩
  simpa using d.length_le_of_subset h

def horizon (r k : Nat) := r*k/100

def HalfInput (r c : Nat) :=
  ∃ C : Nat, ∀ k : Nat, 1≤k →
    (unhalved (2^k) (horizon r k)).length^10000 ≤ C*2^(c*k)

def OutputBound (r c : Nat) :=
  ∃ C : Nat, ∀ k : Nat, 1≤k → ∀ a b, a+b=horizon r k →
    (joinedRows (paidLine (a+b)) a b (2^k)).length^10000 ≤ C*2^(c*k)

theorem output_of_half_input (p : 100≤r) (e : HalfInput r c) : OutputBound r c := by
  obtain ⟨C,g⟩ := e
  refine ⟨C,fun k h a b s => ?_⟩
  have z : k≤a+b := by
    have := Nat.mul_le_mul_right k p
    unfold horizon at s
    omega
  have u := (between_counts (Nat.pow_le_pow_right (by decide : 0<2) z)
    (by omega) (paid_cover (Nat.le_refl (a+b)))).2
  specialize g k h
  rw [← s] at g
  exact Nat.le_trans (Nat.pow_le_pow_left u 10000) g

theorem two_deadlines (short : HalfInput 150 9288) (long : HalfInput 191 9229) :
    OutputBound 150 9288 ∧ OutputBound 191 9229 :=
  ⟨output_of_half_input (by decide) short,output_of_half_input (by decide) long⟩

end Collatz.DropScan

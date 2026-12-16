import Collatz.StreamKernels

/-!
# Getting powers of two and three close together

To make the argument about bases self-contained, we will
prove Cobham's theorem for bases 2 and 3 and questions with
a yes or no answer. We follow the idea of local periods in
[Krebs](https://arxiv.org/abs/1801.06704). A common multiple
of their lengths will let us use just one period on a tail.

First fix any positive integer $M$. We can find a power of
two and a power of three, the larger $A$ and the smaller $B$,
such that $M(A-B)\le B$. The two cannot be equal. This time
we need powers that are **relatively close**, quite different
from the absolute lower bound on their difference in the
[analysis of height comparisons](Chapter70.html).

For each $i$ choose $e_i$ with $2^{e_i}\le3^i<2^{e_i+1}$.
Give $i$ the label
$$
            \left\lfloor M\,3^i/2^{e_i}\right\rfloor .
$$
Two indices $i<j$ share a label $q$ between $M$ and $2M-1$.
Thus $3^{j-i}/2^{e_j-e_i}$ lies between $q/(q+1)$ and
$(q+1)/q$. Everything can be checked with integers.
-/

namespace Collatz.TwoBases

def exponent (i : Nat) := (3^i).log2

def label (M i : Nat) := M*3^i/2^exponent i

variable {M i j A B : Nat}

theorem interval (i : Nat) : 2^exponent i≤3^i ∧ 3^i<2^exponent i*2 := by
  have p := Nat.ne_zero_of_lt (Nat.pow_pos (by decide : 0<3) (n:=i))
  exact ⟨Nat.log2_self_le p,by rw [← Nat.pow_succ];exact (Nat.log2_lt p).mp (Nat.lt_succ_self _)⟩

theorem by_label (p : 0<M) (i : Nat) : M≤label M i ∧ label M i<2*M := by
  rw [label,Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact ⟨Nat.mul_le_mul_left _ (interval i).1,
    by rw [Nat.mul_comm 2 M,Nat.mul_assoc,Nat.mul_comm 2 (2^_)]
       exact Nat.mul_lt_mul_of_pos_left (interval i).2 p⟩

theorem repeat_label (p : 0<M) : ∃ i j, i<j ∧ label M i=label M j := by
  apply Classical.byContradiction
  intro no
  let xs := (List.range (2*M+1)).map (label M)
  have nd : xs.Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => no ⟨_,_,h,e⟩) List.pairwise_lt_range
  have inc : xs ⊆ List.range (2*M) := by
    intro t h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (by_label p _).2
  have := nd.length_le_of_subset inc
  simp [xs] at this
  omega

theorem window (M i : Nat) :
    label M i*2^exponent i≤M*3^i ∧ M*3^i<(label M i+1)*2^exponent i :=
  ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)⟩

theorem ratio (l : i<j) (e : label M i=label M j) :
    let q := label M i
    let a := 3^(j-i)
    let b := 2^(exponent j-exponent i)
    q*a<(q+1)*b ∧ q*b<(q+1)*a := by
  have le : exponent i≤exponent j := by
    apply Nat.le_of_not_gt
    intro bad
    have x := (Nat.log2_lt (Nat.ne_zero_of_lt (Nat.pow_pos (by decide : 0<3) (n:=j)))).mp bad
    exact Nat.not_le_of_gt x (Nat.le_trans (interval i).1 (Nat.pow_le_pow_right (by decide) (by omega)))
  dsimp only
  have f := window M j
  rw [← e,← Nat.pow_sub_mul_pow 3 (Nat.le_of_lt l),← Nat.pow_sub_mul_pow 2 le] at f
  have g := window M i
  rw [Nat.mul_left_comm M] at f
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=2^exponent i)
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm _ (3^_)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ g.1) f.2
  · apply Nat.lt_of_mul_lt_mul_right (a:=2^exponent i)
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm _ (3^_)]
    exact Nat.lt_of_le_of_lt f.1 (Nat.mul_lt_mul_of_pos_left g.2 (Nat.pow_pos (by decide)))

def Power (A : Nat) := ∃ i, A=2^i ∨ A=3^i

theorem Power.pos (p : Power A) : 0<A := by
  obtain ⟨i,rfl|rfl⟩ := p <;> exact Nat.pow_pos (by decide)

theorem small_gap {q : Nat} (m : M≤q) (h : q*A<(q+1)*B) : M*(A-B)≤B := by
  rw [Nat.add_mul,Nat.one_mul] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ m) (by rw [Nat.mul_sub];omega)

theorem close (p : 0<M) : ∃ A B, Power A ∧ Power B ∧ B<A ∧ M*(A-B)≤B := by
  obtain ⟨i,j,l,e⟩ := repeat_label p
  have k := ratio l e
  have m := (by_label p i).1
  let a := 3^(j-i)
  let b := 2^(exponent j-exponent i)
  have f : Power a := ⟨_,.inr rfl⟩
  have g : Power b := ⟨_,.inl rfl⟩
  rcases Nat.lt_trichotomy b a with h|h|h
  · exact ⟨_,_,f,g,h,small_gap m k.1⟩
  · exfalso
    have u := Cuts.binary_unit (exponent j-exponent i)
    change b%3≠0 at u
    apply u
    rw [h]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (by decide : 3 ∣ 3^1)
      (Nat.pow_dvd_pow _ (by omega : 1≤j-i)))
  · exact ⟨_,_,g,f,h,small_gap m k.2⟩

end Collatz.TwoBases

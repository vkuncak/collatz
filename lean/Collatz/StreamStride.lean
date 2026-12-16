import Collatz.StreamSymmetry

/-!
# Shifts and odd strides

We can change the high digits of any one input as long as
the starting value stays at least $2^k$. This changes every
height, yet keeps their whole order. Thus we can pick **any**
$2^k$ such starts representing all residues modulo $2^k$.

In particular, use a block $C+at$ for $0\le t<2^k$,
$C\ge2^k$ and odd $a$. The stride permutes the low residues.
We can still select any set of total rise counts. For an
unaligned block, the endpoint bands can now depend on the
high part of each individual start.
-/

namespace Collatz.OrderWalk

open ResidueProduct DropScan WordGrowth

variable {k i j x r a c N : Nat}

theorem root (odd : a%2=1) (small : x<2^k) (fit : r<2^k) (c : Nat) :
    binaryRoot a (c+(2^k-r)) k=x ↔ (a*x+c)%2^k=r := by
  rw [binaryRoot_eq odd small,← Nat.add_assoc]
  constructor
  · rintro ⟨v,e⟩
    cases v with
    | zero => rw [Nat.mul_zero] at e; omega
    | succ v =>
      rw [Nat.mul_succ] at e
      rw [show a*x+c=r+2^k*v by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
  · intro eq
    have t := Nat.mod_add_div (a*x+c) (2^k)
    exact ⟨(a*x+c)/2^k+1,by rw [Nat.mul_add,Nat.mul_one];omega⟩

theorem perm (odd : a%2=1) (k c : Nat) :
    ((List.range (2^k)).map (fun t => (a*t+c)%2^k)).Perm (List.range (2^k)) := by
  apply (List.perm_ext_iff_of_nodup _ List.nodup_range).mpr
  · intro r
    rw [List.mem_range,List.mem_map]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · intro small
      have eq := (root odd (binaryRoot_lt a (c+(2^k-r)) k) small c).mp rfl
      exact ⟨_,List.mem_range.mpr (binaryRoot_lt ..),eq⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro x y u v lt same
    have fit := Nat.mod_lt (a*y+c) (Nat.two_pow_pos k)
    have f := (root odd (List.mem_range.mp u) fit c).mpr same
    have g := (root odd (List.mem_range.mp v) fit c).mpr rfl
    omega

theorem change_high (sep : PowerGap.Separation) (pos : 0<N) (small : x<2^k) (l : i≤k) :
    rank k (x+2^k*N) i=rank k (x+2^k*1) i := by
  obtain ⟨L,R,rfl,rfl,rfl⟩ := marked l small
  rw [rank_eq sep pos,rank_eq sep (by decide)]

def survey (a c k i j : Nat) (keep : Nat → Bool) :=
  (List.range (2^k)).countP fun t =>
    keep (oddCount k (a*t+c)) && decide (rank k (a*t+c) i=j)

theorem survey_eq (sep : PowerGap.Separation) (odd : a%2=1) (big : 2^k≤c)
    (l : i≤k) (j : Nat) (keep : Nat → Bool) :
    survey a c k i j keep=number 1 k i j keep := by
  have eq := (perm odd k c).countP_eq
    (fun u => keep (oddCount k (u+2^k*1)) && decide (rank k (u+2^k*1) i=j))
  rw [survey,number,rows,← List.countP_eq_length_filter,← eq,List.countP_map]
  apply List.countP_congr
  intro t _
  have p : 0<(a*t+c)/2^k :=
    Nat.div_pos (Nat.le_trans big (Nat.le_add_left _ _)) (Nat.two_pow_pos _)
  have e := change_high sep p (Nat.mod_lt (a*t+c) (Nat.two_pow_pos _)) l
  rw [Nat.mod_add_div] at e
  simp only [Function.comp_apply,e,Coverage.lift (Nat.le_refl k),Bands.reduce]

theorem all_strides (sep : PowerGap.Separation) (odd : a%2=1) (big : 2^k≤c)
    (u : i≤k) (v : j≤k) (keep : Nat → Bool) :
    survey a c k i j keep=survey a c k j i keep := by
  rw [survey_eq sep odd big u,survey_eq sep odd big v,symmetry sep (by decide) u v]

end Collatz.OrderWalk

/-!
## Exercise 77.1

**Statement.** Can the restriction $X\ge2^k$ be removed from the
ordering argument? Look at the first eight steps from 7.
Then explain why holding the *total* rise count fixed does not
by itself determine the rank of a given time.

<details class="proof" markdown="1">
<summary>Solution</summary>

$T^8(7)=8>7$ despite $3^5<2^8$. Thus a negative coefficient
comparison can fail to predict the order for a small start.
For the second question compare the two five-step paths
from 54 and 57. They both have three rises, but at time 2
their heights 41 and 43 have ranks 3 and 5 respectively.

</details>
-/

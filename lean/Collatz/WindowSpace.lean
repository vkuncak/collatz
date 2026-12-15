import Collatz.CostPool
import Collatz.CleanWords

/-!
# The space needed to report the answers

In a group with fixed lengths and odd counts, one
prefix of length $a$ can match at most
$2^{\max(k-a,0)}$ suffixes with address below $N$
(`DropScan.suffix_window`). Its low $a$ bits are fixed.
That is how many answers we might have to hold for
one prefix while the circular interval moves.

Every short piece fits the cost budget $Q+1$.
Consequently a list of distinct pieces has fewer than
$2^{B(t)}$ entries, where
$$
 B(t)=\left\lfloor 25(Q+1)/36\right\rfloor+2 .
$$
At $t=\lfloor1.91k\rfloor$, $B(t)\le 0.456k+4$.
The number of pairs from two lists is at most
$2^{0.912k+8}$ (`DropScan.both_pairs`). At either
of our deadlines the output for one prefix fits in
the space allowed for a list (`DropScan.room_for_window`).
-/

namespace Collatz.DropScan

open ResidueProduct Coordinated WordGrowth

variable {u v w z y : Word} {k x i h q t n : Nat}

theorem position_mod (p : matchesWord x u) : address u=x%2^u.length := by
  rw [word_iff,shifted_numerator,← Nat.dvd_add_iff_left (Nat.dvd_refl (2^u.length))] at p
  apply (binaryRoot_eq (odd_three_pow _) (Nat.mod_lt x (Nat.two_pow_pos u.length))).mpr
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd p

theorem queue_bound {xs : List Nat} (d : xs.Nodup)
    (p : ∀ x∈xs, x<2^k ∧ matchesWord x u) : xs.length≤2^(k-u.length) := by
  let ys := (List.range (2^(k-u.length))).map fun j => address u+2^u.length*j
  have s : xs ⊆ ys := by
    intro x l
    obtain ⟨a,b⟩ := p x l
    have m : x/2^u.length<2^(k-u.length) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
      exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
    exact List.mem_map.mpr ⟨x/2^u.length,List.mem_range.mpr m,by
      rw [position_mod b,Nat.mod_add_div]⟩
  simpa [ys] using d.length_le_of_subset s

theorem suffix_window {xs : List Word} (d : xs.Nodup)
    (p : ∀ v∈xs, v.length=n ∧ address (u++v)<2^k) :
    xs.length≤2^(k-u.length) := by
  let ys := xs.map fun v => address (u++v)
  have h : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ d
    intro a b f g m e
    exact m (List.append_cancel_left (address_inj
      (by rw [List.length_append,List.length_append,(p _ f).1,(p _ g).1]) e))
  have l : ∀ x∈ys, x<2^k ∧ matchesWord x u := by
    intro x a
    obtain ⟨v,r,rfl⟩ := List.mem_map.mp a
    exact ⟨(p _ r).2,(CleanReturn.match_append.mp (realizes_address (u++v))).1⟩
  simpa [ys] using queue_bound h l

def pieceBits (t : Nat) := 25*(quota t+1)/36+2

theorem cost_space {xs : List Word} (p : ∀ w∈xs, cost w≤quota t+1) (d : xs.Nodup) :
    xs.length<2^(pieceBits t) := piece_capacity p d

theorem first_cut_space (k : Nat) :
    pieceBits (horizon 150 k) ≤ 3581*k/10000+4 ∧
    pieceBits (horizon 191 k) ≤ 456*k/1000+4 := by
  unfold pieceBits quota horizon
  omega

theorem both_pairs (k : Nat) :
    2*pieceBits (horizon 150 k) ≤ 7162*k/10000+8 ∧
    2*pieceBits (horizon 191 k) ≤ 912*k/1000+8 := by
  obtain ⟨a,b⟩ := first_cut_space k
  omega

theorem room_for_window (k : Nat) (h : horizon 150 k≤t) (l : t≤2*n) :
    k-n ≤ k/4+1 ∧ k-n≤pieceBits t := by
  unfold horizon at h
  unfold pieceBits quota
  omega

end Collatz.DropScan

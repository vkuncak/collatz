import Collatz.StreamPartner

/-!
# The symmetry theorem

We can keep any set of total rise counts we like
(`keep` is supplied as an argument to the count).
Equivalently we may select ranges of final height. On the
block $N2^k+x$ with $N\ge1$ and $x<2^k$, exactly $h$ rises
put the endpoint in
$$
               [N3^h,(N+1)3^h).
$$
Indeed it is $N3^h+T^k(x)$, and the carry is below $3^h$.
These bands are disjoint. The partner preserves the band.
It need not preserve the individual endpoint.

In particular, among starts in any one such band the number
of paths with **peak at time $j$** equals the number having
**exactly $j$ heights above their start**. Take time zero on
one side of the symmetry.
-/

namespace Collatz.OrderWalk

def rows (N k i j : Nat) (keep : Nat → Bool) :=
  (List.range (2^k)).filter fun x =>
    keep (oddCount k (x+2^k*N)) && decide (rank k (x+2^k*N) i=j)

def number (N k i j : Nat) (keep : Nat → Bool) := (rows N k i j keep).length

variable {k i j x N h : Nat} {keep : Nat → Bool}

theorem member : x ∈ rows N k i j keep ↔
    x<2^k ∧ keep (oddCount k (x+2^k*N))=true ∧ rank k (x+2^k*N) i=j := by
  simp [rows]

theorem image (sep : PowerGap.Separation) (pos : 0<N) (l : i≤k)
    (p : x ∈ rows N k i j keep) :
    partner k i x ∈ rows N k j i keep ∧ partner k j (partner k i x)=x := by
  obtain ⟨small,ok,r⟩ := member.mp p
  have f := paired sep pos l small
  dsimp only at f
  rw [r] at f
  exact ⟨member.mpr ⟨f.2.1,by rwa [f.2.2.2.1],f.2.2.1⟩,f.2.2.2.2⟩

theorem injection (sep : PowerGap.Separation) (pos : 0<N) (l : i≤k)
    (j : Nat) (keep : Nat → Bool) : number N k i j keep≤number N k j i keep := by
  have distinct : ((rows N k i j keep).map (partner k i)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (show (rows N k i j keep).Nodup from
      List.filter_sublist.nodup List.nodup_range)
    intro x y a b ne eq
    apply ne
    rw [← (image sep pos l a).2,eq,(image sep pos l b).2]
  have sub : (rows N k i j keep).map (partner k i) ⊆ rows N k j i keep := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (image sep pos l hy).1
  simpa only [List.length_map,number] using distinct.length_le_of_subset sub

theorem symmetry (sep : PowerGap.Separation) (pos : 0<N) (a : i≤k) (b : j≤k)
    (keep : Nat → Bool) : number N k i j keep=number N k j i keep :=
  Nat.le_antisymm (injection sep pos a _ _) (injection sep pos b _ _)

theorem band (small : x<2^k) (N : Nat) :
    let h := oddCount k (x+2^k*N)
    let y := walk k (x+2^k*N)
    N*3^h≤y ∧ y<(N+1)*3^h := by
  dsimp only
  obtain ⟨e,a⟩ := walk_lift k x N
  have u : walk k x<3^oddCount k x := Stream.available_valid (Stream.low_state false x k 0 small)
  rw [e,a,Nat.mul_comm (3^_),Nat.succ_mul]
  omega

theorem apart (pos : 0<N) (l : i<j) : (N+1)*3^i≤N*3^j := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide) l))
  rw [Nat.pow_succ',← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem band_iff (pos : 0<N) (small : x<2^k) :
    let y := walk k (x+2^k*N)
    (N*3^h≤y ∧ y<(N+1)*3^h) ↔ oddCount k (x+2^k*N)=h := by
  have b := band small N
  dsimp only at *
  constructor
  · intro f
    rcases Nat.lt_trichotomy (oddCount k (x+2^k*N)) h with l|l|l
    · have := apart pos l; omega
    · exact l
    · have := apart pos l; omega
  · rintro rfl; exact b

theorem peak (k x j : Nat) :
    rank k x j=0 ↔ ∀ i, i≤k → walk i x≤walk j x := by
  simp [rank,List.countP_eq_zero,List.mem_range',Nat.lt_succ_iff]

theorem sample : number 1 5 2 3 (fun _ => true)=7 ∧ number 1 5 3 2 (fun _ => true)=7 :=
  by decide +kernel

end Collatz.OrderWalk

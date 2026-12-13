import Collatz.OneFall

/-!
# Building a start from a congruence

Many of our search problems take this form. We know an odd number
$A$, a correction $B$ and a number of bits $n$. We want the unique
integer $0\le d<2^n$ with
$$
  A d+B\equiv 0\pmod {2^n}.
$$
For instance, the one-fall test in Chapter 3 uses $A=3^a$ and $B=1$.
Trying every $d$ would take up to $2^n$ tests. We can solve the same
problem with $n$ choices between two digits.

Start with zero bits and $d=0$. Given $j$ correct digits, we can
either keep $d$ or add $2^j$. The latter adds the odd number $A$ to
$(Ad+B)/2^j$, so exactly one choice makes the quotient even. Keep
$d$ if the quotient is already even, and add the new bit otherwise.
-/

namespace Collatz.WordGrowth

/-- Solve $Ad+B=0$ modulo a power of two, one low bit at a time. An odd $A$ makes
each choice unique. -/
def binaryRoot (A B : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let d := binaryRoot A B j
    d + 2^j * ((A*d+B) / 2^j % 2)

theorem binaryRoot_lt (A B n : Nat) : binaryRoot A B n < 2^n := by
  induction n with
  | zero => simp [binaryRoot]
  | succ n ih =>
    rw [binaryRoot,Nat.pow_succ]
    dsimp only
    have edge : (A*binaryRoot A B n+B) / 2^n % 2 ≤ 1 := by omega
    have := Nat.mul_le_mul_left (2^n) edge
    omega

theorem binaryRoot_dvd {A : Nat} (odd : A%2 = 1) (B n : Nat) :
    2^n ∣ A*binaryRoot A B n+B := by
  induction n with
  | zero => simp
  | succ n ih =>
    let d := binaryRoot A B n
    obtain ⟨q,hq⟩ := ih
    have quo : (A*d+B) / 2^n = q := by
      unfold d
      rw [hq,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    change A*d+B = _ at hq
    rw [binaryRoot,Nat.pow_succ]
    change 2^n*2 ∣ A*(d + 2^n*((A*d+B)/2^n%2))+B
    rw [quo,Nat.mul_add,Nat.add_right_comm,hq,Nat.mul_left_comm A, ← Nat.mul_add]
    apply Nat.mul_dvd_mul_left
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,odd]
    omega

theorem residue_eq {A B n d z : Nat} (odd : A%2 = 1)
    (hi : d < 2^n) (hz : z < 2^n) (dv : 2^n ∣ A*d+B) (zv : 2^n ∣ A*z+B) :
    d = z := by
  have cop : Nat.Coprime (2^n) A :=
    Nat.Coprime.pow_left _ (by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,odd]; simp)
  have upper (x y : Nat) (lt : x < 2^n) (dx : 2^n ∣ A*x+B) (dy : 2^n ∣ A*y+B) :
      x ≤ y := by
    have q := Nat.dvd_sub dx dy
    rw [Nat.add_sub_add_right, ← Nat.mul_sub] at q
    have h := cop.dvd_of_dvd_mul_left q
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.le_of_dvd (by omega) h
    omega
  exact Nat.le_antisymm (upper _ _ hi dv zv) (upper _ _ hz zv dv)

theorem binaryRoot_eq {A B n d : Nat} (odd : A%2 = 1) (hi : d < 2^n) :
    binaryRoot A B n = d ↔ 2^n ∣ A*d+B :=
  ⟨fun h => h ▸ binaryRoot_dvd odd B n, fun h =>
    residue_eq odd (binaryRoot_lt _ _ _) hi (binaryRoot_dvd odd B n) h⟩

/-!
## One candidate for each possible fall position

Suppose we have $k$ bits and $k+1+u$ steps. Put the fall just after
$a$ rises. The odd factor $d$ of $x+1$ satisfies
$$
  d\le 2^{k-a}<2^{k-a+u+1}.
$$
So the congruence from `single_iff` specifies $d$ completely. Make
the candidate $2^a d-1$ and keep it if it fits the band. Filtering
this short list of $k+1$ candidates needs no orbit computation.

For $k=8$ and ten steps, $a=4$ gives $d=15$ because $81\cdot15+1$
is divisible by 64. Thus $x=239$. The full list below shows whether
there are any rivals with one fall.
-/

theorem odd_three_pow (a : Nat) : 3^a%2 = 1 := by
  rw [Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]

/-- The possible start for a single even input after $a$ rises. We still have to
check the bit length. -/
def candidate (k u a : Nat) :=
  2^a * binaryRoot (3^a) 1 (k-a+u+1) - 1

/-- All $k$-bit starts having exactly one even input in $k+1+u$ steps, found by
trying its position. -/
def singleStarts (k u : Nat) : List Nat :=
  ((List.range (k+1)).map (candidate k u)).filter
    (fun x => decide (2^(k-1) ≤ x ∧ x < 2^k))

theorem root_odd (a n : Nat) : binaryRoot (3^a) 1 (n+1)%2 = 1 := by
  have dv := binaryRoot_dvd (odd_three_pow a) 1 (n+1)
  have h := Nat.dvd_trans (show 2 ∣ 2^(n+1) from ⟨2^n,Nat.pow_succ'⟩) dv
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,odd_three_pow] at h
  omega

theorem candidate_factor (k u a : Nat) :
    candidate k u a+1 = 2^a*binaryRoot (3^a) 1 (k-a+u+1) := by
  have := root_odd a (k-a+u)
  have p := Nat.mul_pos (Nat.two_pow_pos a)
    (by omega : 0 < binaryRoot (3^a) 1 (k-a+u+1))
  unfold candidate
  omega

theorem candidate_one {k a : Nat} (ha : a ≤ k) (u : Nat) :
    falls (k+1+u) (candidate k u a) = 1 := by
  have h := (single_iff (candidate_factor k u a) (root_odd _ _) (k-a+u)).mpr
    (binaryRoot_dvd (odd_three_pow a) 1 _)
  rwa [show a+1+(k-a+u)=k+1+u by omega] at h

theorem single_complete {k x u : Nat} (hi : x < 2^k)
    (one : falls (k+1+u) x = 1) :
    ∃ a, a ≤ k ∧ candidate k u a = x := by
  obtain ⟨a,d,h,odd⟩ := split_twos_odd (by omega : 0 < x+1)
  have p : 2^a ≤ x+1 := by
    rw [h]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ha : a ≤ k := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    omega
  have db : d ≤ 2^(k-a) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
    rw [← h,← Nat.pow_add, Nat.add_sub_of_le ha]
    omega
  have up := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k-a < k-a+u+1)
  have dv := (single_iff h odd (k-a+u)).mp
    (by rwa [show a+1+(k-a+u)=k+1+u by omega])
  refine ⟨a,ha,?_⟩
  rw [candidate,(binaryRoot_eq (odd_three_pow a) (by omega : d < 2^(k-a+u+1))).mpr dv,← h]
  omega

theorem singleStarts_iff (k u x : Nat) :
    x ∈ singleStarts k u ↔ bits k x ∧ falls (k+1+u) x = 1 := by
  simp only [singleStarts,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq,bits]
  constructor
  · rintro ⟨⟨a,h,rfl⟩,size⟩
    exact ⟨size,candidate_one (by omega) u⟩
  · rintro ⟨sz,h⟩
    obtain ⟨a,ha,e⟩ := single_complete sz.2 h
    exact ⟨⟨a,by omega,e⟩,sz⟩

/-!
## Certifying the winner

The list for ten steps is $[239,159]$. The larger entry gives
$M(8,10)=4616$, beating the starting value 255. The proof inspects
nine possible fall positions and computes the orbit of the winner.
It never evaluates the maximum over all 128 starts.

In general a nonempty list gives the answer for $k\ge3$.
An empty list certifies that at least two falls are necessary.
-/

theorem single_search {k u z : Nat} (hk : 3 ≤ k)
    (found : (singleStarts k u).max? = some z) :
    bits k z ∧ ∀ x, bits k x → (walk (k+1+u) x = M k (k+1+u) ↔ x = z) := by
  obtain ⟨head,rest⟩ := List.max?_eq_some_iff.mp found
  obtain ⟨size,one⟩ := (singleStarts_iff _ _ _).mp head
  exact ⟨size,single_winner hk (by omega) size one
    (fun x sx h => rest x ((singleStarts_iff _ _ _).mpr ⟨sx,h⟩))⟩

theorem single_empty (k u : Nat) :
    singleStarts k u = [] ↔ ∀ x, bits k x → 2 ≤ falls (k+1+u) x := by
  constructor
  · intro miss x size
    have pos := compulsory size.2 (by omega : k < k+1+u)
    have := singleStarts_iff k u x
    rw [miss] at this
    simp [size] at this
    omega
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hit
    obtain ⟨sz,eq⟩ := (singleStarts_iff _ _ _).mp hit
    have := h _ sz
    omega

theorem eight_bits : M 8 10 = 4616 ∧ walk 10 255 = 1640 := by
  have found : (singleStarts 8 1).max? = some 239 := by decide +kernel
  obtain ⟨size,win⟩ := single_search (by decide) found
  have val : walk (8+1+1) 239 = M 8 (8+1+1) := (win _ size).mpr rfl
  exact ⟨val.symm.trans (by decide +kernel), by decide +kernel⟩

end Collatz.WordGrowth

import Collatz.WordComparison

/-!
# Reconstructing the running maximum from selected times

A row of the table $M(k,t)$ has a fixed start. In a block of
$L$ steps, we could retain just the state at greatest multiplier
(`WordShape.coefficientTime`). What if the row goes down and our
floor bound fails?

For the **running maximum over the band**, that failure does
not matter. Consider the first time a target height is reached
by anyone. Every winning start stays above the band after its
first step (`BandRecord.outside`). Thus the order comparison
applies right up to the winning time. Once a multiplier record
has appeared, its replacement at a later time is necessarily
higher. So it suffices to test one candidate from each row
in each block.

The argument uses the original $k$-bit starts throughout. It
does not permit a fresh choice of arbitrary $k$-bit starts
at the beginning of a later block.
-/

namespace Collatz.WordComparison

open WordGrowth BandRecord WordShape

/-- Actual height at the time maximizing the uncorrected multiplier. -/
def candidate (x n : Nat) := walk (coefficientTime x n) x

theorem candidate_le (x n : Nat) : candidate x n ≤ height x n :=
  (peak_spec x n).2.1 _ (coefficient_spec x n).1

theorem candidate_mono {x t n : Nat} (pos : 0 < x) (le : t ≤ n) :
    candidate x t ≤ candidate x n := by
  let i := coefficientTime x t
  let j := coefficientTime x n
  have it : i ≤ t := (coefficient_spec x t).1
  have jn : j ≤ n := (coefficient_spec x n).1
  by_cases e : i=j
  · change walk i x ≤ walk j x
    rw [e]; exact Nat.le_refl _
  have w := (coefficient_spec x n).2 i (by omega) e
  have ij : i < j := by
    apply Nat.lt_of_not_ge
    intro q
    have u := (coefficient_spec x t).2 j (by omega) (by exact Ne.symm e)
    have a := (weight_lt_iff q it).mp u
    have b := (weight_gt_iff q (Nat.le_trans it le)).mp w
    omega
  have h := increases (walk_pos pos i) ((weight_lt_iff (Nat.le_of_lt ij) jn).mp w)
  rw [show walk (j-i) (walk i x)=walk (i+(j-i)) x from (orbit_add _ _ _ _).symm,
      Nat.add_sub_of_le (Nat.le_of_lt ij)] at h
  exact Nat.le_of_lt h

theorem Accurate.covers {N L n x : Nat} (ok : Accurate N L) (pos : 0 < x)
    {t : Nat} (le : t ≤ n) (len : t ≤ L) (high : Floor N t x) :
    walk t x ≤ candidate x n := by
  have b := (peak_spec x t).2.1 _ (Nat.le_refl _)
  unfold height at b
  rw [← ok.peak pos len high] at b
  exact Nat.le_trans b (candidate_mono pos le)

/-- Running maximum through time $u$, including time zero. -/
def runningMax (k u : Nat) := bandMax k (fun x => height x u)

/-- One candidate on each original row in the block $[a,a+n]$. -/
def blockMax (k a n : Nat) := bandMax k (fun x => candidate (walk a x) n)

theorem running_spec {k : Nat} (hk : 0 < k) (u : Nat) :
    (∃ i, i ≤ u ∧ runningMax k u = M k i) ∧
    ∀ i, i ≤ u → M k i ≤ runningMax k u := by
  obtain ⟨⟨x,sx,e⟩,bound⟩ := band_spec hk (fun x => height x u)
  have h (i : Nat) (le : i ≤ u) : M k i ≤ runningMax k u := by
    obtain ⟨y,sy,v⟩ := (maximum hk i).1
    rw [v]
    exact Nat.le_trans ((peak_spec y u).2.1 _ le) (bound _ sy)
  refine ⟨⟨_,(peak_spec x u).1, Nat.le_antisymm ?_ (h _ (peak_spec x u).1)⟩,h⟩
  exact Nat.le_trans (Nat.le_of_eq e) ((maximum hk _).2 _ sx)

theorem block_le {k : Nat} (hk : 0 < k) (a n : Nat) :
    blockMax k a n ≤ runningMax k (a+n) := by
  obtain ⟨x,sx,e⟩ := (band_spec hk (fun x => candidate (walk a x) n)).1
  let j := coefficientTime (walk a x) n
  have h : j ≤ n := (coefficient_spec _ _).1
  have add : candidate (walk a x) n = walk (a+j) x := (orbit_add _ _ _ _).symm
  exact Nat.le_trans (Nat.le_of_eq (e.trans add))
    (Nat.le_trans ((maximum hk _).2 x sx) ((running_spec hk _).2 _ (by omega)))

theorem running_mono {k a b : Nat} (hk : 0 < k) (le : a ≤ b) :
    runningMax k a ≤ runningMax k b := by
  obtain ⟨i,lt,e⟩ := (running_spec hk a).1
  rw [e]
  exact (running_spec hk b).2 _ (by omega)

theorem record_spec {k : Nat} (hk : 0<k) (u : Nat) :
    ∃ t x, t ≤ u ∧ Fresh k t ∧ bits k x ∧ walk t x=M k t ∧ M k t=runningMax k u := by
  obtain ⟨i,le,e⟩ := (running_spec hk u).1
  obtain ⟨t,tl,reach,pre⟩ := BandRecord.first_hit (Nat.le_of_eq e)
  obtain ⟨x,sx,win⟩ := (maximum hk t).1
  exact ⟨t,x,by omega,fun j lt => Nat.lt_of_lt_of_le (pre j lt) reach,
    sx,win.symm,Nat.le_antisymm ((running_spec hk u).2 _ (by omega)) reach⟩

theorem Accurate.winner {N L t k x a n : Nat} (ok : Accurate N L) (hk : 0 < k)
    (floor : N ≤ 2^k) (fresh : Fresh k t) (sx : bits k x) (win : walk t x=M k t)
    (start : a ≤ t) (stop : t ≤ a+n) (len : n ≤ L) :
    M k t ≤ blockMax k a n := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1
  have high : Floor N t x := fun i lt _ =>
    Nat.le_trans floor (outside hk fresh sx win (i+1) (by omega) (by omega))
  have h := ok.covers (walk_pos pos a) (show t-a ≤ n by omega)
    (by omega) (subfloor high (by omega))
  rw [show walk (t-a) (walk a x)=walk (a+(t-a)) x from (orbit_add _ _ _ _).symm,
      Nat.add_sub_of_le start,win] at h
  exact Nat.le_trans h ((band_spec hk (fun y => candidate (walk a y) n)).2 _ sx)

/-!
## Exact formula at every deadline

Write $R(k,u)=\max_{0\le t\le u} M(k,t)$. On a first block
$[0,n]$ we get $R(k,n)$ from the candidates alone. To extend
the deadline from $a$ to $a+n$ take the larger of $R(k,a)$
and the best candidate for the new block. As long as each
block fits the comparison range, the **total** horizon is
unrestricted. The result concerns a running maximum. A fixed
column without a new record may have a quite different winner.
-/

theorem Accurate.first_block {N L k n : Nat} (ok : Accurate N L) (hk : 0 < k)
    (floor : N ≤ 2^k) (len : n ≤ L) :
    runningMax k n = blockMax k 0 n := by
  obtain ⟨t,x,le,fresh,sx,w,e⟩ := record_spec hk n
  rw [← e]
  refine Nat.le_antisymm (ok.winner hk floor fresh sx w (Nat.zero_le _) (by omega) len) ?_
  rw [e,← Nat.zero_add n]
  simpa using block_le hk 0 n

theorem Accurate.extend {N L k n : Nat} (ok : Accurate N L) (hk : 0 < k)
    (floor : N ≤ 2^k) (len : n ≤ L) (a : Nat) :
    runningMax k (a+n) = max (runningMax k a) (blockMax k a n) := by
  refine Nat.le_antisymm ?_ (Nat.max_le.mpr
    ⟨running_mono hk (by omega),block_le hk a n⟩)
  obtain ⟨t,x,le,fresh,sx,w,e⟩ := record_spec hk (a+n)
  rw [← e]
  by_cases h : a ≤ t
  · exact Nat.le_trans (ok.winner hk floor fresh sx w h le len) (Nat.le_max_right _ _)
  exact Nat.le_trans ((running_spec hk _).2 t (by omega)) (Nat.le_max_left _ _)

end Collatz.WordComparison

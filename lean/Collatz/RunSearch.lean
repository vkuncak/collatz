import Collatz.RunWindow
import Collatz.FallLengths

/-!
# Search through a band of millions of table sizes

Take $k=22$, $L=2$. There are $2^{22}$ possible
cutoffs $2^{22}\le N<2^{23}$. Which tables miss
new records at steps 24, 25 and 26?

Reuse the [one-fall search](results.html#r-one-search)
on 23-bit starts. It solves 24 congruences, one for
a first fall after each possible initial climb length
from 0 through 23. Keep only the starts $x$
with $3(x+1)\ge2^{24}$ and return $N=x+1$.

There are just two answers, **7,456,540 and 7,643,136**.
The largest gives more than a record in its own table.
Its final row 7,643,135 wins the whole 23-bit band
at step 26. We obtain $M(23,26)=96\,499\,056\,779$.
The proof checks a short list and evaluates one path.
The check is by kernel reduction (`Multiplier.maximum23`).

In general this takes $k+2$ candidate positions for
$2^k$ possible tables. We are counting the positions
tested, not bounding the bit cost of each test.
-/

namespace Collatz.Multiplier

open WordGrowth

variable {k L x N : Nat}

def runCutoffs (k L : Nat) : List Nat :=
  ((singleStarts (k+1) L).filter (fun x => decide (2^(k+2)≤3*(x+1)))).map (·+1)

theorem cutoffs_length (k L : Nat) : (runCutoffs k L).length≤k+2 := by
  rw [runCutoffs,List.length_map]
  refine Nat.le_trans (List.length_filter_le ..) ?_
  rw [singleStarts]
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem cutoffs_high (p : 1≤k) (h : 2≤L) :
    x+1 ∈ runCutoffs k L ↔ bits (k+1) x ∧ HighColumn k L x := by
  simp only [runCutoffs,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Nat.add_right_cancel_iff,exists_eq_right,singleStarts_iff]
  constructor
  · rintro ⟨⟨u,q⟩,r⟩
    exact ⟨u,(window_size p h u).mpr ⟨q,r⟩⟩
  rintro ⟨u,q⟩
  obtain ⟨v,w⟩ := (window_size p h u).mp q
  exact ⟨⟨u,v⟩,w⟩

theorem cutoffs_iff (p : 1≤k) (h : 2≤L) :
    N ∈ runCutoffs k L ↔ 2^k≤N ∧ N<2^(k+1) ∧ MissedRun N (k+2) L := by
  cases N with
  | zero =>
    simp [runCutoffs]
  | succ x =>
    rw [cutoffs_high p h]
    constructor
    · rintro ⟨b,q⟩
      exact ⟨Nat.le_trans (show 2^k≤x from b.1) (Nat.le_succ x),(window_run p h b).mp q⟩
    rintro ⟨l,u,m⟩
    have z : 2^k≠x+1 := by
      intro e
      have v := m 0 (Nat.zero_le _)
      rw [← e] at v
      exact no_first_dyadic k v
    have b : bits (k+1) x := ⟨show 2^k≤x by omega,by omega⟩
    exact ⟨b,(window_run p h b).mpr ⟨u,m⟩⟩

theorem cutoffs_winner (p : 1≤k) (h : 2≤L)
    (e : (runCutoffs k L).max?=some (x+1)) :
    bits (k+1) x ∧ ∀ v, bits (k+1) v → (walk (k+2+L) v=M (k+1) (k+2+L) ↔ v=x) := by
  obtain ⟨j,g⟩ := List.max?_eq_some_iff.mp e
  obtain ⟨b,y⟩ := (cutoffs_high p h).mp j
  refine ⟨b,?_⟩
  have q := high_fall p b y
  have top (v) (a : bits (k+1) v) (w : walk (k+2+L) v=M (k+1) (k+2+L)) :
      v=x := by
    have r := (maximum (Nat.succ_pos k) (k+2+L)).2 x b
    rw [← w] at r
    have i : HighColumn k L v :=
      Nat.lt_of_lt_of_le y (Nat.mul_le_mul_left _ (Nat.succ_le_succ r))
    have l := g _ ((cutoffs_high p h).mpr ⟨a,i⟩)
    apply Nat.le_antisymm (by omega)
    exact Nat.le_of_not_gt fun s => Nat.not_lt_of_ge r
      (one_leader (by omega : k+1<k+2+L) s (Nat.le_of_lt b.2) q)
  obtain ⟨u,c,d⟩ := (maximum (Nat.succ_pos k) (k+2+L)).1
  have z := top u c d.symm
  subst u
  exact fun v a => ⟨top v a,fun e => by rw [e,d]⟩

theorem cutoffs22 : runCutoffs 22 2=[7456540,7643136] := by decide +kernel

theorem maximum23 : M 23 26=96499056779 := by
  have q := cutoffs_winner (k:=22) (L:=2) (x:=7643135) (by decide) (by decide)
    (by rw [cutoffs22];decide)
  have e := (q.2 _ q.1).mpr rfl
  exact e.symm.trans (by decide +kernel)

/-!
# Rare table sizes in almost every band

We have bounded the number of cutoffs in a single
band. What if we count the bands themselves?

Write $b=k+1$ for the bit length and fix $L\ge2$.
The previous search lists at most $b+1$ cutoffs
among the $2^{b-1}$ possible values of $N$.
But [Chapter 5](results.html#r-near) provides
one-fall starts near the top of almost every band.
Take $g=2$ and $s=L+1$ in that argument. The
upper quarter of the full range clears our height
threshold. Therefore in a block of $2B^j$ consecutive
bit lengths starting at $C\ge5+(L+3)j$, where
$B=2^{L+3}$, at most $2(B-1)^j$ have **no** such cutoff.

**Two density theorems.** For fixed $L\ge2$, almost
all bit lengths contain at least one such table, yet
almost all individual cutoffs have no such run. For
the first assertion, fix $j$ and cover a long interval
by blocks of the stated size. The initial segment and
the final partial block are negligible. Now let $j$
increase. For the second assertion, sum the list lengths
over all bands below $2^b$. The count grows at most
quadratically in $b$. Both [limits](results.html#r-run-density)
are checked in Mathlib.

**Further consequence [NoLean].** The [earlier
argument](results.html#r-near-limit) also permits
growing run lengths. The report gives the range.
-/

theorem near_cutoff (p : 1≤k) (h : 2≤L) (u : Near 2 (L+1) (k+1)) :
    ∃ N, N ∈ runCutoffs k L := by
  obtain ⟨x,b,g,q⟩ := u
  have z : 2^(k+1) = 2^(k+1-2)*4 := by
    rw [show 4=2^2 by decide,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have a : 2^(k+2)≤3*(x+1) := by rw [Nat.pow_succ 2 (k+1)];omega
  refine ⟨x+1,(cutoffs_high p h).mpr ⟨b,(window_size p h b).mpr ⟨?_,a⟩⟩⟩
  rwa [show k+2+L=k+1+(L+1) by omega]

theorem empty_bands {j C : Nat} (h : 2≤L) (g : 5+(L+3)*j≤C)
    (bad : List Nat) (d : bad.Nodup)
    (f : ∀ b ∈ bad, C≤b ∧ b<C+2*(2^(L+3))^j ∧ runCutoffs (b-1) L=[]) :
    bad.length≤2*(2^(L+3)-1)^j := by
  rw [show L+3=2+(L+1) by omega] at f g ⊢
  refine near_count (by decide : 0<2) (Nat.succ_pos L) g bad d ?_
  intro b a
  obtain ⟨u,v,w⟩ := f b a
  refine ⟨u,v,?_⟩
  intro e
  obtain ⟨N,q⟩ := near_cutoff (show 1≤b-1 by omega) h (by
    rw [Nat.sub_add_cancel (by omega)]
    exact e)
  rw [w] at q
  contradiction

end Collatz.Multiplier

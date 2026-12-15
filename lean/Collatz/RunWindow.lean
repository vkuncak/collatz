import Collatz.RunFrequency

/-!
# Return to the fixed-time maximum

The run test is also a result about unusually **high
trajectories of the original map**. No inverse estimate
is needed to state the height test. For a $(k+1)$-bit
start $x$, $k\ge1$, look at the single comparison
$$
       2^L\big(T^{k+2+L}(x)+1\big)>3^{k+L}.
$$

**Theorem.** For $L\ge2$ this holds exactly when the
table ending on row $x$ has $x+1<2^{k+1}$ and misses
$L+1$ consecutive new records starting at time $k+2$.

For example, take $k=4$, $L=2$. The test is
$4(T^8(x)+1)>729$. The path from 27 passes, and
so the table with 28 rows has the three misses.
The largest five-bit start 31 fails. This compares
**one endpoint** in one column to a statement about
the entire history of a table.

First exclude two falls using `WordGrowth.charged_upper`.
There is at least one fall by $k+2$.
The top row $2^{k+1}-1$ is excluded because a single
fall there would require $3^{k+1}+1$ divisible by
eight, which never happens.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {a k r m x L : Nat}

def HighColumn (k L x : Nat) := 3^(k+L)<2^L*(walk (k+2+L) x+1)

theorem high_fall (p : 1≤k) (b : bits (k+1) x) (g : HighColumn k L x) :
    falls (k+2+L) x=1 := by
  have u := compulsory b.2 (show k+1<k+2+L by omega)
  by_cases e : 2≤falls (k+2+L) x
  · have v := charged_upper e
    rw [show k+2+L-2=k+L by omega, Nat.pow_add 2, Nat.mul_assoc] at v
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k+1 by omega)
    have t : x+2^2≤2^(k+2) := by
      have := b.2
      rw [Nat.pow_succ 2 (k+1)]
      omega
    have q := Nat.mul_le_mul_left (3^(k+L)) t
    rw [Nat.mul_comm _ (2^(k+2))] at q
    exact (Nat.not_lt_of_ge (Nat.le_trans v q)
      (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos _))).elim
  omega

theorem top_two_falls (h : 2≤L) (u : x+1=2^(k+1)) :
    falls (k+2+L) x≠1 := by
  intro p
  have z := (single_iff (show x+1=2^(k+1)*1 by simpa using u)
    (by decide) L).mp p
  have d : 8 ∣ 3^(k+1)*1+1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 3≤L+1 by omega)) z
  rw [Nat.mul_one,Nat.dvd_iff_mod_eq_zero,Nat.add_mod] at d
  rcases three_eight (k+1) with q|q <;> rw [q] at d <;> contradiction

theorem cutoff_factor (b : bits (k+1) x) (j : x+1<2^(k+1)) :
    ∃ a r m, x+1=2^a*m ∧ m%2=1 ∧ 2^r≤m ∧ m<2^(r+1) ∧ k=a+r := by
  obtain ⟨a,m,f,h⟩ := split_twos_odd (show 0<x+1 by omega)
  have p : a≤k := by
    have z := Nat.le_mul_of_pos_right (2^a) (show 0<m by omega)
    apply Nat.le_of_not_gt
    intro g
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤a by omega)
    omega
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le p
  subst k
  refine ⟨a,r,m,f,h,?_,?_,rfl⟩
  · have l : 2^(a+r)≤x := b.1
    rw [Nat.pow_add] at l
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans l (by omega)) (Nat.two_pow_pos a)
  rw [f,Nat.add_assoc a r, Nat.pow_add] at j
  exact Nat.lt_of_mul_lt_mul_left j

theorem two_initial (b : m<2^(r+1)) (h : 2≤L)
    (d : 2^(r+2+L) ∣ 3^a*m+1) : 2≤a := by
  have p := Nat.le_of_dvd (Nat.succ_pos _) d
  have q := Nat.pow_le_pow_right (by decide : 0<2) (show r+1+3≤r+2+L by omega)
  rw [Nat.pow_add 2 (r+1)] at q
  by_cases g : 2≤a
  · exact g
  have w := Nat.pow_le_pow_right (by decide : 0<3) (show a≤1 by omega)
  have := Nat.mul_le_mul_right m w
  omega

theorem pushed_height (b : bits (k+1) x) (q : falls (k+2+L) x=1) :
    HighColumn k L x ↔ 3^k≤walk (k+2) x := by
  have p := compulsory b.2 (show k+1<k+2 by omega)
  rw [falls_add] at q
  have h := (PeakTail.climb ((no_falls L (walk (k+2) x)).mp (by omega))).2
  unfold HighColumn
  rw [show walk (k+2+L) x=walk L (walk (k+2) x) from orbit_add ..,h,
    Nat.pow_add 3,Nat.mul_comm (3^k)]
  exact ⟨fun g => Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left g),
    fun g => Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le g) (Nat.pow_pos (by decide))⟩

/-!
# The same condition in three forms

After exactly one fall the last $L$ steps are rises.
This lets us move the height test back to time $k+2$
(`Multiplier.pushed_height`). It is exactly the test
against the old record. Equivalently, the cutoff must
lie in the upper two thirds of the interval from
$2^k$ to $2^{k+1}$ and the path must have one fall.

The restriction $L\ge2$ ensures that the fall comes
after at least two rises. It also keeps the very last
start of the band out of the answer.
-/

theorem window_size (p : 1≤k) (h : 2≤L) (b : bits (k+1) x) :
    HighColumn k L x ↔ falls (k+2+L) x=1 ∧ 2^(k+2)≤3*(x+1) := by
  have aux (q : falls (k+2+L) x=1) :
      HighColumn k L x ↔ 2^(k+2)≤3*(x+1) := by
    have j : x+1<2^(k+1) := by
      have z := b.2
      have : x+1≠2^(k+1) := fun e => top_two_falls (k:=k) (x:=x) h e q
      omega
    obtain ⟨a,r,m,f,o,l,u,rfl⟩ := cutoff_factor b j
    have d := (tail_fall f o).mp q
    have d' := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right (r+2) L)) d
    rw [pushed_height b q,beats_old_peak f o (two_initial u h d) d',
      Nat.add_assoc a r,Nat.pow_add 2 a (r+2),f,Nat.mul_left_comm 3]
    exact ⟨Nat.mul_le_mul_left _,fun w => Nat.le_of_mul_le_mul_left w (Nat.two_pow_pos _)⟩
  exact ⟨fun g => ⟨high_fall p b g,(aux (high_fall p b g)).mp g⟩,fun z => (aux z.1).mpr z.2⟩

theorem window_run (p : 1≤k) (h : 2≤L) (b : bits (k+1) x) :
    HighColumn k L x ↔ x+1<2^(k+1) ∧ MissedRun (x+1) (k+2) L := by
  by_cases j : x+1<2^(k+1)
  · obtain ⟨a,r,m,f,o,l,w,rfl⟩ := cutoff_factor b j
    rw [window_size p h b,tail_fall f o,run_test f o l w,
      Nat.add_assoc a r 2,Nat.pow_add 2 a (r+2),f,Nat.mul_left_comm 3]
    constructor
    · rintro ⟨d,z⟩
      exact ⟨by omega, two_initial w h d,Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _),d⟩
    rintro ⟨_,_,z,d⟩
    exact ⟨d,Nat.mul_le_mul_left _ z⟩
  have z := b.2
  exact ⟨fun g => (top_two_falls (k:=k) (x:=x) h (by omega) (high_fall p b g)).elim,
    fun g => (j g.1).elim⟩

/-!
# A threshold for $M$ itself

Take the maximum over all the starts of that bit
length (`WordGrowth.M`). The previous test gives
$$
  2^L\big(M(k+1,k+2+L)+1\big)>3^{k+L}
$$
**if and only if** some cutoff $2^k\le N<2^{k+1}$
misses $L+1$ consecutive records from step $k+2$.
For the reverse implication we must exclude the
bottom cutoff $2^k$, whose last row has only $k$
bits. It cannot supply a missed record at $k+2$
(`Multiplier.no_first_dyadic`).
-/

theorem maximum_run (p : 1≤k) (h : 2≤L) :
    3^(k+L)<2^L*(M (k+1) (k+2+L)+1) ↔
      ∃ N, 2^k≤N ∧ N<2^(k+1) ∧ MissedRun N (k+2) L := by
  obtain ⟨⟨x,b,e⟩,g⟩ := maximum (Nat.succ_pos k) (k+2+L)
  constructor
  · intro w
    rw [e] at w
    obtain ⟨j,v⟩ := (window_run p h b).mp w
    exact ⟨x+1,Nat.le_trans (show 2^k≤x from b.1) (Nat.le_succ _),j,v⟩
  rintro ⟨N,l,u,v⟩
  have c : 2^k<N := by
    by_cases j : N=2^k
    · subst N
      exact (no_first_dyadic k (v 0 (Nat.zero_le _))).elim
    omega
  have z : bits (k+1) (N-1) := ⟨show 2^k≤N-1 by omega,by omega⟩
  have a := (window_run p h z).mpr (by rw [Nat.sub_add_cancel (by omega)];exact ⟨u,v⟩)
  exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ (Nat.succ_le_succ (g _ z)))

end Collatz.Multiplier

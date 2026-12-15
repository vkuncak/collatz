import Collatz.FallSum

/-!
# Checking a range without visiting each start

If $x<2^s$, then $x+1$ is in $[1,2^s]$. The congruence
determines it exactly as
$$
                2^s-(C\bmod 2^s).
$$
Notice that a zero residue gives $2^s$
(`FallResidue.cut_value`).

Compute the $s$ residues $u_i=(2r)^i\bmod 2^s$.
For each single $u_i$, require the resulting $x+1$
to exceed $N$ (`FallResidue.noSingle`). Then every
$x<N$ has at least two falls if $N<2^s$.
For each $u_i+2u_j$, require $x+1\le D$ or $x+1>N$
(`FallResidue.noPair`). Thus any two-fall path starting
below $N$ starts below $D$.

The square includes pairs in the wrong order. This
can cause a rejection, but an accepted check covers
all real pairs. We only need acceptance here.
-/

namespace Collatz.FallResidue

open WordGrowth

variable {r x t i j n v D N k y : Nat}

def residues (t r : Nat) := (List.range t).map (fun i => (2*r)^i%2^t)

def noSingle (t r N : Nat) : Bool :=
  (residues t r).all fun a => decide (N<2^t-a)

def noPair (t r D N : Nat) : Bool :=
  let l := residues t r
  l.all (fun a => l.all (fun b =>
    let v := 2^t - (a+2*b)%2^t
    decide (v≤D ∨ N<v)))

theorem cut_value {c : Nat} (h : 2^t ∣ x+1+c) (l : x<2^t) :
    2^t-c%2^t=x+1 := by
  rcases Nat.lt_or_eq_of_le (show x+1≤2^t by omega) with b|b
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_of_lt b] at h
    have d := Nat.mod_lt c (Nat.two_pow_pos t)
    have u : 2^t ≤ x+1+c%2^t := by
      apply Nat.le_of_not_gt
      intro m
      rw [Nat.mod_eq_of_lt m] at h
      omega
    rw [Nat.mod_eq_sub_mod u,Nat.mod_eq_of_lt (by omega)] at h
    omega
  rw [b,Nat.dvd_add_right (Nat.dvd_refl _)] at h
  rw [b,Nat.mod_eq_zero_of_dvd h,Nat.sub_zero]

theorem no_single {s : Nat} (h : 3*r=1+2^t*s) (p : N<2^t)
    (ok : noSingle t r N) (e : x<N) : 2≤falls t x := by
  have z1 : 0<falls t x := by
    apply Nat.lt_of_not_ge
    intro u
    have := Nat.le_of_dvd (by omega) ((no_falls t x).mp (by omega))
    omega
  apply Nat.le_of_not_gt
  intro u
  obtain ⟨i,g,w⟩ := sum_single r (by omega : falls t x=1)
  have q := scaled_word s h x
  rw [w] at q
  have a := cut_value q (Nat.lt_trans e p)
  have d := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨i,List.mem_range.mpr g,rfl⟩)
  exact Nat.not_lt_of_ge (show 2^t-(2*r)^i%2^t≤N by omega) (of_decide_eq_true d)

theorem no_pair {s : Nat} (h : 3*r=1+2^t*s) (p : N≤2^t)
    (ok : noPair t r D N) (e : x<N) (u : falls t x=2) : x<D := by
  obtain ⟨i,j,ij,g,w⟩ := sum_pair r u
  have q := scaled_word s h x
  rw [w] at q
  have a := cut_value q (Nat.lt_of_lt_of_le e p)
  have d := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  have f := of_decide_eq_true (List.all_eq_true.mp d _
    (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,Nat.mul_mod_mod,Nat.add_mod_mod] at f
  omega

/-!
## Exercise 47.1

**Statement.** Use $s=5$, $r=11$ and start 7.
The successive inputs are $7,11,17,26,13$.
What does the single-residue formula recover?

<details class="proof" markdown="1">
<summary>Solution</summary>

The only fall has three preceding rises.
$22^3\bmod32=24$ and $32-24=8$. This is the
shifted start $7+1$.

</details>
-/

end Collatz.FallResidue

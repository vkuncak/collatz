import Collatz.FirstBand
import Collatz.ProfileVolume

/-!
# How far can we extend the computation?

The exact profile needs more ternary digits at every step.
For a long computation we would like to keep the exact first
part and put a bound on **everything discovered later**.
A first arrival still has to win at every earlier time.
This makes the last few known widths useful even when the
deadline is far beyond the bit length.

Here is the counting step. Suppose all winning sources at
step $d$ have positive prefix growth (`BandRecord.Growing`).
They use at most $W_d$ remainders modulo $2^d$, where
$W_d$ counts `BandRecord.active`. Repeat these remainders
over enough blocks to cover $[0,N)$. In particular, if
$d=20j$ and $2^d\le N$, the width is at most $2N/2^j$.
This follows from the binary word estimate in Chapter 7.
-/

namespace Collatz.FirstRows

open BandRecord

theorem First.large {x t N : Nat} (h : First T N t x) (p : 0<t) : N≤2*x := by
  have a := (h.prefix p).outside (by decide : 0<1)
  change N≤T x at a
  unfold T at a
  split at a <;> omega

theorem First.stays {x t N : Nat} (h : First T N t x) (i : Nat) (le : i≤t) :
    x ≤ walk i x := by
  by_cases a : i=0
  · subst i; exact Nat.le_refl _
  exact Nat.le_trans (Nat.le_of_lt h.1) ((h.prefix le).outside (by omega))

theorem active_residue {x d : Nat} (g : Growing d x) : x%2^d ∈ active d := by
  refine mem_active.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  intro i l p
  have e : oddCount i (x%2^d) = oddCount i x := by
    rw [← Modification.binary_odd_mod (x%2^d),Nat.mod_mod_of_dvd x
      (Nat.pow_dvd_pow 2 l),Modification.binary_odd_mod]
  rw [e]
  exact g _ l p

theorem width_cover {N d b : Nat} (cover : N ≤ b*2^d)
    (g : ∀ x, First T N d x → Growing d x) :
    width T N d ≤ b*(active d).length := by
  let lift := fun r => (List.range b).map (fun i => r+2^d*i)
  have size (a : List Nat) : (a.flatMap lift).length = b*a.length := by
    induction a with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
      simp [lift,Nat.add_comm]
  rw [← size]
  apply (unique_rows _ _ _).length_le_of_subset
  intro x h
  have v := mem_rows.mp h
  have k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr (Nat.lt_of_lt_of_le v.1 cover)
  exact List.mem_flatMap.mpr ⟨_,active_residue (g x v),List.mem_map.mpr
    ⟨_,List.mem_range.mpr k,Nat.mod_add_div x _⟩⟩

theorem active_twenty (j : Nat) : 2^j*(active (20*j)).length ≤ 2^(20*j) := by
  by_cases p : j=0
  · subst j; decide
  rw [active_eq (by omega : 0<20*j)]
  suffices f : (2^j*(tree (20*j) (20*j)).length)^20 ≤ (2^(20*j))^20 from
    Nat.le_of_not_gt (fun bad => Nat.not_lt_of_ge f (Nat.pow_lt_pow_left bad (by decide)))
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (tree_size _ _))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_twenty {j N : Nat} (le : 2^(20*j)≤N)
    (g : ∀ x, First T N (20*j) x → Growing (20*j) x) :
    2^j*width T N (20*j) ≤ 2*N := by
  let m := 2^(20*j)
  have small := Nat.mod_lt N (Nat.two_pow_pos (20*j))
  have e := Nat.div_add_mod N m
  have cov : N ≤ (N/m+1)*2^(20*j) := by
    change N ≤ (N/m+1)*m
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/m)]
    unfold m at *
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (width_cover cov g))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (active_twenty j))
  change (N/m+1)*m ≤ _
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/m)]
  unfold m at *
  omega

/-!
## Summing over blocks

After step $20i$ the next twenty widths are each no larger
than the width at that step. Summing $40N/2^i$ from $i=j$
onwards costs at most $80N/2^j$. We only need this width
bound through the last full block $m$ available. We pay for
all remaining steps at its rate. When the deadline $h$ is
at most $2^{m-j}$ that costs at most $2N/2^j$ more.

The theorem `FirstRows.tail_volume` has a width hypothesis.
In the Mathlib development we discharge it for every $N$
with $2^{20m+1}\le N$. The same bound applies to any subset
of the new destinations, such as the ones below a fixed
height.
-/

theorem extra (f : Nat → Nat) (N i r : Nat) :
    volume f N (i+r) ≤ volume f N i + r*width f N i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a := width_anti f N (show i ≤ i+r+1 by omega)
    rw [← Nat.add_assoc,increment,Nat.succ_mul]
    omega

theorem blocks {f : Nat → Nat} {N j m : Nat} (le : j≤m)
    (h : ∀ i ≤ m, 2^i*width f N (20*i) ≤ 2*N) :
    2^j*volume f N (20*m) ≤ 2^j*volume f N (20*j)+80*N := by
  by_cases eq : j=m
  · subst j; omega
  · have ih := blocks (j:=j+1) (by omega : j+1≤m) h
    have one := Nat.mul_le_mul_left (2^j) (extra f N (20*j) 20)
    have u := h j (by omega)
    rw [Nat.mul_add,Nat.mul_left_comm (2^j) 20,← Nat.mul_succ,Nat.succ_eq_add_one] at one
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at ih
    omega

termination_by m-j

theorem tail_volume {f : Nat → Nat} {N j m t : Nat} (le : j≤m) (limit : 2^j*t≤2^m)
    (h : ∀ i ≤ m, 2^i*width f N (20*i) ≤ 2*N) :
    2^j*volume f N t ≤ 2^j*volume f N (20*j)+82*N := by
  have a := volume_mono (f:=f) (Nat.le_refl N) (Nat.le_add_left t (20*m))
  have b := Nat.mul_le_mul_left (2^j) (Nat.le_trans a (extra f N (20*m) t))
  rw [Nat.mul_add,← Nat.mul_assoc (2^j) t] at b
  have c := Nat.mul_le_mul_right (width f N (20*m)) limit
  have d := h m (Nat.le_refl _)
  have e := blocks le h
  omega

theorem below_increment (N t B : Nat) :
    below N (t+1) B ≤ below N t B + width T N (t+1) := by
  rw [below,seen,List.filter_append,List.length_append]
  apply Nat.add_le_add_left
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [width,layer])

theorem below_extra {N t u B : Nat} (le : t≤u) :
    below N u B + volume T N t ≤ below N t B + volume T N u := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k h ih =>
    have a := below_increment N k B
    rw [Nat.succ_eq_add_one,increment]
    omega

/-!
## The limiting experiment

Here is what these estimates give. At time $t$ put
$C_t=\sum_{r<3^t}P_t(r)/6^t$ using `FirstRows.mass`.
This is precisely the count per start at cutoff $6^t$.
Start **all** the rows $0\le x<N$ at once. Let the deadline
$h$ and the cutoff $N$ tend to infinity with $h^{20}/N\to0$.
Then
$
   \frac{V(N,h)}{N} \longrightarrow C=\sup_t C_t.
$
The chapter on modifying the map provided the word estimate.
Here paths always take the original shortcut, even at 1.

Why do two limits cause no difficulty? Round the cutoff to
multiples of $6^{20j}$ at the fixed time $20j$. The rounding
error in the ratio goes to zero. All later discoveries up
to $h$ cost at most $82/2^j$ in that ratio by the block
argument. We can take $j$ as large as we like. This also
gives an effective procedure for approximating $C$. The
[limit theorem](results.html#r-volume-limit) is checked
in the separate Mathlib project.

The same argument counts distinct values below a rational
multiple of $N$. This gives a distribution of **heights**
with one vote for each visited number. A single very high
record might have little effect on this distribution.

**Open question** What happens if one takes the entire
trajectory from each start? If even one row escapes, the
total is infinite from then on as the cutoff grows. Even
for terminating trajectories we would still need to bound
very late discoveries.
-/

end Collatz.FirstRows

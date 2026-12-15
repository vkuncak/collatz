import Collatz.RelativeCost
import Collatz.DiscoveryWidth

/-!
# One correction list for all future records

Can we repair the estimate without running all the starts?
Use the table $0\le x<2^k$ with $k>0$. Its maximum **through**
time $n$ is also the running maximum (`WordComparison.runningMax`)
from the $k$-bit band. Every height missed by the inverse
profile must come from the very top of the table, at every
deadline. We can use [the binary search tree](results.html#r-record-tree)
to discard even more of those rows.

The next three steps give an explicit list. The numerical
constants keep the integer inequalities short. They are
not thought to be optimal.

## How many low bits can vary?

Put $r=\lfloor(k-2)/40\rfloor$ for $k\ge2$. With $m=8r$
we have $A=3\cdot32^m<2^k$ and $2^r B<2^{11} A$, since
$2\cdot29^8<32^8$. When $r\ge12$ the previous estimate
therefore confines every miss to the last $2^{k+11-r}$
rows. For smaller $k$ we can always take the upper half
since [a new arrival](Chapter13.html) after time zero must
start there.

Write $d$ for the smaller of $k-1$ and $k+11-r$
(`Multiplier.suffixBits`). Take $r=0$ at $k=1$.
Only the low $d$ bits of a missing height's first row
can vary. Its other bits are ones.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord WordGrowth WordComparison

variable {k d r n x y i : Nat}

theorem by_blocks (r : Nat) :
    2^r*arcError (8*r) < 2^11*arcScale (8*r) := by
  unfold arcScale arcError
  rw [Nat.pow_mul 29, Nat.pow_mul 32, Nat.mul_left_comm, ← Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3712
    (Nat.pow_le_pow_left (by decide +kernel : 2*29^8≤32^8) r))
      (Nat.mul_lt_mul_of_pos_right (by decide : 3712<2^11*3) (Nat.pow_pos (Nat.pow_pos (by decide))))

theorem dyadic_strip (p : 12≤r) (a : 40*r+2≤k)
    (h : ¬Predicted (2^k) n (walk n x)) : 2^r*(2^k-x)≤2^11*2^k := by
  have c := by_blocks r
  have t : 2*arcError (8*r)<arcScale (8*r) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^11)
    rw [← Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p)) c
  have b : arcScale (8*r)<2^k := by
    unfold arcScale
    rw [show 32=2^5 from rfl,← Nat.pow_mul]
    have v := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [Nat.pow_add] at v
    rw [show 5*(8*r)=40*r by omega]
    have := Nat.two_pow_pos (40*r)
    omega
  have u := missed_row t b (Nat.le_refl n) rfl h
  apply Nat.le_of_mul_le_mul_left _ (arcScale_pos (8*r))
  calc
    _ = 2^r*(arcScale (8*r)*(2^k-x)) := by ac_rfl
    _ ≤ 2^r*(arcError (8*r)*2^k) := Nat.mul_le_mul_left _ u
    _ = 2^r*arcError (8*r)*2^k := (Nat.mul_assoc ..).symm
    _ ≤ 2^11*arcScale (8*r)*2^k := Nat.mul_le_mul_right _ (Nat.le_of_lt c)
    _ = _ := by ac_rfl

def suffixBits (k : Nat) := min (k-1) (k+11-(k-2)/40)

theorem enough_bits (k : Nat) : suffixBits k≤k-1 ∧ 40*suffixBits k≤39*k+482 := by
  unfold suffixBits
  omega

theorem strip_source (h : First T (2^k) n x) (b : ¬Predicted (2^k) n (walk n x)) (p : 0<n) :
    2^k-x ≤ 2^(suffixBits k) := by
  have a := h.band p
  have e : 0<k := by
    unfold bits at a
    by_cases f : k=0
    · simp [f] at a
      omega
    omega
  have f : 2^k=2^(k-1)*2 := by
    conv => lhs;rw [show k=k-1+1 by omega,Nat.pow_succ]
  suffices u : 2^k-x ≤ 2^(k-1) by
    by_cases t : (k-2)/40≤12
    · rwa [show suffixBits k=k-1 by unfold suffixBits;omega]
    let r := (k-2)/40
    have m : 12≤r := by unfold r;omega
    have l : 40*r+2≤k := by unfold r;omega
    have g := dyadic_strip m l b
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    rw [← Nat.pow_add,show r+suffixBits k=11+k by unfold suffixBits r;omega,Nat.pow_add]
    exact g
  have := a.1
  omega

/-!
## Fill these bits with the old search tree

There are **no misses** through time $k$. The cutoff is
then a whole number of binary periods. A true first arrival
at any later time must be at least $2^k$ after each of
its first $d$ steps. By the [prefix test](results.html#r-record-tree),
its multiplier exceeds one on every nonempty prefix through
length $d$. Only the low $d$ bits matter for this test.

Keep the passing residues (`BandRecord.active`) and add
$2^k-2^d$ to each. This produces our list of starts
(`Multiplier.recoveryRows`). For positive $d$ this residue
list equals the recursively pruned tree `BandRecord.tree`
with both parameters $d$. For $d=0$ the only residue is zero.
-/

theorem full_prediction (l : n≤k) (a : y ∈ seen T (2^k) n) :
    Predicted (2^k) n y := by
  have f : 2^k=2^(k-n)*2^n := by rw [← Nat.pow_add,Nat.sub_add_cancel l]
  rw [f,profile_exact] at a
  rw [Predicted,f,Nat.mul_comm (2^(k-n)),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)

def recoveryRows (k : Nat) :=
  let d := suffixBits k
  (active d).map (fun u => 2^k-2^d+u)

theorem recovery_inside (p : 0<k) (a : x ∈ recoveryRows k) : bits k x := by
  obtain ⟨u,l,rfl⟩ := List.mem_map.mp a
  have s := (mem_active.mp l).1
  have b := Nat.pow_le_pow_right (by decide : 0<2) (enough_bits k).1
  have f : 2^k=2^(k-1)*2 := by
    conv => lhs;rw [show k=k-1+1 by omega,Nat.pow_succ]
  unfold bits
  omega

theorem end_remainder {K m : Nat} (pos : 0<m) (a : m∣K)
    (l : x<K) (b : K-x≤m) : K-m+x%m=x := by
  have e : m≤K := Nat.le_of_dvd (by omega) a
  have w := Nat.sub_add_cancel e
  have u : m∣K-m := Nat.dvd_sub a (Nat.dvd_refl m)
  let v := x-(K-m)
  have h : x%m=v := by
    calc
      _ = (v+(K-m))%m := by rw [show v+(K-m)=x by unfold v;omega]
      _ = v%m := by obtain ⟨j,t⟩ := u;rw [t,Nat.add_mul_mod_self_left]
      _ = _ := Nat.mod_eq_of_lt (by unfold v;omega)
  omega

theorem unpredicted_first (a : First T (2^k) n x) (b : ¬Predicted (2^k) n (walk n x)) :
    x ∈ recoveryRows k := by
  have f : k<n := Nat.lt_of_not_ge fun l => b (full_prediction l
    (all_seen.mpr ⟨x,n,a.1,Nat.le_refl _,rfl⟩))
  have p : 0<n := by omega
  have t := strip_source a b p
  have d : suffixBits k≤k := Nat.le_trans (enough_bits k).1 (by omega)
  have g := growing_after (a.band p) d (fun i pos l =>
    (a.prefix (show i≤n by omega)).outside pos)
  exact List.mem_map.mpr ⟨_,active_residue g,
    end_remainder (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 d) a.1 t⟩

/-!
## Size of the list

The binary counting bound gives length at most $2^{19d/20}$.
Since $40d\le39k+482$, the length to power 800 is at most
$2^{741k+9158}$. In terms of the table size $N=2^k$ the
bound is $O(N^{741/800})$. It bounds the number of extra
**forward rows**. Computing inverse profiles can still
be expensive. This is not a time bound for the whole search.
-/

theorem active_size (d : Nat) : (active d).length^20 ≤ 2^(19*d) := by
  cases d with
  | zero => decide
  | succ d => rw [active_eq (by omega)];exact tree_size _ _

theorem recovery_size (k : Nat) : (recoveryRows k).length^20 ≤ 2^(19*suffixBits k) := by
  unfold recoveryRows
  rw [List.length_map]
  exact active_size _

set_option exponentiation.threshold 800 in
theorem recovery_power (k : Nat) : (recoveryRows k).length^800 ≤ 2^(741*k+9158) := by
  have q := Nat.pow_le_pow_left (recovery_size k) 40
  rw [← Nat.pow_mul,← Nat.pow_mul] at q
  have := (enough_bits k).2
  exact Nat.le_trans q (Nat.pow_le_pow_right (by decide) (by omega))

/-!
## Recovering the maximum and the dates

Include a height by time $n$ if it is predicted or visited
by then on one of the listed rows (`Multiplier.recovered`).
Predictions are sound. Conversely, if the prediction misses
a height, it also missed that height on the true first date.
So the start of the first arrival is on our list.

This recovers the full set (`FirstRows.seen`) and hence
the running maximum and **all** first dates, for every
deadline with the very same list. For the maximum at a
specified time (`WordGrowth.M`) an old height can win
again. Its first date does not say when it will return.
-/

def recovered (k n y : Nat) := Predicted (2^k) n y ∨
  ∃ x ∈ recoveryRows k, ∃ i≤n, walk i x=y

instance (k n y : Nat) : Decidable (recovered k n y) := by
  unfold recovered
  infer_instance

theorem recovered_iff (p : 0<k) : recovered k n y ↔ y ∈ seen T (2^k) n := by
  constructor
  · rintro (a | ⟨x,m,i,l,e⟩)
    · exact predicted_sound a
    exact all_seen.mpr ⟨x,i,(recovery_inside p m).2,l,e⟩
  intro a
  by_cases f : Predicted (2^k) n y
  · exact Or.inl f
  obtain ⟨i,l,v⟩ := mem_seen.mp a
  obtain ⟨x,h,e⟩ := mem_layer.mp v
  subst y
  exact Or.inr ⟨x,unpredicted_first h (fun g => f (predicted_later g l)),i,l,rfl⟩

theorem recovery_maximum (p : 0<k) (n b : Nat) :
    runningMax k n ≤ b ↔ ∀ y, recovered k n y → y≤b := by
  rw [FirstRows.maximum_iff p]
  simp only [recovered_iff p]

theorem recovery_date (p : 0<k) :
    y ∈ layer T (2^k) n ↔ recovered k n y ∧ ∀ t<n, ¬recovered k t y := by
  simp only [recovered_iff p]
  constructor
  · intro h
    refine ⟨mem_seen.mpr ⟨n,Nat.le_refl _,h⟩,?_⟩
    intro t l a
    obtain ⟨x,b,rfl⟩ := mem_layer.mp h
    obtain ⟨z,i,q,r,e⟩ := all_seen.mp a
    have := (b.2 i (by omega) z q e).1
    omega
  rintro ⟨a,h⟩
  obtain ⟨t,l,b⟩ := mem_seen.mp a
  have e : n=t := Nat.le_antisymm (Nat.le_of_not_gt fun u => h t u
    (mem_seen.mpr ⟨t,Nat.le_refl _,b⟩)) l
  rwa [e]

/-!
## Exercise 24.3

**Statement.** Take $k=5$. At step 9 the start 31 gives
137 and its profile is 2187. Does the prediction work?
Which rows does the correction list contain? Check also
the record at time 14.

<details class="proof" markdown="1">
<summary>Solution</summary>

The test requires $512\cdot137<32\cdot2187$. The two
sides are 70144 and 69984, so it fails. Here $d=4$.
The residues are 7, 11 and 15. Add 16 to get 23, 27 and
31. The last row supplies the missing 137 and also the
new record 350 at step 14, which the profile misses too.

</details>
-/

theorem missing_record :
    recoveryRows 5=[23,27,31] ∧
    walk 9 31=137 ∧ profile 9 137=2187 ∧ ¬Predicted 32 9 137 ∧ recovered 5 9 137 ∧
    walk 14 31=350 ∧ runningMax 5 13 < 350 ∧ runningMax 5 14=350 ∧
    ¬Predicted 32 14 350 ∧ recovered 5 14 350 := by
  decide +kernel

end Collatz.Multiplier

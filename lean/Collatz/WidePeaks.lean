import Collatz.TwoLongRuns

/-!
# An isolated peak near the maximum at every large time

Can the comparison window grow with time? Return to
[the maximum](Chapter01.html) $M(k,t)$ over $k$-bit starts.
We will exhibit a $k$-bit start with a whole neighborhood of
$k$-bit starts on each side. At **both** times $k-1$ and $k$
it dominates that neighborhood by a large factor. Its height
is within a factor of 6 of the first maximum and 18 of the second.

## A margin on both sides

Use $n$ steps and $n+1$-bit starts. Each parity word occurs
exactly once. If it starts with $a$ rises and a fall, $x+1$
is an odd multiple of $2^a$. Both edges of the shifted interval
are multiples of $2^{a+1}$, so there is space to compare all
starts within $2^m$ for $m<a$.
-/

namespace Collatz.Neighbors

open WordGrowth

def insideBand (k m x : Nat) : Prop :=
  2^(k-1)+2^m ≤ x ∧ x+2^m < 2^k

theorem twoRuns.margins {a b x m n : Nat} (run : twoRuns a b x)
    (high : bits (n+1) x) (time : a<n) (room : m<a) :
    insideBand (n+1) m x := by
  obtain ⟨w,f,o,_⟩ := run
  have s := Nat.pow_lt_pow_right (by decide : 1<2) room
  have p := Nat.two_pow_pos a
  have l : 2^n = 2^a*2^(n-a) := by rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt time)]
  have u : 2^(n+1) = 2^a*(2^(n-a)*2) := by rw [Nat.pow_succ,l,Nat.mul_assoc]
  obtain ⟨lo,hi⟩ := high
  rw [Nat.add_sub_cancel,l] at lo
  rw [u] at hi
  have left : 2^(n-a)<w := by
    by_cases small : w≤2^(n-a)
    · have := Nat.mul_le_mul_left (2^a) small
      omega
    omega
  have right : w<2^(n-a)*2 := by
    have e := Nat.le_of_mul_le_mul_left (show 2^a*w ≤ 2^a*(2^(n-a)*2) by omega) p
    omega
  have v := Nat.mul_le_mul_left (2^a) left
  have z := Nat.mul_le_mul_left (2^a) right
  rw [Nat.mul_succ] at v z
  unfold insideBand
  rw [Nat.add_sub_cancel,u,l]
  omega

theorem insideBand.size {k m x : Nat} (p : insideBand k m x) :
    bits k x :=
  ⟨Nat.le_trans (Nat.le_add_right ..) p.1,Nat.lt_of_le_of_lt (Nat.le_add_right ..) p.2⟩

theorem insideBand.neighbor {k m x y : Nat} (p : insideBand k m x)
    (h : closeTo m x y) : bits k y := by
  unfold bits
  unfold insideBand at p
  unfold closeTo at h
  constructor <;> omega

/-!
## Choosing the center

Let $n=a+1+b$. The [one-fall test](results.html#r-one-search)
asks for an odd number $w$ solving
$$
  3^a w+1\equiv0\pmod {2^{b+1}}.
$$
Use the least nonnegative solution and add $2^{b+1}$.
The new $w$ still solves the same congruence, and the start
$x=2^a w-1$ is now in the desired band. This choice uses one
modular inverse (`WordGrowth.binaryRoot`). There is no search
over the interval of starts.
-/

def peakStart (a b : Nat) :=
  2^a * (binaryRoot (3^a) 1 (b+1) + 2^(b+1)) - 1

theorem peakStart_spec (a b : Nat) : bits (a+1+b+1) (peakStart a b) ∧
    twoRuns a b (peakStart a b) := by
  let w := binaryRoot (3^a) 1 (b+1)
  have o : w%2=1 := root_odd _ _
  have hi : w<2^(b+1) := binaryRoot_lt ..
  have low := Nat.mul_pos (Nat.two_pow_pos a) (show 0<w by omega)
  have up := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos a)
  have p : peakStart a b+1 = 2^a*(w+2^(b+1)) := by
    change 2^a*(w+2^(b+1))-1+1=_
    rw [Nat.mul_add]
    omega
  constructor
  · rw [Nat.mul_add] at p
    have e : 2^(a+1+b)=2^a*2^(b+1) := by
      rw [← Nat.pow_add,show a+1+b=a+(b+1) by omega]
    unfold bits
    rw [Nat.add_sub_cancel,Nat.pow_succ,e]
    omega
  · refine ⟨_,p,by rw [Nat.pow_succ]; omega,?_⟩
    rw [Nat.mul_add,Nat.add_right_comm]
    exact Nat.dvd_add (binaryRoot_dvd (odd_three_pow a) 1 _) (Nat.dvd_mul_left ..)

theorem upper_band_iff {d n x : Nat} (sz : bits (n+1) x) (room : d<n) :
    falls n x ≤ d ↔ 3^(n-d) ≤ walk n x := by
  rw [budget_iff sz (by omega : d+2 ≤ n+1),Nat.add_sub_cancel,Nat.mul_comm _ (2^n)]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _),Nat.mul_le_mul_left _⟩

theorem upper_band_same {d n x y : Nat} (hx : bits (n+1) x) (hy : bits (n+1) y)
    (room : d<n) (budget : falls n x ≤ d) (hit : walk n y=walk n x) :
    falls n y=falls n x := by
  by_cases h : falls n y ≤ falls n x
  · have e := (upper_band_iff hx (Nat.lt_of_le_of_lt (Nat.le_trans h budget) room)).mpr
      (by rw [← hit]; exact (upper_band_iff hy
        (Nat.lt_of_le_of_lt (Nat.le_trans h budget) room)).mp (Nat.le_refl _))
    omega
  · have e := (upper_band_iff hy (Nat.lt_of_le_of_lt budget room)).mpr
      (by rw [hit]; exact (upper_band_iff hx
        (Nat.lt_of_le_of_lt budget room)).mp (Nat.le_refl _))
    omega

theorem last_two {n x : Nat} (sz : bits (n+1) x) (len : 1<n) (one : falls n x=1) :
    M (n+1) n+1 ≤ 6*walk n x ∧ M (n+1) (n+1)+1 ≤ 18*walk (n+1) x := by
  have high := (upper_band_iff sz len).mp (Nat.le_of_eq one)
  have last : walk n x ≤ 2*walk (n+1) x := by
    rw [show walk (n+1) x=T (walk n x) from orbit_succ _ _ _,T]
    split <;> omega
  have e : 3^n = 3^(n-1)*3 := by
    rw [← Nat.pow_succ,show (n-1).succ = n by omega]
  rw [before_cut (Nat.zero_lt_succ n) (Nat.le_succ n),
      before_cut (Nat.zero_lt_succ n) (Nat.le_refl _),
      show n.succ-n = 1 by omega,Nat.pow_one,Nat.sub_self,Nat.pow_zero,Nat.mul_one,
      Nat.pow_succ,e]
  omega

theorem two_deadlines {a b m g n x : Nat} (t : a+1+b=n)
    (sz : bits (n+1) x) (run : twoRuns a b x)
    (first : span (2+g) m ≤ a) (second : span (2+g) (2*(2+g)) ≤ b) :
    insideBand (n+1) m x ∧
    M (n+1) n+1 ≤ 6*walk n x ∧ M (n+1) (n+1)+1 ≤ 18*walk (n+1) x ∧
    standsOut n (2^m) (3^g) (x-2^m) = true ∧
    standsOut (n+1) (2^m) (3^g) (x-2^m) = true := by
  have room := Nat.lt_of_lt_of_le (span_pos _ _) first
  have lb := Nat.lt_of_lt_of_le (span_pos _ _) second
  have one := (twoRuns_iff.mp run).2.2
  rw [t] at one
  have inside := run.margins sz (by omega) room
  have left := inside.1
  rw [Nat.add_sub_cancel] at left
  have inBand := sz.1
  rw [Nat.add_sub_cancel] at inBand
  have lft : 2^m ≤ x := Nat.le_trans (Nat.le_add_left ..) left
  have big : 2^(2+g+1) ≤ x := Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (show 2+g+1≤n by omega)) inBand
  have h := last_two sz (by omega) one
  refine ⟨inside,h.1,h.2,window_passes run first second (by omega)
    (by omega) big (by omega),window_passes run first second (by omega) ?_ big (by omega)⟩
  have := split_count 1 (walk n x)
  rw [falls_add]
  omega

/-!
## An old friend with two new comparisons

The [eight-bit example](results.html#r-one-search) was 239.
With $a=4,b=2$ the construction gives that very start.
Look at the five starts from 237 to 241. The middle entry
is largest at both times, by more than a factor of three.

| Start | Step 7 | Step 8 |
| --- | --- | --- |
| 237 | 152 | 76 |
| 238 | 152 | 76 |
| 239 | 1367 | 2051 |
| 240 | 53 | 80 |
| 241 | 17 | 26 |

This small example can be checked directly. The general
length condition below is only sufficient.
-/

theorem near_239 : peakStart 4 2 = 239 ∧
    (List.range 5).map (fun i => walk 7 (237+i)) = [152,152,1367,53,17] ∧
    (List.range 5).map (fun i => walk 8 (237+i)) = [76,76,2051,80,26] ∧
    standsOut 7 2 3 237 ∧ standsOut 8 2 3 237 := by decide +kernel

/-!
## One start, two times

Put $F=g+2$. Choose $a$ to be the minimum allowed for the
first climb and devote all remaining positions, apart from the
fall and the last step, to the second climb. Thus it suffices to
have
$$
 k\ge \operatorname{span}(F,m)+
 \operatorname{span}(F,2F)+2 .
$$
The last step can cost one extra fall. At time $k-1$ we have
$T^{k-1}(x)\ge3^{k-2}$. At time $k$ this value can at worst
be halved. Compare these estimates with $M(k,k-1)+1=2\cdot3^{k-1}$
and $M(k,k)+1=3^k$.

For example, set $g=1$. For **every** $k\ge 15m+122$ the
constructed center exceeds three times its neighbors to distance
$2^m$ at both times (`Neighbors.wide_peak`). Thus the radius
may grow exponentially in the number of steps.
-/

def needed (m g : Nat) := span (2+g) m + span (2+g) (2*(2+g)) + 2

def center (k m g : Nat) :=
  let a := span (2+g) m
  peakStart a (k-a-2)

def wideAt (k m g x : Nat) : Prop :=
  insideBand k m x ∧
  M k (k-1)+1 ≤ 6*walk (k-1) x ∧ M k k+1 ≤ 18*walk k x ∧
  standsOut (k-1) (2^m) (3^g) (x-2^m) = true ∧
  standsOut k (2^m) (3^g) (x-2^m) = true

theorem wide_peak {k m g : Nat} (h : needed m g ≤ k) :
    wideAt k m g (center k m g) := by
  let a := span (2+g) m
  let b := k-a-2
  change wideAt k m g (peakStart a b)
  unfold needed at h
  have last : span (2+g) (2*(2+g)) ≤ b := by unfold b a; omega
  have sz : a+1+b+1=k := by unfold b a; omega
  rw [← sz]
  obtain ⟨size,runs⟩ := peakStart_spec a b
  exact two_deadlines rfl size runs (Nat.le_refl _) last

theorem times_three (m : Nat) : needed m 1 = 15*m+122 := by
  change 15*(m+1)+15*7+2=_
  omega

/-!
## Can both the radius and the factor grow?

Yes. For $k\ge64\cdot4^g$ the radius can be $2^{2^g}$ and the
factor $3^g$ simultaneously. The conclusion is uniform over
all larger $k$, with the start computed from $k$ and $g$.
For example, $g=5$ gives a factor of 243 throughout a window
of more than eight billion starts. The proof never enumerates
this window. This theorem asks for one start near the maximum.
The [earlier count](results.html#r-peak-rate) concerns many
distinct heights on a different scale.
-/

theorem enough_time (g : Nat) : needed (2^g) g ≤ 64*4^g := by
  have q : 2*g+6 ≤ 6*2^g := by
    induction g with
    | zero => decide
    | succ g ih => rw [Nat.pow_succ]; omega
  unfold needed span
  rw [← Nat.mul_add,show 2+g+1=3+g by omega,Nat.pow_add,show 4^g=2^g*2^g by
    rw [← Nat.mul_pow]]
  have p := Nat.mul_le_mul (show 2^3*2^g-1 ≤ 8*2^g by omega)
    (show 2^g+1+(2*(2+g)+1) ≤ 7*2^g by omega)
  have u : 8*2^g*(7*2^g)=56*(2^g*2^g) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm (2^g) 7,← Nat.mul_assoc]
  rw [u] at p
  have := Nat.mul_pos (Nat.two_pow_pos g) (Nat.two_pow_pos g)
  omega

theorem growing_peak {k g : Nat} (h : 64*4^g ≤ k) :
    wideAt k (2^g) g (center k (2^g) g) :=
  wide_peak (Nat.le_trans (enough_time g) h)

/-!
## Why not take the actual maximizer?

The upper edge of the band has no room on its right. There
is also a problem on its left. At time $k$ the start $2^k-1$
has shifted height $3^k$, and its immediate predecessor has
shifted height $3^{k-1}$. Their ordinary heights have ratio
tending to three. A single long climb does not give a growing
factor even at distance one.
-/

theorem top_pair (n : Nat) :
    walk (n+1) (2^(n+1)-1)+1 = 3^(n+1) ∧
    walk (n+1) (2^(n+1)-2)+1 = 3^n := by
  have p := Nat.two_pow_pos n
  constructor
  · simpa using (odd_run_shift (u:=2^(n+1)-1) (r:=n+1) (w:=1)
      (by rw [Nat.mul_one]; have := Nat.two_pow_pos (n+1); omega))
  · change walk n (T (2^(n+1)-2))+1=_
    have eq : T (2^(n+1)-2)+1 = 2^n*1 := by
      rw [T,Nat.pow_succ,Nat.mul_one]
      split <;> omega
    simpa using odd_run_shift eq

end Collatz.Neighbors

import Collatz.ShiftBridge
import Collatz.WordGrowth

/-!
# Which part of a path certifies a smaller start?

Pick a positive reference size $A$ and a positive integer $W$.
We want to reach $WA-1$ from a source strictly below $A-1$.
For example take $A=2^L$ and $W=3^h$. Then the reference start is
a Mersenne number.

A path of $t$ steps with $q$ rises has multiplier $3^q/2^t$.
If this is greater than $W$, the path certifies that its own
start is small. Indeed the shifted value at the end is at least
the multiplier times the shifted start. But an additive correction
may let a smaller source reach the target even if the multiplier
is too low. Must some **suffix** of that same path certify a
smaller source?

Suppose every suffix has multiplier at most $W$
(`ShiftBridge.SuffixBound`). Each fall adds $1/2$ to the shifted
value after multiplication by $1/2$. By the time we finish, that
addition contributes at most $W/2$. With $f$ falls the entire
correction at the endpoint is at most $fW/2$. The key comparison
is between this small additive correction and the distance of
the whole multiplier from $W$.
-/

namespace Collatz.LastSource

open ShiftBridge WordGrowth

/-- The multiplier of this path beats the prescribed factor. -/
def Gain (t x W : Nat) : Prop := 2^t * W < 3^oddCount t x

/-- There is a nonempty final part of this path whose
multiplier beats the prescribed factor. -/
def HasSuffix (t x W : Nat) : Prop :=
  ∃ i, i<t ∧ Gain (t-i) (walk i x) W

theorem small {t x W A : Nat} (hit : walk t x+1=W*A)
    (g : Gain t x W) : x+1<A := by
  have e := identity t x
  rw [hit, ← Nat.mul_assoc] at e
  apply Nat.lt_of_not_ge
  intro bad
  have high := Nat.mul_le_mul_left (2^t*W) bad
  exact (Nat.not_lt_of_ge (by omega : 3^oddCount t x*(x+1) ≤ 2^t*W*(x+1)))
    (Nat.mul_lt_mul_of_pos_right g (by omega))

theorem has_or_bound {W : Nat} (pw : 0<W) (t x : Nat) :
    HasSuffix t x W ∨ SuffixBound t x W := by
  by_cases s : HasSuffix t x W
  · exact .inl s
  refine .inr ?_
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · simpa [oddCount] using (show 1≤W by omega)
  · exact Nat.le_of_not_gt (fun h => s ⟨_,lt,h⟩)

theorem extract {t x W A : Nat} (hit : walk t x+1=W*A)
    (s : HasSuffix t x W) :
    ∃ i, i<t ∧ walk i x+1<A ∧ walk (t-i) (walk i x)+1=W*A ∧
      Gain (t-i) (walk i x) W := by
  obtain ⟨i,lt,g⟩ := s
  have endpt : walk (t-i) (walk i x)+1=W*A := by
    change orbit T (t-i) (orbit T i x)+1=W*A
    rw [← orbit_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
    exact hit
  exact ⟨i,lt,small endpt g,endpt,g⟩

/-!
## When the correction cannot make up the difference

Write $B=2^t W$ and $Q=3^q$. If $B>Q$ and $Q<c(B-Q)$,
the relative shortfall is greater than $1/(c+1)$. If the
start is at most $A-1$, the shortfall costs more than
$AW/(c+1)$ at the endpoint. So $f(c+1)\le 2A$ rules out
the possibility that every suffix has multiplier at most $W$.
-/

theorem shortfall {A B Q C x f c : Nat} (hi : x+1≤A)
    (hit : B*A=Q*(x+1)+C) (low : 2*C≤f*B)
    (room : Q<c*(B-Q)) : 2*A < f*(c+1) := by
  have bq : Q < B := Nat.lt_of_not_ge (fun h => by
    rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero] at room; omega)
  have m := Nat.mul_le_mul_left Q hi
  have e := Nat.sub_mul B Q A
  have order := Nat.mul_le_mul_right A (Nat.le_of_lt bq)
  have base : (B-Q)*A ≤ C := by omega
  have st : B<(c+1)*(B-Q) := by rw [Nat.add_mul,Nat.one_mul]; omega
  have nz : 0<f := by
    have : 0<(B-Q)*A := Nat.mul_pos (by omega) (by omega)
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.zero_mul] at low
    omega
  have t := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 base) low)
    (Nat.mul_lt_mul_of_pos_left st nz)
  rw [Nat.mul_comm (B-Q) A, ← Nat.mul_assoc, ← Nat.mul_assoc] at t
  exact Nat.lt_of_mul_lt_mul_right t

/-- The parameter `c` may depend on the actual number of rises.
Only the full word needs a power comparison. -/
theorem suffix_of_gap {A W t x c : Nat} (pw : 0<W)
    (hit : walk t x+1=W*A) (hi : x+1≤A)
    (gap : ¬ Gain t x W → 3^oddCount t x < c*(2^t*W-3^oddCount t x))
    (budget : falls t x*(c+1)≤2*A) : HasSuffix t x W := by
  rcases has_or_bound pw t x with s|bound
  · exact s
  have e := identity t x
  rw [hit, ← Nat.mul_assoc] at e
  have no : ¬ Gain t x W := Nat.not_lt_of_ge (bound 0 (Nat.zero_le _))
  exact False.elim ((Nat.not_lt_of_ge budget) (shortfall hi e (even_bound bound) (gap no)))

/-!
## One comparison for many paths

A uniform gap certificate (`GapThrough`) compares pure powers of
two and three. For a target $3^h A-1$, divide both terms in the
comparison by the smaller of $3^q$ and $3^h$. The reduced form uses
the exponent $q-h$ if it is positive, and zero otherwise.
-/

/-- A relative bound whenever the power of two is the larger one.
Only the positive periods through `N` and exponents at most the
period are used. -/
def GapThrough (N c : Nat) : Prop :=
  ∀ t b, 0<t → t≤N → b≤t → 3^b<2^t → 3^b<c*(2^t-3^b)

theorem scaled_gap {N c t q : Nat} (g : GapThrough N c) (ht : 0<t)
    (upper : t≤N) (cnt : q≤t) (h : Nat) (le : 3^q ≤ 2^t * 3^h) :
    3^q<c*(2^t*3^h-3^q) := by
  have odd (i : Nat) : 3^i%2=1 := by
    rw [Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  have even : 2^t%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤t by omega))
  rcases Nat.le_total h q with high|low
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le high
    rw [Nat.pow_add,Nat.mul_comm (3^h) (3^b)] at le ⊢
    have l := Nat.le_of_mul_le_mul_right le (Nat.pow_pos (by decide))
    have lt : 3^b<2^t := by have := odd b; omega
    have a := Nat.mul_lt_mul_of_pos_right (g t b ht upper (by omega) lt)
      (Nat.pow_pos (n:=h) (by decide : 0<3))
    rw [Nat.mul_assoc,Nat.sub_mul] at a
    exact a
  · have lt : 1<2^t := Nat.one_lt_two_pow (by omega)
    have a := g t 0 ht upper (Nat.zero_le _) lt
    rw [Nat.pow_zero] at a
    have b := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (n:=q) (by decide : 0<3))
    rw [Nat.one_mul,Nat.mul_assoc,Nat.sub_mul,Nat.one_mul] at b
    exact Nat.lt_of_lt_of_le b (Nat.mul_le_mul_left c (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) low)) _))

theorem suffix {N c t x h A : Nat} (g : GapThrough N c)
    (ht : 0<t) (upper : t≤N) (hit : walk t x+1=3^h*A) (hi : x+1≤A)
    (budget : falls t x*(c+1)≤2*A) : HasSuffix t x (3^h) := by
  have cnt := split_count t x
  exact suffix_of_gap (Nat.pow_pos (by decide)) hit hi
    (fun ng => scaled_gap g ht upper (by omega) h (Nat.le_of_not_gt ng)) budget

/-- With the horizon fixed, existence of a smaller source is equivalent
to existence of a path certified by its multiplier alone. The time in
the second assertion can be shorter. -/
theorem criterion {N c h A : Nat} (g : GapThrough N c)
    (budget : N*(c+1)≤2*A) :
    (∃ t x, 0<x ∧ 0<t ∧ t≤N ∧ walk t x+1=3^h*A ∧ x+1<A) ↔
    (∃ t x, 0<x ∧ 0<t ∧ t≤N ∧ walk t x+1=3^h*A ∧ Gain t x (3^h)) := by
  constructor
  · rintro ⟨t,x,hx,ht,up,hit,less⟩
    have cnt := split_count t x
    have room := Nat.le_trans (Nat.mul_le_mul_right (c+1) (show falls t x≤N by omega)) budget
    have s := suffix g ht up hit (by omega) room
    obtain ⟨i,lt,_,e,gain⟩ := extract hit s
    exact ⟨t-i,walk i x,walk_pos hx i,by omega,by omega,e,gain⟩
  · rintro ⟨t,x,hx,ht,up,hit,gain⟩
    exact ⟨t,x,hx,ht,up,hit,small hit gain⟩

/-!
## Counting only the falls

A close comparison between $3^q$ and $2^t W$ is possible only
when there are many rises. If $8q \le 5t$, use $3^5=243<256=2^8$.
Already for $t=1$, the eighth power of $3^q/2^t$ is at most
$243/256<(200/201)^8$. Otherwise fewer than three eighths of the
steps are falls. This distinction saves a factor of $8/3$ in
the budget for the close comparisons.
-/

theorem few_rises {t q : Nat} (ht : 0<t) (low : 8*q≤5*t) :
    201*3^q < 200*2^t := by
  have a : 256*(3^q)^8 ≤ 243*(2^t)^8 := by
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm q,Nat.mul_comm t]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) low)) ?_
    rw [Nat.pow_mul,Nat.pow_mul]
    change 256*243^t ≤ 243*256^t
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht)
    rw [e,Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm 256 243]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have high := Nat.mul_le_mul_left (201^8) a
  have b := Nat.mul_lt_mul_of_pos_right (show 201^8*243 < 200^8*256 by decide)
    (show 0<(2^t)^8 from Nat.pow_pos (Nat.pow_pos (by decide)))
  have v : (201*3^q)^8 < (200*2^t)^8 := by
    rw [Nat.mul_pow,Nat.mul_pow]
    omega
  exact Nat.lt_of_not_ge (fun bad => (Nat.not_le_of_gt v) (Nat.pow_le_pow_left bad _))

theorem weak_gap {t q W : Nat} (ht : 0<t) (low : 8*q≤5*t) (pw : 0<W) :
    3^q < 200*(2^t*W-3^q) := by
  have hi := few_rises ht low
  have aux := Nat.le_mul_of_pos_right (2^t) pw
  omega

theorem suffix_precise {N c t x h A : Nat} (g : GapThrough N c)
    (ht : 0<t) (upper : t≤N) (hit : walk t x+1=3^h*A) (hi : x+1≤A)
    (coarse : N*201≤2*A) (fine : 3*N*(c+1)≤16*A) : HasSuffix t x (3^h) := by
  have cnt := split_count t x
  by_cases low : 8*oddCount t x ≤ 5*t
  · exact suffix_of_gap (c:=200) (Nat.pow_pos (by decide)) hit hi
      (fun _ => weak_gap ht low (Nat.pow_pos (by decide))) (by omega)
  have m := Nat.mul_le_mul_right (c+1) (show 8*falls t x ≤ 3*N by omega)
  rw [Nat.mul_assoc] at m
  exact suffix g ht upper hit hi (by omega)

/-- A minimum on a closed path cannot have the strictly smaller
source just extracted. No least-period assumption is needed. -/
theorem no_return {N c P x : Nat} (g : GapThrough N c)
    (hp : 0<P) (cyc : walk P x=x) (minimum : ∀ i, i<P → x≤walk i x)
    (coarse : N*201≤2*(x+1)) (fine : 3*N*(c+1)≤16*(x+1)) : N<P := by
  apply Nat.lt_of_not_ge
  intro le
  have hit : walk P x+1=3^0*(x+1) := by simp [cyc]
  have s := suffix_precise g hp le hit (Nat.le_refl _) coarse fine
  obtain ⟨i,lt,small_i,_⟩ := extract hit s
  have := minimum i lt
  omega

/-!
## An actual path that needs trimming

The shortcut from 884 reaches 911 in 46 steps, a case in
the project’s list of examples of a multiplier below one
with an increase of the value, in the terminology of [Rozier and Terracol](https://arxiv.org/abs/2502.00948).
The 29 rises are too few for the whole path to have multiplier
greater than one. After nine steps the value is 47. The final
37 steps have 26 rises, which suffice.
-/

theorem trimming :
    3^29 < 40*(2^46-3^29) ∧ 17*41≤2*912 ∧
    walk 46 884=911 ∧ oddCount 46 884=29 ∧ ¬ Gain 46 884 1 ∧
    walk 9 884=47 ∧ walk 37 47=911 ∧ oddCount 37 47=26 ∧ Gain 37 47 1 := by
  unfold Gain
  decide +kernel

/-- A factor of three instead of one. The reference size is 132.
The first two steps change which source passes the multiplier test. -/
theorem trimming_three :
    3^18 < 26*(2^27*3-3^18) ∧ 9*27≤2*132 ∧
    oddCount 27 129=18 ∧ walk 27 129=395 ∧ ¬ Gain 27 129 3 ∧ walk 2 129=97 ∧
    walk 25 97=395 ∧ Gain 25 97 3 := by
  unfold Gain
  decide +kernel

end Collatz.LastSource

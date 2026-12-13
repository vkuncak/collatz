import Collatz.WordGrowth

/-!
# When the first fall is compulsory

Write $I_k=[2^{k-1},2^k)$ for the band of $k$-bit starts. At time
$k+1$ all of them have used at least one even input. Indeed, $t$
successive rises would require $2^t$ to divide $x+1\le 2^k$.

Here is the advantage of counting falls. If there are at least $b$,
we have
$$
 2^t(T^t(x)+1)\le 3^{t-b}(x+2^b).
$$
This follows from the earlier envelope since each further fall
increases the correction by a factor of two and costs a factor
of three. In the opposite direction, shifting by one **before**
multiplying along the orbit gives a strict lower bound as soon
as there is any fall. On a fall $2(T(x)+1)=x+2>x+1$.
-/

namespace Collatz.WordGrowth

theorem no_falls (t x : Nat) :
    falls t x = 0 ↔ 2^t ∣ x+1 := by
  constructor
  · intro h
    apply (PeakTail.climb_iff _ _).mp
    intro i lt
    have ht : t = i + (1+(t-i-1)) := by omega
    rw [ht, falls_add, falls_add] at h
    have a : falls 1 (walk i x) = 0 := by omega
    simp only [falls, oddCount] at a
    rw [show walk (i+1) x = T (walk i x) from orbit_succ T _ _, T]
    split <;> omega
  · rintro ⟨w,e⟩
    rw [falls, Coordinated.initial_count e, Nat.sub_self]

theorem compulsory {k t x : Nat} (hi : x < 2^k) (late : k < t) :
    0 < falls t x := by
  apply Nat.lt_of_not_ge
  intro h
  have div := (no_falls t x).mp (by omega)
  have := Nat.le_of_dvd (by omega) div
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) late
  omega

theorem charged_upper {t x b : Nat} (paid : b ≤ falls t x) :
    2^t*(walk t x+1) ≤ 3^(t-b)*(x+2^b) := by
  have := split_count t x
  let d := falls t x - b
  have hd : falls t x = b+d := by unfold d; omega
  refine Nat.le_trans (envelope t x) ?_
  rw [show t-b = oddCount t x+d by omega, Nat.pow_add, Nat.mul_assoc, hd,
      Nat.pow_add, Nat.mul_add (3^d), Nat.mul_comm (2^b)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (n:=d) (by decide : 0 < 3)))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)))

theorem shifted_lower (t x : Nat) :
    3^(oddCount t x)*(x+1) + falls t x ≤ 2^t*(walk t x+1) := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount,falls]
  | succ t ih =>
    have q := Nat.mul_le_mul_left 2 (ih (T x))
    have a := falls_add 1 t x
    rw [Nat.add_comm 1] at a
    rw [oddCount, Nat.pow_succ', Nat.mul_assoc, show walk (t+1) x = walk t (T x) by rfl, a]
    rw [Nat.mul_add,Nat.mul_left_comm] at q
    change _ + (falls 1 x + falls t (T x)) ≤ _
    by_cases p : x%2 = 0
    · have hx : 2*(T x + 1) = x+1+1 := by unfold T; split <;> omega
      have nf : falls 1 x = 1 := by simp [falls,oddCount,p]
      rw [p,Nat.zero_add,nf]
      rw [hx,Nat.mul_add _ (x+1),Nat.mul_one] at q
      have := Nat.pow_pos (n := oddCount t (T x)) (by decide : 0 < 3)
      omega
    · have hx : 2*(T x + 1) = 3*(x+1) := by unfold T; split <;> omega
      have nf : falls 1 x = 0 := by simp [falls,oddCount,show x%2=1 by omega]
      rw [show x%2 = 1 by omega,Nat.add_comm 1,Nat.pow_succ,Nat.mul_assoc,nf]
      rw [hx] at q
      omega

/-!
## How many nearby starts matter?

Suppose the fewest attainable falls at our time is $b>0$. Take a
start $z$ with that count. Any start $x$ at least $2^b-1$ below $z$
loses to it, since $x+2^b\le z+1$. If $z$ is the **largest** start
with that count and $b+2\le k$, the budget test also eliminates
every larger start. Only $2^b-1$ candidates remain, including $z$.

For a single fall this leaves just one candidate. The larger start
wins even if the other one fell in a different position.
-/

theorem behind {x z t b : Nat} (paid : b ≤ falls t x) (exactly : falls t z = b)
    (positive : 0 < b) (gap : x+2^b ≤ z+1) : walk t x < walk t z := by
  have u := charged_upper paid
  have l := shifted_lower t z
  have := split_count t z
  rw [show t-b = oddCount t z by omega] at u
  have mid := Nat.mul_le_mul_left (3^oddCount t z) gap
  have : 2^t*(walk t x+1) < 2^t*(walk t z+1) := by omega
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left this)

theorem winner_window {k t b z x : Nat} (room : b+2 ≤ k) (positive : 0 < b)
    (sz : bits k z) (exactly : falls t z = b)
    (least : ∀ u, bits k u → b ≤ falls t u)
    (last : ∀ u, bits k u → falls t u = b → u ≤ z)
    (sx : bits k x) (wins : walk t x = M k t) :
    falls t x = b ∧ x ≤ z ∧ z+1 < x+2^b := by
  have lead := (maximum (by omega : 0 < k) t).2 z sz
  rw [← wins] at lead
  have meets := (budget_iff sz room t).mp (Nat.le_of_eq exactly)
  have e := (budget_iff sx room t).mpr
    (Nat.le_trans meets (Nat.mul_le_mul_left _ lead))
  have eq := Nat.le_antisymm e (least x sx)
  refine ⟨eq,last x sx eq, Nat.lt_of_not_ge fun h => ?_⟩
  exact Nat.not_lt_of_ge lead (behind (least x sx) exactly positive h)

theorem one_leader {k t z x : Nat} (late : k < t) (smaller : x < z)
    (hi : z ≤ 2^k) (one : falls t z = 1) :
    walk t x < walk t z := by
  exact behind (compulsory (by omega : x < 2^k) late) one (by decide) (by omega)

/-!
## Reading the first fall from $x+1$

Factor $x+1=2^a d$ with $d$ odd. After $a$ rises the shifted value
is $3^a d$, so the next input is even. Immediately after the fall
the shifted value is $(3^a d+1)/2$. Thus a total of exactly one fall
in $a+1+u$ steps amounts to **one divisibility test**,
$$
  2^{u+1}\mid 3^a d+1.
$$
In particular, take $a=k-r$ and a finish time $k+s$ with $s>0$.
Then the modulus is $2^{r+s}$. For each $r$ from 1 to $k$ there is
just one residue $d\equiv-3^{r-k}$ modulo this power of two. Only
the interval $2^{r-1}<d<2^r$ is eligible. The separate case $r=0$
is the top start $2^k-1$, where $d=1$.
-/

theorem after_first {x a d : Nat} (factor : x+1 = 2^a*d) (odd : d%2 = 1) :
    falls (a+1) x = 1 ∧ 2*(walk (a+1) x+1) = 3^a*d+1 := by
  have eq := odd_run_shift factor
  have par : (3^a*d)%2 = 1 := by
    rw [Nat.mul_mod, odd, Nat.pow_mod, show 3%2 = 1 from rfl, Nat.one_pow]
  have even : walk a x%2 = 0 := by omega
  constructor
  · rw [falls_add, (no_falls _ _).mpr ⟨_,factor⟩]
    simp [falls,oddCount,even]
  · rw [show walk (a+1) x = T (walk a x) from orbit_succ _ _ _, T, ite_eq_left even]
    omega

theorem single_iff {x a d : Nat} (factor : x+1 = 2^a*d) (odd : d%2 = 1)
    (u : Nat) : falls (a+1+u) x = 1 ↔ 2^(u+1) ∣ 3^a*d+1 := by
  obtain ⟨count,eq⟩ := after_first factor odd
  rw [falls_add,count, ← eq, Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
    ← no_falls]
  omega

theorem single_value {x a d u : Nat} (factor : x+1 = 2^a*d)
    (odd : d%2 = 1) (test : 2^(u+1) ∣ 3^a*d+1) :
    2^(u+1)*(walk (a+1+u) x+1) = 3^u*(3^a*d+1) := by
  obtain ⟨_,eq⟩ := after_first factor odd
  rw [← eq,Nat.pow_succ'] at test ⊢
  have div := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp test
  rw [show walk (a+1+u) x = walk u (walk (a+1) x) from orbit_add _ _ _ _,
      Nat.mul_assoc,(PeakTail.climb div).2,Nat.mul_left_comm]

private theorem top_size {k : Nat} (hk : 0 < k) : bits k (2^k-1) := by
  have half : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega,Nat.pow_succ]
  have := Nat.two_pow_pos (k-1)
  constructor <;> omega

theorem top_wins {k u : Nat} (hk : 0 < k) (test : 2^(u+1) ∣ 3^k+1) :
    (∀ x, bits k x → (walk (k+1+u) x = M k (k+1+u) ↔ x = 2^k-1)) ∧
      2^(u+1)*(M k (k+1+u)+1) = 3^u*(3^k+1) := by
  have top := top_size hk
  have factor : 2^k-1+1 = 2^k*1 := by rw [Nat.mul_one]; have := top.2; omega
  have dv : 2^(u+1) ∣ 3^k*1+1 := by rwa [Nat.mul_one]
  have one := (single_iff factor (by decide) u).mpr dv
  have unique (x) (sz : bits k x) (win : walk (k+1+u) x = M k (k+1+u)) : x = 2^k-1 := by
    have : x < 2^k := sz.2
    by_cases lt : x < 2^k-1
    · have := one_leader (k := k) (by omega) lt (by omega) one
      have := (maximum hk (k+1+u)).2 _ top
      omega
    · omega
  obtain ⟨x,sz,eq⟩ := (maximum hk (k+1+u)).1
  rw [unique x sz eq.symm] at eq
  refine ⟨fun y sy => ⟨unique y sy,fun h => h.symm ▸ eq.symm⟩,?_⟩
  rw [eq,single_value factor (by decide) dv,Nat.mul_one]

/-!
## The first two answers past the bit length

The top start still wins uniquely at $k+1$ for every $k\ge1$.
For odd $k$, $3^k\equiv3\bmod 4$ and it wins again at $k+2$.
For even $k$ the latter test fails and we must consider other
starts. With eight bits the top start 255 is at 1640 after ten
steps. The start 239 reaches 4616.
-/

theorem first_extra {k : Nat} (hk : 0 < k) :
    2*M k (k+1)+1 = 3^k := by
  have dv : 2^(0+1) ∣ 3^k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod 3,show 3%2^(0+1)=1 from rfl,
      Nat.one_pow]
  have v := (top_wins hk dv).2
  simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at v
  omega

theorem second_extra {k : Nat} (odd : k%2 = 1) :
    4*M k (k+2)+1 = 3^(k+1) := by
  have dv : 2^(1+1) ∣ 3^k+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,show k=2*(k/2)+1 by omega,Nat.pow_succ,Nat.pow_mul,
        Nat.add_mod,Nat.mul_mod,Nat.pow_mod,show 3^2%2^(1+1)=1 from rfl,Nat.one_pow]
  have v := (top_wins (by omega : 0 < k) dv).2
  rw [Nat.pow_succ 3 k]
  change 4*(M k (k+2)+1) = 3*(3^k+1) at v
  omega

/-!
## A bound for every later time

Use the exact maximum at $k+1$ and then the unrestricted $u$-step
envelope. We get
$$
  2^{u+1}\big(M(k,k+1+u)+1\big) \le 3^u(3^k+1).
$$
Compared with a fictitious continuation by rises from time $k$,
one compulsory fall cuts the leading term to a third.
The inequality (`WordGrowth.later_upper`) holds for every
$k\ge1$ and $u\ge0$.

An actual trajectory can approach the bound. For fixed $u$,
Chapter 5 gives [a finite count](results.html#r-near) of bit
lengths admitting a start near the top with just one fall.
The [density-one consequence](results.html#r-near-limit) uses
a written limiting argument.
-/

theorem later_upper {k : Nat} (hk : 0 < k) (u : Nat) :
    2^(u+1)*(M k (k+1+u)+1) ≤ 3^u*(3^k+1) := by
  obtain ⟨x,sz,eq⟩ := (maximum hk (k+1+u)).1
  have hi := (maximum hk (k+1)).2 x sz
  have v := first_extra hk
  rw [eq,Nat.pow_succ',Nat.mul_assoc, show walk (k+1+u) x =
    walk u (walk (k+1) x) from orbit_add _ _ _ _]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (PeakTail.envelope _ _))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem single_winner {k t z : Nat} (hk : 3 ≤ k) (late : k < t)
    (sz : bits k z) (one : falls t z = 1)
    (last : ∀ x, bits k x → falls t x = 1 → x ≤ z) :
    ∀ x, bits k x → (walk t x = M k t ↔ x = z) := by
  have unique (x) (s : bits k x) (w : walk t x = M k t) : x = z := by
    obtain ⟨_,l,h⟩ := winner_window (by omega) (by decide) sz one
      (fun u su => compulsory su.2 late) last s w
    omega
  obtain ⟨x,sx,eq⟩ := (maximum (by omega : 0 < k) t).1
  rw [unique x sx eq.symm] at eq
  exact fun y sy => ⟨unique y sy,fun h => h.symm ▸ eq.symm⟩

end Collatz.WordGrowth

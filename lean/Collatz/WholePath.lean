import Collatz.LastSource
import Collatz.PowerGap

/-!
# How long can we keep the whole path?

Fix $A\ge2$. As in the preceding section, we want a start
below $A-1$ reaching $3^h A-1$. Now we ask if the multiplier
of **this very path** decides the comparison. Keeping the word
matters when it specifies the required parities or the visits
to a particular residue class.

Here is the cost of keeping all $t$ steps. If the multiplier
is too small, the start can be small only if
$$
 2^h A < 2^u \cdot 2^{24t/65}.
$$
The exponent $u$ measures how close a smaller power of three
can come to $2^t$. More precisely we need
$2^t \le 2^u(2^t-3^b)$ whenever $3^b<2^t$.
The exponent $24/65$ comes from $3^{41}<2^{65}$.
These are integer comparisons after clearing denominators.

The optional [Mathlib proof](results.html#r-whole-path) supplies
a bound on $u$ for **every** length. In particular for $A=2^L$,
$$
 37t+1000 \le 100(L+h)
$$
suffices. For $L=71$ and $h=0$ this covers 164 steps, beyond the
first 71 parities of the reference number. The test applies to a
path that exists. Finding a path with the right parities remains
a separate problem.
-/

namespace Collatz.WholePath

open ShiftBridge WordGrowth LastSource

/-- For fixed counts the biggest correction comes from putting
all the falls first. This is the shifted numerator, before
division by the power of two. -/
theorem correction (t x : Nat) :
    3^oddCount t x + C t x ≤ 2^falls t x * 3^oddCount t x := by
  induction t generalizing x with
  | zero => simp [C,oddCount,falls]
  | succ t ih =>
    have a := ih (T x)
    have b := split_count t (T x)
    have d := split_count (t+1) x
    rw [oddCount] at d
    rw [C_succ,oddCount]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [e,ite_eq_left rfl,Nat.zero_add,show falls (t+1) x = falls t (T x)+1 by omega,
        Nat.pow_succ',Nat.mul_assoc]
      omega
    · rw [e,ite_eq_right (by decide),Nat.zero_add,Nat.pow_add,
        show falls (t+1) x = falls t (T x) by omega,Nat.pow_one,
        Nat.mul_left_comm (2^falls t (T x)) 3]
      omega

/-- If a path is on the low side of the multiplier comparison,
$(3/2)^b$ is bounded by $2^{24t/65}$ for the excess rise count $b$.
Use the same integer $u$ as in the comparison between the powers. -/
theorem reduced {t b V u : Nat} (lo : 3^b≤2^t)
    (room : 2^(24*t+65*u)≤V^65) : 2^u*3^b≤V*2^b := by
  have a : 3^(41*b) ≤ 2^(65*b) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have c : 3^(24*b) ≤ 2^(24*t) := by
    rw [Nat.mul_comm 24 b,Nat.mul_comm 24 t,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left lo _
  have d : (2^u*3^b)^65 ≤ (V*2^b)^65 := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm u 65,Nat.mul_comm b 65, show 3^(65*b)=3^(24*b+41*b) by rw [show 65*b=24*b+41*b by omega],
      Nat.pow_add,← Nat.mul_assoc]
    rw [Nat.pow_add,Nat.mul_comm] at room
    exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ c) room) a
  exact Nat.le_of_not_gt (fun bad => Nat.not_le_of_gt
    (Nat.pow_lt_pow_left bad (by decide)) d)

theorem scaled {t q h A u : Nat} (lo : 3^q≤2^t*3^h)
    (room : 2^(24*t+65*u)≤(2^h*A)^65) : 2^u*3^q≤A*2^q*3^h := by
  rcases Nat.le_total h q with high|low
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le high
    rw [Nat.pow_add,Nat.mul_comm (3^h) (3^b)] at lo ⊢
    rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc A,Nat.mul_comm A (2^h)]
    exact Nat.mul_le_mul_right _ (reduced (Nat.le_of_mul_le_mul_right lo
      (Nat.pow_pos (by decide))) room)
  have a := reduced (b:=0) (Nat.pow_pos (by decide : 0<2)) room
  rw [Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.mul_comm (2^h)] at a
  refine Nat.le_trans (Nat.mul_le_mul_right _ a) ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,
    Nat.mul_right_comm _ (2^k) (3^q),← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem mult {t f q h A u : Nat} (lo : 3^q≤2^t*3^h)
    (room : 2^(24*t+65*u)≤(2^h*A)^65) (count : q+f=t) :
    2^u*(2^f*3^q)≤2^t*3^h*A := by
  have a := Nat.mul_le_mul_left (2^f) (scaled lo room)
  rw [Nat.mul_left_comm (2^f) (2^u),← Nat.mul_assoc (2^f),Nat.mul_left_comm (2^f) A,
    ← Nat.pow_add,Nat.add_comm f q,count,Nat.mul_comm A,Nat.mul_right_comm _ A] at a
  exact a

/-- The gap forces the required correction above the maximum allowed
by the two counts. -/
theorem impossible {A B Q U x C R : Nat}
    (hi : x+1≤A) (hit : B*A=Q*(x+1)+C) (corr : C<R)
    (lo : Q≤B) (gap : Q<(U-1)*(B-Q)) (room : U*R≤B*A) : False := by
  have a := Nat.mul_le_mul_left Q hi
  have sub := Nat.sub_mul B Q A
  have ord := Nat.mul_le_mul_right A lo
  have b : (B-Q)*A < R := by omega
  have c : B < U*(B-Q) := by rw [Nat.sub_mul,Nat.one_mul] at gap; omega
  have d := Nat.mul_le_mul_left U (Nat.le_of_lt b)
  rw [← Nat.mul_assoc] at d
  have e := Nat.mul_lt_mul_of_pos_right c (show 0<A by omega)
  omega

/-!
## Keeping the specified path

Write $Q=3^q$ and $B=2^t3^h$. When $Q<B$, a start at most $A-1$
would force the correction to reach $(B-Q)A$. But it is strictly
below $2^f Q$, where $f=t-q$. Our integer comparison puts
$2^u 2^f Q$ at most $BA$, whereas the power gap puts $BA$
strictly below $2^u (B-Q)A$.
-/

/-- Exact test on the original path. In the given range the
source cannot even equal the reference number. -/
theorem test {t x h A u : Nat} (ht : 0<t)
    (gap : GapThrough t (2^u-1)) (room : 2^(24*t+65*u)≤(2^h*A)^65)
    (hit : walk t x+1=3^h*A) : x+1≤A ↔ Gain t x (3^h) := by
  refine ⟨?_,fun g => Nat.le_of_lt (small hit g)⟩
  intro hi
  apply Nat.lt_of_not_ge
  intro lo
  have count := split_count t x
  have sep := scaled_gap gap ht (Nat.le_refl _) (by omega : oddCount t x≤t) h lo
  have e := identity t x
  rw [hit,← Nat.mul_assoc] at e
  have c := correction t x
  have p := Nat.pow_pos (n:=oddCount t x) (show 0<3 by decide)
  exact impossible hi e (show C t x < 2^falls t x * 3^oddCount t x by omega)
    lo sep (mult lo room count)

/-- In the Mersenne case the budget is linear in $L+h$. -/
theorem mersenne {t x h L u : Nat} (ht : 0<t)
    (gap : GapThrough t (2^u-1)) (room : 24*t+65*u≤65*(L+h))
    (hit : walk t x+1=3^h*2^L) : x+1<2^L ↔ Gain t x (3^h) := by
  have a : 2^(24*t+65*u)≤(2^h*2^L)^65 := by
    rw [← Nat.pow_add,← Nat.pow_mul,Nat.mul_comm (h+L),Nat.add_comm h]
    exact Nat.pow_le_pow_right (by decide) room
  exact ⟨fun sm => (test ht gap a hit).mp (Nat.le_of_lt sm),small hit⟩

/-!
## The short range, including the small exponents

For very small reference values the constant ten in the longer
range is expensive. The older short comparison admits a direct
extension to $2^t\le 2^h A$ using the relative gap from
`PowerGap.Separation`. The only delicate small powers are
$2^2$ and $3^1$. In that case the correction bound **including**
the subtracted one suffices.
-/

theorem excess {t b f A : Nat} (sep : PowerGap.Separation)
    (pb : 0<b) (lt : 3^b<2^t) (count : b+f≤t) (size : 2^(b+f)≤A) :
    (2^f-1)*3^b < A*(2^t-3^b) := by
  by_cases ex : b=1 ∧ t=2
  · obtain ⟨rfl,rfl⟩ := ex
    have a : f=0 ∨ f=1 := by omega
    rcases a with rfl|rfl <;> omega
  have g : 3^b<2^b*(2^t-3^b) := by
    by_cases two : 2≤b
    · exact sep t b two lt
    have one : b=1 := by omega
    subst b
    have three : 3≤t := Nat.le_of_not_gt (fun low => by
      have v := Nat.pow_le_pow_right (by decide : 0<2) (show t≤1 by omega)
      omega)
    have v := Nat.pow_le_pow_right (by decide : 0<2) three
    omega
  have p : 0<2^f := Nat.pow_pos (by decide)
  have m := Nat.mul_lt_mul_of_pos_left g p
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm f b] at m
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.lt_of_lt_of_le m (Nat.mul_le_mul_right _ size))

theorem enough {t q h f A : Nat} (sep : PowerGap.Separation)
    (ht : 0<t) (pa : 2≤A) (count : q+f=t) (size : 2^t≤2^h*A)
    (lo : 3^q≤2^t*3^h) :
    (2^f-1)*3^q < A*(2^t*3^h-3^q) := by
  rcases Nat.lt_or_ge h q with high|low
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt high)
    have room : 2^(b+f)≤A := by
      rw [← count,Nat.add_assoc,Nat.pow_add] at size
      exact Nat.le_of_mul_le_mul_left size (Nat.pow_pos (by decide))
    rw [Nat.pow_add,Nat.mul_comm (3^h) (3^b)] at lo ⊢
    have l := Nat.le_of_mul_le_mul_right lo (Nat.pow_pos (by decide))
    have lt : 3^b<2^t := by
      have odd : 3^b%2=1 := by rw [Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
      have even : 2^t%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤t by omega))
      omega
    rw [← Nat.mul_assoc,← Nat.sub_mul,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (excess sep (by omega) lt (by omega) room)
      (Nat.pow_pos (by decide))
  · have up := Nat.pow_le_pow_right (by decide : 0<2) (show f≤t by omega)
    have grow := Nat.mul_le_mul_left (2^t) (Nat.pow_le_pow_right (by decide : 0<3) low)
    have m := Nat.mul_le_mul_right (3^q) (Nat.sub_le_sub_right up 1)
    rw [Nat.sub_mul (2^t),Nat.one_mul] at m
    have d : 0<2^t*3^h-3^q := by
      have v := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (show t≠0 by omega))
        (Nat.pow_pos (n:=q) (by decide : 0<3))
      rw [Nat.one_mul] at v
      omega
    have a := Nat.mul_le_mul_right (2^t*3^h-3^q) pa
    omega

theorem short {t x h A : Nat} (sep : PowerGap.Separation)
    (ht : 0<t) (pa : 2≤A) (size : 2^t≤2^h*A)
    (hit : walk t x+1=3^h*A) : x+1≤A ↔ Gain t x (3^h) := by
  refine ⟨?_,fun g => Nat.le_of_lt (small hit g)⟩
  intro hi
  apply Nat.lt_of_not_ge
  intro lo
  have count := split_count t x
  have a := enough sep ht pa count size lo
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm A, Nat.sub_mul] at a
  have c := correction t x
  have m := Nat.mul_le_mul_left (3^oddCount t x) hi
  have e := identity t x
  rw [hit,← Nat.mul_assoc] at e
  have ord := Nat.mul_le_mul_right A lo
  omega

end Collatz.WholePath

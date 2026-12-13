import Collatz.Adjacent
import Collatz.Compression

/-!
# Shifted affine identity along an actual shortcut segment

A useful identity connects different rising runs of the original shortcut. For
$t$ steps with $h$ odd inputs write

$$
2^t(T^t(x)+1)=3^h(x+1)+C.
$$

An odd step multiplies the shifted value by $3/2$. An even step multiplies by
$1/2$ and adds $1/2$. After clearing denominators, each even input at time $i$
contributes $2^i$ times a factor of 3 for every later odd step
(`ShiftBridge.term`). Their sum is the correction (`ShiftBridge.C`).

If every suffix has multiplier at most $W$ (`ShiftBridge.SuffixBound`), the
sum is at most $t 2^t W$ (`ShiftBridge.bound`). A segment beginning just after
a complete odd run begins at an even input, so for $t>0$ its correction is
strictly positive. These bounds help compare the end of one climb with the
beginning of another (`ShiftBridge.bridge`).
-/

namespace Collatz.ShiftBridge

/-- Contribution of the input at time i to the numerator at time t. -/
def term (t x i : Nat) : Nat :=
  if walk i x % 2 = 0 then
    2^i * 3^(oddCount (t-(i+1)) (walk (i+1) x))
  else 0

/-- Sum the contributions of even inputs to the shifted affine numerator for this actual segment. -/
def C (t x : Nat) := ((List.range t).map (term t x)).sum

private theorem tail (t x : Nat) (l : List Nat) :
    (l.map (term (t+1) x ∘ Nat.succ)).sum = 2 * (l.map (term t (T x))).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h : term (t+1) x (i+1) = 2 * term t (T x) i := by
      unfold term
      rw [Nat.succ_sub_succ, show walk (i+1) x = walk i (T x) from rfl,
          show walk (i+1+1) x = walk (i+1) (T x) from rfl]
      split
      · rw [Nat.pow_succ', Nat.mul_assoc]
      · rfl
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Function.comp_apply,h,Nat.mul_add]

theorem C_succ (t x : Nat) :
    C (t+1) x = (if x%2 = 0 then 3^(oddCount t (T x)) else 0) + 2*C t (T x) := by
  unfold C
  rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,tail]
  have h : term (t+1) x 0 = (if x%2 = 0 then 3^(oddCount t (T x)) else 0) := by
    simp [term,walk,orbit]
  rw [h]

theorem identity (t x : Nat) :
    2^t * (walk t x+1) = 3^(oddCount t x) * (x+1) + C t x := by
  induction t generalizing x with
  | zero => simp [C,walk,orbit,oddCount]
  | succ t ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, show walk (t+1) x = walk t (T x) from rfl,
        ih, Nat.mul_add, Nat.mul_left_comm 2, C_succ, oddCount]
    by_cases he : x%2 = 0
    · have ht : 2*(T x+1) = x+1+1 := by rw [T,ite_eq_left he]; omega
      rw [ite_eq_left he, he, Nat.zero_add, ht, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    · have ht : 2*(T x+1) = 3*(x+1) := by rw [T,ite_eq_right he]; omega
      rw [ite_eq_right he, show x%2 = 1 by omega, Nat.add_comm 1, Nat.pow_succ, ht,
          Nat.zero_add, Nat.mul_assoc]

theorem positive {t x : Nat} (ht : 0 < t) (he : x%2 = 0) : 0 < C t x := by
  cases t with
  | zero => omega
  | succ t =>
    rw [C_succ, ite_eq_left he]
    exact Nat.add_pos_left (Nat.pow_pos (by decide)) _

/-- Every suffix of the segment, including the empty one, has linear
multiplier at most W. -/
def SuffixBound (t x W : Nat) : Prop :=
  ∀ i, i ≤ t → 3^(oddCount (t-i) (walk i x)) ≤ 2^(t-i)*W

private theorem count_le (t x : Nat) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [oddCount]
    have := ih (T x)
    omega

/-- Charge W/2 for each even input, measured at the final endpoint. -/
theorem even_bound {t x W : Nat} (h : SuffixBound t x W) :
    2 * C t x ≤ (t - oddCount t x) * (2^t * W) := by
  induction t generalizing x with
  | zero => simp [C]
  | succ t ih =>
    have tailBound : SuffixBound t (T x) W := by
      intro i hi
      have b := h (i+1) (by omega)
      rw [Nat.succ_sub_succ] at b
      exact b
    have b := ih tailBound
    rw [C_succ, oddCount, Nat.pow_succ', Nat.mul_assoc 2, Nat.mul_left_comm _ 2]
    apply Nat.mul_le_mul_left
    by_cases he : x%2 = 0
    · have initial : 3^(oddCount t (T x)) ≤ 2^t*W := tailBound 0 (Nat.zero_le _)
      have le := count_le t (T x)
      rw [ite_eq_left he, he, Nat.zero_add,
          show t+1-oddCount t (T x) = t-oddCount t (T x)+1 by omega, Nat.add_mul (t-oddCount t (T x)) 1, Nat.one_mul]
      omega
    · rw [ite_eq_right he, Nat.zero_add, show x%2 = 1 by omega, Nat.add_comm 1,
          Nat.succ_sub_succ]
      exact b

theorem bound {t x W : Nat} (h : SuffixBound t x W) : C t x ≤ t * 2^t * W := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans (by have := even_bound h; omega)
    (Nat.mul_le_mul_right _ (Nat.sub_le t (oddCount t x)))

/-- Factor out a prescribed initial run of a odd inputs. Only the
following t shortcut steps contribute to the new numerator. -/
theorem after_run {x a u : Nat} (start : x+1 = 2^a*u) (t : Nat) :
    2^t * (walk (a+t) x+1) =
      3^(a + oddCount t (walk a x)) * u + C t (walk a x) := by
  rw [show walk (a+t) x = walk t (walk a x) from orbit_add _ _ _ _,
      identity, odd_run_shift start, Nat.pow_add]
  congr 1
  ac_rfl

/-- With the initial odd run maximal and the bridge nonempty,
the endpoint equation has a strictly positive bounded correction. -/
theorem bridge {x a u t b v W : Nat} (start : x+1 = 2^a*u) (odd : u%2 = 1)
    (pos : 0 < t) (finish : walk (a+t) x + 1 = 2^b*v)
    (h : SuffixBound t (walk a x) W) :
    2^(t+b)*v = 3^(a + oddCount t (walk a x)) * u + C t (walk a x) ∧
    0 < C t (walk a x) ∧ C t (walk a x) ≤ t * 2^t * W := by
  have parity (k : Nat) : (3^k*u)%2 = 1 := by
    induction k with
    | zero => simpa using odd
    | succ k ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have even : walk a x%2 = 0 := by have := parity a; have := odd_run_shift start; omega
  refine ⟨?_,positive pos even, bound h⟩
  rw [Nat.pow_add, Nat.mul_assoc, ← finish, after_run start]

end Collatz.ShiftBridge

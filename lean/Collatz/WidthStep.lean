import Collatz.WidthCongruence
import Collatz.WrapCut

/-!
# One correct transition

Suppose the first parity is $e$ and the correction
after moving that letter to the end is $c'$.
Then
$$
          2c'=3^ec+e(Q-P).
$$
This follows by writing out the two sums of odd
contributions (`ResidueProduct.C_append`).

The congruence for $x$ forces its parity to be
$e$ (`Width.first`). Substitute $2T(x)=3^ex+e$
in the congruence for the next point. Cancelling
one factor of two gives
$$
          P T(x)+c'\equiv Q T(x)\pmod{2^b}.
$$
We have lost one bit. If the next candidate fits
in the lower half, these $b$ bits already identify
it. So the next unsigned state is exactly that
candidate (`Width.machine_shift`).
-/

namespace Collatz.Width

open WordGrowth ResidueProduct Wrap Digit

abbrev mult (u : Word) := 3^ones u
abbrev scale (u : Word) := 2^u.length
abbrev root (u : Word) (w x : Nat) := agrees (mult u) (scale u) (C u) w x

variable {b w x y : Nat} {u v : Word} {a : Bool}

theorem even (p : 0<u.length) : scale u%2=0 := by
  unfold scale
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  rw [h,Nat.pow_succ',Nat.mul_mod_right]

theorem unique (p : 0<u.length) (s : x<2^w) (r : root u w x)
    (t : y<2^w) (h : root u w y) : x=y :=
  agrees_unique (odd_three_pow _) (even p) s r t h

theorem reduce (r : root u (b+1) x) : root u b x := by
  have l : 2^b∣2^(b+1) := Nat.pow_dvd_pow 2 (by omega)
  unfold root agrees at *
  rw [← Nat.mod_mod_of_dvd _ l,r,Nat.mod_mod_of_dvd _ l]

theorem first (r : root (a::v) (b+1) x) : (x%2==1)=a := by
  have h := congrArg (·%2) r
  rw [parity (by omega),parity (by omega),Nat.add_mod,Nat.mul_mod,
      Nat.mul_mod (scale _),even (by simp),odd_three_pow] at h
  cases a <;> rw [C] at h <;>
    simp only [ite_true,Bool.false_eq_true,ite_false,Nat.add_mod _ (2*C _) 2,
      Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,odd_three_pow,Nat.zero_mod,
      Nat.zero_mul,Nat.one_mul] at h <;> simp <;> omega

theorem shift (r : root (a::v) (b+1) x) : root (v++[a]) b (T x) := by
  have parity' := first r
  have p : mult (v++[a])=mult (a::v) := by
    cases a <;> simp [mult,ones]
  have q : scale (v++[a])=scale (a::v) := by simp [scale]
  unfold root agrees
  rw [p,q]
  let P := mult (a::v)
  let Q := scale (a::v)
  let f : Nat := if a then 3 else 1
  let e : Nat := if a then 1 else 0
  have t : 2*T x=f*x+e := by
    unfold f e T
    cases a <;> simp at parity' ⊢ <;> split <;> omega
  have l : 2*(P*T x+C (v++[a]))=f*(P*x+C (a::v))+Q*e := by
    rw [Nat.mul_add,Nat.mul_left_comm 2 P,t,Nat.mul_add,Nat.mul_left_comm P,
        Nat.mul_add f]
    unfold P Q f e mult scale
    cases a <;>
      simp [C_append,ones,C,Nat.pow_succ] <;> omega
  have g : 2*(Q*T x)=f*(Q*x)+Q*e := by
    rw [Nat.mul_left_comm,t,Nat.mul_add,Nat.mul_left_comm]
  change (P*x+C (a::v))%2^(b+1)=(Q*x)%2^(b+1) at r
  have m : (2*(P*T x+C (v++[a])))%2^(b+1)=2*(Q*T x)%2^(b+1) := by
    rw [l,g,← Nat.mod_add_mod,← Nat.mul_mod_mod,r,Nat.mul_mod_mod,Nat.mod_add_mod]
  rw [Nat.pow_succ',Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at m
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) m

theorem machine_shift (b : Nat) (r : root (a::v) (b+1) x)
    (h : fits (mult (v++[a])) (scale (v++[a])) (C (v++[a])) b) :
    root (v++[a]) (b+1) (step (b+1) x) := by
  obtain ⟨z,l,k⟩ := h
  have u : root (v++[a]) b (step (b+1) x) := by
    change agrees _ _ _ b (T x%2^b)
    unfold agrees
    rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_mod_mod]
    exact shift r
  rw [unique (by simp) Wrap.lower u l (reduce k)]
  exact k

end Collatz.Width

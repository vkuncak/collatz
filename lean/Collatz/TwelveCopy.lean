import Collatz.TwelveRise
import Collatz.LapProjection

/-!
# Copying one word across several widths

Each lower bit $b$ missing on the exact segment
is also missing on the lap just extracted. Hence
the lap's word is admitted at every corresponding
width $b+1$ (`Twelve.extract`).

Conversely suppose we have an expanding lap at
width $B+1$. Copy $k$ laps to the low $B+1$ bits
of an exact trajectory using the lifting rule of
[Chapter 53](Chapter53.html). This fixes one
residue modulo $2^{B+1+kp}$. A positive start
always exists in that class.

Discarding the positive additions gives a gain
of at least $(3^h/2^p)^k$. To exceed an integer
$K>0$ we can take $k=K2^p$, since
$(1+1/2^p)^k\ge1+k/2^p$. As at least one whole
lap was copied, the missing bits through $B$ are
**exactly** those omitted by the lap
(`Twelve.duplicate`).
-/

namespace Collatz.Twelve

open Digit Wrap Overflow Width ResidueProduct

variable {B b t x p y k r : Nat} {u : Word}

theorem extract (s : 0<x) (z : ZeroRun B t x) (g : 3^(2^B)*x<walk t x) :
    ∃ u : Word, u.length≤2^B ∧ scale u<mult u ∧ ∀ b≤B, ZeroRun b t x → Lap b u := by
  obtain ⟨i,p,l,k,v,h,a⟩ := crossing s z g
  let r := walk i x%2^(B+1)
  have w : ZeroRun B p (walk i x) := by
    intro j m
    rw [walk,← orbit_add]
    exact z _ (by omega)
  refine ⟨parities (B+1) p r,by rwa [letters],?_,?_⟩
  · rw [shadow_count w.trace] at a
    rwa [scale,letters]
  intro b d c
  apply (Width.compare d l h).mpr
  intro n f
  rw [← w.trace n (by omega),Gap.bit_mod (by omega),walk,← orbit_add]
  exact c _ (by omega)

theorem power (g : y<x) (k : Nat) : (y+k)*y^k≤y*x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ x,Nat.mul_left_comm _ (y^k),← Nat.mul_assoc y]
    have a : (y+(k+1))*y≤(y+k)*x := by
      have d := Nat.mul_le_mul_left (y+k) g
      rw [Nat.mul_succ] at d
      rw [← Nat.add_assoc,Nat.succ_mul]
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ a)
      (by rw [Nat.mul_left_comm,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih)

theorem amplify (g : y<x) (q : 0<y) (K : Nat) :
    K*y^(K*y)<x^(K*y) := by
  have v := power g (K*y)
  have a := Nat.mul_lt_mul_of_pos_right (by omega : K*y<y+K*y) (Nat.pow_pos (n:=K*y) q)
  rw [Nat.mul_comm K y,Nat.mul_assoc] at a
  rw [Nat.mul_comm K y] at v ⊢
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le a v)

theorem duplicate (l : 0<p) (h : orbit (machine B) p r=r)
    (g : 2^p<3^odds (B+1) p r) (K : Nat) (a : 0<K) :
    ∃ x>0, ∃ t, K*x<walk t x ∧
      ∀ b≤B, ZeroRun b t x ↔ Five.missing b B p r := by
  have m : r<2^(B+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [← h,orbit_succ]
    exact Nat.lt_of_lt_of_le (Wrap.lower (w:=B+1))
      (Nat.pow_le_pow_right (by decide) (by omega))
  let k := K*2^p
  let t := k*p
  let x := seed B r t + 2^(B+1+t)*1
  have s : 0<x := Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  have e : shadow (B+1) t r x := realize m t 1
  have q : oddCount t x=k*odds (B+1) p r := by
    rw [shadow_count e,← wrap_count,← wrap_count]
    exact repeat_sum h _ k
  refine ⟨x,s,t,?_,fun b d => ?_⟩
  · have u := TwoSided.backward t x
    rw [q,Nat.mul_comm k (odds _ _ _),Nat.pow_mul,show t=p*k by exact Nat.mul_comm _ _,
      Nat.pow_mul 2 p] at u
    have w := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (amplify g (Nat.two_pow_pos p) K) s) u
    rw [Nat.mul_comm K ((2^p)^k),Nat.mul_assoc,← show t=p*k by exact Nat.mul_comm _ _] at w
    exact Nat.lt_of_mul_lt_mul_left w
  have z (i : Nat) (f : i≤t) : bit b (walk i x)=bit b (orbit (machine B) i r) := by
    rw [← Gap.bit_mod (a:=B+1) (by omega),e i f]
  have v : p≤t := Nat.le_mul_of_pos_left p (Nat.mul_pos a (Nat.two_pow_pos _))
  constructor
  · intro c i j
    rw [← z i (by omega)]
    exact c i (by omega)
  intro c i j
  rw [z i j]
  exact Five.all_missing h l c i

end Collatz.Twelve

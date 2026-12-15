import Collatz.GapNearby

/-!
# A missing digit on a machine lap

Suppose that a machine of width $B+1$ returns to
$x$ in $p>0$ steps, overflows somewhere, and never
sets bit $b$ with $b<B$ (`Five.missing`). Taking
remainders modulo $2^{b+1}$ through the lap gives
another machine lap at width $b+1$
(`Five.projected`).

**The smaller lap must also overflow**
(`Five.projects_wrap`). Otherwise it would be the
exact orbit of $r=x\bmod2^{b+1}$. Write $x_i,r_i$
for the two paths. Initially $r\le x$ and the
parities agree throughout. Thus
$$
              (r+1)(x_i+1)\le(x+1)(r_i+1).
$$
For odd inputs both shifted values multiply by
$3/2$ before subtracting any wrap loss. For even
ones both add one and halve, which preserves the
inequality since $r\le x$. A wrap on the larger
path makes it **strict** and strictness persists
(`Five.comparison`). Returning to both starting
states would give equality again.
-/

namespace Collatz.Five

open Digit Wrap Overflow

def missing (b B p x : Nat) : Prop :=
  ∀ i<p, bit b (orbit (machine B) i x)=0

variable {a b B p x y n d : Nat}

theorem all_missing (h : orbit (machine B) p x=x) (l : 0<p) (m : missing b B p x)
    (i : Nat) : bit b (orbit (machine B) i x)=0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases s : i<p
    · exact m i s
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt s)
    rw [orbit_add,h]
    exact ih _ (by omega)

theorem projected (h : orbit (machine B) p x=x) (l : 0<p) (u : b<B)
    (m : missing b B p x) (i : Nat) :
    orbit (machine b) i (x%2^(b+1))=orbit (machine B) i x%2^(b+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [erase (all_missing h l m (i+1)),orbit_succ,orbit_succ,ih]
    unfold machine
    rw [← next_low]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt u))).symm

theorem comparison (ap : 0<a) (ad : a≤d) (q : x%2=y%2)
    (le : a*(x+1)≤d*(y+1)) (B : Nat) :
    a*(machine B x+1)≤d*(T y+1) ∧
      (a*(machine B x+1)=d*(T y+1) → a*(x+1)=d*(y+1) ∧ T x<2^B) := by
  have s : a*(T x+1)≤d*(T y+1) ∧ (a*(T x+1)=d*(T y+1) → a*(x+1)=d*(y+1)) := by
    have f (z k : Nat) : 2*(k*(T z+1))=
        if z%2=0 then k*(z+1)+k else 3*(k*(z+1)) := by
      rw [Nat.mul_left_comm]
      split
      · rw [show 2*(T z+1)=z+1+1 by unfold T;split <;> omega,Nat.mul_succ]
      rw [show 2*(T z+1)=3*(z+1) by unfold T;split <;> omega,Nat.mul_left_comm]
    have g := f x a
    have r := f y d
    rw [q] at g
    split at g <;> split at r <;> omega
  have v : machine B x ≤ T x := Nat.mod_le _ _
  have low : a*(machine B x+1)≤a*(T x+1) := Nat.mul_le_mul_left a (Nat.succ_le_succ v)
  refine ⟨Nat.le_trans low s.1,fun eq => ⟨s.2 (by omega),?_⟩⟩
  have e : a*(machine B x+1)=a*(T x+1) := by omega
  have bnd : machine B x<2^B := Wrap.lower
  rwa [Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ap e)] at bnd

theorem whole (ap : 0<a) (ad : a≤d) (le : a*(x+1)≤d*(y+1))
    (v : ∀ i<n, orbit (machine B) i x%2=walk i y%2) :
    a*(orbit (machine B) n x+1)≤d*(walk n y+1) ∧
      (a*(orbit (machine B) n x+1)=d*(walk n y+1) →
        ∀ i<n, T (orbit (machine B) i x)<2^B) := by
  induction n with
  | zero => exact ⟨le,fun _ _ u => by omega⟩
  | succ k ih =>
    have f := ih (fun i l => v i (by omega))
    have g := comparison ap ad (v k (by omega)) f.1 B
    rw [orbit_succ,walk,orbit_succ T]
    refine ⟨g.1,fun e i l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|s
    · exact (g.2 e).2
    exact f.2 (g.2 e).1 i s

theorem projects_wrap (h : orbit (machine B) p x=x) (l : 0<p) (u : b<B)
    (m : missing b B p x) (hit : 0<count B p x) :
    orbit (machine b) p (x%2^(b+1))=x%2^(b+1) ∧ 0<count b p (x%2^(b+1)) := by
  have z := projected h l u m p
  rw [h] at z
  refine ⟨z,Nat.pos_of_ne_zero fun no => ?_⟩
  let y := x%2^(b+1)
  have r (i : Nat) : orbit (machine b) i y=walk i y := (no_loss l z no).2 i
  have same (i : Nat) (_ : i<p) : orbit (machine B) i x%2=walk i y%2 := by
    rw [← r i,projected h l u m,parity (by omega)]
  have e := whole (Nat.succ_pos y) (Nat.succ_le_succ (Nat.mod_le x (2^(b+1))))
    (Nat.le_of_eq (Nat.mul_comm _ _)) same
  have c : walk p y=y := (r p).symm.trans z
  have q := e.2 (by rw [h,c,Nat.mul_comm])
  obtain ⟨i,k,g⟩ := (hit_iff B p x).mp hit
  exact Nat.not_lt_of_ge g (q i k)

end Collatz.Five

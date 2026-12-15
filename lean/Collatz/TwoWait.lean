import Collatz.RecordRun

/-!
# When can a two-fall record occur?

Let $2^k\le N<2^{k+1}$ and suppose that the last row
sets a record at $t$ with exactly two falls. The
complete climb from $2^k-1$ reaches $3^k-1$ at $k$.
Our new record must reach at least $3^k$. Even at
$k+3$ the two-fall upper estimate is too low, so
$t\ge k+4$ (`Multiplier.two_wait`).

Now compare an earlier rival at date $i$ with the
strict lower bound $3^{t-2}N/2^t$ on the shifted
height of our candidate. With one or more falls
the rival has shifted height at most
$3^{i-1}(v+2)/2^i$. At $i=t-3$ we need only
$8(v+2)\le9N$, which follows from $N\ge8$.
An earlier date is easier. With at least two falls
even one column of delay suffices. The comparison
is now $2(v+4)\le3N$ (`Multiplier.early_two`).
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y z L : Nat}

variable {k u A : Nat}

theorem advance_ceiling (r : 2≤i) (l : i≤t)
    (a : 2^i*(z+1)≤3^(i-2)*A) : 2^t*(z+1)≤3^(t-2)*A := by
  induction l with
  | refl => exact a
  | @step s h ih =>
    have qs : 2≤s := Nat.le_trans r h
    rw [Nat.pow_succ',Nat.mul_assoc,show s+1-2=s-2+1 by omega,Nat.pow_succ',
      Nat.mul_assoc]
    omega

theorem early_one (d : 8≤N) (b : v<N) (c : 1≤falls i v) (l : i+3≤t) :
    2^t*(walk i v+1)≤3^(t-2)*N := by
  apply advance_ceiling (show 2≤i+3 by omega) l
  have := split_count i v
  have h := charged_upper c
  have e : 2^3*(v+2^1)≤3^2*N := by omega
  calc
    _ = 2^3*(2^i*(walk i v+1)) := by rw [Nat.pow_add];ac_rfl
    _ ≤ 2^3*(3^(i-1)*(v+2^1)) := Nat.mul_le_mul_left _ h
    _ = 3^(i-1)*(2^3*(v+2^1)) := by ac_rfl
    _ ≤ 3^(i-1)*(3^2*N) := Nat.mul_le_mul_left _ e
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add,show i-1+2=i+3-2 by omega]

theorem early_two (d : 8≤N) (b : v<N) (c : 2≤falls i v) (l : i<t) :
    2^t*(walk i v+1)≤3^(t-2)*N := by
  have := split_count i v
  apply advance_ceiling (show 2≤i+1 by omega) l
  have h := charged_upper c
  have e : 2*(v+2^2)≤3*N := by omega
  calc
    _ = 2*(2^i*(walk i v+1)) := by rw [Nat.pow_succ',Nat.mul_assoc]
    _ ≤ 2*(3^(i-2)*(v+2^2)) := Nat.mul_le_mul_left _ h
    _ = 3^(i-2)*(2*(v+2^2)) := by ac_rfl
    _ ≤ 3^(i-2)*(3*N) := Nat.mul_le_mul_left _ e
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_succ,show (i-2).succ=i+1-2 by omega]

theorem two_floor (e : x+1=N) (a : falls t x=2) :
    3^(t-2)*N<2^t*(walk t x+1) := by
  have c := shifted_lower t x
  have := split_count t x
  rw [e,show oddCount t x=t-2 by omega] at c
  omega

theorem two_wait (l : 2^k≤N) (h : N<2^(k+1)) (e : x+1=N)
    (a : falls t x=2) (p : TableRecord N t (walk t x)) :
    k+4≤t ∧ 3^k≤walk t x := by
  have b : x<N := by omega
  have u := (short_record b p (by omega)).mpr ⟨e,by omega⟩
  have d := few_size b p (by omega) u
  have r : k<t := by
    apply Nat.lt_of_not_ge
    intro c
    have j := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) c) l
    exact u (records_right j p).2.2
  have f := p.2.2 k r _ (complete_peak l).1
  rw [(first_incomplete l h).1] at f
  refine ⟨?_,by omega⟩
  apply Nat.le_of_not_gt
  intro g
  have := split_count t x
  have upper := advance_ceiling (by omega : 2≤t) (by omega : t≤k+3)
    (charged_upper (Nat.le_of_eq a.symm))
  have q : 3*(x+2^2)≤2^(k+3) := by
    rw [Nat.pow_succ] at h
    rw [Nat.pow_add]
    omega
  rw [show k+3-2=k+1 by omega,Nat.pow_succ 3,Nat.mul_assoc (3^k)] at upper
  have v := Nat.le_trans upper (Nat.mul_le_mul_left _ q)
  rw [Nat.mul_comm (3^k)] at v
  have := Nat.le_of_mul_le_mul_left v (Nat.two_pow_pos _)
  omega

end Collatz.Multiplier

import Collatz.WindowCount
import Collatz.RecoveryRows

/-!
# Chapter overview

[Chapter 34](Chapter34.html) put two rows in one
hypothetical escaping component. The row $z$ is
always first in a table of $N$ rows (`FirstRows.Permanent`).
The row $v$ always wins the multiplier contest
(`Multiplier.AlwaysWins`). If they differ then
$z<N\le v$. What would allow this reversal?

We first study just one finite visit. The new point is
to bound how much **time the competitor saves**, even
when both visits are arbitrarily long. Then we slide
$N$ across a band of integers. Either there is a single
row passing both tests forever, or there must be many
different reversals, each saving substantial time. The
argument uses integer comparisons. A final estimate
in the Mathlib project takes advantage of good gaps
between powers of two and three.
-/

/-!
# Pay for a disagreement with the additions

Assume a visit from $z>0$ is first among the rows at
most $z$ (`Multiplier.OwnRow`). It reaches $y$ in $i$
steps. A visitor from $v\ge z$ arrives in $s\le i$
steps. Write
$$
 P=3^{h_i(z)},\qquad Q=2^{i-s}3^{h_s(v)}.
$$
The difference in time puts the multipliers in the
same units. Suppose $P\le Q$.

Take an integer $G>0$ such that the additions on the
path from $z$ account for at most $1/G$ of $y$.
[The high path estimate](results.html#r-least-relative)
will supply it. Then
$$
         (G-1)Qv\le (G-1)2^i y\le GPz .
$$
We can cancel either $z$ or $P$ after weakening one
side. Thus the relative increases in starting value
and multiplier each cost at most $1/G$ as a share of
the new value (`Multiplier.two_gaps`).
-/

namespace Collatz.Multiplier

open FirstRows LastSource

variable {x z v m i s G P Q k d L C : Nat}

def ScaledVisit (G z i : Nat) :=
  (G-1)*(2^i*walk i z)≤G*(3^oddCount i z*z)

theorem scaled_visit (h : OwnRow z i) (b : arcScale m≤2*z)
    (g : G*arcError m≤arcScale m) : ScaledVisit G z i := by
  have p := first_correction b h
  have a := Nat.mul_le_mul_left G p
  have w := Nat.mul_le_mul_right (2^i*walk i z) g
  rw [Nat.mul_add, Nat.mul_left_comm G (arcScale m), Nat.mul_left_comm G (arcScale m),
    ← Nat.mul_assoc G (arcError m)] at a
  unfold ScaledVisit
  apply Nat.le_of_mul_le_mul_left _ (arcScale_pos m)
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub]
  omega

theorem visitor_base (l : s≤i) (e : walk s v=walk i z) :
    2^(i-s)*3^oddCount s v*v ≤ 2^i*walk i z := by
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (TwoSided.backward ..))
  rw [e,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel l]
  exact Nat.le_refl _

theorem two_gaps (b : 0<z) (p : 0<P) (d : z≤v) (u : P≤Q)
    (w : (G-1)*(Q*v)≤G*(P*z)) :
    G*(v-z)≤v ∧ G*(Q-P)≤Q := by
  have a := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right v u)) w
  have c := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Q d)) w
  rw [Nat.mul_left_comm _ P,Nat.mul_left_comm G P] at a
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at c
  have f := Nat.le_of_mul_le_mul_left a p
  have r := Nat.le_of_mul_le_mul_right c b
  rw [Nat.sub_mul,Nat.one_mul] at f r
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem scaled_comparison (a : AtProfile i (walk i z) v s) :
    3^oddCount i z≤2^(i-s)*3^oddCount s v := by
  have e := a.comparison (Nat.le_refl i) rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos s)
  rw [Nat.mul_comm (2^_),Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel a.1]
  exact e

theorem ScaledVisit.near (f : ScaledVisit G z i) (p : 0<z)
    (a : AtProfile i (walk i z) v s) (d : z≤v) :
    G*(v-z)≤v ∧
      G*(2^(i-s)*3^oddCount s v - 3^oddCount i z)≤2^(i-s)*3^oddCount s v :=
  two_gaps p (Nat.pow_pos (by decide)) d (scaled_comparison a)
    (Nat.le_trans (Nat.mul_le_mul_left _ (visitor_base a.1 a.2.1)) f)

/-!
# A small gap requires a long lead

Put $t=i-s>0$, and let $h$ and $u$ be the rise counts.
If $h\ge u$, remove the common factor $3^u$.
The gap test (`LastSource.GapThrough`) up to $L$ says
$$
     3^j<C(2^t-3^j)
$$
whenever $0<t\le L$ and $3^j<2^t$. For $j=h-u$ this
gives $Q<(C+1)(Q-P)$. For $h<u$ use $j=0$ instead.
Equality of multipliers at different times is impossible.

If $C<G$ this contradicts $G(Q-P)\le Q$. Hence $i-s>L$.
We need the power bound only up to the proposed **lead**,
regardless of the lengths of the paths.
-/

theorem lead_gap {h u t : Nat} (g : GapThrough L C) (l : 0<t) (b : t≤L)
    (a : 3^h≤2^t*3^u) : 3^h<C*(2^t*3^u-3^h) := by
  by_cases p : h≤u
  · have e := g t 0 l b (Nat.zero_le _) (Nat.one_lt_two_pow (by omega))
    rw [Nat.pow_zero] at e
    have r := Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos (n:=h) (by decide : 0<3))
    rw [Nat.one_mul,Nat.mul_assoc,Nat.sub_mul,Nat.one_mul] at r
    exact Nat.lt_of_lt_of_le r (Nat.mul_le_mul_left C (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p)) _))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge p)
  rw [Nat.pow_add,Nat.mul_comm (3^u)] at a ⊢
  have w := Nat.le_of_mul_le_mul_right a (Nat.pow_pos (by decide))
  have d : j≤t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _) w)
  have e := scaled_gap g l b d 0 (by simpa using w)
  simp only [Nat.pow_zero,Nat.mul_one] at e
  rw [← Nat.sub_mul,← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos (by decide))

theorem ScaledVisit.lead (f : ScaledVisit G z i) (p : 0<z)
    (a : AtProfile i (walk i z) v s) (d : z≤v) (b : s<i)
    (g : GapThrough L C) (c : C<G) : L<i-s := by
  apply Nat.lt_of_not_ge
  intro h
  have e := lead_gap g (by omega : 0<i-s) h (scaled_comparison a)
  have u := Nat.mul_le_mul_right (2^(i-s)*3^oddCount s v-3^oddCount i z)
    (show C+1≤G from c)
  rw [Nat.succ_mul] at u
  have := (f.near p a d).2
  omega

/-!
# How much accuracy does a bit length buy?

Let $z\ge2^k$ with $k\ge40d+642$. Apply
[the estimate in groups of forty bits](results.html#r-miss-bits)
to the row that wins the first-arrival test. It gives
$G=2^{d+5}$. The constant 642 accommodates the threshold
in that earlier estimate and leaves room for the interval
subdivision below. It is a sufficient condition.
-/

theorem scale_from_blocks {r : Nat} (h : OwnRow z i) (p : 2^k≤z)
    (b : 40*r+2≤k) (w : 2^11*G=2^r) : ScaledVisit G z i := by
  apply scaled_visit (m:=8*r) h
  · unfold arcScale
    rw [show 32=2^5 from rfl,← Nat.pow_mul,show 5*(8*r)=40*r by omega]
    have e := Nat.pow_le_pow_right (by decide : 0<2) b
    rw [Nat.pow_add] at e
    omega
  have a := by_blocks r
  rw [← w,Nat.mul_assoc] at a
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left a)

theorem scale_at_bits (h : OwnRow z i) (p : 2^k≤z) (b : 40*d+642≤k) :
    ScaledVisit (2^(d+5)) z i :=
  scale_from_blocks (r:=d+16) h p (by omega)
    (by rw [← Nat.pow_add, show 11+(d+5)=d+16 by omega])

theorem integer_gap (L : Nat) : GapThrough L (2^L) := by
  intro t j _ b _ q
  exact Nat.lt_of_lt_of_le q (Nat.le_trans (Nat.pow_le_pow_right (by decide) b)
    (Nat.le_mul_of_pos_right _ (by omega)))

theorem elementary_lead (h : OwnRow z i) (p : 2^k≤z) (b : 40*d+642≤k)
    (a : AtProfile i (walk i z) v s) (l : s<i) : d+4<i-s := by
  have f := scale_at_bits h p b
  exact f.lead (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) p) a
    (first_lower h a.1 a.2.1) l (integer_gap (d+4))
    (Nat.pow_lt_pow_right (by decide) (by omega))

end Collatz.Multiplier

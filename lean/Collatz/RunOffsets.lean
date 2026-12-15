import Collatz.BoundedCredit
import Collatz.AgreedBlock

/-!
# The gap at the end of a comparison

Why can reading backwards help when we start the comparison
going forwards? A whole interval of steps can have **few
possible exit triples**, given its entrance triple. We can
list the exits and work backwards from each.

Write $U,V$ for the two words inside the interval, of
common length $L$. At the exit suppose that the paths
have equal numbers $h$ of rises left. The offset there is
$3^h D$ for an integer $D$ (`Multiplier.Encounter.divides`).
Writing $c$ for the offset at the entrance, concatenation
gives
$$
 c/3^h=2^L D+C(V)-C(U).
$$
We will bound the possible $D$ without any dependence on
the time still to go or the size of $c$.

Suppose our multiplier on every prefix of the full word
stays in $[1,K]$. Let the rival be a shortest one. Its
prefix multipliers are at least one. At the interval exit
its multiplier is less than twice ours. Indeed the suffixes
still to go have the same length and rise count, and
[the full ratio](results.html#r-short-window) is less
than $3/2$.

If $U$ follows a prefix $p$, its additive correction
$C(U)/2^L$ is a sum of terms each at most the multiplier
at the end of $pU$. To see this, divide the full
multiplier at that endpoint by the multiplier immediately
after each rise inside $U$, and divide again by two.
Below we use the weaker bound of one full multiplier
per position.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {u v p q r s : Word} {y K : Nat}

theorem ballot_segment (g : Ballot (p++u)) :
    2^p.length*C u≤u.length*3^ones (p++u) := by
  induction u generalizing p with
  | nil => simp [C]
  | cons i u ih =>
    have g' : Ballot (p++[i]++u) := by simpa using g
    have w := ih g'
    rw [List.length_append,show [i].length=1 from rfl,Nat.pow_succ,List.append_assoc] at w
    have l : 2^p.length*(if i then 3^ones u else 0) ≤ 3^ones (p++i::u) := by
      cases i
      · simp
      · change 2^p.length * 3^ones u ≤ 3^ones (p++true::u)
        rw [ones_append,before_rise,← Nat.add_assoc,Nat.pow_succ,Nat.pow_add]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^p.length≤3^ones p from
          (show Ballot p from g.prefix).bound)) (Nat.le_mul_of_pos_right _ (by decide))
    rw [C,Nat.mul_add,← Nat.mul_assoc,List.length_cons,Nat.succ_mul,Nat.add_comm (u.length*_)]
    exact Nat.add_le_add l w

theorem segment_cap (g : Ballot (p++u)) (m : 3^ones (p++u)≤K*2^(p++u).length) :
    C u≤u.length*K*2^u.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos p.length)
  refine Nat.le_trans (ballot_segment g) (Nat.le_trans (Nat.mul_le_mul_left _ m) ?_)
  rw [List.length_append,Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem same_tail_bound (a : ShortRival (q++s) (p++r) y) (l : q++s≠[])
    (h : ones r=ones s) (j : r.length=s.length)
    (m : 3^ones p≤K*2^p.length) :
    3^ones q≤2*K*2^q.length := by
  have z := a.window l
  rw [ones_append,ones_append p r,List.length_append,List.length_append,
    h,j,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add] at z
  have v : 3^ones q*2^p.length≤2*(3^ones p*2^q.length) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
      (Nat.pow_pos (n:=ones s) (by decide : 0<3)) (Nat.two_pow_pos s.length))
    rw [show 3^ones q*2^p.length*(3^ones s*2^s.length)=
        3^ones q*3^ones s*(2^p.length*2^s.length) by ac_rfl,
      show 2*(3^ones p*2^q.length)*(3^ones s*2^s.length)=
        2*(3^ones p*3^ones s*(2^q.length*2^s.length)) by ac_rfl]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos p.length)
  exact Nat.le_trans v (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ m))
    (Nat.le_of_eq (by ac_rfl)))

theorem rival_piece (g : Ballot (p++u++r)) (m : CreditCap K (p++u++r))
    (a : ShortRival (q++v++s) (p++u++r) y) (l : q++v++s≠[])
    (h : ones r=ones s) (j : r.length=s.length) :
    C u ≤ u.length*K*2^u.length ∧ C v ≤ v.length*(2*K)*2^v.length := by
  have d := m (p++u) r rfl
  exact ⟨segment_cap g.prefix d,
    segment_cap a.1.2.2.1.ballot.prefix (same_tail_bound a l h j d)⟩

/-!
# Only a short interval of possible exits

Each of the two terms $C(U),C(V)$ now lies between zero
and $2^L(2KL)$. Therefore $D$ is within $2KL$ of
$c/(2^L 3^h)$. That permits at most $4KL+1$ integer
choices even on a very long comparison. Crucially $L$
measures only the interval we just read.

The statement below clears both denominators. The
existence of such an exit with integral difference is
needed only on a real comparison, where the remaining
paths satisfy `Multiplier.Encounter`.
-/

theorem run_exit (g : Ballot (p++u++r)) (m : CreditCap K (p++u++r))
    (a : ShortRival (q++v++s) (p++u++r) y) (l : q++v++s≠[])
    (e : Encounter r s) (h : ones r=ones s) (b : u.length=v.length) :
    ∃ D : Int, offset r s=3^ones r*D ∧
      (offset (u++r) (v++s)-3^ones r*2^u.length*D).natAbs ≤
        3^ones r*(u.length*(2*K)*2^u.length) := by
  have f := e.divides
  rw [← h,Nat.min_self] at f
  have d : (3:Int)^ones r∣offset r s := Int.natAbs_dvd_natAbs.mp (by simpa using f)
  obtain ⟨D,k⟩ := d
  refine ⟨D,k,?_⟩
  obtain ⟨c,z⟩ := rival_piece g m a l h e.1
  rw [← b] at z
  have y' : (offset u v).natAbs ≤ u.length*(2*K)*2^u.length := by
    rw [Nat.mul_left_comm u.length 2 K, Nat.mul_assoc 2] at z ⊢
    unfold offset
    omega
  have a' : offset (u++r) (v++s)=
      (3:Int)^ones r*offset u v+2^u.length*offset r s := by
    simp only [offset,C_append,← h,← b,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    grind
  rw [a',k,show (3:Int)^ones r*2^u.length*D=2^u.length*(3^ones r*D) by ac_rfl,
    Int.add_sub_cancel,Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ y'

/-!
# How long can we skip?

The same calculation viewed at the beginning of a
segment bounds $C(U)/3^{h(U)}$ by its length times
the multiplier on entry. With $s$ steps left and equal
remaining counts, the absolute gap between the two
inputs is therefore at most $2Ks$. A common block of
length $L$ forces that nonzero integer to be divisible
by $2^L$. Thus $2^L\le 2Ks$.

This estimate still depends on $s$. Treating one bit
as informative every $\log_2(2Ks)$ steps is too costly
on arbitrary intervals. This is why we also need the
exit estimate for the parts we cannot skip.
-/

theorem start_cap (g : Ballot (p++u)) (m : 3^ones p≤K*2^p.length) :
    C u≤u.length*K*3^ones u := by
  have h := ballot_segment g
  rw [ones_append,Nat.pow_add] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos p.length)
  exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ m))
    (Nat.le_of_eq (by ac_rfl)))

theorem equal_gap (g : Ballot (p++u)) (m : CreditCap K (p++u))
    (a : ShortRival (q++v) (p++u) y) (l : q++v≠[])
    (h : ones u=ones v) (j : u.length=v.length) :
    (offset u v).natAbs ≤ u.length*(2*K)*3^ones u := by
  have f := m p u rfl
  have i := start_cap g f
  have z := start_cap a.1.2.2.1.ballot (same_tail_bound a l h j f)
  rw [← j,← h] at z
  rw [Nat.mul_left_comm u.length 2 K,Nat.mul_assoc 2] at z ⊢
  unfold offset
  omega

theorem skip_bound {L k : Nat}
    (e : Encounter u v) (b : u≠[]) (h : ones u=ones v)
    (g : (offset u v).natAbs ≤ L*3^ones u) (j : (2:Int)^k ∣ offset u v) :
    2^k≤L := by
  have f := e.divides
  rw [← h,Nat.min_self] at f
  have z : 2^k∣(offset u v).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr j
  have c : Nat.Coprime (2^k) (3^ones u) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have t := Nat.le_of_dvd
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<3)) (e.separation b h))
    (c.mul_dvd_of_dvd_of_dvd z f)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans t g) (Nat.pow_pos (by decide))

end Collatz.Multiplier

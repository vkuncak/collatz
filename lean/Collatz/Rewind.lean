import Collatz.Shadow
import Collatz.ShiftBridge
import Collatz.BinaryRoot
import Collatz.Record

/-!
# Why would two paths meet?

We now look for a second path to the same endpoint with the same **balance**,
the number of rises minus the number of falls (`Padded.Meets`). Equal balances
allow different durations. Every extra fall in the rival costs it one more
rise, hence two extra steps. No condition is imposed on where it started, how
it got to this balance, or how many times it passed the endpoint.

A useful way of comparing the two paths is to run part of a
rival backwards. Use the shifted coordinate $X=x+1$. Subtract
a reference value at the cut between its prefix and tail. When
the reference value has enough factors of three, the difference
stays integral as we undo all the steps before the cut.

The signed difference follows the two rules of `Record.Shadow`.
Each odd step undone divides by three after doubling. Each even
step undone doubles and subtracts one. The earlier size estimate
limits the number of divisions unless this difference is zero.
-/

namespace Collatz.Padded

open WordGrowth ShiftBridge Record

/-- Both paths end at the same value with the same number of rises minus falls.
Their durations may differ. -/
def Meets (x t y u : Nat) : Prop :=
  walk u y = walk t x ∧ excess u y = excess t x

theorem Meets.extend {x t y u : Nat} (m : Meets x t y u) (r : Nat) :
    Meets x (t+r) y (u+r) := by
  obtain ⟨eq,b⟩ := m
  constructor
  · unfold walk at *
    rw [orbit_add,orbit_add T t,eq]
  · rw [excess_add,excess_add t,eq,b]

theorem Meets.diff {x t y u : Nat} (m : Meets x t y u) :
    t+2*falls u y=u+2*falls t x := by
  have e := m.2
  unfold excess at e
  have := split_count t x
  have := split_count u y
  omega

/-- Signed subtraction of two natural numbers, retaining negative answers. -/
def difference (a b : Nat) : Int := (a : Int)-b

theorem rewind (y p U : Nat) :
    Shadow (oddCount p y) (falls p y)
      (difference (walk p y+1) (3^(oddCount p y)*U))
      (difference (y+1) (2^p*U)) := by
  induction p generalizing y U with
  | zero =>
    simp only [walk,orbit,oddCount,falls,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    exact .refl _
  | succ p ih =>
    have a := split_count (p+1) y
    have b := split_count p (T y)
    rw [oddCount] at a ⊢
    change Shadow _ _ (difference (walk p (T y)+1) _) _
    rw [Nat.pow_succ',Nat.mul_assoc]
    by_cases e : y%2=0
    · have g : 2*T y=y := by unfold T; split <;> omega
      rw [e,Nat.zero_add,show falls (p+1) y = falls p (T y)+1 by omega]
      exact (ih (T y) U).even (by unfold difference; omega)
    · have g : 2*T y=3*y+1 := by unfold T; split <;> omega
      rw [show y%2=1 by omega,Nat.add_comm 1,Nat.pow_succ,Nat.mul_assoc,
        show falls (p+1) y=falls p (T y) by omega]
      apply (ih (T y) (3*U)).odd
      rw [Nat.mul_left_comm (2^p) 3]
      unfold difference
      omega

/-!
## Comparing equal-length tails

Suppose the original tail starts at $a$ and has length $\ell$.
Cut the rival $\ell$ steps before the common endpoint, after
a prefix of $p$ steps. Let $i,j$ count the rises and falls before
the cut and $q,s$ count those after. Suppose $3^{i+q}U$ matches
the original tail's leading term $3^h(a+1)$.

Write $B$ for the shifted rival value at the cut. Compare it
with $3^i U$. The envelope gives $3^i U-B<2^s$. If $s$ does not
exceed the original fall count, we also have $B-3^i U<2^s$.
So when $i\ge2(s+j)$ and $i>0$, the reverse calculation rules
out the first difference being positive. With both inequalities
it forces equality of the two correction numerators.
-/

theorem compare_scales {l a z : Nat} (le : falls l z ≤ falls l a) :
    3^(oddCount l a)*2^(falls l a) ≤ 3^(oddCount l z)*2^(falls l z) := by
  let d := falls l a - falls l z
  have := split_count l z
  have := split_count l a
  have eq : oddCount l z=oddCount l a+d := by unfold d; omega
  have eq' : falls l a=d+falls l z := by unfold d; omega
  rw [eq,eq',Nat.pow_add,Nat.pow_add 3,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d))

theorem sandwich {l a z B : Nat}
    (eq : walk l z=walk l a)
    (align : 3^(oddCount l z)*B=3^(oddCount l a)*(a+1)) :
    B ≤ z+1+2^falls l z ∧
    (falls l z ≤ falls l a → z+1 ≤ B+2^falls l z) := by
  have h1 := shifted_lower l a
  have h2 := shifted_lower l z
  have a1 := envelope l a
  have a2 := envelope l z
  rw [eq] at h2 a2
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=oddCount l z) (by decide))
    rw [align]
    exact Nat.le_trans (show _ ≤ 2^l*(walk l a+1) by omega)
      (Nat.le_trans a2 (Nat.mul_le_mul_left _ (by omega)))
  intro le
  have cmp := compare_scales le
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=oddCount l z) (by decide))
  rw [Nat.mul_add _ B,align,Nat.mul_add _ a]
  rw [Nat.mul_add _ a] at a1
  omega

theorem cut {l p a y U : Nat} (eq : walk (p+l) y=walk l a)
    (align : 3^(oddCount (p+l) y)*U=3^(oddCount l a)*(a+1))
    (long : 2*falls (p+l) y ≤ oddCount p y) (pos : 0<oddCount p y) :
    3^(oddCount p y)*U ≤ walk p y+1 ∧
    (falls l (walk p y) ≤ falls l a →
      walk p y+1=3^(oddCount p y)*U ∧ C l (walk p y)=C l a) := by
  rw [walk,orbit_add] at eq
  rw [oddCount_add,Nat.add_comm, Nat.pow_add,Nat.mul_assoc] at align
  rw [falls_add] at long
  let Z := walk p y
  let B := 3^(oddCount p y)*U
  obtain ⟨h1,h2⟩ := sandwich (l:=l) (z:=Z) (B:=B) eq align
  have force (b : Z+1 ≤ B+2^falls l Z) : Z+1=B := by
    apply Classical.byContradiction
    intro ne
    have neq : difference (Z+1) B ≠ 0 := by unfold difference; omega
    have bound : (difference (Z+1) B).natAbs ≤ 2^falls l Z := by
      unfold difference; omega
    have h := (rewind y p U).sharp neq bound pos
    change 2*(falls p y+falls l Z) ≤ oddCount p y at long
    omega
  constructor
  · by_cases le : Z+1≤B
    · exact Nat.le_of_eq (force (by omega)).symm
    exact Nat.le_of_not_gt (fun lt => le (Nat.le_of_lt lt))
  intro le
  have atCut := force (h2 le)
  refine ⟨atCut,?_⟩
  have a1 := identity l Z
  have a2 := identity l a
  rw [show walk l Z=walk l a from eq,atCut,show 3^(oddCount l Z)*B=_ from align] at a1
  exact Nat.add_left_cancel (a1.symm.trans a2)

/-!
## An elementary test for the tail

Let $C(\ell,a)$ be the shifted correction numerator. We say
the tail is minimal when no tail of the same length and same
correction has fewer falls. This test makes sense independently
of the prefix and the source of a possible rival.

An even first input makes the correction odd. Any word giving
this same number must therefore also begin with a fall. If the
original tail has $h$ rises, a tail with fewer falls would have
at least $h+1$ rises. Its first contribution alone would be at
least $3^{h+1}$. This proves minimality whenever $C<3^{h+1}$.
-/

/-- Among paths of length $\ell$ with the same shifted correction, the one
starting at $a$ uses as few falls as possible. -/
def Minimal (l a : Nat) : Prop :=
  ∀ z : Nat, C l z = C l a → falls l a ≤ falls l z

theorem small_minimal {l a : Nat} (even : a%2=0)
    (small : C l a < 3^(oddCount l a+1)) : Minimal l a := by
  intro z eq
  cases l with
  | zero => exact Nat.le_refl _
  | succ l =>
    rw [C_succ,C_succ (x:=a),ite_eq_left even] at eq
    have ez : z%2=0 := by
      by_cases h : z%2=0
      · exact h
      rw [ite_eq_right h] at eq
      have := odd_three_pow (oddCount l (T a))
      omega
    rw [ite_eq_left ez] at eq
    have ze : oddCount (l+1) z=oddCount l (T z) := by simp [oddCount,ez]
    apply Nat.le_of_not_gt
    intro lt
    have h : oddCount (l+1) a + 1 ≤ oddCount l (T z) := by
      have := split_count (l+1) a
      have := split_count (l+1) z
      omega
    have p := Nat.pow_le_pow_right (by decide : 0<3) h
    rw [C_succ,ite_eq_left even] at small
    omega

theorem correction_size (l a : Nat) :
    C l a < 3^(oddCount l a)*2^(falls l a) := by
  have hi := envelope l a
  rw [identity,Nat.mul_add _ a,Nat.mul_add _ a,Nat.mul_one] at hi
  have pos : 0<3^oddCount l a := Nat.pow_pos (by decide)
  omega

theorem after_rises {a r : Nat} (h : falls r a=0) (l : Nat) :
    C (r+l) a=2^r*C l (walk r a) := by
  induction r generalizing a with
  | zero => simp [walk,orbit]
  | succ r ih =>
    rw [Nat.add_comm,falls_add] at h
    have e : falls 1 a=0 := by omega
    have f : falls r (T a)=0 := (show falls r (walk 1 a)=0 by omega)
    simp [falls,oddCount] at e
    rw [Nat.succ_add,C_succ,ite_eq_right (by omega),Nat.zero_add,ih f,
      Nat.pow_succ',Nat.mul_assoc]
    rfl

theorem many_rises {l r a : Nat} (h : falls r a=0) (le : r≤l)
    (plenty : 2*falls l a ≤ r) : C l a < 3^(oddCount l a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have c := split_count r a
  rw [falls_add,h,Nat.zero_add] at plenty
  let d := falls t (walk r a)
  have power : 2^(r+d) ≤ 3^r := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:Nat) ≠ 0)).mp
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r 2,Nat.pow_mul 3]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show (r+d)*2≤3*r by unfold d; omega))
        (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
  rw [after_rises h,oddCount_add,show oddCount r a=r by omega,Nat.pow_add 3]
  refine Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (correction_size t (walk r a)) (Nat.two_pow_pos r)) ?_
  rw [Nat.mul_left_comm,← Nat.pow_add,Nat.mul_comm (3^r)]
  exact Nat.mul_le_mul_left _ power

theorem second_run {t r a : Nat} (even : a%2=0) (h : falls r (T a)=0)
    (le : r≤t) (plenty : 2*falls t (T a) ≤ r) : Minimal (t+1) a := by
  apply small_minimal even
  rw [C_succ,ite_eq_left even,oddCount,even,Nat.zero_add,Nat.pow_succ]
  have := many_rises h le plenty
  omega

end Collatz.Padded

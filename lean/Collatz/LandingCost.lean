import Collatz.FirstHeights

/-!
# One inequality for every number of falls

The first two equality families have one fall and two falls. Count the even
inputs $E$ before the landing (`LandingCost.count`), including the final steps
and excluding the endpoint. For every $x\in S$ and $\alpha=\log_3 2$, the
result (`CollatzAnalysis.landing_fall_bound`) is

$$
  (4L(x)+1)^\alpha - 4
    \le \frac{16}{9}(3/4)^E(x-2).
$$

Every positive value of $E$ has infinitely many equality cases.
There is also a gap. When equality fails the left side is strictly
less than **two thirds** of the right side.

We first check the finite arithmetic of the statement. The proof
in the separate Mathlib project imports this file to compare real
powers. The count includes all even inputs, including any among
the final two steps. It excludes the endpoint.
-/

namespace Collatz.LandingCost

open FirstHeights
open WordGrowth (falls split_count)

/-- The number of falls in this first-return segment, including falls on the final approach. -/
def count (x : Nat) := falls (gap x) x

/-- One for an even input and zero for an odd input. -/
def fall (x : Nat) := 1 - x%2

theorem counts (x : Nat) :
    (Stop (T x) → count x = fall x ∧ landing x = T x) ∧
    (¬ Stop (T x) → 0 < x →
      count x = count (T x) + fall x ∧ landing x = landing (T x) ∧ gap (T x) < gap x) := by
  constructor
  · intro hs
    have pos : 0 < x := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e] at hs
      exact (by decide : ¬ Stop (T 0)) hs
    obtain ⟨g,h⟩ := gap_stop pos hs
    exact ⟨by rw [count,g,falls,oddCount,oddCount,Nat.add_zero,fall],h⟩
  · intro ns pos
    obtain ⟨g,h⟩ := gap_continue pos ns
    refine ⟨?_,h,by omega⟩
    have a := split_count (gap x) x
    have b := split_count (gap (T x)) (T x)
    rw [g,oddCount] at a
    unfold count fall
    rw [g]
    omega

/-!
## Why subtract 54?

Let $W$ be the weight taking values $8,12,18,27$. On a rise
$W(Tx)(Tx+1)$ is unchanged or decreases. On a fall,
$$
 W(Tx)(Tx+1)\le(3/4)W(x)(x+1)+27/2 .
$$
The constant 54 solves $54=(3/4)54+27/2$. Subtract it and
the affine inequality becomes a multiplication by $3/4$.
On the section the resulting quantity is just $18(x-2)$.

Starting at residue 20, the residues $20,10,2,1,17,26$ suffice
for every path that still has a chance of achieving equality.
A fall that breaks this pattern costs strictly more. It multiplies
the adjusted quantity by less than $1/2$.
-/

/-- Test membership of a residue in the six classes used to track possible
equality in the fall bound. -/
def alignedCode : Nat → Bool
  | 1 | 2 | 10 | 17 | 20 | 26 => true
  | _ => false

/-- The current value has one of the selected residues modulo 27. -/
def Aligned (x : Nat) : Prop := alignedCode (x%27) = true

instance (x : Nat) : Decidable (Aligned x) := by unfold Aligned; infer_instance

/-- The shifted input $x+1$ multiplied by the factor for its residue level. -/
def potential (x : Nat) := factor x * (x+1)

/-- Use the endpoint multiplier on $x+1$ when closing the estimate. -/
def finalPotential (x : Nat) := terminal x * (x+1)

/-- The only possible way to hit the small section point 20 is
through residue 13, which requires an earlier visit to 26. -/
private theorem table : ∀ i : Fin 54, i.val%27 ≠ 26 → i.val%27 ≠ 13 →
    T i.val%27 ≠ 13 ∧
    (i.val%2=0 → 2*terminal (T i.val) ≤ 3*factor i.val ∧ terminal (T i.val) ≤ 27) ∧
    (Aligned i.val →
      ((T i.val%27 ≠ 20 ∧ Aligned (T i.val) ∧
        ((i.val%2=0 ∧ factor i.val=18 ∧ terminal (T i.val)=27) ∨
        (i.val%2=1 ∧ 3*terminal (T i.val)=2*factor i.val))) ∨
        (i.val%2=0 ∧ terminal (T i.val) ≤ factor i.val))) := by decide +kernel

theorem local_bound {x : Nat} (pos : 0 < x) (outside : x%27 ≠ 26) (before : x%27 ≠ 13) :
    (T x%27 ≠ 13 ∧ T x ≠ 20) ∧
    (x%2=0 → 4*finalPotential (T x) ≤ 3*potential x+54) ∧
    (x%2=1 → finalPotential (T x) ≤ potential x) ∧
    (Aligned x →
      ((¬ InS (T x) ∧ Aligned (T x) ∧
       ((x%2=0 ∧ 4*finalPotential (T x) = 3*potential x+54) ∨
        (x%2=1 ∧ finalPotential (T x) = potential x))) ∨
       (x%2=0 ∧ 2*finalPotential (T x) < potential x+54))) := by
  have t := table ⟨x%54,by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp only at t
  unfold Aligned terminal factor VisitPieces.grade at t
  rw [← step_mod x,show x%54%27=x%27 by omega,show x%54%2=x%2 by omega] at t
  unfold finalPotential potential
  refine ⟨⟨t.1,?_⟩,?_,fun _ => edge pos outside,?_⟩
  · unfold T
    split <;> omega
  · intro even
    have half : 2*T x=x := by rw [T,ite_eq_left even]; omega
    have bounds : 2*terminal (T x) ≤ 3*factor x ∧ terminal (T x) ≤ 27 := t.2.1 even
    have h := Nat.mul_le_mul_right (x+1) bounds.1
    rw [Nat.mul_assoc,Nat.mul_assoc 3] at h
    have f := congrArg (fun u => terminal (T x)*u) (show 2*(T x+1)=(x+1)+1 by omega)
    rw [Nat.mul_left_comm,Nat.mul_add _ (x+1),Nat.mul_one] at f
    omega
  intro a
  rcases t.2.2 a with ⟨s,m,b⟩|⟨even,le⟩
  · left
    refine ⟨s,m,?_⟩
    rcases b with ⟨even,f,g⟩|⟨odd,e⟩
    · left
      have half : 2*T x=x := by rw [T,ite_eq_left even]; omega
      change factor x=18 at f
      change terminal (T x)=27 at g
      rw [f,g]
      omega
    · right
      change 3*terminal (T x) = 2*factor x at e
      have rise : 2*(T x+1) = 3*(x+1) := by unfold T; split <;> omega
      refine ⟨odd,Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide) ?_⟩
      rw [Nat.mul_left_comm,rise,Nat.mul_left_comm _ 3,← Nat.mul_assoc 3,e,Nat.mul_assoc]
  · right
    have b : terminal (T x) ≤ factor x := le
    have bound := Nat.mul_le_mul_right (x+1) b
    have f : factor x ≤ 27 := by unfold factor factorOf; split <;> decide
    have half : 2*T x=x := by rw [T,ite_eq_left even]; omega
    refine ⟨even,?_⟩
    rw [Nat.mul_left_comm,show 2*(T x+1)=x+1+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem section_count {x : Nat} (mem : InS x) : 0 < count x := by
  have pos : 0 < x := by unfold InS at mem; omega
  apply Nat.pos_of_ne_zero
  intro eq
  obtain ⟨u,fac⟩ := (WordGrowth.no_falls (gap x) x).mp eq
  have d : 27 ∣ landing x+1 := by
    rw [landing,odd_run_shift fac]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (gap_ge_three mem)) (Nat.dvd_mul_right _ _)
  have stop := (gap_spec pos).2.2.1
  unfold Stop InS at stop
  omega

/-!
## Leaving residue 26

At the start of a run in residue 26 write $x+1=2^r q$ with
$q$ odd. The next $r$ inputs are odd and the last two inputs
are either `01` or `00`. In the first case the jump has one fall
left, in the second it has two. In particular only $q=27$ and
the final `01` can attain equality in the cost bound.
-/

theorem tail_count {x r u : Nat} (len : gap x = r+2) (fac : x+1 = 2^r*u) :
    count x = falls 2 (3^r*u-1) := by
  have start := (WordGrowth.no_falls r x).mpr ⟨u,fac⟩
  have endpt : walk r x = 3^r*u-1 := by rw [← odd_run_shift fac]; omega
  rw [count,len,WordGrowth.falls_add,start,endpt,Nat.zero_add]

theorem pair_value {v : Nat} (odd : v%2=1) :
    (falls 2 (v-1) = 1 ∧ 4*walk 2 (v-1)+1 = 3*v) ∨
    (falls 2 (v-1) = 2 ∧ 4*walk 2 (v-1)+1 = v) := by
  have h : (v-1)%2=0 := by omega
  have a : T (v-1) = (v-1)/2 := by rw [T,ite_eq_left h]
  rw [falls,oddCount,h,oddCount,oddCount,a]
  change _ ∧ 4*T (T (v-1))+1 = _ ∨ _ ∧ 4*T (T (v-1))+1 = _
  rw [a,T]
  split <;> omega

theorem last {x : Nat} (hit : x%27 = 26) :
    ∃ r q, x+1 = 2^r*q ∧ (q = 27 ∨ 81 ≤ q) ∧
     ((count x = 1 ∧ 4*landing x+1 = 3^(r+1)*q) ∨
      (count x = 2 ∧ 4*landing x+1 = 3^r*q)) := by
  obtain ⟨r,q,fac,odd⟩ := split_twos_odd (Nat.succ_pos x)
  have d : 27 ∣ 2^r*q := by rw [← fac]; omega
  have cop : Nat.Coprime 27 (2^r) := (show Nat.Coprime 27 2 by decide).pow_right _
  have high := cop.dvd_of_dvd_mul_left d
  obtain ⟨time,ret⟩ := run26 r q x odd hit fac
  refine ⟨r,q,fac,by omega,?_⟩
  rw [tail_count time fac,ret,Nat.pow_succ',Nat.mul_assoc 3]
  exact pair_value (odd_mul odd r)

theorem on_section {x : Nat} (mem : InS x) :
    potential x = 18*(x+1) ∧ Aligned x ∧ x%27 ≠ 13 := by
  unfold InS at mem
  unfold potential factor VisitPieces.grade Aligned
  rw [mem]
  exact ⟨rfl,rfl,by decide⟩

end Collatz.LandingCost

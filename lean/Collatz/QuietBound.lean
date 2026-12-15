import Collatz.ExactCharges
import Collatz.OverflowSign

/-!
# Chapter overview

Which positive integers can get far above their start
before a particular binary digit appears? Use the ordinary
shortcut $T$ with **exact arithmetic**. Fix $b\ge1$. Ask
for bit $b$, the digit worth $2^b$, to stay zero in **all**
the values from $x$ up to and including $T^t x$
(`Digit.ZeroRun`). We will call such a segment a run
with bit $b$ clear.

Here are two striking facts.

* The gains $T^t x/x$ on those runs are unbounded
  (`Quiet.Unbounded`) exactly when the $(b+1)$-bit
  unsigned map has a cycle with an overflow
  (`Quiet.Wraps`). For example $b=8$ works. We do not
  know the answer for $b=63$.
* All unsigned words stop exactly when there is a
  **uniform deadline** by which every exact start $x>1$
  either falls below its start or shows bit $b$.

Thus even the time of the first drop can connect the
two problems. [Chapter 57](Chapter57.html) used
counts of odd steps. This chapter asks about the
actual sizes of the iterates. We use no assumption
that the Collatz conjecture holds.

-/

/-!
# Why a repeated residue can bound a peak

Start with $L=2^b$ and project to the low $b+1$ bits.
As long as bit $b$ stays clear the residues are below
$L$ and follow the unsigned rule
$W_{b+1}(r)=T(r)\bmod L$ (`Digit.ZeroRun.trace`).
Within $L$ steps one of these $L$ residues must repeat.

Suppose that **no** unsigned cycle overflows. Then
from any repeated residue $r$ the machine follows exact
$T$ round a cycle. The larger exact value $u$ at this
position has $u\ge r$ and follows the same parities
for the duration of the cycle. The ratio
$$
                    \frac{T^i u+1}{T^i r+1}
$$
cannot increase. At odd inputs we multiply top and
bottom by $3/2$. At even inputs we add one to both
before halving. The shift by one covers $r=0$ as well.

When the low residue returns to $r$, the exact value
is at most $u$ (`Quiet.lap_drop`). The same holds
from any later position on the cycle for which we
see a full lap. Hence every endpoint from step $L$
on can be matched or exceeded earlier on **that same
path**, before step $L$ (`Quiet.early_peak`).
-/

namespace Collatz.Quiet

open Overflow Digit

def Wraps (b : Nat) : Prop :=
  ∃ r p, 0<p ∧ orbit (machine b) p r=r ∧ 0<Overflow.count b p r

def Unbounded (b : Nat) : Prop :=
  ∀ K, ∃ x > 0, ∃ t, ZeroRun b t x ∧ K*x < walk t x

variable {b i j t x r p y A : Nat}

theorem early_cycle (s : r<2^b) :
    ∃ i < 2^b, ∃ p > 0, i+p≤2^b ∧ orbit (machine b) p (orbit (machine b) i r) =
      orbit (machine b) i r := by
  obtain ⟨i,j,h,l,e⟩ := Digit.pair (L:=2^b) (fun i => orbit (machine b) i r)
    (fun k _ => by
      cases k with
      | zero => exact s
      | succ k => rw [orbit_succ];exact Wrap.lower)
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  exact ⟨i,by omega,p,by omega,l,by rwa [← orbit_add,Eq.comm]⟩

theorem ratio {a d s : Nat} (small : s≤1) (m : a≤d)
    (h : ∀ k, k<t → walk k x%2=walk k y%2) (u : a*(x+s) ≤ d*(y+s)) :
    a*(walk t x+s) ≤ d*(walk t y+s) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    have l := ih (fun k v => h k (by omega))
    have f (v : Nat) : 2*(T v+s)=if v%2=0 then v+s+s else 3*(v+s)+(1-s) := by
      unfold T
      split <;> omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    rw [walk,orbit_succ,orbit_succ,Nat.mul_left_comm 2 a,Nat.mul_left_comm 2 d,f,f]
    rw [show orbit T t x%2=orbit T t y%2 from h t (by omega)]
    split
    · rw [Nat.mul_add a _ s,Nat.mul_add d _ s]
      exact Nat.add_le_add l (Nat.mul_le_mul_right _ m)
    rw [Nat.mul_add a,Nat.mul_add d,Nat.mul_left_comm a,Nat.mul_left_comm d]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul_right _ m)

theorem quiet_low (z : ZeroRun b t x) : x%2^(b+1)<2^b := by
  rw [Digit.erase (x:=x) (z 0 (by omega))]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lap_drop (no : ¬Wraps b) (z : ZeroRun b p x) (pos : 0<p)
    (lap : orbit (machine b) p (x%2^(b+1))=x%2^(b+1)) : walk p x≤x := by
  let r := x%2^(b+1)
  have c : Overflow.count b p r=0 :=
    Nat.eq_zero_of_not_pos (fun hit => no ⟨r,p,pos,lap,hit⟩)
  have h := (no_loss pos lap c).2
  have parity (j : Nat) (v : j<p) : walk j x%2=walk j r%2 := by
    rw [← h j,← z.trace j (by omega),Digit.parity (by omega)]
  have cmp := ratio (s:=1) (by decide) (Nat.succ_le_succ (Nat.mod_le x (2^(b+1))))
    parity (Nat.le_of_eq (Nat.mul_comm _ _))
  rw [← h p,lap,Nat.mul_comm (x+1)] at cmp
  exact Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left cmp (Nat.succ_pos _))

theorem early_peak (no : ¬Wraps b) (z : ZeroRun b t x) :
    ∃ i, i<2^b ∧ i≤t ∧ walk t x≤walk i x := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<2^b
    · exact ⟨t,l,Nat.le_refl _,Nat.le_refl _⟩
    obtain ⟨i,_,p,hp,s,lap⟩ := early_cycle (quiet_low z)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i+p≤t)
    have k := (rotated lap a).1
    unfold machine at k
    rw [← orbit_add _ i a,← z.trace (i+a) (by omega)] at k
    have zh : ZeroRun b p (walk (i+a) x) := by
      intro j u
      rw [walk,← orbit_add]
      exact z _ (by omega)
    have d := lap_drop no zh hp k
    rw [walk,← orbit_add,show i+a+p=i+p+a by omega] at d
    obtain ⟨j,v,f,w⟩ := ih (i+a) (by omega) (z.shorter (by omega))
    exact ⟨j,v,by omega,Nat.le_trans d w⟩

theorem doubles (i x : Nat) : walk i x ≤ 2^i*x := by
  induction i with
  | zero => simp [walk,orbit]
  | succ i ih =>
    rw [walk,orbit_succ,Nat.pow_succ',Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    change T (walk i x) ≤ 2*walk i x
    unfold T
    split <;> omega

theorem bounded (no : ¬Wraps b) (pos : 0<x) (z : ZeroRun b t x) :
    walk t x < 2^(2^b)*x := by
  obtain ⟨i,h,_,u⟩ := early_peak no z
  exact Nat.lt_of_le_of_lt (Nat.le_trans u (doubles i x))
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) h) pos)

end Collatz.Quiet

import Collatz.PeakTail
import Collatz.BinaryRoot
import Collatz.GreedyGap

/-!
# A long second climb with a prescribed landing

A fixed number of visits still allows a factor that tends to infinity more
slowly than every positive power of the start. This can occur even if we stop
at a landing (`PeakTail.fixed_gain`). In particular, for every $r\ge3$ there
are arbitrarily large $n$ for which the second landing from the peak start
$p_n$ satisfies $2^r L^2(p_n)\ge3^{6n+r}$. Increasing $r$ increases the factor
relative to $3^{6n}$.

Take the earlier family $x=48\cdot64^n-1$. Its first landing $y$
satisfies $4y+1=729^{n+1}$. The next input is even. Write $u=y/2$.
We know how to choose the low bits of $u$ by choosing $n$. We will
use some bits to pay for the length of the second climb, two to make
the next two steps falls and the rest to prescribe the low bits of
the second landing. This separates the size decision from the
decision about what comes next.
-/

namespace Collatz.PeakTail

private theorem half_eq {x z p : Nat} (e : 4*x+1 = 729*p) (d : 8*z+1 = 729*p) :
    InS x ∧ x = 2*z := by
  constructor
  · have m : 27 ∣ 4*x+1 := ⟨27*p, by omega⟩
    clear e d
    unfold InS
    omega
  · have h := e.trans d.symm
    clear e d
    omega

theorem half_after (n : Nat) :
    InS (landing (peak n)) ∧ landing (peak n) = 2*after n := by
  have h := (landing_peak n).2
  rw [show 6*n+6 = 6*(n+1) by omega,Nat.pow_mul] at h
  change 4*landing (peak n)+1 = 729^(n+1) at h
  have a := (after_peak n).2
  rw [Nat.pow_succ'] at h a
  exact half_eq h a

/-- The intermediate residues after the initial fall are 10, 2,
17 and 26. All further rises stay at residue 26. -/
theorem second_prefix {y u r w : Nat} (mem : InS y) (first : y = 2*u)
    (hr : 3 ≤ r) (div : u+1 = 2^r*w) (odd : w%2 = 1) :
    gap y = r+3 ∧ landing y = walk 2 (3^r*w-1) := by
  have pow := Nat.sub_add_cancel hr
  rw [← pow,Nat.pow_add,Nat.mul_comm (2^(r-3)),Nat.mul_assoc] at div
  unfold InS at mem
  have h0 : T y = u := by unfold T; split <;> omega
  have h1 : 2*T u = 3*u+1 := by unfold T; split <;> omega
  have h2 : 2*T (T u) = 3*T u+1 := by rw [T]; split <;> omega
  have h3 : 2*T (T (T u)) = 3*T (T u)+1 := by rw [T]; split <;> omega
  have a := gap_continue (x:=y) (by omega) (by unfold Stop InS; omega)
  rw [h0] at a
  have b := gap_continue (x:=u) (by omega) (by unfold Stop InS; omega)
  have c := gap_continue (x:=T u) (by omega) (by unfold Stop InS; omega)
  have d := gap_continue (x:=T (T u)) (by omega) (by unfold Stop InS; omega)
  have e := run26 (r-3) (27*w) (T (T (T u))) (by omega) (by omega)
    (by rw [Nat.mul_left_comm]; omega)
  have mul : 3^(r-3)*(27*w) = 3^r*w := by
    rw [← Nat.mul_assoc,show 27 = 3^3 from rfl,← Nat.pow_add,pow]
  rw [mul] at e
  exact ⟨by omega,by rw [a.2,b.2,c.2,d.2,e.2]⟩

theorem second_run {y u r w : Nat} (mem : InS y) (first : y = 2*u)
    (hr : 3 ≤ r) (div : u+1 = 2^r*w) (last : 3^r*w % 4 = 1) :
    gap y = r+3 ∧ 4*landing y+1 = 3^r*w ∧ InS (landing y) := by
  have odd : w%2 = 1 := by
    have := show 3^r*w%2=1 by omega
    rw [Nat.mul_mod, Nat.pow_mod, show 3%2=1 from rfl, Nat.one_pow] at this
    omega
  obtain ⟨time,eq⟩ := second_prefix mem first hr div odd
  have ret : 4*landing y+1 = 3^r*w := by
    rw [eq]
    change 4*T (T (3^r*w - 1))+1 = _
    unfold T
    split <;> split <;> omega
  have dz : 27 ∣ 3^r*w := Nat.dvd_trans (Nat.pow_dvd_pow 3 hr) (Nat.dvd_mul_right _ _)
  exact ⟨time,ret,by unfold InS; omega⟩

/-!
## Two independent choices

Choose any $r\ge3$ and any target class $-b-1$ modulo $2^L$.
A second climb of length $r$ has $u+1=2^r w$ for an odd $w$.
The requirement that two falls finish the return at $z$ means
$4z+1=3^r w$. Both requirements on the end are enforced by
$$
  3^r w + (4b+3)\equiv0\pmod{2^{L+2}}.
$$
The binary root of Chapter 5 supplies $w$ modulo $2^{L+2}$.
This prescribes one class of $u$ modulo $2^{r+L+2}$, so every
interval of that many consecutive choices of $n$ suffices.
-/

private theorem prescribe_factor (r l d C : Nat) (p : 0 < d) (size : d < 2^l) :
    ∃ n k, C ≤ n ∧ n < C+2^(r+l) ∧ after n+1 = 2^r*(d+2^l*k) := by
  obtain ⟨n,lo,hi,g⟩ := prescribe (r+l) (2^r*d-1) C
  have bit : (after n+1)%2^(r+l) = 2^r*d := by
    have p' := Nat.mul_pos (Nat.two_pow_pos r) p
    rw [Nat.add_mod,g,← Nat.add_mod,Nat.sub_add_cancel p',Nat.pow_add]
    exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left size (Nat.two_pow_pos _))
  refine ⟨n,(after n+1)/2^(r+l),lo,hi,?_⟩
  have eq := Nat.mod_add_div (after n+1) (2^(r+l))
  rw [bit] at eq
  rw [Nat.mul_add,← Nat.mul_assoc _ (2^l),← Nat.pow_add,eq]

theorem select_second (r L b C : Nat) (hr : 3 ≤ r) :
    ∃ n w, C ≤ n ∧ n < C+2^(r+(L+2)) ∧
      after n+1 = 2^r*w ∧ gap (landing (peak n)) = r+3 ∧
      4*landing (landing (peak n))+1 = 3^r*w ∧ InS (landing (landing (peak n))) ∧
      2^L ∣ landing (landing (peak n))+(b+1) := by
  let d := WordGrowth.binaryRoot (3^r) (4*b+3) (L+2)
  have odd : 3^r%2 = 1 := by rw [Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  have root : 2^(L+2) ∣ 3^r*d+(4*b+3) := WordGrowth.binaryRoot_dvd odd _ _
  have pos : 0 < d := by
    have dv := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ L+2 by omega)) root
    apply Nat.pos_of_ne_zero
    intro fail
    rw [fail,Nat.mul_zero] at dv
    omega
  obtain ⟨n,k,lo,hi,fac⟩ := prescribe_factor r _ d C pos (WordGrowth.binaryRoot_lt _ _ _)
  let w := d+2^(L+2)*k
  have dv : 2^(L+2) ∣ 3^r*w+(4*b+3) := by
    rw [show w=d+2^(L+2)*k from rfl,Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm _ (2^(L+2))]
    exact Nat.dvd_add root (Nat.dvd_mul_right _ _)
  have four := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ L+2 by omega)) dv
  obtain ⟨mem,half⟩ := half_after n
  obtain ⟨time,eq,hit⟩ := second_run mem half hr (w:=w) fac (by omega)
  refine ⟨n,w,lo,hi,fac,time,eq,hit,?_⟩
  rw [← eq,Nat.pow_add,Nat.mul_comm (2^L)] at dv
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
  rwa [show 4*(landing (landing (peak n))+(b+1)) =
      4*landing (landing (peak n))+1+(4*b+3) by omega]

/-- The excursion is still large at the landing itself. -/
theorem second_size {r n w z : Nat} (fac : after n+1 = 2^r*w)
    (land : 4*z+1 = 3^r*w) (mem : InS z) :
    3^(6*n+r) ≤ 2^r*z := by
  have eq : 8*(2^r*(4*z+1)) = 3^r*(729^(n+1)+7) := by
    rw [land,Nat.mul_left_comm (2^r),← fac,Nat.mul_left_comm,← (after_peak n).2]
    rw [show 8*(after n+1) = 8*after n+1+7 by omega]
  have p : 0 < z := by unfold InS at mem; omega
  have low : 2^r ≤ 2^r*z := Nat.le_mul_of_pos_right _ p
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^r),Nat.pow_succ',
    Nat.mul_add (3^r),Nat.mul_left_comm (3^r)] at eq
  rw [Nat.add_comm,Nat.pow_add,Nat.pow_mul]
  change 3^r*729^n ≤ _
  omega

/-!
## Keeping the gain for any fixed number of further returns

Require $8^h\mid z+7$. This makes the next $h$ jumps all shortest
returns. Each of them multiplies the value shifted by seven by $9/8$.
The lower bound at the second landing therefore persists.
-/

theorem shortest_tail {z h : Nat} (mem : InS z) (dv : 8^h ∣ z+7) :
    (∀ i, i < h → gap (orbit landing i z) = 3) ∧
    8^h*(orbit landing h z+7) = 9^h*(z+7) ∧
    z ≤ orbit landing h z ∧ InS (orbit landing h z) := by
  have steps : ∀ i, i < h → gap (orbit landing i z) = 3 := by
    have e : 27*(z/27)+20 = z := point_index mem
    have d : 8^h ∣ 27*(z/27+1) := by rwa [show 27*(z/27+1)=z+7 by omega]
    have p : Nat.Coprime (8^h) 27 := Nat.Coprime.pow_left _ (by decide)
    have u := (short_run_iff (z/27) h).mpr (p.dvd_of_dvd_mul_left d)
    rwa [e] at u
  refine ⟨steps,short_run_formula mem steps,?_⟩
  cases h with
  | zero => exact ⟨Nat.le_refl _,mem⟩
  | succ h =>
    have e := short_run_formula mem steps
    have low := Nat.mul_le_mul_right (z+7)
      (Nat.pow_le_pow_left (by decide : 8 ≤ 9) (h+1))
    rw [← e] at low
    have := Nat.le_of_mul_le_mul_left low (Nat.pow_pos (by decide : 0 < 8))
    have hit := (CleanReturn.shortest_greedy mem dv h (by omega)).1.2.1
    rw [orbit_succ]
    rw [orbit_succ] at this
    exact ⟨by omega,hit⟩

theorem fixed_gain (r h C : Nat) (hr : 3 ≤ r) :
    ∃ n, C ≤ n ∧ n < C+2^(r+(3*h+2)) ∧
      3^(6*n+r) ≤ 2^r * orbit landing (h+2) (peak n) ∧
      InS (orbit landing (h+2) (peak n)) := by
  obtain ⟨n,w,lo,hi,fac,_,land,mem,dv⟩ := select_second r (3*h) 6 C hr
  rw [Nat.pow_mul] at dv
  obtain ⟨_,_,inc,finish⟩ := shortest_tail mem dv
  exact ⟨n,lo,hi,Nat.le_trans (second_size fac land mem)
    (Nat.mul_le_mul_left _ inc),finish⟩

end Collatz.PeakTail

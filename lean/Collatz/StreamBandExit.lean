import Collatz.StreamPeakScale

/-!
# How quickly can we leave through the lower edge?

The peak result used a return below the **upper** edge. To
leave through the **lower** edge we need actual progress.
Let $A$ be that lower edge. Use a power separation certificate
(`LastSource.GapThrough`) through time $L$ with parameter $D$.
It guarantees $3^h<D(2^i-3^h)$ whenever $3^h<2^i$ in this
range. At the first contraction $i\le L$ the correction bound
therefore gives
$$
   (D+1)T^i(x)\le D(x+L).
$$
If $2DL\le A\le x$ this cuts at least $A/(2(D+1))$ from $x$.
We can repeat at most $2(D+1)$ times before leaving $[A,2A)$.
This estimate will use extra information about powers, unlike
the preceding result on peaks.
-/

namespace Collatz.Overshoot

open WordGrowth LastSource Coverage

variable {A x i k L D : Nat}

theorem first_drop (g : GapThrough L D) (e : First x i) (l : i≤L) :
    (D+1)*walk i x≤D*(x+L) := by
  let q := 3^oddCount i x
  have h := split_count i x
  have gap : (D+1)*q≤D*2^i := by
    have w := g i (oddCount i x) e.pos l (by omega) e.1
    rw [Nat.mul_sub] at w
    have : 0<3^oddCount i x := Nat.pow_pos (by decide)
    unfold q
    rw [Nat.succ_mul]
    omega
  have cost : 2^i*walk i x≤q*(x+L) := by
    have a := correction e.2
    have b := Nat.mul_le_mul_left q (show 3*x+oddCount i x≤3*(x+L) by omega)
    have u := Nat.le_trans a b
    rw [Nat.mul_left_comm,Nat.mul_left_comm q] at u
    exact Nat.le_of_mul_le_mul_left u (by decide)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^i) D]
  calc
    _ ≤ (D+1)*(q*(x+L)) := Nat.mul_le_mul_left _ cost
    _ ≤ D*(2^i*(x+L)) := by rw [← Nat.mul_assoc,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ gap

theorem progress (g : GapThrough L D) (e : First x i) (l : i≤L)
    (room : 2*D*L≤A) (hi : A≤x) :
    2*(D+1)*walk i x+A≤2*(D+1)*x := by
  have w := first_drop g e l
  rw [Nat.succ_mul,Nat.mul_add] at w
  rw [Nat.mul_assoc] at room
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (D+1) x,Nat.succ_mul D,Nat.succ_mul D]
  omega

theorem leave (g : GapThrough L D) (room : 2*D*L≤A)
    (all : ∀ y, A≤y → y<2*A → Contracts L y)
    (fit : x<2*A) {b : Nat} (paid : 2*(D+1)*x<2*(D+1)*A+b*A) :
    ∃ s, s≤b*L ∧ walk s x<A := by
  induction b generalizing x with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at paid
    exact ⟨0,Nat.zero_le _,Nat.lt_of_mul_lt_mul_left paid⟩
  | succ b ih =>
    by_cases low : x<A
    · exact ⟨0,Nat.zero_le _,low⟩
    obtain ⟨i,l,e⟩ := first (all x (by omega) fit)
    have step := progress g e l room (by omega)
    have lt : walk i x<x := Nat.lt_of_mul_lt_mul_left
      (show 2*(D+1)*walk i x<2*(D+1)*x by omega)
    rw [Nat.succ_mul b] at paid
    obtain ⟨s,time,hit⟩ := ih (x:=walk i x) (by omega) (by omega)
    exact ⟨i+s,by rw [Nat.succ_mul];omega,by rw [walk,orbit_add];exact hit⟩

theorem band_exit (hk : 0<k) (g : GapThrough L D) (room : 2*D*L≤2^(k-1))
    (all : Band k L) (fit : x<2^k) :
    ∃ s, s≤2*(D+1)*L ∧ walk s x<2^(k-1) := by
  have e : 2*2^(k-1)=2^k := by rw [← Nat.pow_succ',show (k-1).succ=k by omega]
  have high : x<2*2^(k-1) := by rwa [e]
  refine leave g room (fun y l h => all y ⟨l,by rwa [← e]⟩) high ?_
  rw [← Nat.mul_add,← Nat.two_mul]
  exact Nat.mul_lt_mul_of_pos_left high (by omega)

end Collatz.Overshoot

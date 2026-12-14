import Collatz.Anchor
import Collatz.CycleMarks

/-!
# Where should we cut a cyclic word?

Suppose a cycle takes $N$ shortcut steps, including $O$ odd
steps, where $N/O=p/q$. To bound the minimum from above, we can
start at **any** point. The right choice makes the odd steps
come early. A late odd step puts a large power of two in the
numerator of the formula for the starting value.

To see the choice, measure the surplus $qt-pj$ after $t$ steps,
$j$ of them odd. It ends at zero. Cut just where the surplus
is largest (`peak`). Starting there, the new surplus never
becomes positive (`GridCut.rotate`). In particular, the odd step with
exactly $j$ preceding odd steps occurs at position at most
$\lfloor pj/q\rfloor$, counting from zero.

This is the upper-bound argument of Halbeisen and Hungerbühler
(1997, Lemmas 4 and 5). We use it directly on the integer
orbit. We allow any number of traversals, so $p,q$ can be in
lowest terms even if the counts are not.
-/

namespace Collatz.GridCut

open FloorRank

theorem peak (f : Nat → Int) (n : Nat) (per : ∀ i, f (n+i)=f i) :
    ∃ i, i≤n ∧ ∀ t, t≤n → f (i+t)≤f i := by
  have max_at (b : Nat) : ∃ i, i≤b ∧ ∀ j, j≤b → f j≤f i := by
    induction b with
    | zero =>
      refine ⟨0,by omega,fun j le => ?_⟩
      rw [show j=0 by omega]
      exact Int.le_refl _
    | succ b ih =>
      obtain ⟨i,hi,h⟩ := ih
      by_cases up : f i≤f (b+1)
      · refine ⟨b+1,by omega,fun j hj => ?_⟩
        by_cases small : j≤b
        · exact Int.le_trans (h _ small) up
        rw [show j=b+1 by omega]
        exact Int.le_refl _
      · refine ⟨i,by omega,fun j hj => ?_⟩
        by_cases small : j≤b
        · exact h _ small
        rw [show j=b+1 by omega]
        omega
  obtain ⟨i,hi,h⟩ := max_at n
  refine ⟨i,hi,fun t ht => ?_⟩
  by_cases small : i+t≤n
  · exact h _ small
  have key : f (i+t)=f (i+t-n) := by
    rw [← per (i+t-n),Nat.add_sub_of_le (by omega : n≤i+t)]
  rw [key]
  exact h _ (by omega)

def Ahead (p q N x : Nat) : Prop :=
  ∀ t, t≤N → q*t≤p*oddCount t x

theorem rotate {x N p q : Nat} (cyc : walk N x=x) (slope : q*N=p*oddCount N x) :
    ∃ i, i≤N ∧ walk N (walk i x)=walk i x ∧ oddCount N (walk i x)=oddCount N x ∧
      Ahead p q N (walk i x) := by
  let f (t : Nat) := (↑(q*t):Int)-↑(p*oddCount t x)
  have per (i : Nat) : f (N+i)=f i := by
    unfold f
    rw [oddCount_add,cyc,Nat.mul_add,Nat.mul_add,slope]
    omega
  obtain ⟨i,hi,h⟩ := peak f N per
  have e := Anchor.rotate cyc i
  refine ⟨i,hi,e.1,e.2.1,fun t ht => ?_⟩
  have a := h t ht
  unfold f at a
  rw [oddCount_add,Nat.mul_add,Nat.mul_add] at a
  omega

/-- Accumulate the numerator in the order of the odd inputs.
A new odd input triples the numerator and adds the power of
two at its position. Here we use the latest allowed position. -/
def upper (p q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 3*upper p q j + 2^(p*j/q)

example : upper 5 3 3=23 := by decide

theorem affine {x N p q : Nat} (ahead : Ahead p q N x) (hq : 0<q)
    {t : Nat} (le : t≤N) :
    2^t*walk t x ≤ 3^oddCount t x*x+upper p q (oddCount t x) := by
  induction t with
  | zero => simp [walk,orbit,oddCount,upper]
  | succ t ih =>
    have bound := ih (by omega)
    have a := ahead t (by omega)
    have v : t ≤ p*oddCount t x/q :=
      (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; exact a)
    have e : 2^(t+1)*walk (t+1) x =
        2^t*((1+2*(walk t x%2))*walk t x+walk t x%2) := by
      rw [← Anchor.step,Nat.pow_succ,Nat.mul_assoc]
      exact congrArg (fun z => 2^t*(2*z)) (orbit_succ T t x)
    rw [e,oddCount_add]
    have f : oddCount 1 (walk t x)=walk t x%2 := by simp [oddCount]
    rw [f]
    by_cases even : walk t x%2=0
    · simpa only [even,Nat.add_zero,Nat.mul_zero,Nat.one_mul] using bound
    rw [show walk t x%2=1 by omega,upper,Nat.pow_succ,Nat.mul_comm (3^_),Nat.mul_assoc 3]
    rw [Nat.mul_add,show 1+2*1=3 by rfl,Nat.mul_comm 3 (walk t x),
      ← Nat.mul_assoc,Nat.mul_one]
    have v' := Nat.pow_le_pow_right (by decide : 0<2) v
    omega

/-!
The closed path with start $y$ at this cut therefore satisfies
$(2^N-3^O)y\le U(p,q,O)$. Any lower bound $m$ on the entire
cycle satisfies the same inequality. The role of integrality is
limited here. A fraction can satisfy this bound with equality
without giving any integer cycle. For instance the word
$11010$ has numerator 23 and denominator 5.
-/

theorem ceiling {x N p q : Nat} (c : MinCycle x N) (hq : 0<q)
    (slope : q*N=p*oddCount N x) :
    (2^N-3^oddCount N x)*x ≤ upper p q (oddCount N x) := by
  obtain ⟨i,_,lap,same,a⟩ := rotate c.loop slope
  have k := affine a hq (Nat.le_refl N)
  rw [lap,same] at k
  refine Nat.le_trans (Nat.mul_le_mul_left _ (c.lower i)) ?_
  rw [Nat.sub_mul]
  omega

end Collatz.GridCut

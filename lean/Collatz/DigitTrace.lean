import Collatz.DigitSpan
import Collatz.Landing

/-!
# Watching a single column forever

There is an equivalence for **every** position $b$,
without a machine hypothesis (`Digit.eventually_periodic`).
The readings in that column are eventually periodic if
and only if the exact orbit repeats a state.

Indeed, suppose a period $p>0$ starts at time $n$
(`Digit.PeriodicRead`). Look at the $2^b+1$ times
$n,n+p,\ldots,n+2^b p$. Two of the values have equal
low $b$ bits. Their entire future readings agree, so the
values coincide (`Digit.read_forces_repeat`). The period
of the states need not be the observed period $p$.

Thus on an escaping trajectory **each fixed bit** must
change infinitely often. Even a repeating pattern of
changes is impossible (`Digit.aperiodic`). This is
compatible with every finite prescription in the first
section.
-/

namespace Collatz.Digit

def PeriodicRead (b x n p : Nat) :=
  ∀ i, bit b (walk (n+i) x) = bit b (walk (n+i+p) x)

theorem translated {b x n p : Nat} (per : PeriodicRead b x n p) (a i : Nat) :
    bit b (walk (n+i+a*p) x) = bit b (walk (n+i) x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc, Nat.add_assoc n i (a*p),← per,← Nat.add_assoc,ih]

theorem read_forces_repeat {b x n p : Nat} (per : PeriodicRead b x n p) :
    ∃ i j, i < j ∧ j ≤ 2^b ∧ walk (n+i*p) x = walk (n+j*p) x := by
  obtain ⟨i,j,l,u,d⟩ := pair (L:=2^b) (fun i => walk (n+i*p) x%2^b)
    (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨i,j,l,u,equal_future d ?_⟩
  intro a
  rw [walk,← orbit_add,← orbit_add,Nat.add_right_comm n (i*p),Nat.add_right_comm n (j*p)]
  exact (translated per i a).trans (translated per j a).symm

theorem eventually_periodic (b x : Nat) :
    (∃ n p, 0 < p ∧ PeriodicRead b x n p) ↔
    ∃ i j, i < j ∧ walk i x = walk j x := by
  constructor
  · rintro ⟨n,p,pos,h⟩
    obtain ⟨i,j,l,_,e⟩ := read_forces_repeat h
    exact ⟨_,_,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right l pos) n,e⟩
  · rintro ⟨i,j,p,e⟩
    refine ⟨i,j-i,by omega,fun t => ?_⟩
    rw [Nat.add_right_comm i t,Nat.add_sub_of_le (by omega),walk,orbit_add,orbit_add T j]
    exact congrArg (fun v => bit b (walk t v)) e

theorem aperiodic {x : Nat} (esc : Escapes T x) (b n p : Nat) (pos : 0 < p) :
    ¬ PeriodicRead b x n p := by
  intro h
  exact (escapes_iff_no_repeat T x).mp esc ((eventually_periodic b x).mp ⟨n,p,pos,h⟩)

end Collatz.Digit

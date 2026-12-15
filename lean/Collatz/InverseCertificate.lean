import Collatz.InverseMask
import Collatz.PrefixMerge

/-!
# What remains to prove on an interval

The starting value itself admits a second, independent
test. If $R_p(x)>0$ and $p\le75235$, some smaller start
leads to $x$ (`Competitor.preimage`). The winning route
uses at most $\lfloor75235p/47468\rfloor$ steps. This
is within the range of the integer score for detecting
a multiplier above one. The assertion also covers the
familiar mod-9 test with $p=2$.

Keep the starts that pass this initial test, the checks
on the first $a$ steps, and the $b$ steps after the cut
(`Competitor.Remains`). If $a+b\le447$, proving convergence
for these starts from $2^{16}$ through the desired limit
suffices (`Competitor.interval`). A least counterexample
would have to pass every test (`Competitor.necessary`).
The smaller interval is already covered by the kernel
proof in [Chapter 4](Chapter04.html).

**Open question.** Can one reuse the same calculation
far enough past a cut to reduce the exponential cost of
an entire interval? A fixed table helps the constant in
the work per start. It leaves a large number of survivors.
-/

namespace Collatz.Competitor

open WordGrowth DropScan

variable {p j a b s v x n : Nat}

theorem reward_path (p x : Nat) : ∃ v s, walk s v=x ∧ oddCount s v ≤ p ∧
    reward p x+47468*s=75235*oddCount s v ∧
    47468*(s-oddCount s v) ≤ 27767*p := by
  obtain ⟨v,s,e,u,w⟩ := realizes p x
  have := split_count s v
  exact ⟨v,s,e,u,w,by omega⟩

theorem positive_source (e : walk s v=x) (pos : 0<x) : 0<v := by
  apply Nat.lt_of_not_ge
  intro low
  have z (s : Nat) : walk s 0=0 := by
    induction s with
    | zero => rfl
    | succ s ih => exact ih
  rw [show v=0 by omega,z] at e
  omega

theorem preimage (pos : 0<x) (lim : p≤75235) (good : 0<reward p x) :
    ∃ v s, 0<v ∧ v<x ∧ walk s v=x ∧ 47468*(s-oddCount s v) ≤ 27767*p := by
  obtain ⟨v,s,e,u,w,d⟩ := reward_path p x
  have t : 0<s := by
    apply Nat.lt_of_not_ge
    intro z
    rw [show s=0 by omega,oddCount] at w
    omega
  have a := (local_counter _ _ t (by omega)).mpr (show 47468*s<75235*oddCount s v by omega)
  have r := TwoSided.backward s v
  rw [e] at r
  exact ⟨v,s,positive_source e pos,
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt r (Nat.mul_lt_mul_of_pos_right a pos)),e,d⟩

def Remains (p j a b x : Nat) : Prop :=
  reward p x=0 ∧ (∀ i≤a, Safe (min j (oddCount i x)) i x) ∧
  demand j b (walk a x)+47468*a ≤ 75235*oddCount a x

theorem necessary (lim : p≤75235) (time : a+b≤447) (big : 2^16≤x)
    (earlier : ∀ v, 0<v → v<x → Reaches T v 1) (bad : ¬ Reaches T x 1) :
    Remains p j a b x := by
  have safe (i k : Nat) (l : i≤a+b) (u : k≤oddCount i x) : Safe k i x := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v,s,z,h,_,e⟩ := smaller big (by omega) u no
    exact bad (reaches_one_of_merger e.symm (earlier v z h))
  refine ⟨?_,fun i l => safe _ _ (by omega) (Nat.min_le_right ..),?_⟩
  · apply Nat.eq_zero_of_not_pos
    intro yes
    obtain ⟨v,s,z,h,e,_⟩ := preimage (by omega) lim yes
    exact bad (reaches_one_of_merger (i:=0) e.symm (earlier v z h))
  rw [need]
  constructor
  · have h := safe a 0 (by omega) (Nat.zero_le _)
    unfold Safe at h
    omega
  intro i l
  have h := safe (a+i) (min j (oddCount i (walk a x))) (by omega)
    (by rw [oddCount_add];omega)
  rwa [Safe,oddCount_add,walk,orbit_add] at h

theorem interval (lim : p≤75235) (time : a+b≤447)
    (tests : ∀ x, 2^16≤x → x≤n → Remains p j a b x → Reaches T x 1) :
    ∀ x, 0<x → x≤n → Reaches T x 1 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro pos size
    by_cases small : x≤2^16
    · exact Prefix.reaches22 x pos (by omega)
    apply Classical.byContradiction
    intro bad
    exact bad (tests x (by omega) size (necessary lim time (by omega)
      (fun v z h => ih v h z (by omega)) bad))

end Collatz.Competitor

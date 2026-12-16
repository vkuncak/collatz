import Collatz.StreamProgression

/-!
# How to defeat a deadline

If none of the first $b$ multipliers is below one, try a longer
deadline $b+r$. Force the next $r$ steps to be rises. At time $b$
the state is $T^b(x)+3^h q u$. We want it to be $-1$ modulo
$2^r$. Since $3^h q$ is odd, this is one soluble congruence.
It has a solution in every block of $2^r$ successive indices $u$.

This even gives counterexamples arbitrarily far out for each
**fixed** deadline. Different deadlines may require different
starts. Nothing here constructs an infinite orbit avoiding descent.
-/

namespace Collatz.Coverage

open WordGrowth

variable {k b q x a u r : Nat}

theorem all_ones {z : Nat} (yes : 2^r ∣ z+1) : oddCount r z=r := by
  obtain ⟨j,e⟩ := yes
  cases j with
  | zero => simp at e
  | succ j =>
    rw [Nat.mul_succ] at e
    have p := Nat.two_pow_pos r
    rw [show z=2^r-1+2^r*j by omega,(walk_lift r _ _).2,Pairs.ones]

theorem force (r b x a : Nat) (odd : q%2=1) :
    ∃ u, a≤u ∧ u<a+2^r ∧ 2^r ∣ walk b (member b q x u)+1 := by
  let A := 3^oddCount b x*q
  let B := A*a+(walk b x+1)
  have o : A%2=1 := by unfold A; rw [Nat.mul_mod,odd_three_pow,odd]
  let z := binaryRoot A B r
  have sm : z<2^r := binaryRoot_lt ..
  refine ⟨a+z,by omega,by omega,?_⟩
  rw [member,(walk_lift b x _).1,← Nat.mul_assoc,Nat.mul_add]
  have e : 2^r ∣ A*z+B := binaryRoot_dvd o B r
  unfold B A at e
  rwa [show walk b x+(3^oddCount b x*q*a+3^oddCount b x*q*z)+1 =
    3^oddCount b x*q*z+(3^oddCount b x*q*a+(walk b x+1)) by omega]

theorem survives (none : ¬Contracts b x) (yes : 2^r ∣ walk b x+1) :
    ¬Contracts (b+r) x := by
  rintro ⟨i,l,p⟩
  by_cases t : i≤b
  · exact none ⟨i,t,p⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge t)
  have good : 2^b≤3^oddCount b x := Nat.le_of_not_lt (fun low => none ⟨b,Nat.le_refl _,low⟩)
  have high : 2^n ∣ walk b x+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : n≤r)) yes
  rw [oddCount_add,all_ones high,Nat.pow_add,Nat.pow_add] at p
  exact Nat.not_lt_of_ge (Nat.mul_le_mul good (Nat.pow_le_pow_left (by decide) _)) p

theorem postpone (odd : q%2=1) (none : ¬Contracts (min k b) x) (a : Nat) :
    ∃ u, a≤u ∧ u<a+2^(k-b) ∧ ¬Contracts k (member b q x u) := by
  obtain ⟨u,lo,hi,rises⟩ := force (k-b) b x a odd
  refine ⟨u,lo,hi,?_⟩
  rcases Nat.le_total k b with l|l
  · rwa [member,contract_lift l,← Nat.min_eq_left l]
  · rw [Nat.min_eq_right l] at none
    have still : ¬Contracts b (member b q x u) := by
      rwa [member,contract_lift (Nat.le_refl b)]
    simpa [Nat.add_sub_of_le l] using survives still rises


/-!
# A finite test that covers arbitrarily large integers

Let $K$ be the proposed deadline. A uniform drop on the tail
occurs exactly when **some** prefix of length at most $\min(K,b)$
contracts. If we include the initial index $u=0$, we must separately
check the initial value $x$. The second equivalence uses power
separation to cover all the other indices without a lower cutoff.
-/

theorem exact (odd : q%2=1) : Eventually k b q x ↔ Contracts (min k b) x := by
  refine ⟨?_,sufficient (by omega)⟩
  rintro ⟨a,good⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨u,l,_,bad⟩ := postpone odd none a
  exact bad (necessary (good u l))

theorem all_positive (sep : PowerGap.Separation) (odd : q%2=1) :
    (∀ u, 0<u → Drops k (member b q x u)) ↔ Contracts (min k b) x :=
  ⟨fun h => (exact odd).mp ⟨1,h⟩,fun h _ hu => positive sep (by omega) h hu⟩

theorem whole (sep : PowerGap.Separation) (odd : q%2=1) :
    (∀ u, Drops k (member b q x u)) ↔ Drops k x ∧ Contracts (min k b) x := by
  constructor
  · intro h
    exact ⟨by simpa [member] using h 0,(exact odd).mp ⟨0,fun u _ => h u⟩⟩
  · rintro ⟨h,t⟩ u
    rcases Nat.eq_zero_or_pos u with rfl|hu
    · simpa [member] using h
    · exact (all_positive sep odd).mpr t u hu

theorem any_deadline (odd : q%2=1) :
    (∃ k, Eventually k b q x) ↔ Contracts b x := by
  constructor
  · rintro ⟨k,w⟩
    obtain ⟨i,l,p⟩ := (exact odd).mp w
    exact ⟨i,(Nat.le_min.mp l).2,p⟩
  · intro c
    exact ⟨b,(exact odd).mpr (by simpa using c)⟩

end Collatz.Coverage

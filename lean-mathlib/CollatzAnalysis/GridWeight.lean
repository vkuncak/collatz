import CollatzAnalysis.ShortValues

/-!
# When the uncovered odd inputs are spread across several scales

The bound using a single threshold charges every small input
the maximum number of doublings. We can give each input just
enough doublings to reach that threshold. We also want to
charge each different input once, even when the stated period
can traverse the cycle several times.

For a natural-valued function $b$, give the odd value $y$
weight $2^{b(y)}-1$. The proof below adds up the weights of
a finite set containing the small odd inputs. One occurrence
maps to the pair consisting of its block of $p$ steps and its
value. Equal values are at least $p$ steps apart, so the pairs
are all different.
-/

namespace CollatzAnalysis.Grid

open Finset Real Collatz LiftCut Gelfond

def cost (b : ℕ → ℕ) (y : ℕ) : ℕ := 2^b y-1
def mass (b : ℕ → ℕ) (A : Finset ℕ) : ℕ := ∑ y ∈ A, cost b y

theorem bill_eq {b : ℕ → ℕ} {H : ℕ} (zero : ∀ y, H≤y → b y=0) (n x : ℕ) :
    bill b n x = ∑ i ∈ times H n x, cost b (walk i x) := by
  induction n with
  | zero => simp [times,bill,SlotCount.total]
  | succ n ih =>
    change bill b n x+extra b (walk n x) = _
    unfold times at ih ⊢
    rw [ih,range_add_one,filter_insert]
    split
    · rename_i h
      rw [sum_insert (by simp)]
      simp only [extra,h.1,one_mul,cost,add_comm]
    · rename_i h
      by_cases a : walk n x<H
      · have e : walk n x%2=0 := by omega
        simp [extra,e]
      · simp [extra,zero _ (by omega : H≤walk n x)]

theorem by_value {p q d x H : ℕ} (lap : walk (p*d) x=x) (o : oddCount (p*d) x=q*d)
    (cop : p.Coprime q) (hp : 0<p) (hd : 0<d)
    {b : ℕ → ℕ} (zero : ∀ y, H≤y → b y=0) :
    bill b (p*d) x ≤ d * mass b (values H (p*d) x) := by
  rw [bill_eq zero]
  exact weighted_values lap o cop hp hd H (cost b)

theorem value_mass {p q d x H : ℕ} {D : ℝ} (lap : walk (p*d) x=x)
    (o : oddCount (p*d) x=q*d) (cop : p.Coprime q)
    (hp : 0<p) (hq : 0<q) (hd : 0<d) (pd : 0<D) (gap : 1/D<Lam p q)
    (b : ℕ → ℕ) (zero : ∀ y, H≤y → b y=0) (high : ∀ i, H≤2^b (walk i x)*walk i x) :
    3*H/(D+d)-q/(2*log 2)-1/2 ≤ (mass b (values H (p*d) x):ℝ) := by
  have c := billed lap o cop hq hd pd gap b high
  have m := by_value lap o cop hp hd zero
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by positivity)
  exact c.trans (by exact_mod_cast m)

/-!
## A different cost in each band

Take the upper threshold $2^{75}$. A start in the lowest band
$[2^{71},2^{72})$ needs four doublings, so it costs 15. An
input in the highest band $[2^{74},2^{75})$ costs just one.
The rule applies to any mixture of the four bands. An upper
bound on the total cost of the unchecked inputs suffices.
-/

def shift75 (y : ℕ) : ℕ :=
  if y<2^72 then 4 else if y<2^73 then 3 else if y<2^74 then 2 else if y<2^75 then 1 else 0

theorem schedule (y : ℕ) :
    cost shift75 y =
      if y<2^72 then 15 else if y<2^73 then 7 else if y<2^74 then 3 else
        if y<2^75 then 1 else 0 := by
  unfold cost shift75
  split_ifs <;> decide

theorem enough {y : ℕ} (low : 2^71≤y) : 2^75≤2^shift75 y*y := by
  unfold shift75
  split_ifs <;> norm_num <;> omega

theorem stop (y : ℕ) (high : 2^75≤y) : shift75 y=0 := by
  unfold shift75
  split_ifs <;> omega

theorem round_mass {B q D d H m : ℕ}
    (cmp : (B:ℚ)<3*H/(D+d)-q/(2*(6931471803/10000000000:ℚ))-1/2)
    (billBound : 3*(H:ℝ)/(D+d)-q/(2*log 2)-1/2 ≤ m) :
    B+1 ≤ m := by
  have v : ((B:ℚ):ℝ) <
      ((3*H/(D+d)-q/(2*(6931471803/10000000000:ℚ))-1/2:ℚ):ℝ) := by
    exact_mod_cast cmp
  push_cast at v
  have l : (6931471803:ℝ)/10000000000<log 2 := by linarith only [log_two_gt_d9]
  have f : (B:ℝ) < m := by
    refine lt_of_lt_of_le v (le_trans ?_ billBound)
    gcongr
  exact Nat.succ_le_of_lt (by exact_mod_cast f)

theorem full_cost {p q d x D : ℕ} (lap : walk (p*d) x=x)
    (o : oddCount (p*d) x=q*d) (cop : p.Coprime q)
    (hp : 0<p) (hq : 0<q) (hd : 0<d) (pd : 0<D) (gap : 1/(D:ℝ)<Lam p q)
    (floor : ∀ i, 2^71≤walk i x)
    (cmp : (2645148804:ℚ)<3*2^75/(D+d)-q/(2*(6931471803/10000000000:ℚ))-1/2) :
    2645148805 ≤ mass shift75 (values (2^75) (p*d) x) := by
  have a := value_mass lap o cop hp hq hd (by positivity) gap shift75 stop
    (fun i => enough (floor i))
  apply round_mass (B:=2645148804) (H:=2^75) (D:=D) (d:=d) (q:=q) _ a
  push_cast
  exact cmp

open FloorRank

theorem bands {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (short : P<332185122221 ∨ oddCount P x<209585477303) :
    2645148805 ≤ mass shift75 (values (2^75) P x) := by
  have f : ∀ i, 2^71≤walk i x := fun i => floor.trans (c.lower i)
  rcases CyclePair.counts c (by omega) with ⟨rfl,o⟩|⟨rfl,o⟩|⟨rfl,o⟩|other
  · exact full_cost (p:=First.steps) (q:=First.odds) (d:=1) (D:=First.D)
      (x:=x) c.loop o First.cop (by decide) (by decide)
      (by decide) (by decide) First.gap f (by decide +kernel)
  · exact full_cost (p:=Second.steps) (q:=Second.odds) (d:=1) (D:=Second.D)
      (x:=x) c.loop o Second.cop (by decide) (by decide)
      (by decide) (by decide) Second.gap f (by decide +kernel)
  · exact full_cost (p:=First.steps) (q:=First.odds) (d:=2) (D:=First.D)
      (x:=x) c.loop o First.cop (by decide) (by decide)
      (by decide) (by decide) First.gap f (by decide +kernel)
  · omega

def WeightedCoverage : Prop :=
  ∃ A : Finset ℕ, mass shift75 A ≤ 2645148804 ∧
    ∀ y, 2^71≤y → y<2^75 → y%2=1 → y ∉ A → Reaches T y 1

theorem of_sparse (covered : Coverage 4 176343253) : WeightedCoverage := by
  obtain ⟨A,size,hit⟩ := covered
  refine ⟨A,?_,hit⟩
  calc
    mass shift75 A ≤ ∑ _y ∈ A, 15 := by
      refine sum_le_sum fun y _ => ?_
      rw [schedule]
      split_ifs <;> decide
    _ = #A*15 := by simp
    _ ≤ 2645148804 := by omega

theorem weighted (verified : LapPeriod.Below (2^71))
    (covered : WeightedCoverage) {x P : ℕ} (cycle : NontrivialCycle x)
    (pos : 0<P) (loop : walk P x=x) :
    332185122221≤P ∧ 209585477303≤oddCount P x := by
  obtain ⟨y,c,floor,odd⟩ := at_start (by decide) verified cycle pos loop
  by_contra! bad
  have h := bands c floor (by omega)
  obtain ⟨A,size,test⟩ := covered
  have sub := exceptions c floor test
  have up : mass shift75 (values (2^75) P y) ≤ mass shift75 A :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  omega

end CollatzAnalysis.Grid

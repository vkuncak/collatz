import Collatz.MarginCode

/-!
# Cutting a binary period short

So far the exact first-row test used a table of $M2^n$
starts. What if we stop at **any** $N$? For a target $y$
let $P$ be the inverse profile through time $n$, measured
in units of $2^{-n}$. Use the test
$$
     2^n y < N P
$$
(`Multiplier.Predicted`). For a complete number of periods
it is exact. For a partial period it can miss a value.
At $N=28$ the path from $27$ reaches $71$ in five steps.
Here $32\cdot71=2272$ while $28\cdot81=2268$.
Can such an error occur far from the top of the table?

Follow **any** path from $x$ for $n$ steps, and let $h$
be its number of odd inputs. We will show
$$
   2^n y\le P(x+h/3).
$$
Thus even when the test misses, every source giving
the height by the deadline must lie in the last
$\lfloor n/3\rfloor$ rows.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {N n i x y : Nat}

def Predicted (N n y : Nat) := 2^n*y<N*profile n y

instance (N n y : Nat) : Decidable (Predicted N n y) := by
  unfold Predicted;infer_instance

theorem cost_step (p x y h : Nat) (a : 3*y≤p*x) (b : h≤p) :
    3*(3*y+h)≤3*p*(x+1) := by
  rw [Nat.mul_succ,Nat.mul_assoc]
  omega

theorem profile_cost (n x : Nat) :
    3*(2^n*walk n x)≤profile n (walk n x)*(3*x+oddCount n x) := by
  induction n with
  | zero => simp [walk,orbit,oddCount,profile]
  | succ n ih =>
    have b := (profile_bounds n (walk n x)).1
    have a := next_profile x n
    rw [InverseTime.last_count]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ a)
    rw [Nat.pow_succ,Nat.mul_assoc,show walk (n+1) x=T (walk n x) from orbit_succ ..]
    rcases Nat.mod_two_eq_zero_or_one (walk n x) with e|e
    · have q : 2*T (walk n x)=walk n x := by unfold T;split <;> omega
      rw [q,e,Nat.pow_zero,Nat.one_mul,Nat.add_zero]
      exact ih
    have q : 2*T (walk n x)=3*walk n x+1 := by unfold T;split <;> omega
    rw [q,e,Nat.pow_one,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^n),← Nat.add_assoc]
    exact cost_step _ _ _ _ ih b

/-!
## Why the additive term stays small in these units

Let $P_i$ be the profile at the height reached at step $i$.
The profile is always at least $2^i$ since we can start at
the destination. If the next step is a fall then
$2^{i+1}y_{i+1}=2^iy_i$ and $P_{i+1}\ge P_i$.
For a rise the scaled height becomes $3\cdot2^iy_i+2^i$
whereas $P_{i+1}\ge 3P_i$. In units of the new profile
the extra term is at most $1/3$. This proves the bound
by induction from $x$.

For the converse use a path actually giving the best
multiplier. The affine correction is nonnegative so
its start is at most $2^n y/P$. Hence a positive answer
to the test never introduces a spurious height.
-/

theorem predicted_of_cost (a : 3*x+oddCount n x<3*N) : Predicted N n (walk n x) := by
  have b := Nat.lt_of_le_of_lt (profile_cost n x) (Nat.mul_lt_mul_of_pos_left a
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (profile_bounds ..).1))
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  exact Nat.lt_of_lt_of_eq b (by ac_rfl)

theorem predicted_later (a : Predicted N i y) (l : i≤n) : Predicted N n y := by
  induction l with
  | refl => exact a
  | @step k _ h =>
    rw [Predicted,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0<2))
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ (profile_next ..))

theorem prediction_iff : Predicted N n y ↔
    ∃ x i, x<N ∧ i≤n ∧ walk i x=y ∧ 2^i*y<N*3^oddCount i x := by
  constructor
  case mpr =>
    rintro ⟨x,i,_,l,rfl,b⟩
    exact predicted_later (Nat.lt_of_lt_of_le b
      (Nat.mul_le_mul_left _ (profile_ge ..)) : Predicted N i _) l
  intro a
  obtain ⟨v,s,l,e,q⟩ := profile_attained n y
  have h : v<N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
    apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount s v)
    calc
      _ = 2^n * (3^oddCount s v*v) := by ac_rfl
      _ ≤ 2^n * (2^s*y) := Nat.mul_le_mul_left _ (e ▸ TwoSided.backward s v)
      _ = 2^s * (2^n*y) := by ac_rfl
      _ < 2^s * (N*profile n y) := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)
      _ = _ := by rw [Nat.mul_left_comm (2^s),← q];ac_rfl
  refine ⟨v,s,h,l,e,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
  calc
    _ = 2^s*(2^n*y) := by ac_rfl
    _ < 2^s*(N*profile n y) := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)
    _ = _ := by rw [Nat.mul_left_comm (2^s),← q];ac_rfl

theorem predicted_sound (a : Predicted N n y) : y ∈ seen T N n := by
  obtain ⟨v,s,h,l,e,_⟩ := prediction_iff.mp a
  exact all_seen.mpr ⟨v,s,h,l,e⟩

theorem predicted_prefix (a : x+n/3<N) (l : i≤n) : Predicted N n (walk i x) := by
  have c : oddCount i x≤i := by
    obtain ⟨w,rfl,g⟩ := path_word x i
    rw [path_count g]
    exact List.count_le_length
  exact predicted_later (predicted_of_cost (by omega)) l

theorem missed_sources (a : ¬Predicted N n y) (l : i≤n) (e : walk i x=y) :
    3*N≤3*x+oddCount i x ∧ N-n/3≤x := by
  subst y
  exact ⟨Nat.le_of_not_gt (fun h => a (predicted_later (predicted_of_cost h) l)),
    Nat.le_of_not_gt fun h => a (predicted_prefix (by omega) l)⟩

theorem partial_example :
    First T 28 5 27 ∧ walk 5 27=71 ∧ profile 5 71=81 ∧ ¬Predicted 28 5 71 := by
  decide +kernel

/-!
## A mistake can affect two dates

Give a height a predicted date, the first time the
profile test includes it (`Multiplier.Due`). The true
date is never later. If they differ, the true first
row must lie in the narrow strip just found. Thus a
discrepancy in either direction at a single date $n$
can be charged to a visit from that strip by time $n$.

Only the true date may exist. If the predicted
date exists, we know the true date exists. In using a
finite deadline we also allow predictions that have
not yet included a height.
-/

def Due (N n y : Nat) :=
  Predicted N n y ∧ N*previous n y≤2^n*y

instance (N n y : Nat) : Decidable (Due N n y) := by unfold Due;infer_instance

theorem due_step : Due N (n+1) y ↔ Predicted N (n+1) y ∧ ¬Predicted N n y := by
  rw [Due,previous,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm N 2,
    Nat.mul_le_mul_left_iff (by decide : 0<2)]
  simp [Predicted]

theorem due_first : Due N n y ↔ Predicted N n y ∧ ∀ i<n, ¬Predicted N i y := by
  cases n with
  | zero => simp [Due,previous]
  | succ n =>
    rw [due_step]
    exact ⟨fun h => ⟨h.1,fun i l e => h.2 (predicted_later e (Nat.le_of_lt_succ l))⟩,
      fun h => ⟨h.1,h.2 n (Nat.lt_succ_self _)⟩⟩

def Edge (N n y : Nat) :=
  ∃ x i, N-n/3≤x ∧ x<N ∧ i≤n ∧ walk i x=y

theorem missed_edge (a : y ∈ seen T N n) (b : ¬Predicted N n y) : Edge N n y := by
  obtain ⟨x,i,p,l,e⟩ := all_seen.mp a
  exact ⟨x,i,(missed_sources b l e).2,p,l,e⟩

theorem due_disagrees (a : ¬(Due N n y ↔ y ∈ layer T N n)) : Edge N n y := by
  by_cases u : y ∈ layer T N n
  · obtain ⟨x,p,e⟩ := mem_layer.mp u
    refine missed_edge (mem_seen.mpr ⟨n,Nat.le_refl _,u⟩) (fun j => a (iff_of_true ?_ u))
    refine due_first.mpr ⟨j,?_⟩
    intro i l d
    obtain ⟨v,t,b,c,f⟩ := all_seen.mp (predicted_sound d)
    exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt c l)) (p.2 t (by omega) v b (f.trans e.symm)).1
  have q : Due N n y := Classical.byContradiction (fun g => a (iff_of_false g u))
  obtain ⟨i,l,h⟩ := mem_seen.mp (predicted_sound q.1)
  have r : i<n := Nat.lt_of_le_of_ne l (fun e => u (e ▸ h))
  obtain ⟨x,p,e⟩ := mem_layer.mp h
  have m := missed_sources ((due_first.mp q).2 i r) (Nat.le_refl _) e
  exact ⟨x,i,by omega,p.1,l,e⟩

/-!
## Exercise 21.3

**Statement.** Why does an error at deadline $n$ point
to at most $(n+1)\lfloor n/3\rfloor$ possible heights, even
in a table with a trillion starts?

<details class="proof" markdown="1">
<summary>Solution</summary>

Use `Multiplier.due_disagrees`. There are at most
$\lfloor n/3\rfloor$ sources in the strip. Each can
contribute at most $n+1$ heights. This also bounds
the number of errors for the cumulative test by
`Multiplier.missed_edge`. Repeated heights can only
decrease these bounds.

</details>
-/

end Collatz.Multiplier

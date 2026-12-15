import Collatz.LeastCostPeriod

/-!
# Where does the first failure come from?

At which horizons do arbitrarily large tables need
more than $b$ extra rows? By the period theorem this
means a failure in the repeating part of the sequence.

There is an exact finite answer. Some winning word
of length at most $n$ must have tag greater than $b$.
The tag (`Multiplier.tag`) is the additive correction
in units of the start, rounded down. We can take the
failure at a cutoff just after a representative of
this word. All records through the horizon are still
predicted correctly at the original cutoff.

For the converse it suffices to look at a failure
above $3^n$. A missed height must be at least as
large as the cutoff itself, so the [comparison at a
large target](results.html#r-one-shift) applies.
Thus we do not need Mathlib even for the necessity
of the whole period at each first failure.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {w : Word} {n b N K : Nat}

theorem live_cost (p : Live w) (l : w.length≤n) (j : Nat) :
    tag w≤extraRows (firstSource w+2^w.length*j+1) n := by
  have c := (source_path w).periods j
  have f := extra_le (Nat.lt_succ_self (firstSource w+2^w.length*j)) l
  rw [show walk _ _=_ from c.orbit_eq,estimate_tag c (passes_of_survives ((live_iff c).mp p))] at f
  rw [Nat.succ_eq_add_one] at f
  omega

theorem often_iff (n b : Nat) :
    OftenOver n b ↔ ∃ w : Word, w.length≤n ∧ Live w ∧ b<tag w := by
  constructor
  · intro f
    obtain ⟨N,l,u⟩ := f (3^n)
    apply Classical.byContradiction
    intro h
    apply Nat.not_le_of_gt u
    apply (winners_base (.inr l) (Nat.le_trans (Nat.pow_le_pow_left (by decide) n) l)).mpr
    intro x g t i p
    obtain ⟨w,rfl,c⟩ := path_word x t
    have a : tag w≤b := Nat.le_of_not_gt fun e => h ⟨w,i,(live_iff c).mpr p,e⟩
    change profileStart w.length (orbit T w.length x)<_
    rw [estimate_tag c (passes_of_survives p)]
    omega
  rintro ⟨w,l,p,d⟩ B
  have g := Nat.le_mul_of_pos_left B (Nat.two_pow_pos w.length)
  exact ⟨_,by omega,Nat.lt_of_lt_of_le d (live_cost p l B)⟩

theorem first_iff (n b : Nat) :
    FirstExcess n b ↔ (∃ w : Word, w.length=n ∧ Live w ∧ b<tag w) ∧
      ∀ v : Word, v.length<n → Live v → tag v≤b := by
  constructor
  · intro f
    have h (v : Word) (l : v.length<n) (p : Live v) : tag v≤b :=
      Nat.le_of_not_gt fun d => f.2 _ l ((often_iff ..).mpr ⟨v,Nat.le_refl _,p,d⟩)
    obtain ⟨w,l,p,d⟩ := (often_iff ..).mp f.1
    exact ⟨⟨w,Nat.le_antisymm l (Nat.le_of_not_gt fun r => Nat.not_lt_of_ge (h w r p) d),
      p,d⟩,h⟩
  rintro ⟨⟨w,l,p,d⟩,h⟩
  refine ⟨(often_iff ..).mpr ⟨w,Nat.le_of_eq l,p,d⟩,fun i r g => ?_⟩
  obtain ⟨v,a,c,t⟩ := (often_iff ..).mp g
  exact Nat.not_lt_of_ge (h _ (Nat.lt_of_le_of_lt a r) c) t

theorem OftenOver.first (g : OftenOver n b) :
    ∃ i, i≤n ∧ FirstExcess i b := by
  obtain ⟨i,l,u⟩ := least_nat (P:=fun i => OftenOver i b) ⟨n,g⟩
  exact ⟨i,u _ g,l,fun j a h => Nat.not_lt_of_ge (u _ h) a⟩

theorem FirstExcess.four (f : FirstExcess n b) : 4*(b+1)≤n := by
  obtain ⟨N,_,u⟩ := f.1 0
  have := extra_quarter N n
  omega

def CostPeriod (n p : Nat) :=
  ∃ L, ∀ N, L≤N → extraRows (N+p) n=extraRows N n

theorem FirstExcess.costs (h : FirstExcess n b) :
    CostPeriod n (2^n) ∧ ∀ p, CostPeriod n p → 2^n ∣ p := by
  refine ⟨⟨3^n,fun _ l => late_period l⟩,?_⟩
  rintro p ⟨L,f⟩
  exact h.least.2 p ⟨L,fun _ l => by rw [f _ l]⟩

/-!
# An example where the least period exceeds two quadrillion

At 50 steps the [best possible tag](results.html#r-last-rise)
under the ballot constraint is seven. All winning
words satisfy this constraint. At step 51 the
tag reaches eight and [the path wins](results.html#r-worst-51).
Thus the first horizon at which arbitrarily large
tables need more than seven extra rows is 51.

The least eventual period of that decision is
$2^{51}=2\,251\,799\,813\,685\,248$. We have no
need to inspect a whole period to prove this.
-/

theorem first_from_order (p : Live (errorWord (n+1)))
    (l : tag (errorWord n)≤b) (u : b<tag (errorWord (n+1))) :
    FirstExcess (n+1) b := by
  apply (first_iff ..).mpr
  refine ⟨⟨_,(errorWord_spec _).1,p,u⟩,fun v h d => ?_⟩
  exact Nat.le_trans (max_tag d.ballot (Nat.le_of_lt_succ h)) l

theorem first_eight : FirstExcess 51 7 := by
  apply first_from_order (n:=50)
  · exact (by decide +kernel : errorWord 51=lowWord 51).symm ▸ live51
  · decide +kernel
  · rw [show errorWord (50+1)=lowWord 51 by decide +kernel,word51.2.2.2]
    decide

theorem period_eight :
    LevelPeriod 51 7 (2^51) ∧ ∀ p, LevelPeriod 51 7 p → 2^51 ∣ p :=
  first_eight.least

theorem through_return (h : ReturnByContraction n) (N : Nat) :
    extraRows N n≤tag (errorWord n) := by
  apply extra_spec.mpr
  intro t l y u
  have g := (least_seen ..).mpr u
  have w : ReturnByContraction t := fun x i b => h x i (Nat.le_trans b l)
  have a := error_bound_of_return w y
  have d := max_tag (errorWord_spec t).2 (show (errorWord t).length≤n by
    rw [(errorWord_spec t).1];exact l)
  unfold excess at a
  exact predicted_start.mpr (by omega)

theorem eight_upper (N : Nat) : extraRows N 51≤8 := by
  have h := through_return return51 N
  rwa [show errorWord 51=lowWord 51 by decide +kernel,word51.2.2.2] at h

theorem eight_family (j : Nat) :
    extraRows (start51+2^51*j+1) 51=8 := by
  have r := (live_iff word51.2.2.1).mp live51
  rw [word51.1] at r
  have a := extra_le (show start51+2^51*j<start51+2^51*j+1 from Nat.lt_succ_self _)
    (Nat.le_refl 51)
  rw [estimate_lifts r,visit51.1,prediction51.2] at a
  exact Nat.le_antisymm (eight_upper _) (by omega)

/-!
# Eight extra rows, no missing records

Take
$$
 N=352\,581\,544\,991\,740 + j\,2^{51},\qquad j\ge1 .
$$
The last row is a binary translate of the earlier
[51-step witness](Chapter27.html). At its own
endpoint its estimate is eight too large. We have
proved that the cost of the entire table is exactly
eight for **each** of these sizes. Yet by the first
lesson every new running record through step 51
is predicted at the original cutoff.

The next statement records both facts about a single
table. The upper bound for all heights uses the
[contraction check through 51](results.html#r-worst-51).
Neither this result nor the period at 51 uses native
evaluation or a conjecture.
-/

def AllRecords (N n : Nat) :=
  ∀ t≤n, ∀ y, TableRecord N t y → excess t y=0 ∧ Predicted N t y

theorem early_records (h : 2^n≤N) : AllRecords N n :=
  fun _ l _ p => (records_right (Nat.le_trans (Nat.pow_le_pow_right (by decide) l) h) p).2

theorem eight_no_records_lost {j : Nat} (p : 1≤j) :
    let N := start51+2^51*j+1
    AllRecords N 51 ∧ extraRows N 51=8 :=
  ⟨early_records (Nat.le_trans (Nat.le_mul_of_pos_right (2^51) p)
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))),eight_family j⟩

/-!
# Would we need the full period again and again?

The [bounded winner construction](results.html#r-bounded-winners)
in Chapter 31 gives a single $K$ such that winning words
of any prescribed length exist with all prefix multipliers
at most $K$ (`Multiplier.BoundedWinners`).

**Conditional theorem.** Under this hypothesis every
allowance $b$ has a first failure on arbitrarily large
tables. Its horizon belongs to $[4(b+1),4K(b+1)]$.
Indeed a word of length $4K(b+1)$ has tag at least
$b+1$. These first horizons increase strictly with $b$.
Thus among the first $4Kr$ positive horizons, at least
$r$ need the full binary period. Even at those horizons
all sufficiently large tables have exact predictions
at every running record.

**Proof status [NoLean].** Existence of the uniform cap
is a written argument. Lean proves the implication from
the cap and the exact period theorem with no such input.
-/

theorem capped_first (g : BoundedWinners K) (b : Nat) :
    ∃ n, 4*(b+1)≤n ∧ n≤4*K*(b+1) ∧ FirstExcess n b := by
  obtain ⟨w,l,p,c⟩ := g (4*K*(b+1))
  have f : b<tag w := by
    have h := credit_tag p c
    rw [l] at h
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  obtain ⟨i,h,u⟩ := ((often_iff ..).mpr ⟨w,Nat.le_of_eq l,p,f⟩).first
  exact ⟨i,u.four,h,u⟩

theorem capped_separation (g : BoundedWinners K) (n : Nat) :
    ∃ N, 2^n≤N ∧ N≤2^(n+1) ∧ AllRecords N n ∧ n/(4*K)≤extraRows N n ∧
      ∀ i, 4*K≤i → i≤n → Miss i (walk i (N-1)) N := by
  obtain ⟨x,a,b,f,_⟩ := missed_interval g n
  refine ⟨x+1,by omega,b,early_records (by omega),?_,?_⟩
  · apply Nat.le_of_not_gt
    intro h
    have p : 4*K*(extraRows (x+1) n+1)≤n :=
      Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le _ _)
    have u := f n (Nat.le_refl _) (x+1+extraRows (x+1) n) (by omega) (by
      rwa [show x+1+extraRows (x+1) n-x=extraRows (x+1) n+1 by omega])
    exact u.2 (predicted_start.mpr (extra_le (by omega : x<x+1) (Nat.le_refl n)))
  · intro i p l
    exact f i l (x+1) (Nat.lt_succ_self _) (by simpa)

/-!
# Counting distinct horizons

For each $b<r$ choose the first horizon at which
arbitrarily large tables can exceed the allowance $b$.
If some winning word through time $n$ has tag at least
$r$, this gives $r$ different horizons through $n$
(`Multiplier.ManyPeriods`). Each of them needs its
whole binary period. This argument works with one
finite witness. It does not require the infinite
construction.
-/

def ManyPeriods (n r : Nat) :=
  ∃ f : Nat → Nat,
    (∀ b, b<r → 0<f b ∧ f b≤n ∧ FirstExcess (f b) b ∧
      LevelPeriod (f b) b (2^(f b)) ∧ ∀ p, LevelPeriod (f b) b p → 2^(f b) ∣ p) ∧
    ∀ a b, a<b → b<r → f a<f b

theorem many_periods {r : Nat} (g : Live w) (l : w.length≤n)
    (h : r≤tag w) : ManyPeriods n r := by
  have e (b : Nat) : ∃ i, b<r → i≤n ∧ FirstExcess i b := by
    by_cases v : b<r
    · obtain ⟨i,u,f⟩ := ((often_iff ..).mpr ⟨w,l,g,Nat.lt_of_lt_of_le v h⟩).first
      exact ⟨i,fun _ => ⟨u,f⟩⟩
    exact ⟨0,fun p => (v p).elim⟩
  let f (b : Nat) := Classical.choose (e b)
  have z (b) (u : b<r) : f b≤n ∧ FirstExcess (f b) b := Classical.choose_spec (e b) u
  refine ⟨f,fun b u => ?_,fun a b d u => ?_⟩
  · have p := z b u
    have := p.2.four
    exact ⟨by omega,p.1,p.2,p.2.least⟩
  cases b with
  | zero => omega
  | succ b => exact (z a (by omega)).2.smaller (z _ u).2 (by omega)

theorem cap_many_periods (g : BoundedWinners K) (r : Nat) :
    ManyPeriods (4*K*r) r := by
  obtain ⟨w,l,p,c⟩ := g (4*K*r)
  apply many_periods p (Nat.le_of_eq l)
  have f := credit_tag p c
  rw [l] at f
  have := Nat.lt_of_mul_lt_mul_left f
  omega

theorem eight_periods : ManyPeriods 51 8 :=
  many_periods live51 (Nat.le_of_eq word51.1) (Nat.le_of_eq word51.2.2.2.symm)

end Collatz.Multiplier

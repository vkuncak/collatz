import Collatz.LastExit

/-!
# Turn the restrictions into a search

For a width $w$ keep only rows in the last $w$
places with $x\equiv3\bmod4$ and $3x+1\ge2N$.
Start with the largest eligible residue below $N$
and work backwards in steps of four. The functions
`Multiplier.tries` and `Multiplier.tryRow` compute how
many to try and which they are. The test `Multiplier.repaired`
accepts the inverse prediction or any height visited by
these rows by the deadline.

* For a budget of $b$ falls take $w=\lceil b/2\rceil$.
  We try at most $\lceil b/8\rceil$ rows and recover
  every height visited within the budget.
* For a deadline of $n$ steps take $w=\lfloor n/5\rfloor$.
  We try at most $\lfloor(n+15)/20\rfloor$ rows and
  recover exactly the whole table of distinct heights
  through that deadline.

With 28 rows through step 51 try 27, 23 and 19.
For a budget of eight falls try just 27. With 31 rows
and at most six falls we need no extra visits at all.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y : Nat}

def tries (N w : Nat) := (min w ((N+2)/3) + 3 - N%4)/4

def tryRow (N j : Nat) := N - (N%4+1+4*j)

theorem tries_iff (N w x : Nat) :
    (∃ j<tries N w, tryRow N j=x) ↔
    x<N ∧ x%4=3 ∧ N≤x+w ∧ 2*N≤3*x+1 := by
  unfold tries tryRow
  constructor
  · rintro ⟨j,u,rfl⟩
    omega
  rintro ⟨u,r,b,e⟩
  exact ⟨(N-x-1)/4,by omega,by omega⟩

def repaired (N n w y : Nat) :=
  Predicted N n y ∨ ∃ j<tries N w, ∃ t≤n, walk t (tryRow N j)=y

instance (N n w y : Nat) : Decidable (repaired N n w y) := by
  unfold repaired
  infer_instance

theorem repaired_sound {w : Nat} (p : repaired N n w y) : y ∈ seen T N n := by
  rcases p with a|⟨j,d,t,l,r⟩
  · exact predicted_sound a
  have u := (tries_iff N w _).mp ⟨j,d,rfl⟩
  exact all_seen.mpr ⟨_,t,u.1,l,r⟩

theorem try_budget (N b : Nat) : tries N ((b+1)/2)≤(b+7)/8 := by
  unfold tries
  omega

theorem try_time (N n : Nat) : tries N (n/5)≤(n+15)/20 := by
  unfold tries
  omega

theorem try_examples :
    tries 28 (51/5)=3 ∧ (List.range 3).map (tryRow 28)=[27,23,19] ∧
    tries 28 ((8+1)/2)=1 ∧ tries 31 ((6+1)/2)=0 ∧
    ¬Predicted 28 5 71 ∧ repaired 28 5 1 71 := by decide +kernel

theorem repair_visit (h : v<N) (l : t≤n) (u : falls t v≤b) :
    repaired N n ((b+1)/2) (walk t v) := by
  obtain ⟨x,i,d,g,e,p,q⟩ := last_exit h t
  rw [← e]
  by_cases a : Predicted N n (walk i x)
  · exact Or.inl a
  obtain ⟨c,z,r⟩ := outside_miss p d (by omega : i≤n) a
  obtain ⟨j,k,f⟩ := (tries_iff N ((b+1)/2) x).mpr ⟨d,z,by omega,r⟩
  exact Or.inr ⟨j,k,i,by omega,by rw [f]⟩

theorem repair_all (N n y : Nat) : repaired N n (n/5) y ↔ y ∈ seen T N n := by
  refine ⟨repaired_sound,fun g => ?_⟩
  by_cases a : Predicted N n y
  · exact Or.inl a
  obtain ⟨v,t,h,l,e⟩ := all_seen.mp g
  obtain ⟨x,i,d,u,q,p,_⟩ := last_exit h t
  have z : walk i x=y := q.trans e
  rw [← z] at a ⊢
  obtain ⟨_,r,c⟩ := outside_miss p d (by omega : i≤n) a
  have := (missed_counts p d (by omega : i≤n) a).2.2
  obtain ⟨j,k,f⟩ := (tries_iff N (n/5) x).mpr ⟨d,r,by omega,c⟩
  exact Or.inr ⟨j,k,i,by omega,by rw [f]⟩

/-!
# The whole running maximum from the fall clock

For $N=2^k$ with $k>0$, let $S_b(k)$ be the latest
date any $k$-bit start can reach with at most $b$
falls (`FallClock.latest`). At **every** deadline
through that date the short list for $b$ suffices to
recover the running maximum (`Multiplier.repair_maximum`)
and hence the first time a threshold is crossed.

Why? At the first appearance of the maximum, the
[clock comparison](Chapter04.html) gives a winning
row within budget when $3b<2N$. For a larger budget
we already include every possible missed winner
by $3x+1\ge2N$. This is a count of extra forward
paths. Optimizing the inverse test over targets is
a separate computation.
-/

open WordComparison BandRecord FallClock

theorem repair_peak {k : Nat} (hk : 0<k) (l : n≤latest k b) :
    repaired (2^k) n ((b+1)/2) (runningMax k n) := by
  obtain ⟨t,x,d,r,h,w,z⟩ := record_spec hk n
  rw [← z,← w]
  by_cases p : 3*b<2*2^k
  · exact repair_visit h.2 d ((aligned hk p _ _ r h w).mpr (Nat.le_trans d l))
  by_cases a : Predicted (2^k) n (walk t x)
  · exact Or.inl a
  obtain ⟨_,g,q⟩ := outside_miss (BandRecord.outside hk r h w) h.2 d a
  obtain ⟨j,u,f⟩ := (tries_iff (2^k) ((b+1)/2) x).mpr ⟨h.2,g,by omega,q⟩
  exact Or.inr ⟨j,u,t,d,by rw [f]⟩

theorem repair_maximum {k : Nat} (hk : 0<k) (l : n≤latest k b) (B : Nat) :
    runningMax k n≤B ↔ ∀ y, repaired (2^k) n ((b+1)/2) y → y≤B := by
  refine ⟨fun h y v => (FirstRows.maximum_iff hk n).mp h y (repaired_sound v),fun h => ?_⟩
  exact h _ (repair_peak hk l)

theorem repair_first {k : Nat} (hk : 0<k) (l : n≤latest k b) (H : Nat) :
    (H≤runningMax k n ∧ ∀ i<n, runningMax k i<H) ↔
      (∃ y, repaired (2^k) n ((b+1)/2) y ∧ H≤y) ∧
      ∀ i<n, ∀ y, repaired (2^k) i ((b+1)/2) y → y<H := by
  constructor
  · rintro ⟨h,p⟩
    refine ⟨⟨_,repair_peak hk l,h⟩,?_⟩
    intro i a y d
    have q := (repair_maximum hk (Nat.le_trans (Nat.le_of_lt a) l) _).mp
      (Nat.le_refl _) y d
    exact Nat.lt_of_le_of_lt q (p i a)
  rintro ⟨⟨y,d,g⟩,q⟩
  exact ⟨Nat.le_trans g ((repair_maximum hk l _).mp (Nat.le_refl _) y d),
    fun i a => q i a _ (repair_peak hk (Nat.le_trans (Nat.le_of_lt a) l))⟩

/-!
## Exercise 43.1

**Statement.** Take a table with 31 rows. How many
falls are necessary before any height can be missed?
How many steps?

<details class="proof" markdown="1">
<summary>Solution</summary>

The largest eligible row is 27, at distance four. A
miss needs at least seven falls and thirteen rises,
hence at least twenty steps. We applied the argument
after the last exit. The original visit can only be
longer. These are necessary conditions.

</details>
-/

end Collatz.Multiplier

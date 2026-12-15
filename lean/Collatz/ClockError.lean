import Collatz.FallCharge
import Collatz.TimeEnvelope

/-!
# Revisiting the last rows

Suppose our table contains the starting numbers $0,\ldots,N-1$.
For each candidate $y$, the quick test $D_n(y)<N$
(`Multiplier.Predicted`) gives only true discoveries.
If we also check the last $b$ starting rows up to the
deadline, which further discoveries can we guarantee?

The combined test `Multiplier.patched` accepts **every**
target with a visit using at most $b$ falls. A missed
visit must start in one of those last rows because
$N\le D_n(y)\le v+b$. Even without the fall count we
can always use $b=\lfloor n/4\rfloor$. Here we apply
the bound to the minimum starting value itself.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth WordComparison BandRecord FallClock

variable {N n b y v s k : Nat}

def patched (N n b y : Nat) : Prop :=
  Predicted N n y ∨ ∃ v<N, N≤v+b ∧ ∃ s≤n, walk s v=y

instance (N n b y : Nat) : Decidable (patched N n b y) := by
  unfold patched
  infer_instance

theorem patch_sound (p : patched N n b y) : y ∈ seen T N n := by
  rcases p with h | ⟨v,m,_,s,l,e⟩
  · exact predicted_sound h
  exact all_seen.mpr ⟨v,s,m,l,e⟩

theorem visit_patch (m : v<N) (l : s≤n) (g : walk s v=y) (a : falls s v≤b) :
    patched N n b y := by
  by_cases h : Predicted N n y
  · exact Or.inl h
  rw [predicted_start] at h
  have := fall_estimate l g
  exact Or.inr ⟨v,m,by omega,s,l,g⟩

theorem patch_quarter (a : n/4≤b) : patched N n b y ↔ y ∈ seen T N n := by
  refine ⟨patch_sound,fun h => ?_⟩
  by_cases p : Predicted N n y
  · exact Or.inl p
  rw [predicted_start] at p
  have q := excess_quarter n y
  unfold excess at q
  exact Or.inr ⟨_,(least_seen ..).mpr h,by omega,(least_spec n y).1⟩

/-!
# To recover only the maximum

For $k>0$ let $N=2^k$. The running maximum
(`WordComparison.runningMax`) over $k$-bit starts
is also the maximum in the whole table $[0,N)$.
Consider its **first** appearance in the band.
At this record time a winning row is known to fit
the fall budget $b$ if the time is no later than
$S_b(k)$ (`FallClock.latest`), the latest time any
row in the band can reach with at most $b$ falls.

This is the [clock comparison](Chapter04.html)
(`BandRecord.Aligned`), valid when $3b<2N$ or
$k\ge500$. If $3b\ge2N$, the
last $b$ rows already contain the entire band.
So for **every** budget, correcting just
the last $b$ rows gives the **exact running maximum**
at every deadline through $S_b(k)$. We need no
agreement about smaller values. The result counts
extra forward trajectories. To actually find the
maximum one must also optimize the inverse test
over targets.
-/

theorem patch_record (hk : 0<k) (l : n≤latest k b) :
    patched (2^k) n b (runningMax k n) := by
  obtain ⟨t,x,d,r,h,w,z⟩ := record_spec hk n
  by_cases p : 3*b<2*2^k
  · exact visit_patch h.2 d (w.trans z) ((aligned hk p _ _ r h w).mpr (Nat.le_trans d l))
  have a : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k=k-1+1 by omega,Nat.pow_succ]
  have := h.1
  exact Or.inr ⟨x,h.2,by omega,t,d,w.trans z⟩

theorem patch_maximum (hk : 0<k) (l : n≤latest k b) (B : Nat) :
    runningMax k n ≤ B ↔ ∀ y, patched (2^k) n b y → y≤B := by
  refine ⟨fun h y v => (FirstRows.maximum_iff hk n).mp h y (patch_sound v),fun h => ?_⟩
  exact h _ (patch_record hk l)

/-!
## Exercise 27.1

**Statement.** Suppose $k>0$ and $n\le S_b(k)$.
Replacing a full search by this corrected test, can we tell
whether $n$ is the first time the running maximum reaches
a given threshold $H$?

<details class="proof" markdown="1">
<summary>Solution</summary>

At each deadline $i\le n$ the test accepts the running
maximum itself and accepts nothing larger. Check that some
accepted height reaches $H$ at $n$ and that every accepted
height is smaller at each earlier deadline. Use the **same**
$b$ at all these deadlines. If $H=0$ only time zero works.
</details>
-/

theorem patch_first (hk : 0<k) (l : n≤latest k b) (H : Nat) :
    (H≤runningMax k n ∧ ∀ i<n, runningMax k i<H) ↔
      (∃ y, patched (2^k) n b y ∧ H≤y) ∧
      ∀ i<n, ∀ y, patched (2^k) i b y → y<H := by
  constructor
  · rintro ⟨h,p⟩
    refine ⟨⟨_,patch_record hk l,h⟩,?_⟩
    intro i a y d
    have q := (patch_maximum hk (Nat.le_trans (Nat.le_of_lt a) l) _).mp
      (Nat.le_refl _) y d
    exact Nat.lt_of_le_of_lt q (p i a)
  rintro ⟨⟨y,d,g⟩,q⟩
  exact ⟨Nat.le_trans g ((patch_maximum hk l _).mp (Nat.le_refl _) y d),
    fun i a => q i a _ (patch_record hk (Nat.le_trans (Nat.le_of_lt a) l))⟩

end Collatz.Multiplier

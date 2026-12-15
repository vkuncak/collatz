import Collatz.RecordMisses

/-!
# Increase the cutoff and keep the same deadline

We often use $N=2^k$, so that the table covers all
$k$-bit patterns. The first table with an unbounded
maximum need not have such a size. What does adding
one bit do?

Call the predictions at size $M$ a cover of the table
of size $N$ (`Multiplier.CoversTable`) if they contain
every actual visit at the original deadline, at **all**
deadlines. For any fixed positive fraction, increasing
$N$ by that fraction suffices at all large $N$.
We can give an explicit threshold for doubling. As soon
as $k\ge500$, going up to $2^{k+1}$ covers the whole
table of size $2^k$.

An enlarged table may introduce new heights from the
extra rows. The resulting running maximum bounds the original one
from above. For exact recovery use
the [correction list](Chapter24.html).
-/

namespace Collatz.Multiplier

open FirstRows

variable {N M x a b D k l q r : Nat}

def CoversTable (N M : Nat) :=
  ∀ {t y}, y ∈ seen T N t → Predicted M t y

theorem covers_fraction (q : Nat) (p : 0<q) :
    ∃ L, ∀ N, L≤N → CoversTable N (N+N/q) := by
  obtain ⟨L,h⟩ := relative_approx q
  refine ⟨fixedCap L+1,?_⟩
  intro N l t y u
  obtain ⟨x,i,b,w,e⟩ := all_seen.mp u
  have v := least_spec t y
  have f := Nat.lt_of_le_of_lt (v.2 x i w e) b
  apply predicted_start.mpr
  by_cases g : L≤leastInput t y
  · have a : profileStart t y-leastInput t y≤N/q := by
      rw [Nat.le_div_iff_mul_le p,Nat.mul_comm]
      exact Nat.le_trans (h g v).2 (Nat.le_of_lt f)
    omega
  obtain ⟨s,c,d⟩ := v.1
  have a := cap_prediction c d
  have : fixedCap (leastInput t y)≤fixedCap L := by unfold fixedCap;omega
  exact Nat.lt_of_lt_of_le (show profileStart t y<N by omega) (Nat.le_add_right ..)

set_option exponentiation.threshold 512

theorem covers_double (u : 2^500≤N) : CoversTable N (2*N) := by
  intro t y w
  obtain ⟨x,i,b,l,e⟩ := all_seen.mp w
  have a := cap_prediction l (show walk i x=y from e)
  apply predicted_start.mpr
  unfold fixedCap highStart at a
  rw [Nat.pow_succ] at u
  omega

theorem CoversTable.high (h : CoversTable N M) (u : HighSeen N) : HighTest M := by
  intro B
  obtain ⟨y,t,l,w⟩ := u B
  exact ⟨y,t,l,h w⟩

theorem CoversTable.component (h : CoversTable N M) (c : ComponentCost x a b D)
    (l : a<N) : D<M := by
  apply c.high.mp
  intro B
  obtain ⟨y,t,u,w,p⟩ := c.visits.mpr l B
  exact ⟨y,t,u,w,h p⟩

theorem CoversTable.count (h : CoversTable N M) (t : Nat) :
    volume T N t≤detectedCount M t :=
  (unique_seen T N t).length_le_of_subset (fun {_} p => mem_detected.mpr (h p))

theorem next_bit (u : 500≤k) (v : k<l) : CoversTable (2^k) (2^l) := by
  intro t y h
  have p := covers_double (Nat.pow_le_pow_right (by decide) u) h
  have e : 2*2^k≤2^l := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) v
  exact predicted_start.mpr (Nat.lt_of_lt_of_le (predicted_start.mp p) e)

/-!
# What can keep getting missed as the table grows?

An escaping component can contribute to the growth
of the miss count at **at most one** binary cutoff
$2^k$ with $k\ge500$. Once present in such a table
it must be visible at the next bit length.

There is also a bound for the total rate. Write $r_N$
for the eventual increment in distinct heights and
$q_N$ for that in missed heights. Whenever size $M$
covers size $N$, we have
$$
                    r_N+q_M\le r_M.
$$
For each deadline, the true count in the old table
is at most the count of predictions in the new one.
The latter eventually increases by $r_M-q_M$ each
step. The two counts cannot stay in order forever if
the first grows faster.
-/

theorem ComponentCost.one_bit (c : ComponentCost x a b D)
    (u : 500≤k) (v : k<l) (w : Present (2^k) x) : Visible (2^l) x :=
  c.visible.mpr (CoversTable.component (next_bit u v) c (c.present.mp w))

theorem compare_increments {f g : Nat → Nat} (le : ∀ t, f t≤g t)
    (u : ∃ i, ∀ t, i≤t → f (t+1)=f t+a)
    (v : ∃ j, ∀ t, j≤t → g (t+1)=g t+b) : a≤b := by
  obtain ⟨i,p⟩ := u
  obtain ⟨j,h⟩ := v
  apply Nat.le_of_not_gt
  intro l
  have w (n : Nat) : f (i+j+n)+g (i+j)≥g (i+j+n)+n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc,p _ (by omega),h _ (by omega)]
      omega
  have := w (g (i+j)+1)
  have := le (i+j+(g (i+j)+1))
  omega

theorem CoversTable.rates (h : CoversTable N M)
    (u : Rate T N a) (v : Rate T M b) (w : MissRate M q) : a+q≤b := by
  have d : a≤b-q := by
    apply compare_increments h.count _ (detected_rate w v)
    obtain ⟨i,f⟩ := u
    exact ⟨i,fun t l => by rw [increment,f _ (by omega)]⟩
  have := w.le v
  omega

theorem rates_at_bits (l : 500≤k) (u : Rate T (2^k) a)
    (v : Rate T (2^(k+1)) b) (w : MissRate (2^(k+1)) q) : a+q≤b :=
  CoversTable.rates (next_bit l (Nat.lt_succ_self k)) u v w

/-!
## Exercise 39.1

**Statement.** At bit lengths $k,k+1,k+2$, suppose
the actual growth rates are $3,4,4$ respectively,
with $k\ge500$. Bound the number of escaping components
in each of the last two tables that are invisible there.

<details class="proof" markdown="1">
<summary>Solution</summary>

The rate inequality bounds these two numbers by
$4-3=1$ and $4-4=0$. These inequalities give no bound on
the delay of a detection. Even the last table could
have a positive stock of old misses.

</details>
-/

end Collatz.Multiplier

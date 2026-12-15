import Collatz.DistinctBlocks
import Collatz.RecoveryRows

/-!
# How many blocks can a rounded line produce?

The ideal rise counts from [Chapter 29](Chapter29.html)
have the form $H_i=\lceil i\alpha+b\rceil$, where
$\alpha=\log_3 2$ and $b$ depends on the target and
visit (`CollatzAnalysis.Survival.staircase`).
Look at the next $k$ increments starting at $i$.
With $u=H_i-(i\alpha+b)$, we have $0\le u<1$ and
$$
 H_{i+r}-H_i=\lceil r\alpha-u\rceil .
$$
For each $r=1,\ldots,k$ this is $\lfloor r\alpha\rfloor$
plus one precisely when the fractional part of $r\alpha$
exceeds $u$. As $u$ increases these extra ones disappear
in a fixed order. Knowing **how many remain** tells
us which ones they are. This number
(`CollatzAnalysis.Survival.cutRank`) takes only $k+1$
values. It recovers each difference, hence also each
individual increment.

With $k=3$ the three cut points, in increasing order,
come from $r=2,1,3$. For $u$ moving from zero to one
the possible blocks are $110,101,011,010$. Check this
by rounding $r\alpha-u$ at $r=1,2,3$. This is a
[classical fact about mechanical words](related-work.html).

# If the line is wrong occasionally

Use a first visit of length $s$ from the least start $x$.
Write $J$ for the number of incorrect counts among the
positions $0,\ldots,s-1$. A wrong count can spoil either
of the steps on its two sides. A wrong bit can affect at
most $k$ blocks. Thus at most $2kJ$ bit changes are needed
**in total**, counting a change in each affected block.

Take $2^k\ge3(x+n+1)$ and use just the good starting
positions $i<s-k$. We have at least $s-k-J$ of these.
At each, the [size bound](results.html#r-block-state)
lets us distinguish the state by its block. Store the
ideal block's rank and the set of bits to change
(`CollatzAnalysis.Survival.edits`). Two identical codes
would give the same state twice. If $J=0$ we immediately
obtain $s-k\le k+1$, or $s\le 2k+1$.

How do we count when some sets are large? Give a set
of $d$ changes weight $z^d$ for $0<z<1$. For each
rank the sum of all possible weights is $(1+z)^k$.
The [weighted count](results.html#r-edit-weight) bounds
our sum by $(k+1)(1+z)^k$. The tangent inequality
$1+v\le e^v$ then converts the total number of changes
into a bound on $s$. For any fixed $\eta>0$ it gives
$$
 s\le k+D_\eta J+(k+1)e^{2\eta k},
$$
where $D_\eta$ is a constant depending only on $\eta$.

If $x\le n^A$ we can take $k$ of order $\log n$. Choose
$\eta$ small enough that $e^{2\eta k}\le\sqrt n$.
Then $s$ can be close to $n$ only if $J$ is at least a
positive fraction of $n$. The [two-sided bound](results.html#r-error-shape)
charges for both unused time and incorrect counts. The
[conclusion in Mathlib](results.html#r-table-gap)
holds for all targets reached from any start at most
$n^A$ by this deadline, even those reached much earlier.
-/

/-!
# Which rows could a missed target come from?

The inverse test for the first $N$ rows predicts $y$
when the estimate $D_t(y)$ is below $N$. Call a number
$B$ a **sufficient margin** (`Multiplier.CoversMargin`)
up to table size $M$ and time $n$ if the following is
true. For **every** deadline $t\le n$ and **every**
size $N\le M$, a missed target can have come only
from the last $B$ rows. It is enough to check the
smallest possible starting value $a_t(y)$. We need
$N\le a_t(y)+B$ whenever $a_t(y)<N\le D_t(y)$.

For a single table the test might work by checking
fewer rows. Finding **one** visit suffices to recover
a target. Here we want a guarantee on the location
of **all** visits to a missed target.
-/

namespace Collatz.Multiplier

open WordShape FirstRows Neighbors ResidueProduct

variable {n M b t N v y : Nat}

def CoversMargin (M n b : Nat) : Prop :=
  ∀ t≤n, ∀ N≤M, ∀ y, Miss t y N → N≤leastInput t y+b

theorem CoversMargin.visits (c : CoversMargin M n b)
    (l : t≤n) (h : N≤M) (m : Miss t y N) {s : Nat} (g : s≤t) (e : walk s v=y) :
    N≤v+b :=
  Nat.le_trans (c t l N h y m) (Nat.add_le_add_right (input_le g e) _)

theorem CoversMargin.recovers (c : CoversMargin M n b)
    (l : t≤n) (h : N≤M) : patched N t b y ↔ y ∈ seen T N t := by
  refine ⟨patch_sound,fun f => ?_⟩
  by_cases a : Predicted N t y
  · exact Or.inl a
  exact Or.inr ⟨_,(least_seen ..).mpr f,c t l N h y ⟨f,a⟩,(least_spec t y).1⟩

theorem clipped_margin :
    CoversMargin M n b ↔ ∀ t≤n, ∀ y, min M (profileStart t y) ≤ leastInput t y + b := by
  constructor
  · intro c t l y
    by_cases h : leastInput t y<min M (profileStart t y)
    · exact c t l _ (Nat.min_le_left ..) y ((miss_iff ..).mpr ⟨h,Nat.min_le_right ..⟩)
    omega
  intro f t l N h y m
  exact Nat.le_trans (Nat.le_min.mpr ⟨h,((miss_iff ..).mp m).2⟩) (f t l y)

/-!
# Can we test the worst case on one finite table?

There are infinitely many possible heights. Instead, for
each time $t$ use exactly $2^t$ starts. For each such $v$,
measure the overestimate at its endpoint against $v$
itself (`Multiplier.rowError`), using zero when the
estimate is smaller. Take the maximum of those numbers,
then the maximum over all $t\le n$ (`Multiplier.margin`).

In the example from 27 to 71 the estimate is 28 at
time five. The first 32 rows include 27, so this test
sees the one-row error. There is a miss for $N=28$.
There is **no** miss for $N=32$. We reuse the larger
table to answer questions about smaller ones.
-/

def rowError (t v : Nat) := profileStart t (walk t v)-v

def testRow (t : Nat) := firstMax (fun v => (rowError t v:Int)) (2^t-1)

def testTime (n : Nat) :=
  firstMax (fun t => (rowError t (testRow t):Int)) n

def margin (n : Nat) := rowError (testTime n) (testRow (testTime n))

theorem row_spec (t : Nat) :
    testRow t < 2^t ∧ ∀ v<2^t, rowError t v≤rowError t (testRow t) := by
  obtain ⟨l,u,_⟩ := firstMax_spec (fun v => (rowError t v:Int)) (2^t-1)
  have := Nat.two_pow_pos t
  unfold testRow
  exact ⟨by omega,fun v h => Int.ofNat_le.mp (u v (by omega))⟩

theorem margin_spec (n : Nat) :
    testTime n≤n ∧ ∀ t≤n, ∀ v<2^t, rowError t v≤margin n := by
  obtain ⟨l,u,_⟩ := firstMax_spec (fun t => (rowError t (testRow t):Int)) n
  exact ⟨l,fun t h v m => Nat.le_trans ((row_spec t).2 _ m) (Int.ofNat_le.mp (u t h))⟩

theorem row_le (t v : Nat) : rowError t v ≤ excess t (walk t v) := by
  have u := input_le (Nat.le_refl t) (v:=v) rfl
  unfold excess rowError
  omega

theorem margin_needed (c : CoversMargin (2^n-1) n b) : margin n≤b := by
  have l := (margin_spec n).1
  have d := (row_spec (testTime n)).1
  have u : profileStart (testTime n) (walk (testTime n) (testRow (testTime n)))<2^n :=
    predicted_start.mp (full_prediction l
      (all_seen.mpr ⟨_,_,Nat.lt_of_lt_of_le d (Nat.pow_le_pow_right (by decide) l),Nat.le_refl _,rfl⟩))
  have r := (clipped_margin.mp c) _ l (walk (testTime n) (testRow (testTime n)))
  have v := input_le (Nat.le_refl (testTime n)) (v:=testRow (testTime n)) rfl
  unfold margin rowError
  omega

/-!
# Reducing a large witness to its low bits

Choose a visit to $y$ from the least start $x$ by time
$t$. Say its actual length is $s$. We can move the
deadline **back** to $s$. The least start stays the
same and the estimate can only increase. If $x<2^s$
this visit is already in our test.

Otherwise [the binary minimum theorem](Chapter25.html)
says the word wins. The theorem uses Mathlib. In the
core project `Multiplier.WinsAbovePeriod` spells out
exactly what we need. For a winning word the difference
between the estimate and the start equals the word's
tag (`Multiplier.tag`). Move back to the first binary
representative below $2^s$. The word still wins there,
so this **difference** is unchanged. The new start
might cease to be minimal. That can only increase the
error against the minimum.

Consequently `Multiplier.margin` is **exactly** the
largest inverse error through time $n$. It is also the
least sufficient margin over all table sizes, already
needed if we test only sizes up to $2^n-1$. We have
reduced infinitely many questions to fewer than
$2^{n+1}$ tests of the inverse estimate. Each test
still has to compute a profile.
-/

def WinsAbovePeriod : Prop :=
  ∀ x s, 2^s≤x → LeastBy s (walk s x) x → ¬Loss x s

theorem reduce_error (r : WinsAbovePeriod) (t y : Nat) :
    ∃ s≤t, ∃ v<2^s, v≤leastInput t y ∧ excess t y≤rowError s v := by
  obtain ⟨s,l,e⟩ := (least_spec t y).1
  by_cases g : leastInput t y<2^s
  · have u := Nat.le_of_lt_succ (predicted_start.mp (predicted_later
      (predicted_start.mpr (Nat.lt_succ_self (profileStart s y))) l))
    refine ⟨s,l,_,g,Nat.le_refl _,?_⟩
    rw [rowError,e]
    exact Nat.sub_le_sub_right u _
  have p := r (leastInput t y) s (Nat.le_of_not_gt g)
    ⟨⟨s,Nat.le_refl _,rfl⟩,fun v i q b =>
      (least_spec t y).2 _ _ (Nat.le_trans q l) (b.trans e)⟩
  obtain ⟨w,h,a⟩ := path_word (leastInput t y) s
  subst s
  have f : Live w := (live_iff a).mpr p
  change orbit T _ _ = _ at e
  rw [e] at a
  have c := visit_tag a l
  have u := estimate_tag (source_path w) (passes_of_survives f)
  refine ⟨_,l,_,source_lt w,Nat.le_trans (Nat.le_of_lt (source_lt w)) (Nat.le_of_not_gt g),?_⟩
  rw [rowError,show walk w.length (firstSource w)=residue w from (source_path w).orbit_eq,u,
    excess]
  omega

theorem through_error (r : WinsAbovePeriod) (l : t≤n) (y : Nat) :
    excess t y≤margin n := by
  obtain ⟨s,a,v,b,_,c⟩ := reduce_error r t y
  exact Nat.le_trans c ((margin_spec n).2 s (Nat.le_trans a l) v b)

theorem through_exact (r : WinsAbovePeriod) (n : Nat) :
    worstError (testTime n)=margin n ∧ ∀ t≤n, worstError t≤margin n := by
  have h (t) (l : t≤n) : worstError t≤margin n := through_error r l _
  refine ⟨Nat.le_antisymm (h _ (margin_spec n).1) ?_,h⟩
  exact Nat.le_trans (row_le ..) ((worst_spec _).2.1 _)

theorem margin_equiv (r : WinsAbovePeriod) (e : 2^n-1≤M) :
    CoversMargin M n b ↔ margin n≤b := by
  constructor
  · intro c
    exact margin_needed (fun t l N h => c t l N (Nat.le_trans h e))
  intro u
  apply clipped_margin.mpr
  intro t l y
  have h := through_error r l y
  unfold excess at h
  omega

/-!
# Smaller tables

Suppose $M=29$. At deadline five, $v=27$ gives a
difference of one. It forces a margin of at least one
because $28\le M$. But if $M=27$, it forces no margin
at all. In general replace each estimate by the smaller
of itself and $M$ before subtracting $v$. This clips
the interval of table sizes on which a mistake matters.

In reducing to a binary representative we preserved
the difference or made it larger **and** moved the
start to the left or left it unchanged. Thus the
clipped test is still exact. The simple finite check
below asks whether a proposed margin works. There is
no need to compute the minimum input or list all the
targets.
-/

def marginTest (M n b : Nat) : Prop :=
  ∀ t≤n, ∀ v<min M (2^t), min M (profileStart t (walk t v))≤v+b

instance (M n b : Nat) : Decidable (marginTest M n b) := by
  unfold marginTest
  infer_instance

theorem finite_margin (r : WinsAbovePeriod) :
    CoversMargin M n b ↔ marginTest M n b := by
  rw [clipped_margin]
  constructor
  · exact fun c t l v _ => Nat.le_trans (c t l (walk t v))
      (Nat.add_le_add_right (input_le (Nat.le_refl _) rfl) _)
  intro h t l y
  obtain ⟨s,a,v,m,u,g⟩ := reduce_error r t y
  by_cases c : v<M
  · have q := h s (Nat.le_trans a l) v (by omega)
    unfold excess rowError at g
    omega
  omega

theorem check_five :
    margin 5=1 ∧ marginTest 27 5 0 ∧ ¬marginTest 28 5 0 := by
  decide +kernel

/-!
## Exercise 30.2

**Statement.** How can the margin for all table sizes
through 32 be positive at time five, when at size 32
no correction is needed?

<details class="proof" markdown="1">
<summary>Solution</summary>

The family includes size 28. There the estimate for 71
is 28, one too high to be accepted. At size 32 every
estimate for a visited target is below 32 by
`Multiplier.full_prediction`. The property of needing
a correction can change in either direction when we
add one row.
</details>

# The two size regimes

For all tables together we need the largest error so far.
Restrict table sizes to $N\le n^A$ and we get a strict
saving over the asymptotic upper rate, **with the same
rows at every deadline through $n$**. For times $t$
with $t^2\ge n$, use $N\le t^{2A}$ and apply the
[polynomial bound](results.html#r-table-gap) at $t$.
At earlier times the [quarter bound](results.html#r-quarter-error)
alone suffices. The [result](results.html#r-table-margin)
recovers each first date and hence all running maxima.
It counts extra forward trajectories. It does not make
the inverse optimization free.

**Open question** For fixed $A>1$, is the largest error
for starts below $n^A$ actually $o(n)$? This question
allows a new start at each deadline. A fixed start
already gives [bounded error](results.html#r-worst-row).
-/

end Collatz.Multiplier

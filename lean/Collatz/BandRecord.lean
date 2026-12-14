import Collatz.TwoTimes

/-!
# New records in a band

A record on one trajectory might be ordinary on another one.
Suppose instead that the **whole column** $M(k,t)$ is strictly
higher than every earlier column (`BandRecord.Fresh`). Put
$N=2^k$. Every winning start leaves the initial band
$[N/2,N)$ on the first step. Every subsequent value through
time $t$ stays at least $N$ (`BandRecord.outside`).

Indeed a later visit to the band would let us start there
and reach the same height sooner. Nor can we go below the band
and then jump directly over it. A step at most doubles a
positive value. The easy way to make this rigorous is to read
the argument backwards from the high endpoint.
-/

namespace Collatz.BandRecord

open WordGrowth FallClock

/-- Every earlier column is strictly lower. -/
def Fresh (k t : Nat) : Prop := ∀ j, j < t → M k j < M k t

theorem outside {k x t : Nat} (hk : 0 < k) (record : Fresh k t)
    (size : bits k x) (win : walk t x = M k t) :
    ∀ i, 0 < i → i ≤ t → 2^k ≤ walk i x := by
  have half : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  have endpt (ht : 0 < t) : 2^k ≤ walk t x := by
    have := record 0 ht
    have z := before_cut hk (Nat.zero_le k)
    simp at z
    omega
  suffices ∀ s i, 0 < i → i+s=t → 2^k ≤ walk i x by
    intro i p le
    exact this (t-i) i p (by omega)
  intro s
  induction s with
  | zero => intro i p eq; simp only [Nat.add_zero] at eq; subst i; exact endpt p
  | succ s ih =>
    intro i p e
    have big := ih (i+1) (by omega) (by omega)
    rw [show walk (i+1) x = T (walk i x) from orbit_succ _ _ _] at big
    have two : T (walk i x) ≤ 2*walk i x := by
      have := walk_pos (show 0 < x from Nat.lt_of_lt_of_le (Nat.two_pow_pos _) size.1) i
      unfold T
      split <;> omega
    apply Nat.le_of_not_gt
    intro low
    have sb : bits k (walk i x) := ⟨by omega,low⟩
    have back := (maximum hk (s+1)).2 _ sb
    have early := record (s+1) (by omega)
    have eq : walk t x = walk (s+1) (walk i x) := e ▸ orbit_add T i (s+1) x
    omega

/-!
## A linear allowance for falls

Here is a useful form of the estimate for **any** walk. Suppose
the value just after each fall is at least $N$. Put $A=2(N+1)$.
At a rise the shifted value $z+1$ is multiplied by $3/2$. At
a fall with output $w$, halving the shifted input gives
$w+1/2$. The missing fraction of $w+1$ is just $1/(2w+2)$,
at most $1/A$. Thus if there are at least $b$ falls,
$$
       (A-b)2^t(T^t(x)+1)\ \le\ A\,3^{t-b}(x+1).
$$
Charge the first $b$ falls, allowing the remaining steps the
full rise factor. The proof (`BandRecord.allowance`) uses
integers and never divides by $A-b$. The bound becomes
uninformative for $b\ge A$.
-/

/-- A floor for just the outputs of falls. -/
def Floor (N t x : Nat) : Prop :=
  ∀ i, i < t → walk i x % 2 = 0 → N ≤ walk (i+1) x

theorem allowance {N t x b : Nat} (high : Floor N t x) (paid : b ≤ falls t x) :
    (2*(N+1)-b) * (2^t*(walk t x+1)) ≤ 2*(N+1) * (3^(t-b)*(x+1)) := by
  let A := 2*(N+1)
  induction t generalizing x b with
  | zero =>
    have : b=0 := Nat.eq_zero_of_le_zero paid
    simp [this,walk,orbit]
  | succ t ih =>
    have tail : Floor N t (T x) := fun i lt => high (i+1) (by omega)
    cases b with
    | zero =>
      simp only [Nat.sub_zero]
      exact Nat.mul_le_mul_left _ (PeakTail.envelope x _)
    | succ b =>
      have f := falls_add 1 t x
      rw [Nat.add_comm 1] at f
      change falls (t+1) x = falls 1 x + falls t (T x) at f
      rw [Nat.pow_succ', Nat.mul_assoc 2 (2^t),show walk (t+1) x = walk t (T x) from rfl]
      by_cases even : x%2=0
      · have p : N ≤ T x := high 0 (by omega) even
        have h : 2*(T x+1) = x+2 := by rw [T,ite_eq_left even]; omega
        have one : falls 1 x = 1 := by simp [falls,oddCount,even]
        by_cases room : A ≤ b+1
        · rw [Nat.sub_eq_zero_of_le room,Nat.zero_mul]
          exact Nat.zero_le _
        have e : (A-(b+1)) * (2*(T x+1)) ≤ (A-b)*(x+1) := by
          rw [h,show x+2=x+1+1 by omega, Nat.mul_add, Nat.mul_one,
            show A-b=A-(b+1)+1 by omega,Nat.add_mul, Nat.one_mul]
          unfold A at *
          omega
        have step := ih tail (b:=b) (by omega)
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A-b)
        rw [Nat.mul_left_comm (A-b),Nat.mul_left_comm (A-b) 2]
        refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 step)) ?_
        rw [Nat.succ_sub_succ]
        exact (show (A-(b+1))*(2*(A*(3^(t-b)*(T x+1)))) ≤ (A-b)*(A*(3^(t-b)*(x+1))) from
          calc
            _ = A*(3^(t-b)*((A-(b+1))*(2*(T x+1)))) := by ac_rfl
            _ ≤ A*(3^(t-b)*((A-b)*(x+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)
            _ = _ := by ac_rfl)
      · have zero : falls 1 x = 0 := by simp [falls,oddCount,show x%2 = 1 by omega]
        have h : 2*(T x+1) = 3*(x+1) := by rw [T,ite_eq_right even]; omega
        have c := split_count t (T x)
        have step := ih tail (b:=b+1) (by omega)
        rw [Nat.mul_left_comm]
        refine Nat.le_trans (Nat.mul_le_mul_left 2 step) ?_
        rw [Nat.mul_left_comm 2,Nat.mul_left_comm 2,h,
          show t+1-(b+1) = t-(b+1)+1 by omega,Nat.pow_succ,Nat.mul_assoc (3^(t-(b+1)))]
        exact Nat.le_refl _

/-!
## A much larger range for the height test

The earlier test worked at every time for $b+2\le k$. At a new
record we can allow $3b<2N$ instead. For a winning start we
know the required floor. If it used at least $b+1$ falls,
then $A-b-1\ge 2A/3$. Applying the estimate with $b+1$ puts
its endpoint strictly below the target. This proof uses a floor
on only the winner. All other starts are free to dip as low as
they like.
-/

theorem high_budget {k t x b : Nat} (hk : 0 < k) (size : bits k x)
    (high : Floor (2^k) t x) (room : 3*b < 2*2^k) :
    falls t x ≤ b ↔ 3^(t-b)*2^(k-1) ≤ 2^t * walk t x := by
  have ht := split_count t x
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      size.1) (TwoSided.backward t x)
  intro grow
  apply Nat.le_of_not_gt
  intro bad
  have u := allowance high bad
  let A := 2*(2^k+1)
  have half : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  have step : 2*A ≤ (A-(b+1))*3 := by unfold A; omega
  have port : A*(x+1) ≤ (A-(b+1))*3*2^(k-1) := by
    have h := Nat.mul_le_mul_left A size.2
    rw [half, ← Nat.mul_assoc A (2^(k-1)), Nat.mul_right_comm A (2^(k-1))] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  rw [show t-b=t-(b+1)+1 by omega,Nat.pow_succ,Nat.mul_assoc] at grow
  have cap : A*(3^(t-(b+1))*(x+1)) ≤ (A-(b+1))*(2^t*walk t x) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ grow)
    rw [Nat.mul_left_comm A, Nat.mul_left_comm (A-(b+1)),← Nat.mul_assoc (A-(b+1))]
    exact Nat.mul_le_mul_left _ port
  have more := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (show walk t x < walk t x+1 by omega) (Nat.two_pow_pos t))
    (show 0 < A-(b+1) by unfold A; omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans u cap)) more

theorem fresh_budget {k t b : Nat} (hk : 0 < k)
    (record : Fresh k t) (room : 3*b < 2*2^k) :
    3^(t-b)*2^(k-1) ≤ 2^t * M k t ↔ t ≤ latest k b := by
  obtain ⟨⟨x,size,win⟩,all⟩ := maximum hk t
  have high : Floor (2^k) t x := fun i lt _ =>
    outside hk record size win.symm (i+1) (by omega) lt
  rw [latest_iff hk]
  constructor
  · intro h
    exact ⟨x,size,(high_budget hk size high room).mpr (by rw [← win]; exact h)⟩
  · rintro ⟨z,sz,f⟩
    have ht := split_count t z
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) sz.1)
      (Nat.le_trans (TwoSided.backward t z) (Nat.mul_le_mul_left _ (all z sz)))

/-!
## Where can the winner start?

Suppose the least fall count in the column is $b>0$ and
$z$ is the last (largest) start using exactly $b$ falls.
At a new record every winning start $x$ satisfies
$$
                           2(z-x)<b .
$$
The earlier interval (`WordGrowth.winner_window`) had room for
$2^b-1$ integers. This one has room for only $\lceil b/2\rceil$.
For $b=10$ this means five instead of 1023. Knowing which column
is a new record is extra information. We still have to find $z$.

To see the inequality, compare our upper bound for $x$ to the
shifted lower bound for $z$. Since $x$ won,
$(A-b)(z+1)\le A(x+1)$. On rearranging, the cost of the
correction is at most $b(z+1)\le bN < bA/2$.
-/

theorem close {N t x z b : Nat} (high : Floor N t x) (paid : b ≤ falls t x)
    (hz : z < N) (same : falls t z = b) (pos : 0 < b)
    (win : walk t z ≤ walk t x) : 2*z < 2*x+b := by
  let A := 2*(N+1)
  have l := shifted_lower t z
  have s := split_count t z
  rw [show oddCount t z=t-b by omega] at l
  have lo := Nat.mul_le_mul_left (2^t) (show walk t z+1 ≤ walk t x+1 by omega)
  have h : (A-b)*(3^(t-b)*(z+1)) ≤ A*(3^(t-b)*(x+1)) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (allowance high paid)
  rw [Nat.mul_left_comm (A-b),Nat.mul_left_comm A] at h
  have f := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  have g := Nat.mul_le_mul_right (z+1) (show A ≤ A-b+b by omega)
  rw [Nat.add_mul] at g
  have j := Nat.mul_lt_mul_of_pos_left (show z+1 < N+1 by omega) pos
  have m : A*(z+1) < A*(x+1)+b*(N+1) := by omega
  unfold A at m
  rw [Nat.mul_comm 2 (N+1), Nat.mul_assoc, Nat.mul_assoc (N+1) 2,
      Nat.mul_comm b, ← Nat.mul_add] at m
  have := Nat.lt_of_mul_lt_mul_left m
  omega

theorem window {k t x z b : Nat} (hk : 0 < k) (record : Fresh k t)
    (room : 3*b < 2*2^k) (pos : 0 < b)
    (sz : bits k z) (exactly : falls t z = b)
    (least : ∀ u, bits k u → b ≤ falls t u)
    (last : ∀ u, bits k u → falls t u = b → u ≤ z)
    (size : bits k x) (win : walk t x = M k t) :
    falls t x = b ∧ x ≤ z ∧ 2*z < 2*x+b := by
  have high : Floor (2^k) t x :=
    fun i lt _ => outside hk record size win (i+1) (by omega) lt
  have paid := least x size
  have early := (latest_iff hk b t).mpr ⟨z,sz,Nat.le_of_eq exactly⟩
  have g := (fresh_budget hk record room).mpr early
  rw [← win] at g
  have eq := Nat.le_antisymm ((high_budget hk size high room).mpr g) paid
  have w := (maximum hk t).2 z sz
  exact ⟨eq,last x size eq,close high paid sz.2 exactly pos (by omega)⟩

/-!
## Reaching a prescribed height for the first time

Fix an integer height $B$. If it can be reached by some time $u$,
choose the earliest successful column. That column is a strict
record (`BandRecord.first_hit`). If $u\le S_b(k)$, then in that
earliest column **every** winner has at most $b$ falls. This
even works for $3b<2^{k+1}$.

In particular, if $b$ is the least number of falls with which any
start reaches $B$ and it is in range, the **earliest** and the
**fewest falls** requirements can be met together
(`BandRecord.simultaneous`). The conclusion concerns the same
walk. It holds even if the walk that first suggested the height
was a different one.
-/

theorem first_hit {k B u : Nat} (hit : B ≤ M k u) :
    ∃ t, t ≤ u ∧ B ≤ M k t ∧ ∀ j, j < t → M k j < B := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : ∃ j, j < u ∧ B ≤ M k j
    · obtain ⟨j,lt,e⟩ := h
      obtain ⟨t,le,r⟩ := ih j lt e
      exact ⟨t,by omega,r⟩
    exact ⟨u,Nat.le_refl _,hit,fun j lt => Nat.lt_of_not_ge (fun v => h ⟨j,lt,v⟩)⟩

theorem fresh_falls {k t b x : Nat} (hk : 0 < k) (record : Fresh k t)
    (room : 3*b < 2*2^k) (size : bits k x) (win : walk t x = M k t) :
    falls t x ≤ b ↔ t ≤ latest k b := by
  have high : Floor (2^k) t x :=
    fun i lt _ => outside hk record size win (i+1) (by omega) lt
  rw [high_budget hk size high room,win,fresh_budget hk record room]

/-- A winner at a record time knows whether the given fall budget suffices. -/
def Aligned (k b : Nat) : Prop :=
  ∀ t x, Fresh k t → bits k x → walk t x = M k t → (falls t x ≤ b ↔ t ≤ latest k b)

theorem Aligned.running {k b : Nat} (ok : Aligned k b) (hk : 0 < k) (B : Nat) :
    (∃ u, u ≤ latest k b ∧ B ≤ M k u) ↔ ∃ j, j ≤ b ∧ B ≤ peakMax k j := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨t,le,hi,earlier⟩ := first_hit h
    have new : Fresh k t := fun i lt => Nat.lt_of_lt_of_le (earlier i lt) hi
    obtain ⟨x,size,e⟩ := (maximum hk t).1
    have low := (ok t x new size e.symm).mpr (Nat.le_trans le hu)
    exact ⟨_,low,Nat.le_trans (show B ≤ walk t x by omega) ((peak_spec hk _).2 x t size rfl)⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨x,size,e⟩ := (peak_spec hk j).1
    have before := (latest_iff hk b (lastTime x j)).mpr ⟨x,size,by rw [(at_peak x j).1]; exact hj⟩
    exact ⟨_,before,Nat.le_trans (show B ≤ walk (lastTime x j) x by omega)
      ((maximum hk _).2 x size)⟩

theorem Aligned.simultaneous {k b B : Nat} (ok : Aligned k b) (hk : 0 < k)
    (reach : B ≤ peakMax k b) (least : ∀ j, j < b → peakMax k j < B) :
    ∃ t, t ≤ latest k b ∧ B ≤ M k t ∧ (∀ i, i < t → M k i < B) ∧
      ∀ x, bits k x → walk t x = M k t → falls t x = b := by
  obtain ⟨u,le,hit⟩ := (ok.running hk B).mpr ⟨b,Nat.le_refl _,reach⟩
  obtain ⟨t,tu,hi,early⟩ := first_hit hit
  have new : Fresh k t := fun i lt => Nat.lt_of_lt_of_le (early i lt) hi
  refine ⟨t,by omega,hi,early,?_⟩
  intro x size win
  have low := (ok t x new size win).mpr (by omega)
  apply Nat.le_antisymm low
  apply Nat.le_of_not_gt
  intro lt
  have := least _ lt
  have := (peak_spec hk _).2 _ _ size (rfl : falls t x = _)
  omega

theorem aligned {k b : Nat} (hk : 0 < k) (room : 3*b < 2*2^k) : Aligned k b :=
  fun _ _ h s w => fresh_falls hk h room s w

theorem running {k b : Nat} (hk : 0 < k) (room : 3*b < 2*2^k) (B : Nat) :
    (∃ u, u ≤ latest k b ∧ B ≤ M k u) ↔ ∃ j, j ≤ b ∧ B ≤ peakMax k j :=
  (aligned hk room).running hk B

theorem simultaneous {k b B : Nat} (hk : 0 < k) (room : 3*b < 2*2^k)
    (reach : B ≤ peakMax k b) (least : ∀ j, j < b → peakMax k j < B) :
    ∃ t, t ≤ latest k b ∧ B ≤ M k t ∧ (∀ i, i < t → M k i < B) ∧
      ∀ x, bits k x → walk t x = M k t → falls t x = b :=
  (aligned hk room).simultaneous hk reach least

end Collatz.BandRecord

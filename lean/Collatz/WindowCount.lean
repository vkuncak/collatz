import Collatz.WindowPair

/-!
# How many winners would one escape require?

A single exceptional row in each interval might sound
compatible with seeing only one per bit length. To
compare the two statements, put several disjoint
intervals next to one another. Take $a/b>3/2$. The
interval $[b^r t,a^r t)$ splits into $r$ consecutive
intervals with integer ends
$$
          b^r t,\ ab^{r-1}t,\ \ldots,\ a^r t.
$$
A component escaping from $x<b^r t$ supplies $r$ **distinct**
permanent winners when $t$ is sufficiently large.
The same threshold works for every $r$.

The subdivision argument (`Multiplier.geometric_rows`)
works for any property $P$ hitting every sufficiently
large interval of the given ratio.
-/

namespace Collatz.Multiplier

open FirstRows

variable {a b r t L x n : Nat}

theorem geometric_rows (P : Nat → Prop) (p : b<a)
    (hits : ∀ m, L≤m → ∃ v, m≤v ∧ b*v<a*m ∧ P v)
    (r : Nat) (h : L≤b^r*t) :
    ∃ l : List Nat, l.Nodup ∧ l.length=r ∧
      ∀ v ∈ l, b^r*t≤v ∧ v<a^r*t ∧ P v := by
  induction r generalizing t with
  | zero => exact ⟨[], by simp⟩
  | succ r ih =>
    have low : b^(r+1)*t≤b^r*(a*t) := by
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt p))
    obtain ⟨v,d,w,f⟩ := hits _ h
    obtain ⟨l,g,s,j⟩ := ih (Nat.le_trans h low)
    have c : v<b^r*(a*t) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      rw [Nat.pow_succ',Nat.mul_assoc] at w
      exact Nat.lt_of_lt_of_eq w (by ac_rfl)
    refine ⟨v::l,List.nodup_cons.mpr ⟨fun z => Nat.not_le_of_gt c (j v z).1,g⟩,
      by simp [s],fun y m => ?_⟩
    have high : b^r*(a*t)≤a^(r+1)*t := by
      rw [Nat.pow_succ a,Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt p) r)
    rcases List.mem_cons.mp m with rfl|o
    · exact ⟨d,Nat.lt_of_lt_of_le c high,f⟩
    obtain ⟨j₁,j₂,j₃⟩ := j _ o
    rw [Nat.pow_succ a,Nat.mul_assoc (a^r)]
    exact ⟨Nat.le_trans low j₁,j₂,j₃⟩

theorem many_winners (p : 0<b) (g : 3*b<2*a) :
    ∃ L, ∀ {r t x}, L≤b^r*t → x<b^r*t → Escapes T x →
      ∃ l : List Nat, l.Nodup ∧ l.length=r ∧
        ∀ v ∈ l, b^r*t≤v ∧ v<a^r*t ∧ Meet T x v ∧ AlwaysWins v := by
  obtain ⟨L,h⟩ := in_every_interval p g
  refine ⟨L,fun {r t x} d e esc => geometric_rows (L:=b^r*t) _ (by omega : b<a)
    (fun m l => h (Nat.le_trans d l) (by unfold edge;omega) esc) r (Nat.le_refl _)⟩

/-!
# The comparison with first visits alone

If we ask only for a row that is always first among
starts no larger than itself (`Multiplier.OwnRow`),
there is a shorter argument. Take the permanent first
row in the table bounded by $\lfloor3m/2\rfloor$. It
clears that edge in one step. This gives the exact
ratio $3/2$ with no large threshold. Getting rows that
always win the **multiplier** comparison is where we
need control of the omitted additions.
-/

theorem own_interval {m : Nat} (c : x<edge m) (esc : Escapes T x) :
    ∃ z, m≤z ∧ z<edge m ∧ Meet T x z ∧ ∀ n, OwnRow z n := by
  obtain ⟨z,h,e,_⟩ := representative c esc
  have d := first_leaves (h 1) (by decide)
  unfold edge at d
  refine ⟨z,by omega,(h 0).1,e,fun n => ⟨Nat.lt_succ_self _,?_⟩⟩
  intro i l u f w
  have := (h n).1
  exact (h n).2 i l u (by omega) w

/-!
# Five in every three bit lengths

Use $a=193$, $b=128$, $r=5$. Then $a/b>3/2$ and
$$
                  193^5<8\cdot128^5.
$$
For $k\ge35$ take $t=2^{k-35}$. Once $k$ is sufficiently
large, one component escaping from below $2^k$ forces
at least **five** permanent winners in $[2^k,2^{k+3})$.
This is a block of three bit lengths, from $k+1$ to $k+3$.

Each of these rows survives to every finite deadline.
We may therefore count all finite survivors
(`Multiplier.bandSurvivors`) without having to check
which trajectories meet.
-/

def bandSurvivors (k n : Nat) :=
  (List.range' (2^k) (7*2^k)).filter fun v => decide (¬rejected v n)

theorem five_winners :
    ∃ K, ∀ {k x}, K≤k → x<2^k → Escapes T x →
      ∃ l : List Nat, l.Nodup ∧ l.length=5 ∧
        ∀ v ∈ l, 2^k≤v ∧ v<2^(k+3) ∧ Meet T x v ∧ AlwaysWins v := by
  obtain ⟨L,h⟩ := many_winners (by decide : 0<128) (by decide : 3*128<2*193)
  refine ⟨L+35,fun {k x} b p e => ?_⟩
  have j : 128^5*2^(k-35)=2^k := by
    rw [show 128^5=2^35 by decide +kernel,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have g : L≤128^5*2^(k-35) := by
    rw [j]
    exact Nat.le_trans (by omega : L≤k) (Nat.le_of_lt Nat.lt_two_pow_self)
  have u : 193^5*2^(k-35)≤2^(k+3) := by
    rw [Nat.pow_add,Nat.mul_comm (2^k),← j,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  obtain ⟨l,d,r,s⟩ := h g (j.symm ▸ p) e
  refine ⟨l,d,r,fun v o => ?_⟩
  obtain ⟨f,q,a⟩ := s v o
  exact ⟨j ▸ f,Nat.lt_of_lt_of_le q u,a⟩

theorem band_mem {k v : Nat} :
    v ∈ bandSurvivors k n ↔ 2^k≤v ∧ v<2^(k+3) ∧ ¬Loss v n := by
  simp only [bandSurvivors,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,rejected_iff_loss]
  rw [Nat.pow_add]
  rw [and_assoc,show 2^k + 7 * 2^k = 2^k * 2^3 by omega]

theorem five_survive :
    ∃ K, ∀ {k x}, K≤k → x<2^k → Escapes T x →
      ∀ n, 5≤(bandSurvivors k n).length := by
  obtain ⟨K,h⟩ := five_winners
  refine ⟨K,fun {k x} b p e n => ?_⟩
  obtain ⟨l,d,r,s⟩ := h b p e
  rw [← r]
  apply d.length_le_of_subset
  intro v o
  obtain ⟨u,a,_,w⟩ := s v o
  exact band_mem.mpr ⟨u,a,w n⟩

/-!
# Four rows may remain unresolved

At arbitrarily late blocks of three bit lengths, it
would suffice to have some deadline leaving at most
four surviving rows. The rows, blocks and deadlines
can all vary. The test can ignore those four entirely
(`Multiplier.four_left`).

This still calls for a strong **absolute** bound.
A vanishing proportion could leave far more than
four rows. In the other direction, if every trajectory
is bounded, the test on each finite block eventually
leaves **zero** survivors.

**Open question** Can we rule out having all five
survivors in a single escaping component? One route
would compare the differences in arrival times at
a common height. No conclusion about a nontrivial
cycle would follow from excluding escape alone.
-/

theorem four_left :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
      ∀ J, ∃ k n, J≤k ∧ (bandSurvivors k n).length≤4 := by
  constructor
  · intro f J
    obtain ⟨n,b⟩ := winners_settle (2^(J+3))
    refine ⟨J,n,Nat.le_refl _,?_⟩
    have empty : bandSurvivors J n=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v i
      obtain ⟨d,a,w⟩ := band_mem.mp i
      obtain ⟨t,r⟩ := word_criterion.mp f v (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) d)
      exact (b _ a w) t ((rejected_iff_loss ..).mp r)
    rw [empty]
    decide
  intro g x
  obtain ⟨K,u⟩ := five_survive
  obtain ⟨k,n,d,w⟩ := g (K+x)
  apply FallClock.repeat_bounded
  apply Classical.byContradiction
  intro a
  have e := (escapes_iff_no_repeat T x).mpr a
  have c := u (by omega : K≤k) (Nat.lt_of_le_of_lt (by omega : x≤k) Nat.lt_two_pow_self) e n
  omega

end Collatz.Multiplier

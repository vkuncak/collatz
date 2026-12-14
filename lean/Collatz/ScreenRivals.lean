import Collatz.CopyPrefix

/-!
# Fifty-one depths from one small check

At a single depth the period contains $2^n$ starts. Checking
all of them at $n=58$ looks forbidding. We can use a shortcut
from [the multiplier comparison](results.html#r-prefix-bounded).

Suppose we know a target $y=T^n(x)$ and want to rule out
earlier arrivals with multiplier above $P/2^n$. If a rival
$v$ reaches $y$ in $s$ steps with at least this multiplier,
then
$$
    (P/2^n)v\le (3^{h_s(v)}/2^s)v\le y .
$$
Hence we need only the starts below $K$ whenever $KP>2^n y$.
Our certificate (`Multiplier.Screen`) checks every meeting
through time $n$ in that small set. It requires that apart
from the target visit, each meeting is earlier and has
multiplier at most $P/2^n$. If $P<H_n$ we get both a winning
word and the desired bound on the earlier ratio.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x n K P v s : Nat}

theorem rival_cap (e : walk s v=walk n x)
    (w : 2^s*P≤2^n*3^oddCount s v)
    (h : 2^n*walk n x<K*P) : v<K := by
  have g : 2^s*P*v<2^s*P*K := by
    calc
      _ ≤ 2^n*3^oddCount s v*v := Nat.mul_le_mul_right _ w
      _ = 2^n*(3^oddCount s v*v) := Nat.mul_assoc ..
      _ ≤ 2^n*(2^s*walk s v) := Nat.mul_le_mul_left _ (TwoSided.backward s v)
      _ = 2^s*(2^n*walk n x) := by rw [e];ac_rfl
      _ < 2^s*(K*P) := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left g

def Screen (x n P K : Nat) := ∀ v<K, ∀ s≤n, walk s v=walk n x →
  (v=x ∧ s=n) ∨ (s<n ∧ 2^n*3^oddCount s v≤2^s*P)

theorem Screen.bounds (c : Screen x n P K) (p : 0<n)
    (h : 2^n*walk n x<K*P) (u : P<3^oddCount n x) :
    ¬Loss x n ∧ previous n (walk n x)≤P := by
  constructor
  · rintro ⟨v,s,l,_,e,w⟩
    have a : 2^s*3^oddCount n x≤2^n*3^oddCount s v := by
      rw [Nat.mul_comm (2^s),Nat.mul_comm (2^n)]
      unfold Wins Prefer at w
      omega
    have b := Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos s)
    rcases c v (rival_cap e (Nat.le_trans (Nat.le_of_lt b) a) h) s l e with d|d
    · obtain ⟨rfl,rfl⟩ := d
      unfold Wins Prefer at w
      omega
    exact Nat.not_lt_of_ge (Nat.le_trans a d.2) b
  apply Nat.le_of_not_gt
  intro f
  obtain ⟨v,s,l,e,r⟩ := before_witness (y:=walk n x) p
  have b := Nat.mul_lt_mul_of_pos_left f (Nat.two_pow_pos s)
  rw [← r] at b
  rcases c v (rival_cap e (Nat.le_of_lt b) h) s (Nat.le_of_lt l) e with d|d
  · omega
  exact Nat.not_lt_of_ge d.2 b

/-!
## All copies of 27 from depth eight onwards

At $n=58$ the height is $46$, with $H_n=3^{37}$. The path
from $31$ reaches $46$ in 55 steps with 35 rises. Its
multiplier is $8/9$ of the original, so try $P=8\cdot3^{35}$.
We have $34P>2^{58}\cdot46$. The following check over
$34\cdot59$ start and time pairs finds exactly the two
visits just listed. At step 59 the word from 27 loses, since
even the empty path has a larger multiplier.
-/

theorem arrivals_at_46 :
    ∀ v : Fin 34, ∀ s : Fin 59, walk s.val v.val=46 →
      (v.val=27 ∧ s.val=58) ∨ (v.val=31 ∧ s.val=55) := by
  decide +kernel

theorem screen27 : Screen 27 58 (8*3^35) 34 := by
  intro v l s a e
  rw [show walk 58 27=46 by decide +kernel] at e
  have h : (v=27 ∧ s=58) ∨ (v=31 ∧ s=55) :=
    arrivals_at_46 ⟨v,l⟩ ⟨s,Nat.lt_succ_of_le a⟩ e
  rcases h with h|⟨rfl,rfl⟩
  · exact Or.inl h
  exact Or.inr (by decide +kernel)

theorem last_win27 :
    ¬Loss 27 58 ∧ previous 58 (walk 58 27)=8*3^35 ∧ Loss 27 59 := by
  have h := screen27.bounds (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨h.1,Nat.le_antisymm h.2 ?_,?_⟩
  · have b := before_bound (show 55<58 by decide)
      (show walk 55 31=walk 58 27 by decide +kernel)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 55)
    exact Nat.le_trans (by decide +kernel : 2^55*(8*3^35)≤2^58*3^oddCount 55 31) b
  apply Classical.byContradiction
  intro f
  exact Nat.not_lt_of_ge (test_bound f) (by decide +kernel)

/-!
## Use both ends of the interval

At step 8 and step 58 the same cutoff $8/9$ works. The
[prefix property](results.html#r-copy-prefix) now gives
every time in between. Thus at every $n\ge8$ and for every
$j<M$, copy $j$ is first precisely when
$$
           n\le58 \quad\text{and}\quad 8M\le9j.
$$
The answer persists for 51 successive depths before every
copy loses. This finite plateau illustrates why observing
an unchanged cutoff for a long time cannot settle the
infinite question.
-/

theorem copies_at_58 {M j : Nat} (l : j<M) :
    FirstCopy 27 58 M j ↔ M*8≤9*j := by
  rw [FirstCopy,earlier_grid last_win27.1 (by decide) l,last_win27.2.1]
  exact grid_round (by decide) (by decide +kernel) (by decide +kernel)

theorem copies_at_8 {M j : Nat} (l : j<M) :
    FirstCopy 27 8 M j ↔ M*8≤9*j := by
  rw [FirstCopy,earlier_grid (no_loss_prefix last_win27.1 (by decide)) (by decide) l]
  exact grid_round (by decide) (by decide +kernel) (by decide +kernel)

theorem copies27 {M j : Nat} (l : j<M) (t : 8≤n) :
    FirstCopy 27 n M j ↔ n≤58 ∧ M*8≤9*j := by
  constructor
  · intro h
    have s := h.prefix (by decide : 0<8) t (by decide) l
    refine ⟨Nat.le_of_not_gt fun u => ?_,(copies_at_8 l).mp s⟩
    exact lost_copy last_win27.2.2 u h
  rintro ⟨u,a⟩
  have b : 27<2^n := Nat.lt_of_lt_of_le (by decide : 27<2^8)
    (Nat.pow_le_pow_right (by decide) t)
  exact ((copies_at_58 l).mpr a).prefix (by omega) u b l

end Collatz.Multiplier

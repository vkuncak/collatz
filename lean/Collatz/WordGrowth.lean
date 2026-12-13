import Collatz.Realize
import Collatz.PeakTail

/-!
# Which starts grow fastest at a fixed time?

Fix a bit length $k>0$. Let $M(k,t)$ be the largest value at time
$t$ among **all** starts with $k$ bits. This is different from taking
the largest value *up to* time $t$. Through time $k$, the start
$2^k-1$ attains the upper bound at every step. Later on, every start
has paid for at least one fall. How much does the position of a fall
matter?

Write $h$ for the number of odd inputs in the first $t$ steps and
$e=t-h$ for the number of even inputs. We call these rises and falls.
We can count falls recursively, without storing a list of parities.
-/

namespace Collatz.WordGrowth

def bits (k x : Nat) : Prop := 2^(k-1) ≤ x ∧ x < 2^k

def falls (t x : Nat) := t - oddCount t x

theorem split_count (t x : Nat) : oddCount t x + falls t x = t := by
  have h : oddCount t x ≤ t := by
    induction t generalizing x with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      rw [oddCount]
      have := ih (T x)
      omega
  unfold falls
  omega

theorem falls_add (s t x : Nat) :
    falls (s+t) x = falls s x + falls t (walk s x) := by
  have := split_count (s+t) x
  rw [oddCount_add] at this
  have := split_count s x
  have := split_count t (walk s x)
  omega

/-!
## A sharper envelope when we know the count

For fixed counts the largest affine correction comes from putting
all halvings first. The point is an inequality, even when the reordered
word would be illegal at the same start. More precisely,

$$
 3^h x \le 2^t T^t(x), \qquad
 2^t(T^t(x)+1) \le 3^h(x+2^e).
$$

The left bound drops the added ones. For the right bound, strip off
the first step. A halving doubles the allowance $2^e$ of the tail.
A rise uses $1+2\cdot 2^e\le3\cdot 2^e$. Equality on the right
really is possible, for example with $x=2^e(2^h-1)$ when $h>0$.
-/

theorem envelope (t x : Nat) :
    2^t * (walk t x + 1) ≤ 3^(oddCount t x) * (x + 2^(falls t x)) := by
  induction t generalizing x with
  | zero => simp [walk, orbit, oddCount, falls]
  | succ t ih =>
    have h := split_count (t+1) x
    rw [oddCount] at h
    have := split_count t (T x)
    rw [Nat.pow_succ', Nat.mul_assoc, oddCount]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 (ih (T x))) ?_
    rw [Nat.mul_left_comm 2]
    by_cases par : x%2 = 0
    · rw [par, Nat.zero_add, show falls (t+1) x = falls t (T x)+1 by omega,
        Nat.pow_succ']
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add,show 2*T x = x by simp [T,par]; omega]
      exact Nat.le_refl _
    · rw [show x%2 = 1 by omega, Nat.add_comm 1, Nat.pow_succ,
        show falls (t+1) x = falls t (T x) by omega, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have hp := Nat.two_pow_pos (falls t (T x))
      have eq : 2*T x = 3*x+1 := by unfold T; split <;> omega
      omega

/-!
## A sharp threshold for a budget of falls

Suppose $x$ has $k$ bits, and $b+2\le k$. Then
$$
 e\le b \quad\Longleftrightarrow\quad
 2^t T^t(x)\ge 3^{t-b}2^{k-1}.
$$
One more fall costs a factor of three. Across the whole band the
starts differ by less than a factor of two. The previous inequality
shows that the added ones cannot bridge the remaining gap. This
holds for arbitrary time, without any spacing condition on the falls.
-/

theorem budget_iff {k b x : Nat} (size : bits k x) (room : b+2 ≤ k) (t : Nat) :
    falls t x ≤ b ↔ 3^(t-b)*2^(k-1) ≤ 2^t * walk t x := by
  have ht := split_count t x
  obtain ⟨lo,hi⟩ := size
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      lo) (TwoSided.backward t x)
  · intro grow
    apply Nat.le_of_not_gt
    intro bad
    let d := falls t x - (b+1)
    have he : falls t x = b+1+d := by unfold d; omega
    have h' : t-b = oddCount t x + (d+1) := by omega
    have scale : 2^(k-1) ≤ 3^d * 2^(k-1) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have small : 2^(falls t x) ≤ 3^d * 2^(k-1) := by
      rw [he, Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have lim := envelope t x
    rw [h', Nat.pow_add, Nat.mul_assoc] at grow
    have cmp : x+2^(falls t x) < 3^(d+1)*2^(k-1) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
      rw [show k = k-1+1 by omega, Nat.pow_succ] at hi
      omega
    have := Nat.mul_lt_mul_of_pos_left cmp (Nat.pow_pos (by decide : 0 < 3)
      (n := oddCount t x))
    rw [Nat.mul_add] at lim
    omega

/-!
## A score that can be computed in pieces

Give a rise weight $+1$ and a fall weight $-2$. Subtract $k$ once
for the starting size. Call the resulting number the score.
At time $k$ the score is simply minus three times the falls
already made. At the cut keep the actual value $T^k(x)$. The net
weight earned by the following steps must cover this cost.

This is a test for a particular target. A negative score does not
imply descent. In particular, a fall and two rises have net weight
zero and increase a positive input by a factor greater than $9/8$.
-/

def weight (t x : Nat) : Int := (t : Int) - 3 * (falls t x : Int)

def score (k t x : Nat) : Int := weight t x - k

theorem weight_add (s t x : Nat) :
    weight (s+t) x = weight s x + weight t (walk s x) := by
  unfold weight
  rw [falls_add]
  omega

theorem score_cut (k s t x : Nat) :
    score k (s+t) x = score k s x + weight t (walk s x) := by
  unfold score
  rw [weight_add]
  omega

theorem repayment (k s x : Nat) :
    score k (k+s) x = weight s (walk k x) - 3 * (falls k x : Int) := by
  rw [score_cut]
  unfold score weight
  omega

theorem score_iff (k n x : Nat) :
    0 ≤ score k (k+3*n) x ↔ falls (k+3*n) x ≤ n := by
  unfold score weight
  omega

/-- At time $k+3n$ the score tests exactly the stated endpoint threshold. -/
theorem target_iff {k n x : Nat} (size : bits k x) (room : n+2 ≤ k) :
    0 ≤ score k (k+3*n) x ↔ 3^k*9^n ≤ 2*8^n*walk (k+3*n) x := by
  rw [score_iff, budget_iff size room, show k+3*n-n = k+2*n by omega,
      Nat.pow_add, Nat.pow_mul 3, show 3^2 = 9 from rfl,
      show k+3*n = (k-1)+(1+3*n) by omega, Nat.pow_add 2, Nat.pow_add 2 1,
      Nat.pow_mul 2, show 2^3 = 8 from rfl, Nat.mul_comm _ (2^(k-1)), Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _), Nat.mul_le_mul_left _⟩

/-!
## Turning the test into a theorem about the maximum

The next definition scans an interval of consecutive starts. It
specifies the maximum without choosing one winner in case of ties.
We use it to state two facts. Through time $k$ the answer is exact.
At time $k+3n$ the threshold for $M$ is equivalent to a search
for a nonnegative score. The scan is a specification. The recursive
word search will avoid scanning the entire band.
-/

private def scan (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => f a
  | r+1 => max (scan f a r) (f (a+r+1))

private theorem scan_spec (f : Nat → Nat) (a r : Nat) :
    (∃ x, a ≤ x ∧ x ≤ a+r ∧ scan f a r = f x) ∧
    ∀ x, a ≤ x → x ≤ a+r → f x ≤ scan f a r := by
  induction r with
  | zero =>
    refine ⟨⟨a,by omega,by omega,rfl⟩,?_⟩
    intro x lo hi
    rw [show x = a by omega, scan]
    exact Nat.le_refl _
  | succ r ih =>
    rw [scan]
    constructor
    · obtain ⟨x,lo,hi,e⟩ := ih.1
      by_cases h : f (a+r+1) ≤ scan f a r
      · exact ⟨x,lo,by omega,by omega⟩
      · exact ⟨a+r+1,by omega,by omega,by omega⟩
    · intro x lo hi
      by_cases h : x ≤ a+r
      · have := ih.2 x lo h
        omega
      · rw [show x = a+r+1 by omega]
        omega

/-- Maximum at time $t$ among $k$-bit positive starts. We use $k>0$. -/
def M (k t : Nat) := scan (walk t) (2^(k-1)) (2^(k-1)-1)

theorem maximum {k : Nat} (hk : 0 < k) (t : Nat) :
    (∃ x, bits k x ∧ M k t = walk t x) ∧
    ∀ x, bits k x → walk t x ≤ M k t := by
  have p := Nat.two_pow_pos (k-1)
  have q : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  obtain ⟨⟨x,a,b,h⟩,all⟩ := scan_spec (walk t) (2^(k-1)) (2^(k-1)-1)
  refine ⟨⟨x,⟨a,by omega⟩,h⟩,?_⟩
  rintro y ⟨lo,hi⟩
  exact all y lo (by omega)

theorem before_cut {k t : Nat} (hk : 0 < k) (ht : t ≤ k) :
    M k t + 1 = 3^t * 2^(k-t) := by
  obtain ⟨⟨x,⟨_,hi⟩,eq⟩,all⟩ := maximum hk t
  have p := Nat.two_pow_pos (k-1)
  have q : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  have decomp : 2^k = 2^t*2^(k-t) := by rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  have on := odd_run_shift (u := 2^k-1) (r := t) (w := 2^(k-t)) (by omega)
  have lo := all (2^k-1) ⟨by omega,by omega⟩
  apply Nat.le_antisymm _ (by omega)
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  refine Nat.le_trans (PeakTail.envelope _ _) ?_
  rw [Nat.mul_left_comm (2^t), ← decomp]
  exact Nat.mul_le_mul_left _ hi

theorem maximum_iff {k n : Nat} (room : n+2 ≤ k) :
    3^k*9^n ≤ 2*8^n*M k (k+3*n) ↔
      ∃ x, bits k x ∧ 0 ≤ score k (k+3*n) x := by
  obtain ⟨⟨x,size,mx⟩,all⟩ := maximum (by omega : 0 < k) (k+3*n)
  constructor
  · intro h
    rw [mx] at h
    exact ⟨x,size,(target_iff size room).mpr h⟩
  · rintro ⟨y,sy,h⟩
    exact Nat.le_trans ((target_iff sy room).mp h) (Nat.mul_le_mul_left _ (all y sy))

/-!
## What does "proportional" buy?

If $n/k$ stays above any positive constant the product lower bound
gives a fixed improvement over $\log_2 3$. The decimal target 1.585
is slightly higher. Here are two explicit choices. In the first,
$2k<261n$ gives exponent $46/29$. In the second, even $k\le4500n$
suffices, at the smaller exponent

$$
 \frac{47466}{29947} = 1.585+\frac{1}{5989400}.
$$

The closer estimate $2^{1054}<3^{665}$ is verified with ordinary
integer arithmetic. These are implications at each successful size.
We still need such sizes to be unbounded. The last theorem gives
hits with arbitrarily many falls and a much weaker bound on $k$.
-/
theorem power_of_maximum {k n : Nat} (room : n+2 ≤ k)
    (short : 2*k < 261*n) (hit : 3^k*9^n ≤ 2*8^n*M k (k+3*n)) :
    ∃ x, bits k x ∧ x^46 < (walk (k+3*n) x)^29 := by
  obtain ⟨x,size,good⟩ := (maximum_iff room).mp hit
  have := (score_iff _ _ _).mp good
  have ht := split_count (k+3*n) x
  exact ⟨x,size,Coordinated.score (k := k) (p := 29) (q := 17)
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) size.1) (Nat.le_of_lt size.2) (by omega)⟩

theorem proportional {k n : Nat} (room : n+2 ≤ k)
    (short : k ≤ 4500*n) (hit : 3^k*9^n ≤ 2*8^n*M k (k+3*n)) :
    ∃ x, bits k x ∧ x^47466 < (walk (k+3*n) x)^29947 := by
  obtain ⟨x,size,good⟩ := (maximum_iff room).mp hit
  have := (score_iff _ _ _).mp good
  have ht := split_count (k+3*n) x
  set_option exponentiation.threshold 48000 in
  exact ⟨x,size,Coordinated.score_base (k := k) (p := 29947) (q := 17519)
    (by decide +kernel : 2^1054 ≤ 3^665)
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) size.1) (Nat.le_of_lt size.2) (by omega)⟩

theorem unbounded_maxima {n : Nat} (hn : 0 < n) (C : Nat) :
    ∃ k, C+17*n ≤ k ∧ k < C+17*n+2^(20*n-4) ∧
      3^k*9^n ≤ 2*8^n*M k (k+3*n) := by
  obtain ⟨m,x,lo,hi,l,h,_,ones,_⟩ := Coordinated.exists_gain hn C
  refine ⟨m+17*n,by omega,by omega,(maximum_iff (by omega)).mpr ⟨x,⟨l,h⟩,?_⟩⟩
  rw [score_iff,show m+17*n+3*n = m+20*n by omega, falls,ones]
  omega

end Collatz.WordGrowth

import Collatz.PeakRecords

/-!
# An integer counter to locate the largest multiplier

Even when we know the order comparison is valid, forming powers
of three at every step is a poor way to read a long word.
Take an upper approximation $p/q$ to $\log_2 3$. We want
$$
  3^h>2^t \quad\Longleftrightarrow\quad ph>qt
$$
for all positive lengths through $L$ (`Separates`). A pair
of neighboring fractions from the cycle work certifies this
for more than a hundred billion steps.

Start a signed counter at zero. Add $p-q$ for a rise and
subtract $q$ for a fall. After $i$ steps its value is
$p h_i-q i$ (`score`). Take the **first** time it attains
its maximum, keeping time zero eligible. On a tie the later
multiplier is strictly smaller, since $p/q$ is above the
irrational number we are approximating.

The counter locates the largest coefficient on **every** row.
The floor condition enters later, when we ask what this says
about actual heights.
-/

namespace Collatz.WordComparison

open WordGrowth WordShape

/-- A finite range in which an integer comparison decides the sign. -/
def Separates (p q L : Nat) : Prop :=
  ∀ t h, 0 < t → t ≤ L → (2^t < 3^h ↔ q*t < p*h)

/-- Signed score for the first $i$ inputs, computed with no logarithms. -/
def score (p q x i : Nat) : Int :=
  (p:Int)*(oddCount i x:Int) - (q:Int)*(i:Int)

/-- Earliest largest score through the deadline. -/
def best (p q x n : Nat) := firstMax (score p q x) n

theorem score_add (p q x i j : Nat) :
    score p q x (i+j) = score p q x i + score p q (walk i x) j := by
  unfold score
  rw [oddCount_add,Int.natCast_add,Int.natCast_add,Int.mul_add,Int.mul_add]
  omega

theorem score_one (p q x i : Nat) :
    score p q x (i+1) = score p q x i +
      (if walk i x%2=0 then -(q:Int) else (p:Int)-q) := by
  rw [score_add]
  have e : oddCount 1 (walk i x)=walk i x%2 := by rfl
  unfold score
  rw [e]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [show walk i x%2=1 by omega]

theorem Separates.later {p q L n x i j : Nat} (sep : Separates p q L)
    (lt : i < j) (top : j ≤ n) (len : j-i ≤ L) :
    WordShape.weight x n i < WordShape.weight x n j ↔
    score p q x i < score p q x j := by
  rw [weight_lt_iff (Nat.le_of_lt lt) top,sep _ _ (by omega) len]
  have d := score_add p q x i (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at d
  rw [d]
  have s : score p q (walk i x) (j-i) =
      (p*oddCount (j-i) (walk i x):Nat) - ((q*(j-i):Nat):Int) := by
    unfold score
    rw [Int.natCast_mul,Int.natCast_mul]
  rw [s]
  omega

theorem Separates.best_eq {p q L x n : Nat} (sep : Separates p q L) (len : n ≤ L) :
    best p q x n = coefficientTime x n := by
  obtain ⟨a,all,early⟩ := firstMax_spec (score p q x) n
  obtain ⟨b,high⟩ := coefficient_spec x n
  unfold best
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro lt
    have w := (sep.later (x:=x) lt a (by omega)).mpr (early _ lt)
    exact Nat.not_le_of_gt w (weight_max a)
  apply Nat.le_of_not_gt
  intro lt
  have w := (sep.later (x:=x) lt b (by omega)).mp (high _ a (by omega))
  exact Int.not_le_of_gt w (all _ b)

theorem score_bound {p q L n : Nat} (lt : p ≤ 2*q)
    (top : n ≤ L) (x : Nat) :
    -((q*L:Nat):Int) ≤ score p q x n ∧ score p q x n ≤ ((q*L:Nat):Int) := by
  have a := split_count n x
  have u := Nat.mul_le_mul lt (show oddCount n x ≤ n by omega)
  have h := Nat.mul_le_mul_left q top
  rw [Nat.mul_assoc] at u
  unfold score
  rw [← Int.natCast_mul,← Int.natCast_mul]
  omega

/-!
## What has been saved?

For the band record problem compute one actual candidate height
on each row in a block. To locate this candidate we only need
an additive counter on the word. We still have to obtain the word.
The bound on the counter does not bound the size of the trajectory
values needed to generate it.
-/

/-- The candidate at the first largest integer score on each row. -/
def scoreBlock (p q k a n : Nat) := bandMax k (fun x =>
  let y := walk a x
  walk (best p q y n) y)

theorem Separates.block {p q L n : Nat} (sep : Separates p q L) (len : n ≤ L)
    (k a : Nat) : scoreBlock p q k a n = blockMax k a n := by
  unfold scoreBlock blockMax candidate
  apply congrArg (bandMax k)
  funext x
  dsimp only
  rw [sep.best_eq len]

theorem by_score {p q N L k n : Nat} (ok : Accurate N L) (sep : Separates p q L)
    (hk : 0 < k) (floor : N ≤ 2^k) (len : n ≤ L) (a : Nat) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock p q k a n) := by
  rw [sep.block len,ok.extend hk floor len]

theorem score_71_range {n : Nat} (top : n < 114208327604) (x : Nat) :
    -(2^70:Int) < score 10439860591 6586818670 x n ∧
    score 10439860591 6586818670 x n < (2^70:Int) := by
  have h := score_bound (n:=n) (p:=10439860591) (q:=6586818670) (L:=114208327603)
    (by decide) (by omega) x
  omega

theorem score_64_range {n : Nat} (top : n < 10439860591) (x : Nat) :
    -(2^62:Int) < score 630138897 397573379 x n ∧
    score 630138897 397573379 x n < (2^62:Int) := by
  have h := score_bound (n:=n) (p:=630138897) (q:=397573379) (L:=10439860590)
    (by decide) (by omega) x
  omega

end Collatz.WordComparison

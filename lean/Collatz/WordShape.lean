import Collatz.ClockLimits
import Collatz.Record

/-!
# Putting the rises before the falls

Fix one start $x>0$ and follow it for $n$ shortcut steps. We
include the starting point and endpoint among the candidates for
the peak $Y$. The word has $H$ rises and $E$ falls.

Counts alone miss the order of these steps. At a proposed cut
after step $i$, let $b$ count the falls before it and $g$ the
rises still to come. The number $b+g$ (`WordShape.misses`)
is exactly the number of positions where our binary word differs
from $i$ ones followed by $n-i$ zeros. Take the minimum
$d$ over all cuts (`WordShape.distance`). We compare binary
words here. Changing an input parity need not preserve the start.

There is an old friend hidden in the minimization. Before the
cut the balance of rises over falls is $(H-g)-b$
(`Record.excess`). Therefore
$$
                 d=H-\max_{0\le i\le n}(2h_i-i),
$$
where $h_i$ counts rises through step $i$. We can find the best
cut by recording new highs of the balance.
-/

namespace Collatz.WordShape

open WordGrowth FallClock

/-- Earliest index of a largest score in the first $n+1$ positions. -/
def firstMax (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := firstMax f n
    if f i < f (n+1) then n+1 else i

theorem firstMax_spec (f : Nat → Int) (n : Nat) :
    firstMax f n ≤ n ∧ (∀ i, i ≤ n → f i ≤ f (firstMax f n)) ∧
      ∀ i, i < firstMax f n → f i < f (firstMax f n) := by
  induction n with
  | zero =>
    rw [firstMax]
    exact ⟨Nat.le_refl _,fun i h => by rw [show i=0 by omega]; exact Int.le_refl _,
      fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨l,bound,first⟩ := ih
    rw [firstMax]
    dsimp only
    split
    · refine ⟨Nat.le_refl _,fun i hi => ?_,fun i hi => ?_⟩
      · by_cases e : i=n+1
        · rw [e]; exact Int.le_refl _
        have := bound i (by omega)
        omega
      have := bound i (by omega)
      omega
    · refine ⟨by omega,fun i hi => ?_,first⟩
      by_cases e : i=n+1
      · rw [e]; omega
      exact bound i (by omega)

/-- Earliest time at the largest actual height. -/
def peakTime (x n : Nat) := firstMax (fun i => walk i x) n

/-- Largest state through the given time. -/
def height (x n : Nat) := walk (peakTime x n) x

/-- First time of greatest excess of rises over falls. -/
def balanceTime (x n : Nat) := firstMax (fun i => Record.excess i x) n

/-- Wrong parities for an ideal word split at position $i$. -/
def misses (x n i : Nat) := falls i x + oddCount (n-i) (walk i x)

/-- Fewest changes needed for a word of rises followed by falls. -/
def distance (x n : Nat) := misses x n (balanceTime x n)

theorem peak_spec (x n : Nat) :
    peakTime x n ≤ n ∧ (∀ i, i ≤ n → walk i x ≤ height x n) ∧
    ∀ i, i < peakTime x n → walk i x < height x n := by
  have h := firstMax_spec (fun i => (walk i x:Int)) n
  exact ⟨h.1,fun i l => Int.ofNat_le.mp (h.2.1 i l),
    fun i l => Int.ofNat_lt.mp (h.2.2 i l)⟩

theorem miss_balance {x n i : Nat} (le : i ≤ n) :
    (misses x n i : Int) + Record.excess i x = oddCount n x := by
  have h := oddCount_add i (n-i) x
  rw [Nat.add_sub_of_le le] at h
  have := split_count i x
  unfold misses Record.excess
  omega

theorem distance_spec (x n : Nat) :
    balanceTime x n ≤ n ∧ (∀ i, i ≤ n → distance x n ≤ misses x n i) ∧
    ∀ i, i < balanceTime x n → distance x n < misses x n i := by
  have h := firstMax_spec (fun i => Record.excess i x) n
  change balanceTime x n ≤ n ∧
    (∀ i, i ≤ n → Record.excess i x ≤ Record.excess (balanceTime x n) x) ∧
    (∀ i, i < balanceTime x n → Record.excess i x < Record.excess (balanceTime x n) x) at h
  have a := miss_balance (x:=x) h.1
  unfold distance
  refine ⟨h.1,fun i hi => ?_,fun i hi => ?_⟩
  · have := h.2.1 i hi
    have := miss_balance (x:=x) hi
    omega
  have := h.2.2 i hi
  have := miss_balance (x:=x) (Nat.le_trans (Nat.le_of_lt hi) h.1)
  omega

/-!
## Joining two pieces

Consider any cut in a concatenation of two words. A cut in the
first piece pays for every rise in the second. A cut in the
second pays for every fall in the first. So the three counts
$(H,E,d)$ are enough to combine summaries of pieces recursively.
Both formulas include a cut exactly on the boundary.
-/

theorem cut_left (x j : Nat) {i n : Nat} (le : i ≤ n) :
    misses x (n+j) i = misses x n i + oddCount j (walk n x) := by
  have a := miss_balance (x:=x) (n:=n+j) (i:=i) (by omega)
  have := miss_balance (x:=x) le
  rw [oddCount_add] at a
  omega

theorem cut_right (x n : Nat) {i j : Nat} (le : i ≤ j) :
    misses x (n+j) (n+i) = falls n x + misses (walk n x) j i := by
  have a := miss_balance (x:=x) (n:=n+j) (i:=n+i) (by omega)
  have := miss_balance (x:=walk n x) le
  have := split_count n x
  rw [Record.excess_add,oddCount_add] at a
  unfold Record.excess at *
  omega

theorem distance_add (x n j : Nat) :
    distance x (n+j) =
      min (distance x n + oddCount j (walk n x)) (falls n x + distance (walk n x) j) := by
  obtain ⟨le,opt,_⟩ := distance_spec x (n+j)
  obtain ⟨u,lu,_⟩ := distance_spec x n
  obtain ⟨v,lv,_⟩ := distance_spec (walk n x) j
  have l := opt _ (Nat.le_trans u (Nat.le_add_right n j))
  have r := opt _ (Nat.add_le_add_left v n)
  rw [cut_left _ _ u, ← distance] at l
  rw [cut_right _ _ v, ← distance] at r
  apply Nat.le_antisymm (Nat.le_min.mpr ⟨l,r⟩)
  unfold distance
  by_cases a : balanceTime x (n+j) ≤ n
  · rw [cut_left _ _ a]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_right (lu _ a) _)
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge a))
  have li : i ≤ j := by omega
  rw [eq,cut_right _ _ li]
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (lv _ li) _)

/-!
## Measuring the loss at any cut

Write $y=T^i(x)$ for the state at the cut and $z=T^n(x)$.
If all rises came first, we could predict the peak from either
end. The two predictions are $2^E z$ and $(3/2)^H(x+1)-1$.

Start at the right. Trace the suffix from $y$ to $z$.
Cancel every halving there with a factor of two from $2^E$.
Each of the $g$ remaining rises multiplies by a factor in
$[3/2,2]$. Each of the $b$ earlier falls leaves an unused two.

From the left, track the state **plus one**. Each rise multiplies
it by exactly $3/2$. At a fall from $v\ge2$ the ratio of old to
new shifted height is $2(v+1)/(v+2)$ in $[3/2,2]$. Each unused
rise contributes another factor of $3/2$.

In either calculation we have $m=b+g$ factors. We state the
bounds on $B/A$ in integer arithmetic (`Window`).
-/

/-- $(3/2)^m\le B/A\le2^m$, with denominators cleared. -/
def Window (m A B : Nat) : Prop := 3^m*A ≤ 2^m*B ∧ B ≤ 2^m*A

theorem Window.adjoin_falls {g y a : Nat} (w : Window g y a) (b : Nat) :
    Window (b+g) y (2^b*a) := by
  constructor
  · have k := Nat.pow_le_pow_left (by decide : 3 ≤ 2*2) b
    rw [Nat.mul_pow] at k
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul k w.1) (by apply Nat.le_of_eq; ac_rfl)
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ w.2

theorem Window.adjoin_rises {b y a : Nat} (w : Window b y a) (g : Nat) :
    Window (b+g) (2^g*y) (3^g*a) := by
  constructor
  · have p := Nat.mul_le_mul_left (3^g*2^g) w.1
    rw [Nat.pow_add,Nat.pow_add]
    exact Nat.le_trans (by exact Nat.le_of_eq (by ac_rfl : _ = (3^g*2^g)*(3^b*y)))
      (Nat.le_trans p (by exact Nat.le_of_eq (by ac_rfl)))
  have k := Nat.pow_le_pow_left (by decide : 3 ≤ 2*2) g
  rw [Nat.mul_pow] at k
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul k w.2) (by apply Nat.le_of_eq; ac_rfl)

theorem suffix {y : Nat} (pos : 0 < y) (t : Nat) :
    Window (oddCount t y) y (2^falls t y * walk t y) := by
  have eq : 2^t = 2^oddCount t y * 2^falls t y := by
    rw [← Nat.pow_add,split_count]
  constructor
  · have l := TwoSided.backward t y
    rwa [eq,Nat.mul_assoc] at l
  have r := at_most_double pos t
  rw [eq,Nat.mul_assoc,show 4=2*2 by decide,Nat.mul_pow,Nat.mul_assoc] at r
  exact Nat.le_of_mul_le_mul_left r (Nat.two_pow_pos _)

theorem from_end {x i n : Nat} (pos : 0 < x) (le : i ≤ n) :
    Window (misses x n i) (walk i x) (2^falls n x * walk n x) := by
  have w := (suffix (walk_pos pos i) (n-i)).adjoin_falls (falls i x)
  rw [← Nat.mul_assoc,← Nat.pow_add,← falls_add,
      show walk (n-i) (walk i x) = walk (i+(n-i)) x from (orbit_add _ _ _ _).symm,
      Nat.add_sub_of_le le] at w
  exact w

theorem prefix_bound {x : Nat} (pos : 0 < x) (i : Nat) :
    Window (falls i x) (2^oddCount i x*(walk i x+1)) (3^oddCount i x*(x+1)) := by
  constructor
  · induction i generalizing x with
    | zero => simp [falls,oddCount,walk,orbit]
    | succ i ih =>
      have tail := ih (T_pos pos)
      have f := falls_add 1 i x
      rw [Nat.add_comm 1] at f
      rw [f,oddCount,show walk 1 x = T x by rfl,
          show walk (i+1) x = walk i (T x) by rfl]
      by_cases e : x%2=0
      · have a : 3*(T x+1) ≤ 2*(x+1) := by rw [T,ite_eq_left e]; omega
        rw [e,Nat.zero_add,show falls 1 x=1 by simp [falls,oddCount,e],
          Nat.pow_add,Nat.pow_one,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
        refine Nat.le_trans (Nat.mul_le_mul_left 3 tail) ?_
        have j := Nat.mul_le_mul_left (2^falls i (T x) * 3^oddCount i (T x)) a
        exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl : _ ≤ _ * (3 * (T x + 1)))
          (Nat.le_trans j (by apply Nat.le_of_eq; ac_rfl))
      have o : x%2=1 := by omega
      have a : 2*(T x+1) = 3*(x+1) := by rw [T,ite_eq_right e]; omega
      rw [o,show falls 1 x=0 by simp [falls,oddCount,o],Nat.zero_add,
          Nat.pow_add 2,Nat.pow_one,Nat.pow_add 3,Nat.pow_one]
      calc
        _ = 2*(3^falls i (T x) * (2^oddCount i (T x) * (walk i (T x)+1))) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left 2 tail
        _ = (2^falls i (T x) * 3^oddCount i (T x)) * (2*(T x+1)) := by ac_rfl
        _ = _ := by rw [a]; ac_rfl
  have t := shifted_lower i x
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (falls i x),split_count]
  omega

theorem from_start {x i n : Nat} (pos : 0 < x) (le : i ≤ n) :
    Window (misses x n i) (2^oddCount n x*(walk i x+1)) (3^oddCount n x*(x+1)) := by
  have w := (prefix_bound pos i).adjoin_rises (oddCount (n-i) (walk i x))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (oddCount (n-i) _),← oddCount_add,
      Nat.add_sub_of_le le,← Nat.mul_assoc,← Nat.pow_add,
      Nat.add_comm (oddCount (n-i) _),← oddCount_add,Nat.add_sub_of_le le] at w
  exact w

/-!
## One distance controls both estimates

For the lower bound, use the time of the **actual** peak. It
has at least $d$ mistakes. For the upper bound, use a cut with
$d$ mistakes. Its height is at most the actual peak. We get
$$
  (3/2)^d \le \frac{2^E z}{Y} \le 2^d,\qquad
  (3/2)^d \le \frac{(3/2)^H(x+1)}{Y+1} \le 2^d .
$$

If $d=0$ the peak is exactly the one predicted from either
end. Conversely either exact prediction forces $d=0$.
-/

theorem Window.lower {m A B d : Nat} (w : Window m A B) (le : d ≤ m) :
    3^d*A ≤ 2^d*B := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le le
  have l := w.1
  rw [eq,Nat.add_comm d,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at l
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)) l)
    (Nat.two_pow_pos _)

theorem of_cuts {x n B : Nat} (a : Nat → Nat)
    (inc : ∀ {v w}, v ≤ w → a v ≤ a w)
    (cuts : ∀ i, i ≤ n → Window (misses x n i) (a (walk i x)) B) :
    Window (distance x n) (a (height x n)) B := by
  obtain ⟨p,pmax,_⟩ := peak_spec x n
  obtain ⟨b,opt,_⟩ := distance_spec x n
  exact ⟨(cuts _ p).lower (opt _ p),
    Nat.le_trans (cuts _ b).2 (Nat.mul_le_mul_left _ (inc (pmax _ b)))⟩

theorem peak_from_end {x : Nat} (pos : 0 < x) (n : Nat) :
    Window (distance x n) (height x n) (2^falls n x * walk n x) :=
  of_cuts (fun v => v) (fun h => h) (fun _ le => from_end pos le)

theorem peak_from_start {x : Nat} (pos : 0 < x) (n : Nat) :
    Window (distance x n) (2^oddCount n x*(height x n+1)) (3^oddCount n x*(x+1)) :=
  of_cuts (fun v => 2^oddCount n x*(v+1))
    (fun h => Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))
    (fun _ le => from_start pos le)

theorem Window.exact_iff {m A B : Nat} (w : Window m A B) (pos : 0 < A) :
    A = B ↔ m = 0 := by
  constructor
  · rintro rfl
    by_cases h : m = 0
    · exact h
    exfalso
    have c := Nat.pow_lt_pow_left (by decide : 2 < 3) h
    exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right c pos) w.1
  rintro rfl
  obtain ⟨l,r⟩ := w
  exact Nat.le_antisymm (by simpa using l) (by simpa using r)

theorem sorted_iff (x n : Nat) :
    distance x n = 0 ↔ ∃ i, i ≤ n ∧ falls i x = 0 ∧ oddCount (n-i) (walk i x) = 0 := by
  obtain ⟨b,opt,_⟩ := distance_spec x n
  constructor
  · intro h
    unfold distance misses at h
    exact ⟨_,b,by omega,by omega⟩
  rintro ⟨i,le,a,c⟩
  have := opt i le
  rw [misses,a,c] at this
  omega

end Collatz.WordShape

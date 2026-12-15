import Collatz.ErrorMaximum

/-!
# A complete check at 51 steps

Can the least visit be non-ballot at time 51 or earlier?
The answer requires dealing with infinitely many possible
starts. A gap between powers cuts the problem down to size.

Suppose the start $x$ remains strictly below every subsequent
value through time $i$. Write $h$ for the rises. At a
contraction we have $3^h<2^i$. The [fall comparison](Chapter04.html)
with floor $x$ gives
$$
 2(x+1)(2^i-3^h)\le(i-h)2^i.
$$
The left side grows with $x$. Testing the two exponents
alone rules out $x\ge 400$ for $i\le51$.
The general test (`Multiplier.PowerLimit`) takes a limit
on the exponents and a proposed cutoff on the starts.

For $x<400$ follow the actual path. Stop as soon as the
current number is at most $x$. Until then check the
multiplier by updating two integers at each step.
This is `Multiplier.returnTest`. No table of large
targets, external verification or logarithm estimate
is needed for the example.
-/

namespace Collatz.Multiplier

open WordGrowth WordComparison BandRecord

variable {x n y s k i t h b P Q : Nat}

def PowerLimit (n k : Nat) : Prop :=
  ∀ i h, i≤n → h≤i → 3^h<2^i → (i-h)*2^i < 2*(k+1)*(2^i-3^h)

theorem PowerLimit.large (a : PowerLimit n k) (l : i≤n) (u : k≤x)
    (g : ∀ j, 0<j → j≤i → x<walk j x) : 2^i≤3^oddCount i x := by
  apply Nat.le_of_not_gt
  intro c
  have pos : 0<i := by
    cases i with
    | zero => simp [oddCount] at c
    | succ => omega
  have f : Floor k i x := fun j d _ => by
    have := g (j+1) (by omega) (by omega)
    omega
  have z : 1*(x+1)≤walk i x+1 := by have := g i pos (Nat.le_refl _);omega
  have m := WordComparison.gap_cost (ratio f z)
  have p := split_count i x
  rw [Nat.mul_one,show falls i x=i-oddCount i x by omega] at m
  exact Nat.not_lt_of_ge m (a _ _ l (by omega) c)

def returnTest (x : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | b+1, y, P, Q =>
    if T y≤x then true else
    let A := P*3^(y%2)
    decide (Q*2≤A) && returnTest x b (T y) A (Q*2)

theorem test_sound (a : returnTest x b y P Q=true) (p : 0<i) (l : i≤b)
    (g : ∀ j, 0<j → j≤i → x<walk j y) :
    Q*2^i≤P*3^oddCount i y := by
  induction i generalizing b y P Q with
  | zero => omega
  | succ i ih =>
    cases b with
    | zero => omega
    | succ b =>
      have d : x<T y := g 1 (Nat.zero_lt_succ 0) (by omega)
      rw [returnTest,ite_eq_right (Nat.not_le_of_gt d)] at a
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a
      rw [oddCount,Nat.pow_add 3,← Nat.mul_assoc P,Nat.pow_succ',← Nat.mul_assoc Q]
      rcases Nat.eq_zero_or_pos i with r|r
      · subst i
        simpa [oddCount] using a.1
      exact ih a.2 r (by omega) (fun j h d => g (j+1) (by omega) (by omega))

theorem finite_return (g : PowerLimit n k)
    (p : ∀ x : Fin k, returnTest x.val n x.val 1 1=true) : ReturnByContraction n := by
  intro x i l h
  apply Classical.byContradiction
  intro c
  have q : ∀ j, 0<j → j≤i → x<walk j x :=
    fun j a b => Nat.lt_of_not_ge (fun e => c ⟨j,a,b,e⟩)
  apply Nat.not_le_of_gt h
  rcases Nat.lt_or_ge x k with z|z
  · have u : 0<i := by
      cases i with
      | zero => simp [oddCount] at h
      | succ => omega
    simpa only [Nat.one_mul] using test_sound (p ⟨x,z⟩) u l q
  exact g.large l z q

theorem limit51 : PowerLimit 51 400 := by
  have a : ∀ i h : Fin 52, h.val≤i.val → 3^h.val<2^i.val →
      (i.val-h.val)*2^i.val < 2*(400+1)*(2^i.val-3^h.val) := by decide +kernel
  exact fun i h l v => a ⟨i,by omega⟩ ⟨h,by omega⟩ v

theorem return51 : ReturnByContraction 51 :=
  finite_return limit51 (by decide +kernel)

/-!
# From one example to all targets

At time 51 the simple word ending in a rise really
wins (`Multiplier.live51`). Combining the two finite
checks with the progression gives `Multiplier.maximum51`.
No target has an error greater than eight. Above any
proposed height there is a target with error eight.
-/

theorem maximum51 (B : Nat) :
    (∀ y, excess 51 y≤8) ∧ ∃ y, B<y ∧ excess 51 y=8 := by
  have h : errorWord 51=lowWord 51 := by decide +kernel
  have a := exact_all (by rw [h];exact live51) return51 B
  rwa [h,word51.2.2.2] at a

/-!
**Open question** Does the word that maximizes the cost
under the ballot constraint win at every deadline?
The upper bound for such words and the check at 51
do not establish this. A shorter path can have a
larger multiplier. To answer the question it is
necessary to compare with paths reaching the same
integer.
-/

end Collatz.Multiplier

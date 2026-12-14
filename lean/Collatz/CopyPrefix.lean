import Collatz.CopyCutoff

/-!
# A failure lasts forever

The cutoff in the preceding section does not tell us how
long to wait. Perhaps a fixed copy can fail once and pass
later? Think of $x$ in binary. At each depth $n$ with $x<2^n$
the start $x+2^n j$ has high part $j$ and low part $x$,
padded on the left with zeros. Increasing the depth inserts
another zero between the two parts.

Keep $x,M,j$ fixed. As we insert zeros the earlier ratio
$B_n/H_n$ can only increase, and the endpoint fraction
$T^n(x)/H_n$ can only decrease. Indeed a fall halves the
height. A rise multiplies it by at most three and also
multiplies $H_n$ by three. The comparison
$$
      M B_n/H_n \le j+T^n(x)/H_n
$$
gets harder to satisfy. Once the underlying word loses,
no copy can be first either. A first arrival
(`Multiplier.FirstCopy`) therefore forces all the shorter
eligible copies to have been first too.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x n t M j : Nat}

theorem suffix_ceiling (x d : Nat) :
    walk d x ≤ 3^oddCount d x*x := by
  induction d generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ d ih =>
    have e : T x≤3^(x%2)*x := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;>
        simp [h,T] <;> omega
    rw [oddCount,Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc]
    exact Nat.le_trans (ih (T x)) (Nat.mul_le_mul_left _ e)

theorem FirstCopy.prefix (a : FirstCopy x t M j)
    (p : 0<n) (l : n≤t) (u : x<2^n) (z : j<M) :
    FirstCopy x n M j := by
  have h : ¬Loss x t := fun f => lost_copy f (Nat.le_refl t) a
  have w := (earlier_grid h (Nat.lt_of_lt_of_le u
    (Nat.pow_le_pow_right (by decide) l)) z).mp a
  apply (earlier_grid (no_loss_prefix h l) u z).mpr
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [oddCount_add,Nat.pow_add] at w
  let C := 3^oddCount d (walk n x)
  have e : walk (n+d) x ≤ C*walk n x := by
    rw [show walk (n+d) x=walk d (walk n x) from orbit_add ..]
    exact suffix_ceiling ..
  apply Nat.le_of_mul_le_mul_left _ (show 0<C from Nat.pow_pos (by decide))
  calc
    _ = M*(previous n (walk n x)*C) := by ac_rfl
    _ ≤ M*previous (n+d) (walk (n+d) x) :=
      Nat.mul_le_mul_left _ (carry_previous x n d p)
    _ ≤ _ := w
    _ ≤ C*walk n x+3^oddCount n x*C*j := Nat.add_le_add_right e _
    _ = _ := by rw [Nat.mul_add];ac_rfl

theorem all_depths_copy (p : 0<x) (z : j<M) :
    (∃ k, ∀ n, k≤n → FirstCopy x n M j) ↔
    ∀ n, x<2^n → FirstCopy x n M j := by
  constructor
  · rintro ⟨k,e⟩ n l
    have r : 0<n := by
      cases n with
      | zero => simp at l;omega
      | succ => omega
    exact (e (n+k) (by omega)).prefix r (by omega) l z
  intro h
  exact ⟨x,fun n l => h n (Nat.lt_of_le_of_lt l Nat.lt_two_pow_self)⟩

/-!
## A new boundedness test

Fix $x>0$ and $M>0$. For each $n$ with $2^n>x$, ask
whether $x+(M-1)2^n$ is the first to reach its endpoint
at time $n$ among the starts below $M2^n$. One **no**
suffices to settle this pair forever.

[Every trajectory is bounded](results.html#r-one-failure)
if and only if there is such a no for **every pair**
$x,M$. An unbounded trajectory would give a single pair
that keeps answering yes. We still have to exclude every
such pair. And even a proof of boundedness would leave
open the [cycle question](results.html#r-first-hit).
-/

theorem bounded_one_failure :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
    ∀ x, 0<x → ∀ M, 0<M → ∃ n, x<2^n ∧ ¬FirstCopy x n M (M-1) := by
  rw [bounded_fixed_copies]
  constructor
  · intro h x p M q
    obtain ⟨k,b⟩ := h x p M q
    exact ⟨x+k,Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self,b (x+k) (by omega)⟩
  intro h x p M q
  obtain ⟨n,l,a⟩ := h x p M q
  have r : 0<n := by
    cases n with
    | zero => simp at l;omega
    | succ => omega
  exact ⟨n,fun t b f => a (f.prefix r b l (by omega))⟩

/-!
## Exercise 23.1

**Statement.** Take $x=27$. At depth 8 the height
is 242 and the powers in the comparison are $H_8=2187$,
$B_8=1944$. What is the smallest number of periods in
which the last copy is first? Can eight periods ever be
enough at a later depth?

<details class="proof" markdown="1">
<summary>Solution</summary>

Put $j=M-1$ in the comparison. We need
$2187\le243M+242$. Eight periods miss by one. Nine work.
The prefix theorem rules out eight at every later time.
At depths 5 through 8 the minimum counts are $2,6,8,9$.
This is a new experiment with the same low bits as
[the peak from 27](results.html#r-lost-peak). The lifted starts
are different integers.

</details>
-/

theorem win_example : ¬rejected 27 8 := by decide +kernel

theorem copy_example (M : Nat) (q : 0<M) :
    (FirstCopy 27 5 M (M-1) ↔ 2≤M) ∧
    (FirstCopy 27 6 M (M-1) ↔ 6≤M) ∧
    (FirstCopy 27 7 M (M-1) ↔ 8≤M) ∧
    (FirstCopy 27 8 M (M-1) ↔ 9≤M) := by
  have a : ¬Loss 27 8 := fun f => win_example ((rejected_iff_loss ..).mpr f)
  have b (n : Nat) (l : n≤8) (h : 27<2^n) : FirstCopy 27 n M (M-1) ↔
      3^oddCount n 27 ≤ M*(3^oddCount n 27-previous n (walk n 27))+walk n 27 := by
    exact (last_copy_iff h q).trans (and_iff_right (no_loss_prefix a l))
  rw [b 5 (by decide) (by decide),b 6 (by decide) (by decide),
    b 7 (by decide) (by decide),b 8 (by decide) (by decide)]
  change (81≤M*9+71 ↔ _) ∧ (243≤M*27+107 ↔ _) ∧
    (729≤M*81+161 ↔ _) ∧ (2187≤M*243+242 ↔ _)
  omega

end Collatz.Multiplier

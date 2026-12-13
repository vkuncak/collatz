import Collatz.Competition

/-!
# Positive competition at every depth

This loss of leastness occurs at every depth and arbitrarily far
out. Given $k$ and a lower bound, two starts $m<n$ above it can be
chosen so that $n$ survives depth $k$, yet both paths meet at a
positive output at depth $k+1$ and $m$ wins there. The construction
(`Record.positive_competition`) varies the starts with $k$.

**Proof of the finite-depth result.** Both starting indices realize the
maximal expansion for $k$ records. Then a balanced block of $k+2$ even and
$k+2$ odd steps takes the larger path to the smaller. The next odd step gives
the same positive record.

**Open question** Is there a single positive index $n$ in every set $K_k$
(`Record.K`)? The construction for each finite depth changes $n$ with $k$,
leaving this order of quantifiers undecided.
-/

namespace Collatz.Record

private theorem meet_binary {z : Nat} (hz : z%2 = 1) (b d L : Nat) :
    ∃ t q, L < t ∧ z*t+d = 2^b*q := by
  induction b with
  | zero => exact ⟨L+1,z*(L+1)+d,Nat.lt_succ_self _,by simp⟩
  | succ b ih =>
    obtain ⟨t,q,lt,eq⟩ := ih
    by_cases even : q%2 = 0
    · exact ⟨t,q/2,lt,by rw [eq,Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega]⟩
    · refine ⟨t+2^b,(q+z)/2,Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _),?_⟩
      rw [Nat.mul_add,Nat.add_right_comm,eq,Nat.mul_comm z (2^b),← Nat.mul_add,
          Nat.pow_succ,Nat.mul_assoc,show 2*((q+z)/2) = q+z by omega]

private theorem parameters (a L : Nat) :
    ∃ t s, L < t ∧ L < s ∧ s%2 = 0 ∧ 3^a*t + (2^a-1) = 2^a*(2^a*s) := by
  have odd : 3^a%2 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨t,q,lt,eq⟩ := meet_binary odd (a+a+1) (2^a-1) (2^(a+a)*L)
  have pos : 0 < 2^(a+a) := Nat.pow_pos (by decide)
  have large := Nat.le_mul_of_pos_left L pos
  have b := Nat.le_mul_of_pos_left t (show 0 < 3^a from Nat.pow_pos (by decide))
  rw [Nat.pow_succ,Nat.mul_assoc] at eq
  refine ⟨t,2*q,by omega,?_,by omega,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := 2^(a+a))
    omega
  · rw [← Nat.mul_assoc,← Nat.pow_add,eq]

private theorem even_block (a z : Nat) :
    walk a (2^a*z) = z ∧ oddCount a (2^a*z) = 0 := by
  induction a with
  | zero => simp [walk,orbit,oddCount]
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have e : T (2*(2^a*z)) = 2^a*z := by simp [T]
    exact ⟨(congrArg (walk a) e).trans ih.1,by rw [oddCount,e,ih.2]; omega⟩

private theorem odd_block {z a s : Nat} (eq : z+1 = 2^a*s) :
    walk a z+1 = 3^a*s ∧ oddCount a z = a := by
  induction a generalizing z s with
  | zero => exact ⟨eq,rfl⟩
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    have e : T z+1 = 2^a*(3*s) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    obtain ⟨u,v⟩ := ih e
    rw [Nat.pow_succ,Nat.mul_assoc,oddCount,v]
    exact ⟨u,by omega⟩

private theorem below_record {a x i : Nat} (even : oddCount a x = 0) (le : i ≤ a+a) :
    excess i x ≤ 0 := by
  unfold excess
  by_cases early : i ≤ a
  · have e := oddCount_add i (a-i) x
    rw [Nat.add_sub_of_le early] at e
    omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
    have bound (t y : Nat) : oddCount t y ≤ t := by
      induction t generalizing y with
      | zero => exact Nat.le_refl _
      | succ t ih => rw [oddCount]; have := ih (T y); omega
    rw [oddCount_add,even]
    have := bound j (walk a x)
    omega

private theorem balanced_collision {n m a s : Nat} (ha : 0 < a) (hn : 0 < n) (hm : 0 < m)
    (par : m%2 = 0) (eq : 9*n + (2^a-1) = 2^a*(2^a*s)) (out : 9*m = 3^a*s) :
    m < n ∧ step n = step m ∧ 0 < step m := by
  let x := Nine.point n
  let y := Nine.point m
  have hx : x+1 = 9*n := Nine.point_eq hn
  have hy : y+1 = 9*m := Nine.point_eq hm
  have hp : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at out
    omega
  have b : 0 < 2^a := Nat.pow_pos (by decide)
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos b hp))
  rw [hz,Nat.mul_succ] at eq
  have ex : x = 2^a*z := by omega
  have first : walk a x = z ∧ oddCount a x = 0 := ex ▸ even_block a z
  obtain ⟨last,num⟩ := odd_block hz.symm
  have endpt : walk (a+a) x = y := by
    rw [show walk (a+a) x = walk a (walk a x) from orbit_add T a a x,first.1]
    omega
  have bal : excess (a+a) x = 0 := by
    rw [excess,oddCount_add,first.1,first.2,num]
    omega
  have lt : m < n := by
    have := (balanced_bound (t := a+a) hx (by rw [endpt]; exact hy) (by omega) bal).2
    omega
  have live : a+a < gap x := by
    apply Nat.lt_of_not_ge
    intro ge
    rcases hit (x := x) (by omega) with term | high
    · have e : walk (a+a-gap x) (landing x) = 1 ∨ walk (a+a-gap x) (landing x) = 2 := by
        rw [term]
        exact trivial_walk _
      rw [landing,walk,← orbit_add,Nat.add_sub_of_le ge] at e
      change walk (a+a) x = 1 ∨ walk (a+a) x = 2 at e
      omega
    · have := below_record first.2 ge
      omega
  have one : excess (a+a+1) x = 1 := by rw [excess_succ,bal,endpt]; omega
  have gx : gap x = a+a+1 := Nat.le_antisymm (gap_le (.inr one)) live
  have gy : gap y = 1 := (even hy par).1
  refine ⟨lt,?_,by rw [step_even par]; omega⟩
  change Nine.index (walk (gap x) x) = Nine.index (walk (gap y) y)
  rw [gx,gy,show walk (a+a+1) x = T (walk (a+a) x) from orbit_succ T _ _,endpt]
  rfl

/-- At the next depth a previously least source n loses to the
strictly smaller least source m, with a common positive output. -/
def Loses (k m n : Nat) : Prop :=
  m < n ∧ K (k+1) m ∧ K k n ∧ 0 < orbit step (k+1) m ∧
    orbit step (k+1) m = orbit step (k+1) n ∧ ¬ K (k+1) n

private theorem competition_of_eq {k t s : Nat} (ht : 0 < t) (hs : 0 < s) (even : s%2 = 0)
    (eq : 3^(k+2)*t + (2^(k+2)-1) = 2^(k+2)*(2^(k+2)*s)) :
    Loses k (2^k*s) (2^k*t) := by
  have scale (u : Nat) : 9*(3^k*u) = 3^(k+2)*u := by
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm 9]
  have pow : 0 < 3^k := Nat.pow_pos (by decide)
  have par : (3^k*s)%2 = 0 := by rw [Nat.mul_mod,even]; simp
  obtain ⟨lt,hit,_⟩ := balanced_collision (s := s) (a := k+2) (n := 3^k*t) (m := 3^k*s)
    (by omega) (Nat.mul_pos pow (by omega)) (Nat.mul_pos pow (by omega)) par
    (by rw [scale]; exact eq) (scale s)
  have two : 0 < 2^k := Nat.pow_pos (by decide)
  have order := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left lt) two
  have kept : K (k+1) (2^k*s) := by
    have e : 2^k*s = 2^(k+1)*(s/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(s/2) = s by omega]
    rw [e]
    exact K.multiple _ (by omega)
  have same : orbit step (k+1) (2^k*s) = orbit step (k+1) (2^k*t) := by
    rw [orbit_succ,orbit_succ,orbit_step_pow,orbit_step_pow,hit]
  exact ⟨order,kept,K.multiple _ ht,kept.1,same,fun bad => bad.2 _ order same⟩

/-- The sources lost at level k+1 include a whole upward arithmetic
progression of stride 2^(3k+5). Their winning competitors also form
a progression, of stride 2^(k+1) times 3^(k+2). -/
theorem competition_progression (k L : Nat) :
    ∃ m n, L < m ∧ ∀ r, Loses k
      (m + 2^(k+1) * (3^(k+2) * r)) (n + 2^(3*k+5) * r) := by
  obtain ⟨t,s,ht,hs,even,eq⟩ := parameters (k+2) L
  have two : 0 < 2^k := Nat.pow_pos (by decide)
  refine ⟨2^k*s,2^k*t,Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left s two),?_⟩
  intro r
  let a := k+2
  have small : 2^k*s + 2^(k+1)*(3^(k+2)*r) = 2^k*(s+3^a*(2*r)) := by
    rw [Nat.pow_succ,Nat.mul_add (2^k) s]
    unfold a
    ac_rfl
  have large : 2^k*t + 2^(3*k+5)*r = 2^k*(t+2^a*(2^a*(2*r))) := by
    rw [show 3*k+5 = k+(a+(a+1)) by unfold a; omega,
      Nat.pow_add,Nat.pow_add,Nat.pow_succ 2 a,Nat.mul_add (2^k) t]
    ac_rfl
  rw [small,large]
  apply competition_of_eq
  · exact Nat.lt_of_lt_of_le (show 0 < t by omega) (Nat.le_add_right _ _)
  · exact Nat.lt_of_lt_of_le (show 0 < s by omega) (Nat.le_add_right _ _)
  · rw [Nat.mul_left_comm (3^a) 2]; omega
  · rw [Nat.mul_add (3^(k+2)) t,Nat.add_right_comm,eq,
        Nat.mul_add (2^(k+2)) s,Nat.mul_add]
    unfold a
    ac_rfl

/-- At every depth arbitrarily large sources first lose their competition
at the very next depth, with a positive common output. The smaller source
is the actual least source of that output. -/
theorem positive_competition (k L : Nat) :
    ∃ m n, L < m ∧ m < n ∧ K (k+1) m ∧ K k n ∧
      0 < orbit step (k+1) m ∧ orbit step (k+1) m = orbit step (k+1) n ∧ ¬ K (k+1) n := by
  obtain ⟨m,n,lt,h⟩ := competition_progression k L
  exact ⟨m,n,lt,by simpa [Loses] using h 0⟩

end Collatz.Record

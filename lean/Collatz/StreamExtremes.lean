import Collatz.StreamPairs

/-!
# Read off the two extreme increases

If $(u,v)$ is accepted and $k=r+d$, then $u+2^k$ has the unique
answer $v+3^{h+j}$, where $j$ is the number of odd steps still
taken at $u$. The smallest exponent is $h$, the largest $h+r$.
Both occur by choosing the low part to be 0 or $2^r-1$. Even the
count of steps already used is thus visible from the accepted pairs.

We also record the value of the answer in the two extreme cases.
Every fall halves the argument. Every rise multiplies the argument
**plus one** by $3/2$ if we also add one to the answer.
-/

namespace Collatz.Pairs

theorem count_bound (r x : Nat) : oddCount r x ≤ r := by
  induction r generalizing x with
  | zero => simp [oddCount]
  | succ r ih =>
    rw [oddCount]
    have := ih (T x)
    omega

theorem falls (r x : Nat) (e : oddCount r x=0) : 2^r*walk r x=x := by
  induction r generalizing x with
  | zero => simp [walk,orbit]
  | succ r ih =>
    rw [oddCount] at e
    have p : x%2=0 := by omega
    rw [Nat.pow_succ',walk,orbit,Nat.mul_assoc,ih (T x) (by omega)]
    unfold T
    rw [ite_eq_left p]
    omega

theorem rises (r x : Nat) (e : oddCount r x=r) :
    2^r*(walk r x+1)=3^r*(x+1) := by
  induction r generalizing x with
  | zero => simp [walk,orbit]
  | succ r ih =>
    rw [oddCount] at e
    have := count_bound r (T x)
    have p : x%2≠0 := by omega
    have step : 2*(T x+1)=3*(x+1) := by unfold T; rw [ite_eq_right p]; omega
    rw [Nat.pow_succ',walk,orbit,Nat.mul_assoc,ih (T x) (by omega),
      Nat.mul_left_comm,step,Nat.pow_succ 3,Nat.mul_assoc]

theorem zeros (r : Nat) : oddCount r 0=0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [oddCount,show T 0=0 by decide,ih]

theorem ones (r : Nat) : oddCount r (2^r-1)=r := by
  suffices ∀ x t, x+1=2^r*t → oddCount r x=r by
    apply this _ 1
    rw [Nat.mul_one]
    have := Nat.two_pow_pos r
    omega
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro x t eq
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    have p : x%2=1 := by omega
    have step : T x+1=2^r*(3*t) := by
      rw [Nat.mul_left_comm]
      unfold T
      rw [ite_eq_right (show x%2≠0 by omega)]
      omega
    rw [oddCount,p,ih _ _ step,Nat.add_comm]

variable {s t : Row} {u v : Nat}

theorem minimum (valid : s.y<2^s.d) : ∃ u v, s.accepts u v ∧ s.gain u=s.h := by
  simpa [zeros] using realize valid (Nat.two_pow_pos s.r)

theorem maximum (valid : s.y<2^s.d) : ∃ u v, s.accepts u v ∧ s.gain u=s.h+s.r := by
  have := Nat.two_pow_pos s.r
  simpa only [ones] using realize valid (a:=2^s.r-1) (by omega)

theorem gain_eq (clock : s.r+s.d=t.r+t.d) (same : s.accepts=t.accepts)
    (e : s.accepts u v) : s.gain u=t.gain u := by
  have a := shift clock e
  rw [same] at a e
  have b := shift (k:=t.r+t.d) rfl e
  unfold Row.accepts at a b
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t.d)
    (Nat.add_left_cancel (a.symm.trans b))
  have pw := Nat.add_left_cancel eq
  rcases Nat.lt_trichotomy (s.gain u) (t.gain u) with lt|eq|gt
  · have := Nat.pow_lt_pow_right (by decide : 1<3) lt
    omega
  · exact eq
  · have := Nat.pow_lt_pow_right (by decide : 1<3) gt
    omega

theorem interval (clock : s.r+s.d=t.r+t.d) (same : s.accepts=t.accepts)
    (valid : s.y<2^s.d) : t.h≤s.h ∧ s.h+s.r≤t.h+t.r := by
  obtain ⟨u,v,e,l⟩ := minimum valid
  obtain ⟨i,j,a,h⟩ := maximum valid
  rw [← h,← l,gain_eq clock same e,gain_eq clock same a]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (count_bound _ _) _⟩

end Collatz.Pairs

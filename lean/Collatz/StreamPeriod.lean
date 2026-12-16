import Collatz.StreamForce

/-!
# Why we cannot discard one more bit

Consider the Boolean function asking for at least $j$ rises
in $r$ shortcut steps, with $1\le j\le r$. It repeats after
adding $2^r$ to its argument. Could it also have some smaller
period?

Choose a word with exactly $j-1$ rises among the first $r-1$
steps. Add $2^{r-1}$ to the input. Lifting leaves those steps
unchanged and adds an odd multiplier to the last input. The
last parity flips and the answer changes. Any period not
divisible by $2^r$ could be doubled repeatedly to give an odd
multiple of $2^{r-1}$, and that would flip the same parity.
-/

namespace Collatz.Bands

def Period (r j t : Nat) := ∀ x, j≤oddCount r x ↔ j≤oddCount r (x+t)

variable {r j t : Nat}

theorem double (p : Period r j t) (n : Nat) : Period r j (2^n*t) := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    intro x
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.two_mul,← Nat.add_assoc]
    exact (ih x).trans (ih _)

theorem near_half (no : ¬ 2^(r+1) ∣ t) :
    ∃ n v, v%2=1 ∧ 2^n*t=2^r*v := by
  induction r generalizing t with
  | zero => exact ⟨0,t,by simp [Nat.dvd_iff_mod_eq_zero] at no; omega,rfl⟩
  | succ r ih =>
    by_cases even : 2 ∣ t
    · obtain ⟨w,rfl⟩ := even
      have nw : ¬ 2^(r+1) ∣ w := by
        intro d
        exact no (by rw [Nat.pow_succ']; exact Nat.mul_dvd_mul_left _ d)
      obtain ⟨n,v,p,e⟩ := ih nw
      exact ⟨n,v,p,by rw [Nat.mul_left_comm,e,Nat.pow_succ',Nat.mul_assoc]⟩
    · exact ⟨r+1,t,by rw [Nat.dvd_iff_mod_eq_zero] at even; omega,rfl⟩

theorem flip {v : Nat} (odd : v%2=1) (le : j≤r) : ¬ Period (r+1) (j+1) (2^r*v) := by
  intro p
  obtain ⟨x,_,e⟩ := Pairs.any_count le
  have test := p x
  rw [oddCount_add,oddCount_add r 1 (x+_), (walk_lift r x v).2,
    (walk_lift r x v).1,e] at test
  simp only [oddCount,Nat.add_zero] at test
  have m : (3^j*v)%2=1 := by rw [Nat.mul_mod,WordGrowth.odd_three_pow,odd]
  omega

theorem minimal (pos : 0<j) (l : j≤r) (p : Period r j t) : 2^r ∣ t := by
  cases r with
  | zero => omega
  | succ r =>
    cases j with
    | zero => omega
    | succ j =>
      apply Classical.byContradiction
      intro no
      obtain ⟨n,v,odd,e⟩ := near_half no
      have d := double p n
      rw [e] at d
      exact flip odd (by omega : j≤r) d

theorem translate {h B x : Nat} (same : test r h x B=test r h (x+t) B) :
    Period r (B-h) t := by
  intro z
  obtain ⟨u,_,w,e⟩ := Pairs.solve h x (Nat.mod_lt z (Nat.two_pow_pos r))
  have eq := congrFun same u
  simp only [test] at eq
  rw [← Nat.add_assoc,e, Nat.add_right_comm (z%2^r) (2^r*w),
    (walk_lift r _ _).2,(walk_lift r _ _).2,reduce] at eq
  have m : (z%2^r+t)%2^r=(z+t)%2^r := by simp
  rw [← same_low m]
  exact ⟨fun l => by have := eq.mp (by omega); omega,
    fun l => by have := eq.mpr (by omega); omega⟩

end Collatz.Bands

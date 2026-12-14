import Collatz.Basic

/-!
# What survives taking a maximum?

Consider two sequences of natural numbers. Suppose that beyond
some index, advancing $q$ terms adds $p$ to the first sequence
and $r$ to the second. Call this an eventual shift
(`Sequences.Shift`). What if the larger of the two values
keeps switching between rows? Does their pointwise maximum
still have an eventual shift?

**Yes.** The maximum gains $\max(p,r)$ every $q$ terms,
once we go far enough. Different starting periods can first
be brought to a common multiple. The result applies to any
finite family by adding one sequence at a time.

The application is to a band of trajectories entering cycles.
Each row then gains a fixed number of shortcut steps per lap.
It will matter that the new gain comes from one of the rows.

## From inequalities to equality

Suppose $d(b+q)\le d(b)$ for all sufficiently large $b$.
Sum $q$ successive terms, beginning at $b$. Advancing one
place removes $d(b)$ and adds $d(b+q)$. The sum can only
decrease. It is a natural number, so eventually it stays
constant. At that point $d(b+q)=d(b)$ in every position.
-/

namespace Collatz.Sequences

/-- From some index on, moving forward $q$ places adds $p$. -/
def Shift (f : Nat → Nat) (q p : Nat) : Prop :=
  ∃ n, ∀ b, n ≤ b → f (b+q) = f b + p

private def block (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => block f b q + f (b+q)

private theorem slide (f : Nat → Nat) (b q : Nat) :
    block f (b+1) q + f b = block f b q + f (b+q) := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    rw [block,block,show b+1+q=b+(q+1) by omega]
    omega

theorem level {f : Nat → Nat} {n : Nat} (le : ∀ b, n ≤ b → f (b+1) ≤ f b) :
    ∃ m, n ≤ m ∧ ∀ b, m ≤ b → f (b+1) = f b := by
  suffices ∀ a, ∀ i, n ≤ i → f i ≤ a →
      ∃ m, n ≤ m ∧ ∀ b, m ≤ b → f (b+1) = f b from
    this _ _ (Nat.le_refl _) (Nat.le_refl _)
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro i hi ha
    by_cases h : ∃ j, i ≤ j ∧ f j < a
    · obtain ⟨j,hj,lt⟩ := h
      exact ih _ lt j (by omega) (Nat.le_refl _)
    have fixed (j : Nat) (hj : i ≤ j) : f j = a := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
      have below : f (i+d) ≤ a := by
        clear hj
        induction d with
        | zero => exact ha
        | succ d hd => exact Nat.le_trans (le (i+d) (by omega)) hd
      exact Nat.le_antisymm below (Nat.le_of_not_gt (fun lt => h ⟨_,by omega,lt⟩))
    exact ⟨i,hi,fun b hb => (fixed _ (by omega)).trans (fixed b hb).symm⟩

theorem stride_level {f : Nat → Nat} {n q : Nat}
    (le : ∀ b, n ≤ b → f (b+q) ≤ f b) : Shift f q 0 := by
  have down (b : Nat) (hb : n ≤ b) : block f (b+1) q ≤ block f b q := by
    have := le _ hb
    have := slide f b q
    omega
  obtain ⟨m,hm,eq⟩ := level (f:=fun i => block f i q) down
  refine ⟨m,fun b hb => ?_⟩
  have e : block f (b+1) q = block f b q := eq b hb
  have := slide f b q
  omega

/-!
## The difference that eventually stops changing

Suppose $p\le r$. At index $b$ take the amount by which the
first row exceeds the second, or zero if it is smaller. This is
the natural subtraction $d(b)=f(b)-g(b)$. Then
$d(b+q)\le d(b)$ eventually. The previous lemma gives
equality eventually. The maximum is $g(b)+d(b)$, so it gains
$r$. Equal gains allow infinitely many switches between the rows.
-/

theorem Shift.times {f : Nat → Nat} {q p : Nat} (h : Shift f q p) (r : Nat) :
    Shift f (q*r) (p*r) := by
  obtain ⟨n,u⟩ := h
  refine ⟨n,fun b hb => ?_⟩
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc b,u _ (by omega),ih,Nat.add_assoc]

theorem Shift.max_right {f g : Nat → Nat} {q p r : Nat}
    (a : Shift f q p) (c : Shift g q r) (le : p ≤ r) :
    Shift (fun b => max (f b) (g b)) q r := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := c
  have d (b : Nat) (hb : n+m ≤ b) : f (b+q) - g (b+q) ≤ f b - g b := by
    rw [h b (by omega),k b (by omega)]
    omega
  obtain ⟨i,v⟩ := stride_level (f:=fun b => f b - g b) d
  refine ⟨i+m,fun b hb => ?_⟩
  have e : f (b+q) - g (b+q) = f b - g b + 0 := v b (by omega)
  have := k b (by omega)
  change max (f (b+q)) (g (b+q)) = max (f b) (g b) + r
  omega

theorem Shift.maximum {f g : Nat → Nat} {q p r : Nat}
    (a : Shift f q p) (c : Shift g q r) :
    Shift (fun b => max (f b) (g b)) q (max p r) := by
  by_cases le : p ≤ r
  · rw [Nat.max_eq_right le]
    exact a.max_right c le
  have h : r ≤ p := by omega
  rw [Nat.max_eq_left h]
  simpa only [Nat.max_comm] using c.max_right a h

/-- Even if neither shift is minimal, they give the same average gain. -/
theorem Shift.same_rate {f : Nat → Nat} {q p s r : Nat}
    (a : Shift f q p) (c : Shift f s r) : p*s = r*q := by
  obtain ⟨n,h⟩ := a.times s
  obtain ⟨m,g⟩ := c.times q
  have x := h (n+m) (by omega)
  have y := g (n+m) (by omega)
  rw [Nat.mul_comm s] at y
  omega

/-- A sequence below another one cannot have a larger eventual gain per term. -/
theorem Shift.rate_le {f g : Nat → Nat} {q p s r : Nat}
    (a : Shift f q p) (c : Shift g s r) (le : ∀ b, f b ≤ g b) :
    p*s ≤ r*q := by
  obtain ⟨n,h⟩ := a.times s
  obtain ⟨m,k⟩ := c.times q
  let b := n+m
  have grow (u : Nat → Nat) (d : Nat) (e : ∀ i, b ≤ i → u (i+q*s) = u i + d)
      (i : Nat) : u (b+q*s*i) = u b+d*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc b,e _ (by omega),ih,Nat.add_assoc]
  have ef := grow f (p*s) (fun i hi => h i (by unfold b at hi; omega))
  have eg := grow g (r*q) (fun i hi => by rw [Nat.mul_comm q]; exact k i (by unfold b at hi; omega))
  apply Nat.le_of_not_gt
  intro bad
  let i := g b+1
  have e := le (b+q*s*i)
  rw [ef,eg] at e
  have z := Nat.mul_le_mul_right i (show r*q+1 ≤ p*s by omega)
  rw [Nat.add_mul,Nat.one_mul] at z
  unfold i at *
  omega

end Collatz.Sequences

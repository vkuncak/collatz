import Collatz.ReadyRows

/-!
# The remaining rounding error on an escape

At date $n$ write $A_n$ for the least starting value
(`Multiplier.rowAt`), $B_n$ for the least source among
maximizers (`Multiplier.Preferred`), and $D_n$ for the
rounded estimate (`Multiplier.estimateAt`). On an escape
the first two are fixed after a ready date.

What about $D_n$? Extend a winning path. The added
suffix has multiplier $q$. Its endpoint is at least
$q$ times its input because every addition in the
shortcut map is nonnegative. Its winning multiplier
is multiplied by exactly $q$. Dividing shows that
$D_n$ can only increase. The same finite upper bound
$K(x)$ still applies. A bounded nondecreasing sequence
of integers is eventually constant.

This argument uses a fixed starting row. There is no
uniform upper bound on $K(x)$ over *all* starts.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x v a b K n s t d y : Nat}

def estimateAt (x n : Nat) := profileStart n (walk n x)

theorem Ready.estimate (h : Ready x n) (e : Escapes T x) (d : Nat) :
    estimateAt x n≤estimateAt x (n+d) := by
  unfold estimateAt
  conv => rhs; rw [profileStart]
  rw [Nat.le_div_iff_mul_le (profile_pos' ..),h.score e d,
    Nat.mul_comm, Nat.mul_right_comm]
  calc
    _ ≤ 2^n*walk n x*3^oddCount d (walk n x) :=
      Nat.mul_le_mul_right _ (estimate_start ..)
    _ = 2^n*(3^oddCount d (walk n x)*walk n x) := by ac_rfl
    _ ≤ 2^n*(2^d*walk d (walk n x)) := Nat.mul_le_mul_left _ (TwoSided.backward ..)
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add]; exact congrArg _ (orbit_add ..).symm

theorem down_settles (f : Nat → Nat)
    (h : ∀ i j, i≤j → f j≤f i) :
    ∃ N, ∀ n, N≤n → f n=f N := by
  obtain ⟨N,p⟩ := value_minimum f 0
  exact ⟨N,fun n l => Nat.le_antisymm (h N n l) (p n)⟩

theorem up_settles (f : Nat → Nat) (H : ∀ i, f i≤K)
    (h : ∀ i j, i≤j → f i≤f j) :
    ∃ N, ∀ n, N≤n → f n=f N := by
  obtain ⟨N,p⟩ := down_settles (fun i => K-f i) (fun i j l => Nat.sub_le_sub_left (h i j l) _)
  refine ⟨N,fun n l => ?_⟩
  have := p n l
  have := H n
  have := H N
  omega

theorem stable_estimate (h : Ready x n) (e : Escapes T x) :
    ∃ m, ∀ t, n+m≤t → estimateAt x t=estimateAt x (n+m) := by
  have H (i : Nat) : estimateAt x (n+i)≤fixedCap x := cap_prediction (Nat.le_refl _) rfl
  have u (i j : Nat) (l : i≤j) : estimateAt x (n+i)≤estimateAt x (n+j) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [← Nat.add_assoc]
    exact (h.later (Nat.le_add_right _ _)).estimate e d
  obtain ⟨m,g⟩ := up_settles _ H u
  refine ⟨m,fun t l => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n≤t by omega)
  exact g i (by omega)

/-!
# Even the winning row has positive rounding loss

Write $a,b,D$ for the eventual values. The error
splits as
$$
             D-a=(D-b)+(b-a),\qquad a\le b\le D.
$$
The second summand measures a disagreement between the
two winning rows. The first measures rounding on the
best multiplier. On escape we can strengthen the last
inequality to $b<D$. Otherwise an exact visit from $b$
would give a fixed height limit by
[Chapter 36](results.html#r-exact-height).

This also settles every positive shift of the target by
a multiple of $3^n$. After one such shift the disagreement
between sources disappears. The remaining error is still
$D-b>0$, uniformly in how many multiples we add.
-/

structure Answer (x n a b D : Nat) : Prop where
  row : rowAt x n=a
  win : Preferred n (walk n x) b
  estimate : estimateAt x n=D

def Steady (x a b D : Nat) :=
  ∃ N, ∀ n, N≤n → Answer x n a b D

variable {D : Nat}

theorem Answer.order (p : Answer x n a b D) : a≤b ∧ b≤D := by
  obtain ⟨s,q⟩ := p.win.1
  rw [← p.row,← p.estimate]
  exact ⟨input_le q.1 q.2.1,q.le_start⟩

theorem Answer.errors (p : Answer x n a b D) :
    errorAt x n=D-a ∧ ∀ r, excess n (walk n x+3^n*(r+1))=D-b := by
  rw [← p.row,← p.estimate]
  exact ⟨rfl,fun r => (p.win.progression r).2⟩

theorem AtProfile.if_exact (p : AtProfile n y v s) (w : profileStart n y=v) :
    ExactVisit v s := by
  apply (exact_iff ..).mpr
  have h : profileStart n y<v+1 := by omega
  rw [p.estimate,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))] at h
  rw [p.2.1,Nat.mul_comm (3^_)]
  exact h

theorem steady_escape (e : Escapes T x) : ∃ a b D, Steady x a b D := by
  obtain ⟨n,h⟩ := ready_exists x
  obtain ⟨b,q⟩ := preferred_exists n (walk n x)
  obtain ⟨m,g⟩ := stable_estimate h e
  refine ⟨rowAt x n,b,estimateAt x (n+m),n+m,fun t l => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n≤t by omega)
  exact ⟨h.row i,h.preferred e q i,g _ l⟩

theorem Steady.strict (u : Steady x a b D) (e : Escapes T x) : a≤b ∧ b<D := by
  obtain ⟨N,f⟩ := u
  obtain ⟨m,g⟩ := e (3^b)
  have h := f (m+N) (by omega)
  have t := h.order
  refine ⟨t.1,Nat.lt_of_le_of_ne t.2 ?_⟩
  intro w
  obtain ⟨s,q⟩ := h.win.1
  have l := (q.if_exact (h.estimate.trans w.symm)).height Nat.lt_two_pow_self
  rw [q.2.1] at l
  exact Nat.not_lt_of_ge (Nat.le_of_lt (g _ (by omega))) l

theorem escape_constants (e : Escapes T x) :
    ∃ u v N, 0<v ∧ v≤u ∧ ∀ n, N≤n →
      errorAt x n=u ∧ ∀ r, excess n (walk n x+3^n*(r+1))=v := by
  obtain ⟨a,b,D,h⟩ := steady_escape e
  have := h.strict e
  obtain ⟨N,f⟩ := h
  exact ⟨D-a,D-b,N,by omega,by omega,fun n l => (f n l).errors⟩

end Collatz.Multiplier

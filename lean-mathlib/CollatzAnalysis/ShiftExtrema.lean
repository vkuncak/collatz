module

public import CollatzAnalysis.Reals

/-!
# Propagating a near extremum

Here is a useful fact about functions of a real variable.
Suppose the value of $f(x)$ is asymptotically the weighted
average of $f(x+a)$ and $f(x-b)$, with both weights strictly
positive. On a sequence of arguments tending to infinity
where $f$ approaches its upper limit, **both** neighbours
must approach that same limit. Otherwise one would have
to overshoot to keep up the average.

It is enough to know that $f$ is eventually below any
strictly larger number. There is a symmetric statement
at the lower limit. We can apply the result repeatedly to
any fixed finite combination of the two shifts.
-/

@[expose] public section

namespace CollatzAnalysis.Shifts

open Filter Topology

def Extreme (f : ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ ε : ℝ, 0<ε → ∀ᶠ x in atTop, f x < M+ε) ∨
  (∀ ε : ℝ, 0<ε → ∀ᶠ x in atTop, M-ε < f x)

def Balanced (f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  Tendsto (fun x => f (x+a)+r*f (x-b)-(1+r)*f x) atTop (𝓝 0)

variable {f : ℝ → ℝ} {a b M r : ℝ} {x : ℕ → ℝ}

theorem shift_top {α : Type} {l : Filter α} {x : α → ℝ}
    (h : Tendsto x l atTop) (d : ℝ) : Tendsto (fun i => x i+d) l atTop :=
  tendsto_atTop_add_const_right _ d h

theorem shift_bot {α : Type} {l : Filter α} {x : α → ℝ}
    (h : Tendsto x l atTop) (d : ℝ) : Tendsto (fun i => x i-d) l atTop := by
  simpa only [sub_eq_add_neg] using shift_top h (-d)

theorem Balanced.next (h : Balanced f a b r) (p : 0<r)
    (e : Extreme f M) (u : Tendsto x atTop atTop)
    (v : Tendsto (fun n => f (x n)) atTop (𝓝 M)) :
    Tendsto (fun n => f (x n+a)) atTop (𝓝 M) ∧
    Tendsto (fun n => f (x n-b)) atTop (𝓝 M) := by
  have av : Tendsto (fun n => f (x n+a)+r*f (x n-b)) atTop (𝓝 ((1+r)*M)) := by
    have z := (Tendsto.comp h u).add (v.const_mul (1+r))
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using z
  have joint (ε : ℝ) (pos : 0<ε) :
      ∀ᶠ n in atTop, |f (x n+a)-M| < ε ∧ |f (x n-b)-M| < ε := by
    let δ := min (ε/(2+2*r)) (r*ε/(2+2*r))
    have dp : 0<δ := by unfold δ; positivity
    have hl := (le_div_iff₀ (by positivity : 0<2+2*r)).mp
      (min_le_left (ε/(2+2*r)) (r*ε/(2+2*r)))
    have hr := (le_div_iff₀ (by positivity : 0<2+2*r)).mp
      (min_le_right (ε/(2+2*r)) (r*ε/(2+2*r)))
    change δ*(2+2*r) ≤ ε at hl
    change δ*(2+2*r) ≤ r*ε at hr
    have dlt : δ<ε := by nlinarith
    have near := Metric.tendsto_nhds.mp av δ dp
    have go (A B : ℝ) (l : |A+r*B-(1+r)*M|<δ)
        (t : (A<M+δ ∧ B<M+δ) ∨ (M-δ<A ∧ M-δ<B)) :
        |A-M|<ε ∧ |B-M|<ε := by
      have dr := mul_pos dp p
      have w := abs_lt.mp l
      rcases t with ⟨j,k⟩|⟨j,k⟩
      · have m := mul_lt_mul_of_pos_left k p
        rw [abs_lt,abs_lt]
        refine ⟨⟨by linarith,by linarith⟩,⟨?_,by linarith⟩⟩
        apply lt_of_mul_lt_mul_left _ p.le
        linarith
      have m := mul_lt_mul_of_pos_left k p
      rw [abs_lt,abs_lt]
      refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,?_⟩⟩
      apply lt_of_mul_lt_mul_left _ p.le
      linarith
    rcases e with hi|lo
    · filter_upwards [near,(shift_top u a).eventually (hi δ dp),
        (shift_bot u b).eventually (hi δ dp)] with n h s t
      exact go _ _ (by simpa only [Real.dist_eq] using h) (.inl ⟨s,t⟩)
    filter_upwards [near,(shift_top u a).eventually (lo δ dp),
      (shift_bot u b).eventually (lo δ dp)] with n h s t
    exact go _ _ (by simpa only [Real.dist_eq] using h) (.inr ⟨s,t⟩)
  constructor <;> apply Metric.tendsto_nhds.mpr <;> intro ε ep <;>
    filter_upwards [joint ε ep] with n hn
  · simpa only [Real.dist_eq] using hn.1
  simpa only [Real.dist_eq] using hn.2

/-!
## A comparison of lengths

For a function $F$ let $A(x)=F(x+a)-F(x)$ and
$B(x)=F(x-b)-F(x)$. If $A+rB$ has a limit, then $A$
satisfies the weighted averaging condition. Subtract
the same combination at $x$ from the one at $x+a$.

Along any sequence where $A$ approaches an extreme $M$,
the negative increment $B$ also has a limit, say $K$.
Now take $m$ forward shifts by $a$ and $n$ backward shifts
by $b$. Every fixed intermediate point has the same two
limiting increments. Telescoping gives $mM+nK$.
-/

def jump (F : ℝ → ℝ) (d x : ℝ) := F (x+d)-F x

def drift (F : ℝ → ℝ) (a b r x : ℝ) := jump F a x + r*jump F (-b) x

variable {F : ℝ → ℝ} {L : ℝ}

theorem balanced_jump (hd : Tendsto (drift F a b r) atTop (𝓝 L)) :
    Balanced (jump F a) a b r := by
  have u := (hd.comp (shift_top tendsto_id a)).sub hd
  rw [sub_self] at u
  refine u.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,id,drift,jump,sub_eq_add_neg,
    show x+a+ -b=x+ -b+a by ring]
  ring

theorem jump_negative (hd : Tendsto (drift F a b r) atTop (𝓝 L))
    (p : 0<r) (u : Tendsto x atTop atTop)
    (v : Tendsto (fun n => jump F a (x n)) atTop (𝓝 M)) :
    Tendsto (fun n => jump F (-b) (x n)) atTop (𝓝 ((L-M)/r)) := by
  refine (((hd.comp u).sub v).div_const r).congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,drift,add_sub_cancel_left]
  field_simp

theorem travel (hd : Tendsto (drift F a b r) atTop (𝓝 L))
    (p : 0<r) (e : Extreme (jump F a) M)
    (u : Tendsto x atTop atTop)
    (v : Tendsto (fun k => jump F a (x k)) atTop (𝓝 M)) (m n : ℕ) :
    Tendsto (fun k => jump F (m*a-n*b) (x k)) atTop (𝓝 (m*M+n*((L-M)/r))) ∧
    Tendsto (fun k => jump F a (x k+(m*a-n*b))) atTop (𝓝 M) := by
  have av := balanced_jump hd
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero]
    induction m with
    | zero => simpa [jump] using v
    | succ m ih =>
      push_cast
      rw [add_mul _ _ M,one_mul]
      constructor
      · apply (ih.1.add ih.2).congr'
        filter_upwards with i
        simp only [jump,add_mul,one_mul,← add_assoc]
        ring
      convert (av.next p e (shift_top u (m*a)) ih.2).1 using 1
      simp only [add_mul,one_mul,add_assoc]
  | succ n ih =>
    push_cast
    rw [add_mul _ _ ((L-M)/r),one_mul,← add_assoc]
    have t := shift_top u (m*a-n*b)
    constructor
    · apply (ih.1.add (jump_negative hd p t ih.2)).congr'
      filter_upwards with i
      have a₀ : x i+(m*a-(n+1)*b) = x i+(m*a-n*b)+ -b := by ring
      simp only [jump,a₀]
      ring
    convert (av.next p e t ih.2).2 using 1
    funext i
    congr 1
    ring

theorem match_slopes {C : ℝ} (ap : 0<a) (bp : 0<b)
    (h : ∀ m n : ℕ, |(m:ℝ)*M+n*C| ≤ |(m:ℝ)*a-n*b|) :
    b*M+a*C = 0 := by
  by_contra ne
  have pp := abs_pos.mpr ne
  obtain ⟨m,hm⟩ := exists_nat_gt ((b*b+b*|C|) / |b*M+a*C|)
  replace hm := (div_lt_iff₀ pp).mp hm
  let n := ⌊(m:ℝ)*a/b⌋₊
  have low : (n:ℝ)*b ≤ m*a :=
    (le_div_iff₀ bp).mp (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*a/b))
  have high : (m:ℝ)*a < (n+1:ℝ)*b :=
    (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one _)
  have small : |(m:ℝ)*a-n*b| ≤ b := by
    rw [abs_of_nonneg (sub_nonneg.mpr low)]
    linarith
  apply hm.not_ge
  calc
    _ = |b*((m:ℝ)*M+n*C)+(m*a-n*b)*C| := by
      rw [show b*((m:ℝ)*M+n*C)+(m*a-n*b)*C=m*(b*M+a*C) by ring,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
    _ ≤ |b*((m:ℝ)*M+n*C)|+|(m*a-n*b)*C| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_pos bp]
      exact add_le_add (mul_le_mul_of_nonneg_left ((h m n).trans small) bp.le)
        (mul_le_mul_of_nonneg_right small (abs_nonneg _))

/-- A bound for increments on every interval, in either direction. -/
def UnitSlope (F : ℝ → ℝ) : Prop := ∀ x d, |jump F d x| ≤ |d|

theorem extreme_value (hd : Tendsto (drift F a b r) atTop (𝓝 L))
    (s : UnitSlope F) (p : 0<r) (ap : 0<a) (bp : 0<b)
    (e : Extreme (jump F a) M) (u : Tendsto x atTop atTop)
    (v : Tendsto (fun k => jump F a (x k)) atTop (𝓝 M)) :
    (a-r*b)*M = a*L := by
  have h := match_slopes (M:=M) (C:=(L-M)/r) ap bp fun m n =>
    le_of_tendsto' (travel hd p e u v m n).1.abs (fun k => s _ _)
  field_simp at h
  linarith only [h]

/-!
## The unique possible limit

The preceding argument used both weights and the two
lengths. We only require a nonzero difference $a-rb$ to
determine the limiting increment from the limiting drift.
Irrationality of the two lengths will enter later, when we
want to recover a point value from short intervals.
-/

theorem jump_limit (hd : Tendsto (drift F a b r) atTop (𝓝 L))
    (s : UnitSlope F) (p : 0<r) (ap : 0<a) (bp : 0<b) (d : a-r*b≠0) :
    Tendsto (jump F a) atTop (𝓝 (a*(L/(a-r*b)))) := by
  have lo : IsBoundedUnder (· ≥ ·) atTop (jump F a) :=
    isBoundedUnder_of_eventually_ge (a:= -|a|) (Eventually.of_forall fun x =>
      (abs_le.mp (s x a)).1)
  have hi : IsBoundedUnder (· ≤ ·) atTop (jump F a) :=
    isBoundedUnder_of_eventually_le (a:=|a|) (Eventually.of_forall fun x =>
      (abs_le.mp (s x a)).2)
  have iden (M : ℝ) (e : Extreme (jump F a) M)
      (ex : ∃ v : ℕ → ℝ, Tendsto (jump F a ∘ v) atTop (𝓝 M) ∧ Tendsto v atTop atTop) :
      M = a*(L/(a-r*b)) := by
    obtain ⟨v,t,u⟩ := ex
    rw [← mul_div_assoc,eq_div_iff d,mul_comm M]
    exact extreme_value hd s p ap bp e u t
  apply tendsto_of_liminf_eq_limsup _ _ hi lo
  · apply iden _ (.inr fun ε ep => eventually_lt_of_lt_liminf
      (sub_lt_self _ ep) lo)
    exact exists_seq_tendsto_liminf hi.isCoboundedUnder_ge lo
  apply iden _ (.inl fun ε ep => eventually_lt_of_limsup_lt
    (lt_add_of_pos_right _ ep) hi)
  exact exists_seq_tendsto_limsup lo.isCoboundedUnder_le hi

theorem reverse_limit (hd : Tendsto (drift F a b r) atTop (𝓝 L))
    (s : UnitSlope F) (p : 0<r) (ap : 0<a) (bp : 0<b) (d : a-r*b≠0) :
    Tendsto (jump F (-b)) atTop (𝓝 (-b*(L/(a-r*b)))) := by
  have j := jump_limit hd s p ap bp d
  have t := (hd.sub j).div_const r
  have e : (L-a*(L/(a-r*b)))/r = -b*(L/(a-r*b)) := by field_simp; ring
  rw [e] at t
  refine t.congr' (Eventually.of_forall fun i => ?_)
  simp only [drift,add_sub_cancel_left]
  field_simp

end CollatzAnalysis.Shifts

import Collatz.InducedBound

/-!
# Two successive canonical records

Can we minimize a source by going backwards greedily? For any positive output
that actually occurs after two record steps, applying the inverse
(`Record.first`) twice gives the least two-step source
(`Record.double_least`).

The third step can fail. In record time $59\to50\to75\to36$ is a valid path.
Going backwards by least predecessors from 36 gives 24, then 16, then no
predecessor (`Record.triple_counterexample`). The last two edges chosen
greedily admit no extension, although another three-edge path exists.
-/

namespace Collatz.Record

private def Marker (x b : Nat) : Prop :=
  ∃ i, i ≤ b ∧ excess i x = -1 ∧ walk i x % 9 = 8 ∧
    ∀ j, i ≤ j → j ≤ b → excess j x < 0

private theorem track {x b : Nat} (hx : x%9 = 8) (lt : b < gap x) :
    (excess b x = 0 → walk b x%3 = 2) ∧
    (((excess b x = -1 → walk b x%3 = 1) ∧ (excess b x = -2 → walk b x%3 = 2)) ∨
      Marker x b) := by
  induction b with
  | zero =>
    change ((0 : Int) = 0 → x%3 = 2) ∧
      ((((0 : Int) = -1 → x%3 = 1) ∧ ((0 : Int) = -2 → x%3 = 2)) ∨ Marker x 0)
    exact ⟨by omega, .inl ⟨by omega,by omega⟩⟩
  | succ b ih =>
    have prev := (initial hx (i := b) (by omega)).2
    have cur := (initial hx lt).2
    have e := excess_succ b x
    have v : walk (b+1) x = T (walk b x) := orbit_succ T _ _
    obtain ⟨base,alt⟩ := ih (by omega)
    constructor
    · intro h
      rw [v,T]; split <;> omega
    by_cases h : excess (b+1) x = 0
    · exact .inl ⟨by omega,by omega⟩
    rcases alt with ⟨one,two⟩ | ⟨i,le,a,r,neg⟩
    · by_cases new : excess (b+1) x = -1 ∧ walk b x%2 = 1
      · right
        refine ⟨b+1,Nat.le_refl _,new.1,?_,?_⟩
        · rw [v,T]; split <;> omega
        · intro j jl ju; rw [show j = b+1 by omega]; omega
      · left
        constructor <;> intro h' <;> rw [v,T] <;> split <;> omega
    · right
      refine ⟨i,by omega,a,r,?_⟩
      intro j jl ju
      by_cases eq : j = b+1
      · rw [eq]; omega
      exact neg j jl (by omega)

private theorem marker_before {x t : Nat} (hx : x%9 = 8) (pos : 0 < t)
    (lt : t < gap x) (bal : excess t x = 0) (fin : walk t x%9 = 8) :
    ∃ i, i < t ∧ excess i x = -1 ∧ walk i x%9 = 8 ∧
      ∀ j, i ≤ j → j < t → excess j x < 0 := by
  cases t with
  | zero => omega
  | succ b =>
    rcases (track hx (b := b) (by omega)).2 with ⟨one,_⟩ | ⟨i,le,a,r,neg⟩
    · have prev := (initial hx (i := b) (by omega)).2
      have e := excess_succ b x
      rw [show walk (b+1) x = T (walk b x) from orbit_succ T _ _,T] at fin
      split at fin <;> omega
    exact ⟨i,by omega,a,r,fun j jl ju => neg j jl (by omega)⟩

private theorem next_record {x i t : Nat} (lt : t < gap x) (bal : excess t x = 0)
    (le : i < t) (deficit : excess i x = -1) (marker : walk i x%9 = 8)
    (neg : ∀ j, i ≤ j → j < t → excess j x < 0) :
    landing (walk i x) = walk t x := by
  have b : excess (t-i) (walk i x) = 1 := by
    have e := excess_add i (t-i) x
    rw [Nat.add_sub_of_le (by omega)] at e
    omega
  have top : gap (walk i x) ≤ t-i := gap_le (.inr b)
  suffices eq : i + gap (walk i x) = t by
    rw [← eq,landing,show walk (i+gap (walk i x)) x = walk (gap (walk i x)) (walk i x)
      from orbit_add T _ _ _]
  apply Nat.le_antisymm (by omega)
  apply Nat.le_of_not_gt
  intro bad
  rcases hit marker with endpt | recd
  · have stop : walk (i+gap (walk i x)) x = 1 := by
      rw [show walk (i+gap (walk i x)) x = walk (gap (walk i x)) (walk i x)
        from orbit_add T _ _ _]
      exact endpt
    have := gap_le (.inl stop)
    omega
  · have h := neg (i+gap (walk i x)) (by omega) (by omega)
    rw [excess_add] at h
    omega

private theorem pair_ratio {k : Nat} (h : 2 ≤ k) :
    8 * 6^(2*k+1) ≤ 3 * (4^k * 11^(k+1)) := by
  induction h with
  | refl => decide
  | @step k _ ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,Nat.pow_add,Nat.pow_succ 4 k,
      Nat.pow_succ 11 (k+1),Nat.mul_mul_mul_comm (4^k)]
    omega

/-- A segment between section points with one extra even step. -/
theorem deficit_bound {x t m n : Nat} (start : x+1 = 9*n)
    (finish : walk t x+1 = 9*m) (balance : excess t x = -1) :
    8*m ≤ 3*n+1 := by
  unfold excess at balance
  obtain ⟨k,rfl,num⟩ : ∃ k, t = 2*k+1 ∧ oddCount t x = k :=
    ⟨oddCount t x,by omega,rfl⟩
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | long
  · change T x + 1 = _ at finish
    have even : x%2 = 0 := by simpa [oddCount] using num
    rw [T,ite_eq_left even] at finish; omega
  · have b := affine_bound x (2*1+1)
    rw [num] at b
    change 8 * (walk (2*1+1) x+1) ≤ 3 * (x+4) at b
    omega
  · have b := unit_bound (x := x) (t := 2*k+1) (by omega) (by omega)
    rw [num,show 2*k+1-k = k+1 by omega] at b
    have pos : 0 < 4^k*11^(k+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have d : 8*(walk (2*k+1) x+1) ≤ 3*(x+1) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      calc
        _ = 8 * (4^k * 11^(k+1) * (walk (2*k+1) x+1)) := by ac_rfl
        _ ≤ 8 * (6^(2*k+1) * (x+1)) := Nat.mul_le_mul_left _ b
        _ = 8 * 6^(2*k+1) * (x+1) := by rw [Nat.mul_assoc]
        _ ≤ 3 * (4^k * 11^(k+1)) * (x+1) := Nat.mul_le_mul_right _ (pair_ratio long)
        _ = _ := by ac_rfl
    omega

/-- A proper nonterminal projection has its own predecessor, on the
same shortcut trajectory at balance minus one. -/
theorem core_predecessor {n : Nat} (h : 0 < step n) (lt : core n < n) :
    0 < first (core n) ∧ step (first (core n)) = core n ∧
    8*first (core n) ≤ 3*n+1 ∧
    ∃ i, excess i (Nine.point n) = -1 ∧ walk i (Nine.point n) = Nine.point (first (core n)) := by
  have hn := Nine.point_eq (n := n) (by omega)
  have hx : Nine.point n%9 = 8 := by omega
  have hc : 0 < core n := (least h rfl).1
  have endpt := Nine.point_eq hc
  obtain ⟨k,s,u,t,p,_,b,o,z,clock,bal,v⟩ := canonical_suffix h
  have he : Edge k (step n) :=
    ⟨s,u,by omega,o,by rw [← z]; exact (canonical b o).2⟩
  have ek : core n = k := he.recover
  rw [← ek] at v
  have pos : 0 < t := by
    by_cases ht : t = 0
    · rw [ht,show walk 0 (Nine.point n) = Nine.point n from rfl] at v
      omega
    omega
  obtain ⟨i,le,a,r,neg⟩ := marker_before hx pos (by omega) bal (by rw [v]; omega)
  let j := Nine.index (walk i (Nine.point n))
  have here : Nine.point j = walk i (Nine.point n) := Nine.point_index (.inr r)
  have hj : 0 < j := by unfold j Nine.index; omega
  have hj' := Nine.point_eq hj
  have bound : 8*j ≤ 3*n+1 := deficit_bound hn (by rw [← here]; exact hj') a
  have sj : step j = core n := by
    rw [step,here,next_record (by omega) bal le a r neg,v]
    exact Nine.index_point _
  obtain ⟨hp,small,same⟩ := least hc sj
  refine ⟨hp,same,by omega,?_⟩
  obtain ⟨l,eb,ev⟩ := core_suffix (n := j) (by omega)
  refine ⟨i+l,?_,?_⟩
  · rw [excess_add,← here,eb,a]; rfl
  · rw [show walk (i+l) (Nine.point n) = walk l (walk i (Nine.point n))
      from orbit_add T _ _ _, ← here,ev,core,sj]

/-- Project to the least predecessor of the next two records. -/
def doubleCore (n : Nat) := first (core (step n))

/-- Advance one record and project to a pair of canonical inputs. -/
def doubleStep (n : Nat) := doubleCore (step n)

theorem doubleCore_zero : doubleCore 0 = 0 := by rw [doubleCore,step_zero,core_zero,first_zero]
theorem doubleStep_zero : doubleStep 0 = 0 := by rw [doubleStep,step_zero,doubleCore_zero]

theorem step_doubleCore (n : Nat) : step (doubleCore n) = core (step n) := by
  by_cases e : core (step n) = step n
  · rw [doubleCore,e]; exact step_core n
  by_cases z : step (step n) = 0
  · rw [doubleCore,core,z,first_zero,first_zero,step_zero]
  exact (core_predecessor (Nat.pos_of_ne_zero z)
    (Nat.lt_of_le_of_ne (core_le _) e)).2.1

theorem doubleCore_reset {n : Nat} (lt : core (step n) < step n) :
    8*doubleCore n ≤ 3*step n+1 := by
  by_cases z : step (step n) = 0
  · rw [doubleCore,core,z,first_zero,first_zero]; omega
  exact (core_predecessor (Nat.pos_of_ne_zero z) lt).2.2.1

theorem doubleCore_le (n : Nat) : doubleCore n ≤ core n := by
  by_cases e : core (step n) = step n
  · rw [doubleCore,e]; exact Nat.le_refl _
  have b := doubleCore_reset (Nat.lt_of_le_of_ne (core_le _) e)
  have u := step_upper (core n)
  rw [step_core] at u
  omega

theorem doubleCore_iff (n : Nat) :
    doubleCore n = n ↔ core n = n ∧ core (step n) = step n := by
  constructor
  · intro e
    have b := doubleCore_le n
    have a := core_le n
    exact ⟨by omega, by rw [← step_doubleCore,e]⟩
  · rintro ⟨a,b⟩; rw [doubleCore,b]; exact a

theorem doubleCore_idem (n : Nat) : doubleCore (doubleCore n) = doubleCore n := by
  rw [doubleCore,step_doubleCore,core_idem]; rfl

theorem doubleCore_bound {n : Nat} (lt : doubleCore n < n) :
    16*doubleCore n ≤ 9*n+3 := by
  rcases Nat.lt_or_eq_of_le (core_le (step n)) with h | h
  · have := doubleCore_reset h; have := step_upper n; omega
  · unfold doubleCore at lt ⊢
    rw [h] at lt ⊢
    exact (core_bound lt).1

theorem doubleCore_path {n : Nat} (h : 0 < step (step n)) :
    ∃ t, excess t (Nine.point n) = 0 ∧
      walk t (Nine.point n) = Nine.point (doubleCore n) := by
  have hn : 0 < step n := Nat.pos_of_ne_zero (fun e => by rw [e,step_zero] at h; omega)
  rcases Nat.lt_or_eq_of_le (core_le (step n)) with lt | e
  · obtain ⟨i,deficit,place⟩ := (core_predecessor h lt).2.2.2
    have start : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,step_zero] at hn; omega)
    have a := Nine.point_eq start
    have b := Nine.point_eq hn
    have recd := (spec (x := Nine.point n) (by omega)).2.2.1
      (by rw [← point_step]; omega)
    have seen : walk (gap (Nine.point n)) (Nine.point n) = Nine.point (step n) :=
      (point_step n).symm
    refine ⟨gap (Nine.point n)+i,?_,?_⟩
    · rw [excess_add,seen,deficit,recd]; rfl
    · rw [show walk (gap (Nine.point n)+i) (Nine.point n) =
        walk i (walk (gap (Nine.point n)) (Nine.point n)) from orbit_add T _ _ _,seen,place]
      rfl
  · rw [doubleCore,e]; exact core_suffix hn

theorem double_least {m n : Nat} (p : 0 < m) (h : step (step n) = m) :
    0 < first (first m) ∧ first (first m) ≤ n ∧ step (step (first (first m))) = m := by
  have a : step (step (doubleCore n)) = m := by rw [step_doubleCore,step_core,h]
  have b := Nat.le_trans (doubleCore_le n) (core_le n)
  have c : 0 < doubleCore n :=
    Nat.pos_of_ne_zero (fun e => by rw [e,step_zero,step_zero] at a; omega)
  subst m
  exact ⟨c,b,a⟩

theorem double_image_iff {m : Nat} (hm : 0 < m) :
    (∃ n, step (step n) = m) ↔ 0 < first (first m) := by
  constructor
  · rintro ⟨n,h⟩; exact (double_least hm h).1
  · intro h
    have b : 0 < first m := Nat.pos_of_ne_zero (fun e => by rw [e,first_zero] at h; omega)
    exact ⟨_,by rw [(first_spec h).realize,(first_spec b).realize]⟩

theorem double_project (t n : Nat) :
    orbit doubleStep t (doubleCore n) = doubleCore (orbit step t n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit_succ,ih,doubleStep,step_doubleCore,orbit_succ,doubleCore,step_core]
    rfl

theorem double_project_pos (n : Nat) {t : Nat} (ht : 0 < t) :
    orbit doubleStep t n = doubleCore (orbit step t n) := by
  cases t with
  | zero => omega
  | succ t => exact double_project t (step n)

theorem double_reaches_iff (n : Nat) :
    Reaches doubleStep n 0 ↔ Reaches step n 0 := by
  constructor
  · rintro ⟨t,h⟩
    by_cases z : t = 0
    · exact ⟨0,by subst t; exact h⟩
    rw [double_project_pos n (by omega)] at h
    exact ⟨t+2,by rw [orbit_succ,orbit_succ,← step_core (step _),← step_doubleCore,h,
      step_zero,step_zero]⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1,by rw [double_project_pos n (by omega),orbit_succ,h,step_zero,doubleCore_zero]⟩

theorem double_conjecture_iff :
    (∀ n, doubleCore n = n → Reaches doubleStep n 0) ↔ CollatzConjecture := by
  rw [← step_conjecture_iff]
  constructor
  · intro h n
    apply (double_reaches_iff n).mp
    obtain ⟨t,e⟩ := h (doubleCore (step n)) (doubleCore_idem _)
    exact ⟨t+1,e⟩
  · exact fun h n _ => (double_reaches_iff n).mpr (h n)

theorem doubleStep_reset {n : Nat} (fix : doubleCore n = n) (lt : doubleStep n < step n) :
    32*doubleStep n ≤ 27*n+4 ∧ 13*doubleStep n ≤ 11*n ∧
      (13*doubleStep n = 11*n ↔ n = 52) := by
  have next := ((doubleCore_iff n).mp fix).2
  have skip : core (step (step n)) < step (step n) := by
    rcases Nat.lt_or_eq_of_le (core_le (step (step n))) with p | p
    · exact p
    rw [doubleStep,doubleCore,p] at lt
    change core (step n) < step n at lt
    omega
  have a : 8*doubleStep n ≤ 3*step (step n)+1 := doubleCore_reset skip
  have b := step_upper (step n)
  have c := step_upper n
  have bad : n = 20 → doubleStep n = 0 := by rintro rfl; decide +kernel
  have good : n = 52 → doubleStep n = 44 := by rintro rfl; decide +kernel
  have pos : 0 < n := by omega
  have sharp : 11*n ≤ 13*doubleStep n → n = 52 := by
    intro h
    have e1 : 2*step n = 3*n := by omega
    have e2 : 2*step (step n) = 3*step n := by omega
    have e : 4*step (step n) = 9*n := by omega
    let t := n/4
    have t4 : n = 4*t := by unfold t; omega
    have eq : 8*doubleStep n = 27*t+1 := by omega
    have d : t = 5 ∨ t = 13 := by omega
    omega
  omega

theorem doubleStep_contraction {n : Nat} (hn : 0 < n) (fix : doubleCore n = n)
    (le : doubleStep n ≤ n) :
    32*doubleStep n ≤ 27*n+7 ∧ 27*doubleStep n ≤ 23*n ∧
      (27*doubleStep n = 23*n ↔ n = 27) := by
  have eq : n = 27 → doubleStep n = 23 := by rintro rfl; decide +kernel
  obtain ⟨a,b⟩ := (doubleCore_iff n).mp fix
  have u : induced n = step n := b
  have c : doubleStep n ≤ step n := Nat.le_trans (doubleCore_le _) (core_le _)
  rcases Nat.lt_or_eq_of_le c with lt | same
  · have e := doubleStep_reset fix lt
    omega
  · have e := canonical_contraction a (by omega)
    have t := canonical_ratio_iff hn a
    have bad : n = 14 → induced n ≠ step n := by rintro rfl; decide +kernel
    omega

/-- A third iteration of the least-predecessor formula fails. -/
theorem triple_counterexample :
    step 59 = 50 ∧ step 50 = 75 ∧ step 75 = 36 ∧
    first 36 = 24 ∧ first 24 = 16 ∧ first 16 = 0 := by
  decide +kernel

end Collatz.Record

import CollatzAnalysis.Positive
import CollatzAnalysis.Visits

/-!
# Sparse positive expansions of the initial integer

Given a representation of 2^a (x+1), apply the trajectory to it
using the shared expansion operations. The main example uses a = 0
and a distinguished term 1 followed by any positive expansion of x.
The choice a = 2 is natural after a large landing with 4x+1 close
to a pure power of three.
-/

namespace CollatzAnalysis

open Collatz Collatz.VisitPieces

theorem expansion_budget (st : SubspaceHeight) (d r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ {e : Expansion} {t y : ℕ}, e.valid → e.terms.length ≤ d →
      e.val = 2^t * (y+1) → K < y+1 →
      r*t ≤ r*e.cost + (t + (y+1).log2 + 1) := by
  obtain ⟨K,b⟩ := sum_budget st d r pr
  refine ⟨K,?_⟩
  intro e t y p len eq large
  have low : K < e.val := by
    rw [eq]
    exact large.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hi : e.val ≤ 2^(t+(y+1).log2+1) := by
    rw [eq,add_assoc,pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_log2_self.le
  have div : 2^t ∣ e.val := ⟨_,eq⟩
  exact b e.u e.h e.bits _ t e.terms len p.1 p.2.1 p.2.2 low hi div

theorem joined_equation {x y a : ℕ} {w : List Piece} {e : Expansion}
    (ch : Chain x y w) (src : e.val = 2^a*(x+1)) :
    (e.join (rises w) a (columns w)).val = 2^(a + duration w)*(y+1) := by
  rw [Expansion.join_val,src,pow_add,mul_assoc (2^a) (2^duration w),telescope ch]
  unfold offset
  ring

/-- An integer bound for the steps from residue 26 back to itself.
The shift a is arbitrary. There is no cutoff on the starting value
or time, only on the endpoint. -/
theorem sparse_chain (st : SubspaceHeight) (d m r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ {x y a : ℕ} {w : List Piece} {e : Expansion},
      Chain x y w → w.length ≤ d → e.valid → e.terms.length ≤ m →
      e.val = 2^a*(x+1) → K < y+1 →
      r*(a+climbs w) ≤ r*(e.cost+9*d) + (a + duration w + (y+1).log2 + 1) := by
  obtain ⟨K,b⟩ := expansion_budget st (m+d) r pr
  refine ⟨K,?_⟩
  intro x y a w e ch len p size src high
  have count := (column_count w).trans len
  have spent := b (Expansion.join_valid p (rises w) a (column_valid ch))
    (by rw [Expansion.join_length]; omega) (joined_equation ch src) high
  have saved := column_cost ch
  have total : cost w + climbs w ≤ duration w + 9*d := by omega
  rw [Expansion.join_cost] at spent
  change r*(a+duration w) ≤ r*(e.cost + cost w) + _ at spent
  have z := Nat.mul_le_mul_left r total
  rw [Nat.mul_add,Nat.mul_add] at z spent ⊢
  omega

theorem sparse_visits_int (st : SubspaceHeight) (J m r : ℕ) (pr : 0 < r) :
    ∃ K : ℕ, ∀ {x t a : ℕ} {e : Expansion},
      arrivals t x ≤ J → e.valid → e.terms.length ≤ m →
      e.val = 2^a*(x+1) → K < walk t x+1 →
      r*(a+selfSteps t x) ≤ r*(e.cost+9*(4*J+4)) +
        (a + t + (walk t x+1).log2 + 1) := by
  obtain ⟨K,b⟩ := sparse_chain st (4*J+4) m r pr
  refine ⟨K,?_⟩
  intro x t a e vis p size src high
  obtain ⟨w,ch,len,time,_,steps⟩ := bounded vis
  have h := b ch len p size src high
  rwa [steps,time] at h

/-- The logarithmic gain from the actual number of self steps. -/
theorem gain_self (J : ℕ) :
    ∃ B : ℕ, ∀ {x t : ℕ}, arrivals t x ≤ J → B < walk t x+1 →
      lg (walk t x+1) + (1-kappa/2)*((t:ℝ)-selfSteps t x) ≤
        lg (x+1) + (kappa-1)*selfSteps t x + allowance J := by
  let d := 4*J+4
  refine ⟨cutoff d ((0+2)*(d+1)),?_⟩
  intro x t vis high
  obtain ⟨w,ch,len,time,odds,steps⟩ := bounded vis
  have hd := (dominates (K:=0) ch len high).2
  have prod : 2^t*(walk t x+1) ≤ 2*((x+1)*3^oddCount t x) := by
    have id := telescope ch
    rw [time] at id
    rw [← odds,id]
    omega
  have grade := ch.counts.2.2
  rw [steps,time,odds] at grade
  have size : (2:ℝ)*oddCount t x ≤ t + (selfSteps t x:ℝ) + 3*d := by
    exact_mod_cast (show 2*oddCount t x ≤ t + selfSteps t x + 3*d by unfold d; omega)
  have endlog := lg_le (by positivity) prod
  rw [lg_mul (by positivity) (by positivity),lg_pow,
      lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity),
      lg_pow,lg_two,mul_one] at endlog
  change (t:ℝ) + lg (walk t x+1) ≤ 1 + (lg (x+1) + oddCount t x*kappa) at endlog
  obtain ⟨lo,hi⟩ := kappa_bounds
  change _ ≤ lg (x+1) + (kappa-1)*selfSteps t x + (1+9*(d:ℝ))
  linarith only [endlog,mul_le_mul_of_nonneg_left size (show 0 ≤ kappa by linarith),
    mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) d),Nat.cast_nonneg (α:=ℝ) d]

private theorem sparse_arithmetic {D X Z P A a c r ε : ℝ}
    (x0 : 0 ≤ X) (a0 : 0 ≤ a) (d : 1 ≤ D) (ep : 0 < ε) (hi : 72 ≤ r) (fine : 72 ≤ ε*r)
    (time : P+A ≤ 32*(X+D)) (other : 0 ≤ P)
    (gain : Z+(1-kappa/2)*P ≤ X+(kappa-1)*A+D)
    (paid : r*(a+A) ≤ r*(c+D-1)+(a + (P+A) + Z + 1)) :
    A + (1-ε)*a ≤ c + ε*X + 2*D ∧
    Z+(1-kappa/2)*P+(kappa-1)*((1-ε)*a) ≤ (1+ε)*X+(kappa-1)*c+3*D := by
  obtain ⟨lo,up⟩ := kappa_bounds
  have size : Z ≤ 33*(X+D) := by
    have h := mul_le_mul_of_nonneg_left (show A ≤ 32*(X+D) by linarith) (sub_nonneg.mpr lo)
    have s := mul_le_mul_of_nonneg_right up (show 0 ≤ X+D by linarith)
    have t := mul_nonneg (show 0 ≤ 1-kappa/2 by linarith) other
    linarith only [gain,h,s,t,x0,d]
  have bound : A+(1-ε)*a ≤ c + ε*X + 2*D := by
    apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
    linarith only [time,size,paid,hi,mul_le_mul_of_nonneg_right fine x0,
      mul_le_mul_of_nonneg_right fine a0,
      mul_le_mul_of_nonneg_right hi (show 0 ≤ D by linarith),a0,x0,d]
  refine ⟨bound,?_⟩
  linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr lo),gain,
    mul_le_mul_of_nonneg_right up (show 0 ≤ ε*X+2*D by nlinarith),mul_nonneg ep.le x0,d]

/-- The start and the binary shift are unrestricted. Only the
numbers of visits and summands, and the precision, are fixed. -/
theorem sparse_estimate (st : SubspaceHeight) (J m : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℕ, ∀ {x t a : ℕ} {e : Expansion},
      arrivals t x ≤ J → e.valid → e.terms.length ≤ m →
      e.val = 2^a*(x+1) → B < walk t x+1 →
      (selfSteps t x:ℝ) + (1-ε)*a ≤ e.cost + ε*lg (x+1) + 2*allowance J ∧
      lg (walk t x+1) + (1-kappa/2)*((t:ℝ)-selfSteps t x) +
        (kappa-1)*((1-ε)*a) ≤ (1+ε)*lg (x+1) + (kappa-1)*e.cost + 3*allowance J := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 72 (72/ε))
  have coarse : (72:ℝ) ≤ r := (le_max_left _ _).trans hr.le
  have fine : (72:ℝ) ≤ ε*r := by
    rw [mul_comm]
    exact (div_le_iff₀ ep).mp ((le_max_right _ _).trans hr.le)
  obtain ⟨K,b⟩ := sparse_visits_int st J m r (by exact_mod_cast (show (0:ℝ) < r by linarith))
  obtain ⟨B,refined⟩ := visits_refined st.atTwo J (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,endpt⟩ := gain_self J
  refine ⟨max K (max B C),?_⟩
  intro x t a e vis p count src high
  have time := (refined vis ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt high))).1
  have gain := endpt vis ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt high))
  have paid := b vis p count src ((le_max_left _ _).trans_lt high)
  obtain ⟨w,ch,_,dur,_,steps⟩ := bounded vis
  have h := ch.counts.1
  rw [dur,steps] at h
  have h0 : 0 ≤ (t:ℝ) - selfSteps t x := sub_nonneg.mpr (by exact_mod_cast h)
  have d : 1 ≤ allowance J := by unfold allowance; simp; positivity
  apply sparse_arithmetic (r:=(r:ℝ)) (lg_nonneg (Nat.succ_pos _)) (by positivity) d ep
    coarse fine (by rwa [sub_add_cancel]) h0 gain
  have re : (r:ℝ)*(a+(selfSteps t x:ℝ)) ≤ r*(e.cost + (9:ℝ)*(↑(4*J+4 : ℕ) : ℝ))
      + (a + (t:ℝ) + ((walk t x+1).log2:ℝ) + 1) := by exact_mod_cast paid
  unfold allowance
  linarith only [re,lg_floor (Nat.succ_pos (walk t x))]

/-- A single upper bound at every stopping time and for every
positive representation, with no restriction on the shift. -/
theorem sparse_log (st : SubspaceHeight) (J m : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {x t a : ℕ} {e : Expansion}, N ≤ x →
      arrivals t x ≤ J → e.valid → e.terms.length ≤ m → e.val = 2^a*(x+1) →
      lg (walk t x) ≤ (1+ε)*lg x + (kappa-1)*e.cost := by
  let δ := min (ε/2) 1
  have dp : 0 < δ := lt_min (by positivity) one_pos
  obtain ⟨B,main⟩ := sparse_estimate st J m dp
  obtain ⟨N,pos,small⟩ := absorb_constant (1+δ+3*allowance J) dp
  refine ⟨max B N,pos.trans_le (le_max_right _ _),?_⟩
  intro x t a e large vis p len src
  have big := (le_max_right _ _).trans large
  have xp := pos.trans_le big
  have zp := walk_pos xp t
  have k0 := sub_nonneg.mpr kappa_bounds.1
  have x0 := lg_nonneg xp
  by_cases high : B < walk t x + 1
  · have bound := (main vis p len src high).2
    have price := (penalties t x).2
    have free := mul_nonneg k0 (mul_nonneg (sub_nonneg.mpr (min_le_right (ε/2) (1:ℝ)))
      (Nat.cast_nonneg (α:=ℝ) a))
    have shift := mul_le_mul_of_nonneg_left (lg_shift xp) (show 0 ≤ 1+δ by linarith)
    have err := mul_le_mul_of_nonneg_right (show δ ≤ ε/2 from min_le_left _ _) x0
    linarith only [bound,price,free,lg_le zp (Nat.le_succ _),small x big,shift,err]
  · have le := lg_le zp (show walk t x ≤ x by omega)
    linarith only [le,mul_nonneg ep.le x0,mul_nonneg k0 (Nat.cast_nonneg (α:=ℝ) e.cost)]

/-- In particular a bounded number of free summands in the start
itself gives exponent one at all bounded-visit stopping times. -/
theorem sparse_start (st : SubspaceHeight) (J m : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {x t : ℕ} {w : List Column}, N ≤ x →
      arrivals t x ≤ J → (∀ a ∈ w, a.valid) → w.length ≤ m →
      (w.map Column.val).sum = x → (w.map Column.cost).sum = 0 →
      (walk t x:ℝ) ≤ (x:ℝ)^(1+ε) := by
  obtain ⟨N,pos,main⟩ := sparse_log st J m ep
  refine ⟨N,pos,?_⟩
  intro x t w large vis p len src cost
  have h := main (a:=0) large vis (Expansion.shift_valid p) len
    (by rw [Expansion.shift_val,src,pow_zero,one_mul])
  rw [Expansion.shift_cost,cost,Nat.cast_zero,mul_zero,add_zero] at h
  have xp := pos.trans_le large
  exact (lg_power_iff xp (walk_pos xp _) _).mp h

theorem two_power_plus_one (st : SubspaceHeight) (J : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ t : ℕ, arrivals t (2^k+1) ≤ J →
      (walk t (2^k+1):ℝ) ≤ ((2^k+1:ℕ):ℝ)^(1+ε) := by
  obtain ⟨N,_,h⟩ := sparse_start st J 2 ep
  refine ⟨N,?_⟩
  intro k large t vis
  have le : k < 2^k := Nat.lt_two_pow_self
  apply h (w:=[⟨k,0,1,0⟩,⟨0,0,1,0⟩]) (by omega) vis
  · simp [Column.valid]
  · exact Nat.le_refl _
  · simp [Column.val]
  · rfl

/-- A small cofactor after a landing controls every walk with a
bounded number of subsequent arrivals. There is no bound on h. -/
theorem after_landing_log (st : SubspaceHeight) (J : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {x t u h : ℕ}, N ≤ x → arrivals t x ≤ J →
      4*x+1 = 3^h*u → lg (walk t x) ≤ (1+ε)*lg x + (kappa-1)*lg u := by
  have half : 0 < ε/2 := by linarith
  obtain ⟨N,pos,main⟩ := sparse_log st J 1 half
  obtain ⟨B,_,small⟩ := absorb_constant (kappa-1) half
  refine ⟨max N B,pos.trans_le (le_max_left _ _),?_⟩
  intro x t u h large vis eq
  have p : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  let e : Expansion := ⟨1,1,0,[⟨0,h,u,u.log2+1⟩]⟩
  have ok : e.valid := by
    refine ⟨Nat.zero_lt_one,Nat.le_refl 1,?_⟩
    intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨p,Nat.lt_log2_self.le⟩
  have id : e.val = 2^2*(x+1) := by
    simp only [e,Expansion.val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Column.val,pow_zero,pow_one,one_mul,add_zero]
    omega
  have bound := main ((le_max_left _ _).trans large) vis ok (Nat.le_refl _) id
  have cost : e.cost=u.log2+1 := by simp [e,Expansion.cost]
  rw [cost,Nat.cast_add,Nat.cast_one] at bound
  linarith only [bound,small x ((le_max_right _ _).trans large),
    mul_le_mul_of_nonneg_left (lg_floor p) (sub_nonneg.mpr kappa_bounds.1)]

theorem after_pure_power (st : SubspaceHeight) (J : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {x t h : ℕ}, N ≤ x → arrivals t x ≤ J →
      4*x+1 = 3^h → (walk t x:ℝ) ≤ (x:ℝ)^(1+ε) := by
  obtain ⟨N,pos,main⟩ := after_landing_log st J ep
  refine ⟨N,pos,?_⟩
  intro x t h large vis eq
  have b := main (u:=1) (h:=h) large vis (by rwa [mul_one])
  rw [show lg 1 = 0 by simp [lg],mul_zero,add_zero] at b
  have xp := pos.trans_le large
  exact (lg_power_iff xp (walk_pos xp _) _).mp b

end CollatzAnalysis

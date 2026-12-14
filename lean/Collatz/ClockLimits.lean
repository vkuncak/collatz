import Collatz.TerminalClock
import Collatz.Landing

/-!
# Can the table distinguish a loop from escape?

We keep all starts in one fixed $k$-bit band and let the fall
budget grow without limit. The time $S_b$ (`FallClock.latest`)
tells us a growth factor
$$
                  Q_b=\frac{3^{S_b-b}}{2^{S_b}}.
$$
This is the multiplier obtained by ignoring the added ones on
a row attaining $S_b$. It need not be a good estimate of an
individual endpoint on a cycle. Precisely that failure tells
us something.

* If every row eventually repeats, then $Q_b\to0$.
* If even one row escapes to infinity, then $Q_b\to\infty$.

The two limits are stated by comparing integers after clearing
denominators (`FallClock.Fades`, `FallClock.Grows`). We assume
no numerical table and make no conjecture about which rows
exist. The previous test for eventual increments of two then
separates the usual loop from other possible loops.
-/

namespace Collatz.FallClock

open WordGrowth

/-- Convergence of the multiplier to zero. -/
def Fades (k : Nat) : Prop :=
  ∀ a, ∃ n, ∀ b, n ≤ b → a*3^(latest k b-b) < 2^latest k b

/-- Divergence of the multiplier to positive infinity. -/
def Grows (k : Nat) : Prop :=
  ∀ a, ∃ n, ∀ b, n ≤ b → a*2^latest k b < 3^(latest k b-b)

/-- One bound for all shortcut times and all starts in this band. -/
def BoundedBand (k : Nat) : Prop :=
  ∃ B, ∀ x, bits k x → ∀ t, walk t x ≤ B

/-- One row eventually exceeds every bound. -/
def EscapingBand (k : Nat) : Prop :=
  ∃ x, bits k x ∧ Escapes T x

/-- An earlier time on the same row has the same value. -/
def Repeats (x : Nat) : Prop := ∃ i j, i < j ∧ walk i x = walk j x

theorem repeat_bounded {x : Nat} (r : Repeats x) : ∃ B, ∀ t, walk t x ≤ B := by
  obtain ⟨i,j,lt,eq⟩ := r
  have pre (m : Nat) : ∃ B, ∀ t, t < m → walk t x ≤ B := by
    induction m with
    | zero => exact ⟨0,fun _ h => False.elim (by omega)⟩
    | succ m ih =>
      obtain ⟨B,h⟩ := ih
      refine ⟨B+walk m x,fun t l => ?_⟩
      by_cases e : t=m
      · rw [e]; omega
      have := h t (by omega)
      omega
  obtain ⟨B,h⟩ := pre j
  refine ⟨B,?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<j
    · exact h _ l
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    have v : walk t x = walk (i+d) x := by
      rw [e,walk,orbit_add,orbit_add T i,show orbit T i x = orbit T j x from eq]
    rw [v]
    exact ih _ (by omega)

theorem bounded_iff_repeat {k : Nat} :
    BoundedBand k ↔ ∀ x, bits k x → Repeats x := by
  constructor
  · rintro ⟨B,h⟩ x sx
    apply Classical.byContradiction
    intro miss
    obtain ⟨n,e⟩ := (escapes_iff_no_repeat T x).mpr miss B
    exact Nat.not_lt_of_ge (h x sx n) (e n (Nat.le_refl _))
  · intro all
    obtain ⟨B,h⟩ := uniform (P:= fun x b => ∀ t, walk t x ≤ b)
      (k:=k) (fun x sx => by
        obtain ⟨N,r⟩ := repeat_bounded (all x sx)
        exact ⟨N,fun b le t => Nat.le_trans (r t) le⟩)
    exact ⟨B, fun x sx => h x sx B (Nat.le_refl _)⟩

theorem bounded_or_escaping (k : Nat) : BoundedBand k ∨ EscapingBand k := by
  by_cases e : EscapingBand k
  · exact .inr e
  refine .inl (bounded_iff_repeat.mpr ?_)
  intro x sx
  exact Classical.byContradiction (fun h => e ⟨x,sx,(escapes_iff_no_repeat _ _).mpr h⟩)

/-!
## On a bounded path the correction keeps accumulating

Suppose every endpoint is at most $B$. Each rise contributes a
relative factor at least $1+1/(3B)$. With $h$ rises we can retain
just the first two terms of the binomial expansion,
$$
       (3B+h)\,3^h x \le 3B\,2^t T^t(x).
$$
There must be many rises if there are many falls. Each rise
can at most double and each fall halves, so $b<h+k$ for
a $k$-bit start. Once $b$ is large, the factor $3B+h$ forces
$3^h/2^t$ to be small, even on the row realizing $S_b$.
-/

theorem height_cost {B t x : Nat} (bounded : ∀ i, i < t → walk i x ≤ B) :
    (3*B+oddCount t x)*(3^oddCount t x*x) ≤ 3*B*(2^t*walk t x) := by
  induction t generalizing x with
  | zero => simp [oddCount,walk,orbit]
  | succ t ih =>
    have tail := ih (x:=T x) (fun i h => bounded (i+1) (by omega))
    have init : x ≤ B := bounded 0 (by omega)
    let h := oddCount t (T x)
    have one : (3*B+(x%2+h))*(3^(x%2)*x) ≤ 2*((3*B+h)*T x) := by
      by_cases he : x%2=0
      · rw [he,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mul_left_comm 2,
            show 2*T x=x by rw [T,ite_eq_left he]; omega]
        exact Nat.le_refl _
      have odd : x%2=1 := by omega
      rw [odd,Nat.pow_one,Nat.mul_left_comm 2,show 2*T x=3*x+1 by rw [T,ite_eq_right he];omega,
          show 3*B+(1+h)=3*B+h+1 by omega,Nat.add_mul,Nat.mul_add (3*B+h)]
      omega
    rw [oddCount,Nat.pow_add, Nat.pow_succ',show walk (t+1) x = walk t (T x) by rfl]
    calc
      _ = 3^h*((3*B+(x%2+h))*(3^(x%2)*x)) := by unfold h; ac_rfl
      _ ≤ 3^h*(2*((3*B+h)*T x)) := Nat.mul_le_mul_left _ one
      _ = 2*((3*B+h)*(3^h*T x)) := by ac_rfl
      _ ≤ 2*(3*B*(2^t*walk t (T x))) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl

theorem at_most_double {x : Nat} (pos : 0 < x) (t : Nat) :
    2^t * walk t x ≤ 4^oddCount t x*x := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount]
  | succ t ih =>
    have q := ih (x:=T x) (walk_pos pos 1)
    have one : 2*T x ≤ 4^(x%2)*x := by
      by_cases h : x%2=0
      · rw [T,h,ite_eq_left rfl,Nat.pow_zero]; omega
      rw [T,ite_eq_right h,show x%2=1 by omega,Nat.pow_one]
      omega
    rw [oddCount,Nat.pow_add 4,Nat.pow_succ',show walk (t+1) x=walk t (T x) by rfl,
        Nat.mul_assoc, Nat.mul_comm (4^(x%2)),Nat.mul_assoc (4^_)]
    refine Nat.le_trans (Nat.mul_le_mul_left _ q) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ one

theorem rises_needed {k x t : Nat} (sx : bits k x) : falls t x < oddCount t x + k := by
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1
  have base := Nat.le_trans (Nat.le_mul_of_pos_right _ (walk_pos pos t)) (at_most_double pos t)
  have e := Nat.lt_of_le_of_lt base (Nat.mul_lt_mul_of_pos_left sx.2
    (Nat.pow_pos (by decide : 0<4)))
  rw [show (4:Nat)=2^2 by decide,← Nat.pow_mul,← Nat.pow_add] at e
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e
  have := split_count t x
  omega

theorem fades_of_bounded {k : Nat} (hk : 0 < k) (bounded : BoundedBand k) :
    Fades k := by
  obtain ⟨B,h⟩ := bounded
  intro a
  refine ⟨k+3*B*B*a,fun b le => ?_⟩
  obtain ⟨x,sx,eq⟩ := (latest_spec hk b).1
  let t := lastTime x b
  have f : falls t x = b := (at_peak x b).1
  have o := split_count t x
  have en := rises_needed (t:=t) sx
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1
  have bp := Nat.lt_of_lt_of_le pos (show x ≤ B from h x sx 0)
  rw [eq,show lastTime x b - b = oddCount t x by unfold t at *; omega]
  apply Nat.lt_of_mul_lt_mul_left (a:=3*B*B)
  calc
    _ = (3*B*B*a)*3^oddCount t x := by ac_rfl
    _ < (3*B+oddCount t x)*3^oddCount t x :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
    _ ≤ (3*B+oddCount t x)*(3^oddCount t x*x) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pos)
    _ ≤ 3*B*(2^t*walk t x) := height_cost (fun i _ => h x sx i)
    _ ≤ 3*B*(2^t*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h x sx t))
    _ = _ := by unfold t; ac_rfl

/-!
## On an escaping path the whole tail has bounded correction

Take a fixed time $n$ beyond which an escaping row always stays
above $2^{500}$. Escape prevents repetitions. On every finite
prefix of this tail the correction costs at most a factor of
$10/9$ by `BandRecord.arc_at_500`. The omitted prefix is fixed.
Thus unbounded growth on the tail forces the multiplier itself
to tend to infinity, even if the escape is extremely slow.

Read this estimate at the individual times $s_b(x)$.
Increasing a time with $b$ fixed multiplies $3^{t-b}/2^t$
by $3/2$ per step. The band maximum time $S_b$ is at least
as late and has the same budget, so it inherits the estimate.
-/

theorem escape_product {x : Nat} (esc : Escapes T x) (a : Nat) :
    ∃ n, ∀ t, n ≤ t → a*2^t < 3^oddCount t x := by
  obtain ⟨n,floor⟩ := esc (2^500)
  obtain ⟨m,big⟩ := esc (10*(a*2^n*walk n x))
  refine ⟨n+m,fun t le => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
  have add (i : Nat) : walk (n+i) x = walk i (walk n x) := orbit_add _ _ _ _
  have lo : ∀ i, i<d → 2^500 ≤ walk i (walk n x) := by
    intro i _
    rw [← add]
    exact Nat.le_of_lt (floor (n+i) (by omega))
  have simple : BandRecord.Simple d (walk n x) := by
    intro i j h _ e
    rw [← add,← add] at e
    exact (escapes_iff_no_repeat _ _).mp esc ⟨_,_,Nat.add_lt_add_left h n,e⟩
  have b : 10*(a*2^n*walk n x) < walk (n+d) x := big _ (by omega)
  have c := BandRecord.arc_at_500 _ _ lo simple
  rw [← add] at c
  have h := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b (Nat.two_pow_pos d))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<9)) c)
  rw [Nat.mul_left_comm,← Nat.mul_assoc (2^d),Nat.mul_left_comm (2^d) a,← Nat.pow_add,
    Nat.add_comm d] at h
  have k := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left h)
  rw [oddCount_add]
  exact Nat.lt_of_lt_of_le k (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left (oddCount d (walk n x)) (oddCount n x)))

theorem multiplier_later {s t b a : Nat} (ec : b ≤ s) (le : s ≤ t)
    (large : a*2^s < 3^(s-b)) : a*2^t < 3^(t-b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show s+d-b=s-b+d by omega,Nat.pow_add 2,Nat.pow_add 3,
      ← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right large (Nat.two_pow_pos _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d))

theorem grows_of_escape {k : Nat} (hk : 0 < k) (esc : EscapingBand k) :
    Grows k := by
  obtain ⟨x,sx,esc⟩ := esc
  intro a
  obtain ⟨m,h⟩ := escape_product esc a
  refine ⟨m,fun b le => ?_⟩
  have f := (at_peak x b).1
  have h1 := split_count (lastTime x b) x
  apply multiplier_later (s:=lastTime x b) (by omega) ((latest_spec hk b).2 _ sx)
  rw [show lastTime x b-b=oddCount (lastTime x b) x by omega]
  exact h _ (by omega)

theorem opposite {k : Nat} (low : Fades k) (high : Grows k) : False := by
  obtain ⟨i,l⟩ := low 1
  obtain ⟨j,h⟩ := high 1
  have := l (i+j) (by omega)
  have := h (i+j) (by omega)
  omega

theorem fades_iff {k : Nat} (hk : 0 < k) : Fades k ↔ BoundedBand k := by
  refine ⟨fun low => ?_,fades_of_bounded hk⟩
  exact (bounded_or_escaping k).resolve_right (fun esc => opposite low (grows_of_escape hk esc))

theorem grows_iff {k : Nat} (hk : 0 < k) : Grows k ↔ EscapingBand k := by
  refine ⟨fun high => ?_,grows_of_escape hk⟩
  exact (bounded_or_escaping k).resolve_left (fun b => opposite (fades_of_bounded hk b) high)

/-!
## Three possibilities for one band

To distinguish the two bounded cases use the earlier finite
criterion (`FallClock.one_entry`). If the multiplier tends
to zero but that criterion never succeeds, every trajectory
eventually repeats and at least one enters a nontrivial cycle.
Such a cycle has a visit to $20\bmod 27$ by `cycle_hits_20`.
An escaping trajectory takes precedence in the third case, even
if other starts were to enter a nontrivial cycle.

The distinction concerns an infinite table. A long stretch of
decreasing multipliers is not a certificate that no escape occurs.
-/

/-- Only bounded paths, with at least one entering a cycle other than 1, 2. -/
def OtherLoop (k : Nat) : Prop :=
  BoundedBand k ∧ ∃ x i, bits k x ∧ NontrivialCycle (walk i x)

theorem loop_of_miss {x : Nat} (hx : 0 < x) (r : Repeats x)
    (miss : ¬ Reaches T x 1) : ∃ i, NontrivialCycle (walk i x) := by
  obtain ⟨i,j,lt,e⟩ := r
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨i,walk_pos hx i,⟨d,by omega,?_⟩,fun f => miss ⟨i,f⟩,?_⟩
  · rw [← orbit_add,← eq]
    exact e.symm
  intro f
  apply miss
  refine ⟨i+1,?_⟩
  rw [orbit_succ,show orbit T i x = 2 from f]
  rfl

theorem loop_iff {k : Nat} (hk : 0 < k) :
    OtherLoop k ↔ Fades k ∧ ∀ b, 8*b < 3*latest k b + 5*k := by
  constructor
  · rintro ⟨bd,x,i,sx,loop⟩
    refine ⟨(fades_iff hk).mpr bd,fun b => Nat.lt_of_not_ge ?_⟩
    intro e
    obtain ⟨t,h⟩ := (one_entry hk).mpr ⟨b,e⟩ x sx
    have hit : walk (t+i) x = 1 ∨ walk (t+i) x = 2 := by
      rw [walk,orbit_add,h]
      exact trivial_walk i
    have n := loop.forward t
    rw [walk, ← orbit_add, Nat.add_comm i] at n
    exact hit.elim (fun f => n.2.2.1 f) (fun f => n.2.2.2 f)
  · rintro ⟨low,all⟩
    have bd := (fades_iff hk).mp low
    refine ⟨bd,?_⟩
    apply Classical.byContradiction
    intro none
    have done : Finished k := by
      intro x sx
      apply Classical.byContradiction
      intro miss
      obtain ⟨i,h⟩ := loop_of_miss (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1)
        (bounded_iff_repeat.mp bd x sx) miss
      exact none ⟨x,i,sx,h⟩
    obtain ⟨b,e⟩ := (one_entry hk).mp done
    exact Nat.not_lt_of_ge e (all b)

theorem trichotomy {k : Nat} (hk : 0 < k) :
    Finished k ∨ OtherLoop k ∨ EscapingBand k := by
  rcases bounded_or_escaping k with bd|esc
  · by_cases done : Finished k
    · exact .inl done
    refine .inr (.inl ((loop_iff hk).mpr ⟨(fades_iff hk).mpr bd,?_⟩))
    exact fun b => Nat.lt_of_not_ge (fun le => done ((one_entry hk).mpr ⟨b,le⟩))
  exact .inr (.inr esc)

end Collatz.FallClock

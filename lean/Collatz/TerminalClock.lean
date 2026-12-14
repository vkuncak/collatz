import Collatz.TimeEnvelope
import Collatz.JumpGrowth
import Collatz.FiniteRank

/-!
# Which bands reach one?

Hold the bit length $k$ fixed and let the fall budget $b$ grow.
Watch only the latest possible time $S_b(k)$ before fall $b+1$
(`FallClock.latest`). If all the starts reach one
(`FallClock.Finished`), each trajectory eventually alternates
between 1 and 2. Each extra fall then costs exactly two steps.
So $S_{b+1}=S_b+2$ from some point onwards.

Can we go in the other direction? A single inequality will suffice.
If even once
$$
                     3 S_b(k)+5 k\le 8 b ,
$$
every start in the band reaches one by time $S_b(k)+100$.
In particular, the eventual increment of two characterizes
convergence of the whole band.

First we pin down the offset of each individual clock. If a
walk reaches 1 at time $t$ after $e$ falls, its latest time
from budget $b=e$ onwards is
$$
                   s_b(x)=2b+1+t-2e .
$$
The extra one comes from $1\to2$ just before the next fall.
We keep the subtraction on the other side in Lean.
-/

namespace Collatz.FallClock

open WordGrowth

/-- Every start with this bit length reaches one. -/
def Finished (k : Nat) : Prop := ∀ x, bits k x → Reaches T x 1

theorem last_one (b : Nat) : lastTime 1 b = 2*b+1 := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    have a := time_eq 1 b
    have e := time_eq 1 (b+1)
    rw [time.eq_2, show step 1 = 1 by decide +kernel, show cost 1 = 2 by decide +kernel] at e
    omega

theorem terminal_time {t x b : Nat} (hit : walk t x = 1) (paid : falls t x ≤ b) :
    lastTime x b + 2*falls t x = 2*b+1+t := by
  let j := b - falls t x
  have eq (u : Nat) : t+u ≤ lastTime x b ↔ u ≤ lastTime 1 j := by
    rw [last_iff,last_iff,falls_add,hit]
    unfold j
    omega
  have a := (eq _).mpr (Nat.le_refl _)
  have c := (eq (lastTime x b-t)).mp (by omega)
  have := last_one j
  unfold j at *
  omega

/-- A bound that holds eventually for each start holds uniformly for one band. -/
theorem uniform {k : Nat} {P : Nat → Nat → Prop}
    (each : ∀ x, bits k x → ∃ n, ∀ b, n ≤ b → P x b) :
    ∃ n, ∀ x, bits k x → ∀ b, n ≤ b → P x b := by
  have all (m : Nat) : ∃ n, ∀ x, x < m → bits k x → ∀ b, n ≤ b → P x b := by
    induction m with
    | zero => exact ⟨0,fun x h => False.elim (by omega)⟩
    | succ m ih =>
      obtain ⟨n,h⟩ := ih
      by_cases hm : bits k m
      · obtain ⟨r,g⟩ := each m hm
        refine ⟨n+r,fun x hx sx b hb => ?_⟩
        by_cases he : x=m
        · exact he.symm ▸ g b (by omega)
        exact h x (by omega) sx b (by omega)
      exact ⟨n,fun x hx sx => h x (by have : x ≠ m := fun eq => hm (eq ▸ sx); omega) sx⟩
  obtain ⟨n,h⟩ := all (2^k)
  exact ⟨n,fun x sx => h x sx.2 sx⟩

theorem two_from_here {k : Nat} (hk : 0 < k) (done : Finished k) :
    ∃ n, ∀ b, n ≤ b → latest k (b+1) = latest k b + 2 := by
  have each (x : Nat) (sx : bits k x) :
      ∃ n, ∀ b, n ≤ b → lastTime x (b+1) = lastTime x b + 2 := by
    obtain ⟨t,e⟩ := done x sx
    change walk t x = 1 at e
    refine ⟨falls t x,fun b hb => ?_⟩
    have := terminal_time e hb
    have := terminal_time (b:=b+1) e (by omega)
    omega
  obtain ⟨n,h⟩ := uniform (P:=fun x b => lastTime x (b+1) = lastTime x b + 2) each
  refine ⟨n,fun b hb => ?_⟩
  obtain ⟨⟨x,sx,ex⟩,lo⟩ := latest_spec hk b
  obtain ⟨⟨z,sz,ez⟩,hi⟩ := latest_spec hk (b+1)
  have := lo _ sz
  have := hi _ sx
  have := h x sx b hb
  have := h z sz b hb
  omega

/-!
## One entry can certify the whole band

If a start has yet to visit the tested interval from 1 to 32,
each odd step multiplies it by at most $100/(2\cdot33)$.
This is the estimate used in the earlier jump argument
(`Excursion.factor_bound`). A walk with $h$ rises above this
interval satisfies
$$
       2^t\,33^h\le 100^h x < 100^h 2^k.
$$
Raise to the fifth power and use $100^5<2^8\,33^5$.
We obtain $5t<8h+5k$, or $8b<3t+5k$ for $b=t-h$.
Apply this at each individual time $s_b(x)\le S_b(k)$.
If even the largest time fails the strict test, every trajectory
has already visited the tested interval. Our small table
(`Thin.small_finishes`) finishes each in at most 100 more steps.

This is a finite certificate once $b$ and the table entry are
given. It gives no efficient way of finding the entry for all
starts in a large band.
-/

theorem high_time {k x t : Nat} (sx : bits k x)
    (above : ∀ i, i < t → 32 < walk i x) : 8*falls t x < 3*t+5*k := by
  let h := oddCount t x
  have pos : 0 < x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1
  have e : 2^t * 33^h < 100^h * 2^k := by
    refine Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ (walk_pos pos _))
      (Excursion.factor_bound above)) ?_
    exact Nat.mul_lt_mul_of_pos_left sx.2 (Nat.pow_pos (by decide))
  have a := Nat.pow_lt_pow_left e (by decide : 5 ≠ 0)
  have c := Nat.pow_le_pow_left (show 100^5 ≤ 2^8 * 33^5 by decide) h
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_pow,
    ← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm t 5,Nat.mul_comm h 5,
    Nat.mul_comm k 5] at a
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at c
  have l := Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_right_comm _ (33^(5*h)), ← Nat.pow_add] at l
  have bound := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right l)
  have := split_count t x
  unfold h at bound
  omega

theorem finish_by {k b : Nat} (hk : 0 < k) (low : 3*latest k b+5*k ≤ 8*b)
    {x : Nat} (sx : bits k x) : ∃ t, t ≤ latest k b+100 ∧ walk t x = 1 := by
  have before := (latest_spec hk b).2 _ sx
  have enter : ∃ i, i < lastTime x b ∧ walk i x ≤ 32 := by
    apply Classical.byContradiction
    intro miss
    have h := high_time (t:=lastTime x b) sx (fun i hi =>
      Nat.lt_of_not_ge (fun le => miss ⟨i,hi,le⟩))
    rw [(at_peak x b).1] at h
    omega
  obtain ⟨i,lt,small⟩ := enter
  have pos : 0 < x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1
  obtain ⟨s,h,e⟩ := Thin.small_finishes _ (by omega) (walk_pos pos i)
  exact ⟨i+s,by omega, (orbit_add T i s x).trans e⟩

private theorem entry_of_two {k n : Nat}
    (h : ∀ b, n ≤ b → latest k (b+1) = latest k b + 2) :
    ∃ b, 3*latest k b+5*k ≤ 8*b := by
  have e (i : Nat) : latest k (n+i) = latest k n + 2*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc,h _ (by omega),ih]
      omega
  refine ⟨n+(3*latest k n+5*k),?_⟩
  rw [e]
  omega

theorem one_entry {k : Nat} (hk : 0 < k) : Finished k ↔
    ∃ b, 3*latest k b+5*k ≤ 8*b := by
  constructor
  · intro done
    obtain ⟨n,h⟩ := two_from_here hk done
    exact entry_of_two h
  · rintro ⟨b,h⟩ x sx
    obtain ⟨t,_,e⟩ := finish_by hk h sx
    exact ⟨t,e⟩

theorem eventually_two {k : Nat} (hk : 0 < k) : Finished k ↔
    ∃ n, ∀ b, n ≤ b → latest k (b+1) = latest k b + 2 := by
  refine ⟨two_from_here hk,?_⟩
  rintro ⟨n,h⟩
  exact (one_entry hk).mpr (entry_of_two h)

/-!
## Reading the same outcome in the compressed maximum

The compressed map $D$ (`FallClock.step`) fixes 1. As soon as
a walk has reached 1 after $e$ falls, $D^n(x)=1$ for every
$n\ge e$. This includes the sample at the fall that first
arrived at 1. A band therefore converges exactly when a
single compressed column has maximum 1 (`FallClock.dMax`).

The terminal height and the terminal time answer different
questions. The height is always 1 in this case. The time offset
still records how many more rises than falls it took to get there.
-/

theorem hit_clock {x t : Nat} (hit : walk t x = 1) :
    time x (falls t x) = t := by
  cases t with
  | zero => rfl
  | succ u =>
    rw [show walk (u+1) x = T (walk u x) from orbit_succ _ _ _, T] at hit
    have even : walk u x % 2 = 0 := by split at hit <;> omega
    have e : falls (u+1) x = falls u x + 1 := by
      rw [falls_add]
      simp [falls,oddCount,even]
    have pre := (at_most x u (falls u x)).mp (Nat.le_refl _)
    have post : ¬ u+1 < time x (falls u x+1) :=
      fun l => (show ¬ falls (u+1) x ≤ falls u x by omega) ((at_most _ _ _).mpr l)
    rw [e]
    omega

theorem one_at_tick {x t n : Nat} (hit : walk t x = 1) (le : falls t x ≤ n) :
    orbit step n x = 1 := by
  have a := (sample x (falls t x)).1
  rw [hit_clock hit,hit] at a
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [orbit_add,← a]
  clear le
  induction d with
  | zero => rfl
  | succ d ih => rw [orbit,show step 1 = 1 by decide +kernel,ih]

theorem dMax_one {k n : Nat} (hk : 0 < k) : dMax k n = 1 ↔
    ∀ x, bits k x → ∃ t, walk t x = 1 ∧ falls t x ≤ n := by
  obtain ⟨⟨z,sz,w⟩,up⟩ := band_spec hk (orbit step n)
  unfold dMax
  constructor
  · intro h x sx
    obtain ⟨e,f⟩ := sample x n
    have a := up x sx
    have pos := walk_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1) (time x n)
    exact ⟨_,by omega,Nat.le_of_eq f⟩
  · intro all
    obtain ⟨t,e,l⟩ := all z sz
    exact w.trans (one_at_tick e l)

theorem finished_iff_max {k : Nat} (hk : 0 < k) :
    Finished k ↔ ∃ n, dMax k n = 1 := by
  constructor
  · intro done
    obtain ⟨n,h⟩ := uniform
      (P:=fun x b => ∃ t, walk t x = 1 ∧ falls t x ≤ b)
      (k:=k) (fun x sx => by
        obtain ⟨t,e⟩ := done x sx
        exact ⟨falls t x,fun _ l => ⟨_,e,l⟩⟩)
    exact ⟨n,(dMax_one hk).mpr (fun x sx => h x sx n (Nat.le_refl _))⟩
  · rintro ⟨n,h⟩ x sx
    obtain ⟨t,e,_⟩ := (dMax_one hk).mp h _ sx
    exact ⟨_,e⟩

end Collatz.FallClock

import Collatz.ClockLimits
import Collatz.EventualShift

/-!
# Does the long-run average come from a real cycle?

Suppose all trajectories in a band are bounded, hence each
eventually repeats. A lap of $q$ falls taking $p$ shortcut steps
adds $p$ to one row of the time table every $q$ entries
(`Sequences.Shift`). For the maximum $S_b$ over the band, we
will find **one actual lap** explaining its eventual increments.
This matters because the start realizing $S_b$ may change
with $b$.

We allow a lap to go around a cycle more than once. This lets
different rows agree on how many falls to compare. A return
(`FallClock.Returns`) means that a row is back at the same
compressed state $q$ ticks later, with $p$ more steps on its
shortcut clock. We can carry this return forward, or repeat it.
-/

namespace Collatz.FallClock

open WordGrowth Sequences

/-- Return between two ticks, including its elapsed shortcut time. -/
def Returns (x i q p : Nat) : Prop :=
  orbit step (i+q) x = orbit step i x ∧ time x (i+q) = time x i + p

/-- A positive number of ticks on a lap reached by some start in the band. -/
def Lap (k q p : Nat) : Prop :=
  0 < q ∧ ∃ x i, bits k x ∧ Returns x i q p

/-- A sequence eventually shifts by the two lengths of an actual lap. -/
def FollowsLap (k : Nat) (f : Nat → Nat) : Prop :=
  ∃ q p, Lap k q p ∧ Shift f q p

theorem time_add (x i q : Nat) :
    time x (i+q) = time x i + time (orbit step i x) q := by
  induction q with
  | zero => simp [time]
  | succ q ih =>
    rw [← Nat.add_assoc,time_succ,ih,orbit_add,time_succ _ q,Nat.add_assoc]

theorem Returns.forward {x i q p : Nat} (r : Returns x i q p) (j : Nat) :
    Returns x (i+j) q p := by
  unfold Returns
  rw [show i+j+q=i+q+j by omega,orbit_add _ (i+q),time_add _ (i+q),
    r.1,r.2,time_add _ i j,orbit_add _ i j]
  exact ⟨rfl,by omega⟩

theorem Returns.many {x i q p : Nat} (r : Returns x i q p) (n : Nat) :
    Returns x i (q*n) (p*n) := by
  induction n with
  | zero => simp [Returns]
  | succ n ih =>
    have a := r.forward (q*n)
    unfold Returns at *
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc i,a.1,a.2,ih.1,ih.2,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

theorem Returns.shift {x i q p : Nat} (r : Returns x i q p) :
    Shift (lastTime x) q p := by
  refine ⟨i,fun b hb => ?_⟩
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i ≤ b+1 by omega)
  have a := (r.forward d).2
  rw [← e,show b+1+q=b+q+1 by omega,time_eq,time_eq] at a
  omega

theorem Lap.scale {k q p : Nat} (l : Lap k q p) {n : Nat} (hn : 0<n) :
    Lap k (q*n) (p*n) := by
  obtain ⟨h,x,i,sx,r⟩ := l
  exact ⟨Nat.mul_pos h hn,x,i,sx,r.many n⟩

theorem Lap.shortcut {k q p : Nat} (l : Lap k q p) :
    ∃ x i, bits k x ∧ walk p (walk i x) = walk i x ∧ falls p (walk i x) = q := by
  obtain ⟨_,x,i,sx,r⟩ := l
  have j := sample x (i+q)
  have a := sample x i
  rw [r.1,r.2,falls_add,a.2] at j
  exact ⟨x,time x i,sx,(orbit_add T _ _ _).symm.trans (j.1.trans a.1.symm),
    Nat.add_left_cancel j.2⟩

theorem Lap.lengths {k q p : Nat} (l : Lap k q p) :
    q ≤ p ∧ 3^(p-q)<2^p := by
  obtain ⟨x,i,sx,e,f⟩ := l.shortcut
  have pos := walk_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1) i
  have a := split_count p (walk i x)
  have b := TwoSided.backward p (walk i x)
  rw [e,show oddCount p (walk i x)=p-q by omega] at b
  have up := Nat.le_of_mul_le_mul_right b pos
  have odd (n : Nat) : 3^n%2=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have even : 2^p%2=0 := by
    have := l.1
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
    rw [hd,Nat.pow_succ]
    omega
  have := odd (p-q)
  exact ⟨by omega,by omega⟩

/-!
## Combining all the rows

For two rows use the product of their periods as a common
period. Take the larger gain. The maximum then follows a
multiple of one of the two original laps. Only the existence
of such a period matters here. The product is not meant as
an efficient way to compute it.
-/

theorem FollowsLap.maximum {k : Nat} {f g : Nat → Nat}
    (a : FollowsLap k f) (c : FollowsLap k g) :
    FollowsLap k (fun b => max (f b) (g b)) := by
  obtain ⟨q,p,u,h⟩ := a
  obtain ⟨s,r,v,w⟩ := c
  have z := w.times q
  rw [Nat.mul_comm s] at z
  refine ⟨_,_,?_,(h.times s).maximum z⟩
  by_cases le : r*q ≤ p*s
  · rw [Nat.max_eq_left le]
    exact u.scale v.1
  rw [Nat.max_eq_right (by omega),Nat.mul_comm q]
  exact v.scale u.1

theorem row_repeat {k x : Nat} (sx : bits k x) (bd : BoundedBand k) :
    ∃ i q p, 0<q ∧ Returns x i q p := by
  obtain ⟨B,h⟩ := bd
  have finite : ∃ i j, i < j ∧ orbit step i x = orbit step j x := by
    apply Classical.byContradiction
    intro none
    obtain ⟨n,e⟩ := (escapes_iff_no_repeat step x).mpr none B
    have hi := e n (Nat.le_refl _)
    have := h x sx (time x n)
    rw [(sample x n).1] at this
    omega
  obtain ⟨i,j,lt,eq⟩ := finite
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have r : Returns x i q (time (orbit step i x) q) := ⟨eq.symm,time_add _ _ _⟩
  exact ⟨_,_,_,by omega,r⟩

theorem one_row {k x : Nat} (sx : bits k x) (bd : BoundedBand k) :
    FollowsLap k (lastTime x) := by
  obtain ⟨i,q,p,pos,r⟩ := row_repeat sx bd
  exact ⟨_,_,⟨pos,x,i,sx,r⟩,r.shift⟩

theorem band_lap {k : Nat} (hk : 0 < k) (bd : BoundedBand k) :
    FollowsLap k (latest k) := by
  have rows (m : Nat) : ∃ f, FollowsLap k f ∧ (∀ b, f b ≤ latest k b) ∧
      ∀ x, x < m → bits k x → ∀ b, lastTime x b ≤ f b := by
    induction m with
    | zero =>
      obtain ⟨x,sx,_⟩ := (latest_spec hk 0).1
      exact ⟨_,one_row sx bd, fun b => (latest_spec hk b).2 x sx,
        fun x h => False.elim (by omega)⟩
    | succ m ih =>
      obtain ⟨f,a,up,prev⟩ := ih
      by_cases sm : bits k m
      · refine ⟨_, a.maximum (one_row sm bd),?_,?_⟩
        · exact fun b => Nat.max_le.mpr ⟨up b,(latest_spec hk b).2 _ sm⟩
        intro x hi sx b
        by_cases e : x=m
        · rw [e]; exact Nat.le_max_right _ _
        exact Nat.le_trans (prev x (by omega) sx b) (Nat.le_max_left _ _)
      exact ⟨f,a,up,fun x hi sx =>
        prev x (by have : x ≠ m := fun e => sm (e ▸ sx); omega) sx⟩
  obtain ⟨f,a,up,lo⟩ := rows (2^k)
  have eq : f=latest k := by
    funext b
    obtain ⟨x,sx,e⟩ := (latest_spec hk b).1
    exact Nat.le_antisymm (up b) (Nat.le_trans (Nat.le_of_eq e) (lo x sx.2 sx b))
  exact eq ▸ a

theorem greatest_rate {k q p : Nat} (hk : 0 < k) (table : Shift (latest k) q p)
    {s r : Nat} (lap : Lap k s r) : r*q ≤ p*s := by
  obtain ⟨_,x,i,sx,u⟩ := lap
  exact u.shift.rate_le table (fun b => (latest_spec hk b).2 _ sx)

/-!
## A converse using time alone

A genuine lap with $p$ steps and $q$ falls satisfies
$3^{p-q}<2^p$ by multiplying the step ratios around it.
The positive correction makes the inequality strict.
Each accessible lap has rate at most that of the table by
`Sequences.Shift.rate_le`. Our maximum rate is attained.

Conversely, if there is an eventual shift with this inequality,
the multiplier $Q_b$ stays bounded along one infinite arithmetic
progression. Escape would force it to grow without bound along
**every** such progression. Thus this numerical property of
the time table characterizes boundedness. We do not assume that
a finite sample of equal increments persists forever.
-/

theorem shift_test {k q p : Nat} (hk : 0 < k) (qpos : 0<q) (len : q ≤ p)
    (small : 3^(p-q) ≤ 2^p) (rule : Shift (latest k) q p) : BoundedBand k := by
  rcases bounded_or_escaping k with h|esc
  · exact h
  obtain ⟨n,eq⟩ := rule
  let a := 3^(latest k n-n)
  have prog (d : Nat) :
      3^(latest k (n+q*d)-(n+q*d)) ≤ a*2^latest k (n+q*d) := by
    induction d with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using
        (Nat.le_mul_of_pos_right a (Nat.two_pow_pos (latest k n)))
    | succ d ih =>
      have enough := BandRecord.enough_time hk (n+q*d)
      rw [Nat.mul_succ,← Nat.add_assoc n,eq _ (by omega),
          show latest k (n+q*d)+p-(n+q*d+q)=(latest k (n+q*d)-(n+q*d))+(p-q)
            by omega,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
      exact Nat.mul_le_mul ih small
  obtain ⟨b,limit⟩ := grows_of_escape hk esc a
  have e := Nat.le_mul_of_pos_left b qpos
  exact False.elim (Nat.not_lt_of_ge (prog b) (limit _ (by omega)))

theorem bounded_iff_shift {k : Nat} (hk : 0 < k) :
    BoundedBand k ↔ ∃ q p, 0<q ∧ q ≤ p ∧ 3^(p-q) < 2^p ∧ Shift (latest k) q p := by
  constructor
  · intro bd
    obtain ⟨q,p,lap,rule⟩ := band_lap hk bd
    exact ⟨q,p,lap.1,lap.lengths.1,lap.lengths.2,rule⟩
  · rintro ⟨q,p,a,b,c,d⟩
    exact shift_test hk a b (Nat.le_of_lt c) d

theorem loop_rate {k q p : Nat} (hk : 0 < k)
    (loop : OtherLoop k) (qpos : 0<q) (rule : Shift (latest k) q p) : 8*q < 3*p := by
  obtain ⟨bd,x,i,sx,hc⟩ := loop
  have miss : ¬ Reaches T x 1 := by
    rintro ⟨t,e⟩
    have a := hc.forward t
    rw [walk,← orbit_add, Nat.add_comm i, orbit_add, e] at a
    exact (trivial_walk i).elim (fun h => a.2.2.1 h) (fun h => a.2.2.2 h)
  have above (j : Nat) : 32 < walk j x := by
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨r,_,e⟩ := Thin.small_finishes _ (by omega)
      (walk_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1) j)
    exact miss ⟨j+r,(orbit_add T _ _ _).trans e⟩
  obtain ⟨n,s,r,hs,rep⟩ := row_repeat sx bd
  have h := sample x (n+s)
  rw [rep.1,rep.2,falls_add,(sample x n).2] at h
  have c : walk r (walk (time x n) x) = walk (time x n) x :=
    (orbit_add T _ _ _).symm.trans (h.1.trans (sample _ _).1.symm)
  have e : falls r (walk (time x n) x) = s := Nat.add_left_cancel h.2
  have a := split_count r (walk (time x n) x)
  have big : ∀ j, j<r → 32 < walk j (walk (time x n) x) := by
    intro j _
    rw [walk,← orbit_add]
    exact above _
  have high := Excursion.growth_score (by omega) big (Nat.le_of_eq c.symm)
  have rate := rep.shift.rate_le rule (fun b => (latest_spec hk b).2 _ sx)
  have strict := Nat.mul_lt_mul_of_pos_right (show 8*s < 3*r by omega) qpos
  rw [Nat.mul_assoc,Nat.mul_assoc] at strict
  apply Nat.lt_of_mul_lt_mul_right (a:=s)
  rw [Nat.mul_right_comm 8,Nat.mul_assoc 8,Nat.mul_assoc 3]
  omega

/-!
## Identifying the middle case

If there is a bounded row that never reaches one, it never
enters $[1,32]$. On a lap in that row the earlier growth test
(`Excursion.growth_score`) forces more than $5/8$ rises, so
there are more than $8/3$ steps per fall. The maximum rate
is at least as great. Conversely, a shift with rate above
$8/3$ and $3^{p-q}<2^p$ implies boundedness and excludes
the eventual rate of two.

Consequently the middle case is described exactly by a rational
shift rate between $8/3$ and $\log_{3/2}3$. The inequalities
are strict. This result does not supply an upper bound on $q$.
-/

theorem other_iff_shift {k : Nat} (hk : 0 < k) :
    OtherLoop k ↔ ∃ q p, 0<q ∧ 8*q < 3*p ∧ 3^(p-q)<2^p ∧ Shift (latest k) q p := by
  constructor
  · intro other
    obtain ⟨q,p,lap,h⟩ := band_lap hk other.1
    exact ⟨q,p,lap.1,loop_rate hk other lap.1 h,lap.lengths.2,h⟩
  · rintro ⟨q,p,pos,above,small,h⟩
    have bd := shift_test hk pos (by omega) (Nat.le_of_lt small) h
    have no : ¬ Finished k := by
      intro done
      have normal : Shift (latest k) 1 2 := two_from_here hk done
      have := h.same_rate normal
      omega
    exact (loop_iff hk).mpr ⟨(fades_iff hk).mpr bd,
      fun b => Nat.lt_of_not_ge (fun le => no ((one_entry hk).mpr ⟨b,le⟩))⟩

end Collatz.FallClock

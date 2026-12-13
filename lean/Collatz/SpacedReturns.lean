import Collatz.ReturnRatio
import Collatz.CleanWords

/-!
# Why the first return is different

A smaller rival can catch up at the second landing. What about the
first? The answer is **never** under our spacing condition. Even
allowing unlimited time, the reference is the unique smallest source.

To see the connection to the earlier one-fall theorem, start in
$S$ and follow the residues. A rise sends $20$ to $17$, then further
rises give $26$. The first fall sends $17$ to $22$ or $26$ to $13$.
Neither is in $S$. The next step must be a rise, and from either
residue it gives $20$. If the path continues, the next step is also
a rise, so the argument starts again.

Thus at each completed return the total number of falls
(`WordGrowth.falls`) equals the number of positive visits to $S$
(`VisitPieces.arrivals`). The proof uses the weaker condition
`Spread.Safe` and an initial rise when leaving $S$. A final unfinished
fall would break the count. This is why we require an endpoint in $S$.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces CleanReturn

private theorem fall_step (t x : Nat) :
    falls (t+1) x = 1 - x%2 + falls t (T x) := by
  have step := split_count (t+1) x
  have := split_count t (T x)
  rw [oddCount] at step
  omega

theorem Safe.count_returns {t x : Nat} (p : Safe t x)
    (start : x%27=20 ∨ x%27=17 ∨ x%27=26)
    (up : x%27=20 → 0<t → x%2=1) (hit : InS (walk t x)) :
    falls t x = arrivals t x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    cases t with
    | zero => rfl
    | succ n =>
      rw [fall_step,arrivals]
      by_cases even : x%2=0
      · have low : T x%27=22 ∨ T x%27=13 := by
          have bad : x%27 ≠ 20 := fun e => by have := up e (by omega); omega
          rw [T,ite_eq_left even]
          omega
        cases n with
        | zero =>
          have : T x%27=20 := hit
          omega
        | succ n =>
          obtain ⟨a,b⟩ := (p.first even).2
          have odd := a (by omega)
          have mark : T (T x)%27=20 := by
            rw [T,ite_eq_right (by omega)]
            omega
          have eq := ih n (by omega) p.tail.tail (.inl mark)
            (fun _ h => b (by omega)) hit
          rw [fall_step,arrivals,arriving,arriving,ite_eq_right (by omega),
              ite_eq_left mark,eq]
          omega
      · have rem : T x%27=17 ∨ T x%27=26 := by
          rw [T,ite_eq_right even]
          omega
        have eq := ih n (by omega) p.tail (.inr rem) (by intros; omega) hit
        rw [arriving,ite_eq_right (by omega),eq]
        omega

theorem Spaced.mark {x j i : Nat} (p : Spaced (landingTime x j) x)
    (s : InS x) (le : i≤j) : InS (orbit landing i x) := by
  cases i with
  | zero => exact s
  | succ i =>
    have low := landingTime_ge x (i+1)
    have high : landingTime x (i+1) ≤ landingTime x j := by
      rcases Nat.eq_or_lt_of_le le with e|lt
      · exact Nat.le_of_eq (congrArg (landingTime x) e)
      · exact Nat.le_of_lt (landingTime_strict x lt)
    have g := p.above (show 0<landingTime x (i+1) by omega) high
    rw [← landing_sample] at g
    have mem : x%27=20 := s
    have away : orbit landing (i+1) x ≠ 1 := by omega
    exact (landing_stop (x:=x) (by omega) (Nat.succ_pos i)).resolve_left away

theorem Spaced.landing_falls {x j : Nat} (p : Spaced (landingTime x j) x)
    (s : InS x) : falls (landingTime x j) x = j := by
  have e := p.mark s (Nat.le_refl j)
  have count := count_exact (x:=x) (by unfold InS at s; omega) e
  rw [landing_sample] at e
  exact (p.safe.count_returns (.inl s) (fun _ => p.head.1) e).trans count

/-!
## Each jump starts at the least predecessor

Subtract the counts for consecutive landings. Every jump uses
exactly one fall (`CleanReturn.Single`), so the earlier
`CleanReturn.single_least` applies at every jump. This explains
how the reference can be locally optimal all the way to a shared
landing even when its original start loses by an arbitrarily
large factor.
-/

theorem Spaced.greedy_returns {x j : Nat} (p : Spaced (landingTime x j) x)
    (s : InS x) : Greedy x j := by
  intro i lt
  have counts (k : Nat) (h : k≤j) : falls (landingTime x k) x=k := by
    have l : landingTime x k≤landingTime x j := by
      rcases Nat.eq_or_lt_of_le h with e|l
      · exact Nat.le_of_eq (congrArg (landingTime x) e)
      · exact Nat.le_of_lt (landingTime_strict x l)
    exact (p.prefix l).landing_falls s
  have a := counts i (by omega)
  have b := counts (i+1) lt
  rw [landingTime_add,falls_add,a,← landing_sample,landingTime,landingTime,Nat.add_zero] at b
  have e := p.mark s (show i+1≤j from lt)
  rw [orbit_succ] at e ⊢
  have single : Single (orbit landing i x) := ⟨p.mark s (by omega),e,by omega⟩
  exact ⟨single,single_least single⟩

theorem Spaced.first_gap {x y : Nat} (p : Spaced (gap x) x)
    (s : InS x) (a : InS y) (meet : landing y=landing x) (diff : y≠x) :
    49*(x+1)<48*(y+1) := by
  have q : Spaced (landingTime x 1) x := by simpa [landingTime] using p
  exact rival_gap (q.greedy_returns s 0 (by decide)).1 a meet diff

theorem two_needed {x y j : Nat} (s : InS x) (a : InS y)
    (p : Spaced (landingTime x j) x)
    (meet : orbit landing j x=orbit landing j y) (smaller : y<x) : 2≤j := by
  cases j with
  | zero =>
    change x=y at meet
    omega
  | succ j =>
    cases j with
    | zero =>
      have h : Spaced (gap x) x := by simpa [landingTime] using p
      have := h.first_gap s a meet.symm (by omega)
      omega
    | succ j => omega

/-!
## A single test covering every number of jumps

The old threshold now has just two conditions. There have to be at
least two jumps, and the extra time must beat the specified size
ratio. For $j=0$ we would require two different starts to coincide.
For $j=1$ we have the quantitative gap `Spread.Spaced.first_gap`.
For every later $j$ we already have the construction.
-/

theorem all_returns_iff {a b : Nat} (ab : b≤a) (j d N : Nat) :
    (∃ x y, InS x ∧ InS y ∧ N<y ∧ a*(y+1)<b*(x+1) ∧
      Spaced (landingTime x j) x ∧ landingTime y j=landingTime x j+d ∧
      orbit landing j x=orbit landing j y ∧ InS (orbit landing j x)) ↔
    2≤j ∧ 2^d*(243*a)<3^d*b := by
  constructor
  · intro h
    have witness := h
    obtain ⟨x,y,s,v,_,gain,p,_,meet,_⟩ := witness
    have small : y<x := Nat.lt_of_not_ge fun l =>
      (Nat.not_le_of_gt gain) (Nat.mul_le_mul ab (by omega))
    have many := two_needed s v p meet small
    exact ⟨many,(landing_ratio_iff many ab d N).mp h⟩
  · exact fun ⟨many,test⟩ => (landing_ratio_iff many ab d N).mpr test

/-!
For the index map `indexStep` we can even omit the guard that the
common index is positive. The reference starts above the rival, so
its index is positive. The spacing condition keeps the entire
reference above its starting value after the first step.
-/

theorem all_indices_iff {a b : Nat} (ab : b≤a) (j d N : Nat) :
    (∃ i k, N<k ∧ a*(9*k+7)<b*(9*i+7) ∧
      Spaced (landingTime (point i) j) (point i) ∧
      landingTime (point k) j=landingTime (point i) j+d ∧
      orbit indexStep j i=orbit indexStep j k) ↔
    2≤j ∧ 2^d*(243*a)<3^d*b := by
  constructor
  · rintro ⟨i,k,l,h,p,delay,meet⟩
    have lt : k<i := Nat.lt_of_not_ge fun bad =>
      (Nat.not_le_of_gt h) (Nat.mul_le_mul ab (by omega))
    have large : point k < point i := by unfold point; omega
    have pos : 0 < orbit indexStep j i := by
      rw [index_orbit,landing_sample]
      by_cases z : landingTime (point i) j=0
      · rw [z,walk,orbit]
        unfold point
        omega
      have := p.above (Nat.pos_of_ne_zero z) (Nat.le_refl _)
      unfold point at *
      omega
    have eq := (positive_index pos (rfl : orbit indexStep j i=_)).trans
      (positive_index pos meet.symm).symm
    have many := two_needed (point_mem _) (point_mem _) p eq large
    exact ⟨many,(index_ratio_iff many ab d N).mp
      ⟨i,k,_,l,h,p,delay,pos,rfl,meet.symm⟩⟩
  · rintro ⟨many,test⟩
    obtain ⟨i,k,c,l,h,p,delay,_,x,y⟩ := (index_ratio_iff many ab d N).mpr test
    exact ⟨i,k,l,h,p,delay,x.trans y.symm⟩

end Collatz.Spread

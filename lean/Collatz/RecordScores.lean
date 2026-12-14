import Collatz.IntegerScore

/-!
# What must be checked on a possible winning row?

Consider a strict record for the band at time $t$. Suppose
the counter has gone up strictly from every time $i<t$
within the last $L$ steps. The block reconstruction works
under this weaker hypothesis (`RecordScores`). It does not
require correct comparisons at all pairs on all paths.
This distinction lets us handle small bit lengths with a
short finite check.
-/

namespace Collatz.WordComparison

open WordGrowth BandRecord WordShape

/-- A new band record on a row always sets a new score over the last $L$ steps. -/
def RecordScores (p q k L : Nat) : Prop :=
  ∀ t x, Fresh k t → bits k x → walk t x=M k t →
    ∀ i, i < t → t-i ≤ L → score p q x i < score p q x t

theorem high_winner {N L p q k x t : Nat} (ok : Accurate N L) (sep : Separates p q L)
    (hk : 0 < k) (floor : N ≤ 2^k) (fresh : Fresh k t) (sx : bits k x)
    (win : walk t x=M k t) {i : Nat} (lt : i < t) (time : t-i ≤ L) :
    score p q x i < score p q x t := by
  have high : Floor N t x := fun j le _ =>
    Nat.le_trans floor (outside hk fresh sx win (j+1) (by omega) (by omega))
  have h := Nat.lt_of_le_of_lt ((maximum hk i).2 x sx) (fresh i lt)
  rw [← win] at h
  rcases ok.pair high lt (Nat.le_refl _) time with low|up
  · omega
  exact (sep.later lt (Nat.le_refl _) time).mp up.2

theorem Accurate.records {N L p q k : Nat} (ok : Accurate N L)
    (sep : Separates p q L) (hk : 0 < k) (floor : N ≤ 2^k) :
    RecordScores p q k L :=
  fun _ _ fresh sx win _ lt time => high_winner ok sep hk floor fresh sx win lt time

theorem RecordScores.block {p q k L a n : Nat} (good : RecordScores p q k L)
    (sep : Separates p q L) (hk : 0 < k) (len : n ≤ L) :
    runningMax k (a+n) = max (runningMax k a) (scoreBlock p q k a n) := by
  rw [sep.block len]
  refine Nat.le_antisymm ?_ (Nat.max_le.mpr
    ⟨running_mono hk (by omega),block_le hk a n⟩)
  obtain ⟨t,x,le,fresh,sx,w,e⟩ := record_spec hk (a+n)
  rw [← e]
  by_cases h : t ≤ a
  · exact Nat.le_trans ((running_spec hk _).2 _ h) (Nat.le_max_left _ _)
  let r := t-a
  have rl : r ≤ n := by unfold r; omega
  have rt : a+r=t := by unfold r; omega
  have at_top : best p q (walk a x) r=r := by
    obtain ⟨b,m,_⟩ := firstMax_spec (score p q (walk a x)) r
    unfold best
    refine Nat.le_antisymm b (Nat.le_of_not_gt (fun lt => ?_))
    have low := m r (Nat.le_refl _)
    have up := good t x fresh sx w (a+_) (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left lt a) rt)
      (by omega)
    rw [score_add,← rt,score_add] at up
    omega
  rw [sep.best_eq (Nat.le_trans rl len)] at at_top
  have pos := walk_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1) a
  have v := candidate_mono pos rl
  unfold candidate at v
  rw [at_top,show walk r (walk a x)=walk (a+r) x from (orbit_add _ _ _ _).symm,rt,w] at v
  exact Nat.le_trans (Nat.le_trans v ((band_spec hk
    (fun y => candidate (walk a y) n)).2 _ sx)) (Nat.le_max_right _ _)

/-!
## An earlier exit

Suppose we already know that every row returns below $2^k$
in at most $D$ steps, at some strictly positive time.
A winning row cannot do that until after the record. Thus a
comparison theorem for $D$ steps suffices on this band, even
if the counter itself is used in much longer blocks.
-/

/-- Each original row has a positive-time exit from the region above its band. -/
def ExitBy (k D : Nat) : Prop :=
  ∀ x, bits k x → ∃ i, 0 < i ∧ i ≤ D ∧ walk i x < 2^k

theorem ExitBy.records {k D N L p q : Nat} (exit : ExitBy k D) (hk : 0 < k)
    (ok : Accurate N D) (floor : N ≤ 2^k) (sep : Separates p q L) (room : D ≤ L) :
    RecordScores p q k L := by
  intro t x fresh sx win i lt _
  obtain ⟨v,pos,le,h⟩ := exit _ sx
  have top : t < v := Nat.lt_of_not_ge fun he => Nat.not_le_of_gt h
    (outside hk fresh sx win v pos he)
  have small : Separates p q D :=
    fun r a pr cap => sep r a pr (Nat.le_trans cap room)
  exact high_winner ok small hk floor fresh sx win lt (by omega)

end Collatz.WordComparison

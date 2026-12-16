import Collatz.StreamPrices

/-!
# Could a counter for survival alone use smaller increments?

We need only one answer after $L$ steps. The preceding
optimality proof asked the counter to compare endpoints
at **all** shorter lengths too. Does that impose extra cost?

No. Suppose a counter starts at zero, adds $p-q$ on a rise,
subtracts $q$ on a fall, and accepts exactly when it stayed
strictly positive after every step. If it is correct on all
words of one length $L$, it must give the correct comparisons
even at shorter lengths. To test the comparison for $h$ rises
in $t$ steps, take those rises first, then $t-h$ falls, then
only rises to fill the word. If the score after step $t$ is
positive the whole test succeeds. It is necessary to have
$p>q$ because a word with only rises must pass.

This proves optimality for the specified counter convention,
with size measured by the difference $p$ of its increments.
It does not assert a lower bound on arbitrary Boolean circuits.
-/

namespace Collatz.Survival

open WordComparison Coverage

def Pass (L p q x : Nat) := ∀ t, 0<t → t≤L → q*t<p*oddCount t x

def Correct (L p q : Nat) := ∀ x, (¬Contracts L x) ↔ Pass L p q x

variable {L p q x t h : Nat}

theorem Optimum.correct (best : Optimum L p q) : Correct L p q := by
  intro x
  constructor
  · exact fun no i pos l => (best.separates _ _ pos l).mp ((Coverage.growing.mpr no) i l pos)
  · intro all
    exact Coverage.growing.mp fun i l pos => (best.separates _ _ pos l).mpr (all i pos l)

theorem Correct.up (pos : 0<L) (good : Correct L p q) : q<p := by
  have e := (good _).mp (ones L) 1 (by decide) pos
  have v := Pairs.count_bound 1 (mask L)
  have m := Nat.mul_le_mul_left p v
  omega

def Probe (x t h L : Nat) :=
  (∀ i, i≤t → oddCount i x=min i h) ∧
  (∀ i, t≤i → i≤L → oddCount i x=h+(i-t))

theorem probe (le : t≤L) (fit : h≤t) : ∃ x, Probe x t h L := by
  obtain ⟨v,_,_,a⟩ := DropScan.extend 0 0 t h 0
  simp only [Nat.zero_add,oddCount] at a
  obtain ⟨x,_,b,f⟩ := DropScan.extend t v (L-t) (L-t) 0
  refine ⟨x,fun i l => (b.counts l).trans (a i l),?_⟩
  intro i low high
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [f _ (by omega),a _ (Nat.le_refl _),Nat.min_eq_right fit,Nat.min_eq_left (by omega)]
  simp

theorem Probe.pass (path : Probe x t h L) (pos : 0<t) (le : t≤L) (fit : h≤t)
    (up : q<p) : Pass L p q x ↔ q*t<p*h := by
  constructor
  · intro all
    have e := all t pos le
    rwa [path.1 t (Nat.le_refl _),Nat.min_eq_right fit] at e
  intro high i z bound
  rcases Nat.le_total i t with l|l
  · rw [path.1 i l]
    rcases Nat.le_total i h with a|a
    · rw [Nat.min_eq_left a]
      exact Nat.mul_lt_mul_of_pos_right up z
    rw [Nat.min_eq_right a]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ l) high
  rw [path.2 i l bound,Nat.mul_add]
  have m := Nat.mul_le_mul_right (i-t) (Nat.le_of_lt up)
  have s : q*t+q*(i-t)=q*i := by rw [← Nat.mul_add,Nat.add_sub_of_le l]
  omega

theorem Correct.compares (pos : 0<L) (good : Correct L p q) : Separates p q L := by
  have up := good.up pos
  intro t h tp le
  by_cases fit : h≤t
  · obtain ⟨x,path⟩ := probe le fit
    have best := optimum pos
    exact (best.separates t h tp le).trans
      ((path.pass tp le fit (smaller best.low)).symm.trans
        (((best.correct x).symm).trans ((good x).trans (path.pass tp le fit up))))
  · have hi := Nat.pow_lt_pow_right (by decide : 1<3) (show t<h by omega)
    have l := Nat.pow_le_pow_left (by decide : 2≤3) t
    have u := Nat.mul_lt_mul_of_pos_right up tp
    have v := Nat.mul_le_mul_left p (show t≤h by omega)
    exact iff_of_true (by omega) (by omega)

theorem least (pos : 0<L) (good : Correct L p q) : (price L).1≤p :=
  (optimum pos).least (Nat.lt_of_le_of_lt (Nat.zero_le _) (good.up pos)) (good.compares pos)

end Collatz.Survival

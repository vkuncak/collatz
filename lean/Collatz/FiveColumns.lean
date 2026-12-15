import Collatz.FiveTest
import Collatz.FiveBound

/-!
# Five positions force the entire list

Take two missing positions $b<c<64$. For $c-b\le11$
the estimate of [Chapter 60](Chapter60.html) gives
a shifted gain at most $2^{120}$. At gap six we
used $b\le57$, so $b+(b+6)\le120$. Hence the gap
is at least twelve (`Five.space`).

If five positions are missing, the first is at most
$63-4\cdot12=15$. The search from that position
must reach a listed state. Only the last row of
the table allows even one more missing position
(`Five.small_column`).

It follows that all five must be the displayed set
(`Five.pattern_of`). There is no room for a sixth.
The proof uses the finite calculation of this
chapter and the graph calculation of Chapter 60.
-/

namespace Collatz.Five

open Digit Wrap Overflow

variable {a b c d e j x t : Nat}

theorem small_column (p : 0<x) (h : large t x) (u : b<16)
    (z : ZeroRun b t x) (w : ZeroRun c t x) (l : c<64) :
    c=b ∨ (b=12 ∧ selected c) := by
  have v := late p h
  obtain ⟨i,g,q⟩ := arrives checked u (Quiet.quiet_low z)
  rw [← z.trace i (by omega)] at q
  rcases q with q|⟨k,r⟩
  · exact False.elim (never_low p h z g q)
  have tail (B : Nat) (f : ZeroRun B t x) : ZeroRun B 90 (walk i x) := by
    intro j ll
    rw [walk,← orbit_add]
    exact f _ (by omega)
  exact hit r (tail _ z) (tail _ w) l

theorem space (p : 0<x) (h : large t x)
    (z : ZeroRun b t x) (w : ZeroRun c t x) (l : b<c) (s : c<64) : b+12≤c := by
  by_cases far : b+12≤c
  · exact far
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have k : j≤11 := by omega
  have m : b+Gap.delay b j≤120 := by
    by_cases a : j=6
    · rw [Gap.delay,ite_eq_left a]
      omega
    have := Gap.max_delay (b:=b) k a
    omega
  have q := Nat.le_trans (Gap.bound_gain (by omega : 0<j) k z w)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) m))
  unfold large at h
  omega

theorem five (p : 0<x) (h : large t x) (l₁ : a<b) (l₂ : b<c) (l₃ : c<d)
    (l₄ : d<e) (l₅ : e<64) (v : ZeroRun a t x) (w : ZeroRun b t x)
    (y : ZeroRun c t x) (z : ZeroRun d t x) (q : ZeroRun e t x) :
    a=12 ∧ b=25 ∧ c=37 ∧ d=50 ∧ e=62 := by
  have u : a<16 := by
    have := space p h v w l₁ (by omega)
    have := space p h w y l₂ (by omega)
    have := space p h y z l₃ (by omega)
    have := space p h z q l₄ l₅
    omega
  have B := small_column p h u v w (by omega)
  have C := small_column p h u v y (by omega)
  have D := small_column p h u v z (by omega)
  have E := small_column p h u v q l₅
  unfold selected at *
  omega

def holes (t x : Nat) := (List.range 64).filter fun c => !(joined x t).testBit c

abbrev pattern := [12,25,37,50,62]

theorem mem : b∈holes t x ↔ b<64 ∧ ZeroRun b t x := by
  simp [holes,absent]

theorem sorted (t x : Nat) : (holes t x).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem pattern_of (p : 0<x) (h : large t x) (f : 5≤(holes t x).length) :
    holes t x=pattern := by
  generalize eq : holes t x=L at *
  have u : ∀ b∈L, b<64 ∧ ZeroRun b t x := by
    rw [← eq]
    exact fun _ e => mem.mp e
  have a := sorted t x
  rw [eq] at a
  match L with
  | []|[_]|[_,_]|[_,_,_]|[_,_,_,_] => contradiction
  | A::B::C::D::E::rest =>
    have ha := u A (by simp)
    have hb := u B (by simp)
    have hc := u C (by simp)
    have hd := u D (by simp)
    have he := u E (by simp)
    simp only [List.pairwise_cons,List.forall_mem_cons] at a
    have r := five p h a.1.1 a.2.1.1 a.2.2.1.1 a.2.2.2.1.1 he.1
      ha.2 hb.2 hc.2 hd.2 he.2
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := r
    cases rest with
    | nil => rfl
    | cons g gs =>
      have hg := u g (by simp)
      have k : 62<g := a.2.2.2.2.1 g (by simp)
      have := space p h he.2 hg.2 k hg.1
      omega

end Collatz.Five

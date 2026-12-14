import CollatzAnalysis.Suffix
import CollatzAnalysis.PowerSeparation
import Collatz.IntegralWord

/-!
# An exact comparison beyond the bit length

For a path ending at $3^h 2^L-1$, compare its source with
$2^L-1$. Through $37t+1000\le100(L+h)$, the multiplier alone
decides the question. This is the original prescribed path.
No deletion of an initial part is allowed.

The exponent in the elementary correction bound is $24/65$.
The difference $37/100-24/65=1/1300$ pays for a factor of
$2^{10+\lfloor t/1300\rfloor}$ in the gap estimate.
Several small Farey comparisons suffice before we can invoke
the uniform estimate for arbitrarily large exponents.
-/

namespace CollatzAnalysis.Cofactor

open Collatz Collatz.LastSource Gelfond

theorem weaken {N M c d : ℕ} (g : GapThrough N c) (size : M≤N) (cost : c≤d) :
    GapThrough M d := by
  intro t b ht up le lt
  exact (g t b ht (up.trans size) le lt).trans_le (Nat.mul_le_mul_right _ cost)

theorem row {p q r s N c : ℕ} (cp : 0<c)
    (cert : Farey.check p q r s N (1/c)) : GapThrough (N-1) c := by
  intro t b ht up _ lt
  refine Suffix.from_log cp lt (fun pos => ?_)
  have lower := Farey.lower cert pos (by omega)
  push_cast at lower
  exact lower

/-- This smaller comparison gives a better concrete range at 71 bits. -/
theorem short : GapThrough 232 127 :=
  row (p:=149) (q:=94) (r:=84) (s:=53) (N:=233) (by decide) (by decide +kernel)

theorem first : GapThrough 1299 1023 :=
  row (p:=485) (q:=306) (r:=1054) (s:=665) (N:=1300) (by decide) (by decide +kernel)

theorem second : GapThrough 12999 2047 :=
  row (p:=12079) (q:=7621) (r:=1054) (s:=665) (N:=13000) (by decide) (by decide +kernel)

theorem third : GapThrough 35099 1048575 :=
  row (p:=24727) (q:=15601) (r:=25781) (s:=16266) (N:=35100) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
/-- The exponent for the comparison grows by one every 1300 steps. -/
theorem distance (t : ℕ) : GapThrough t (2^(10+t/1300)-1) := by
  by_cases a : t<1300
  · exact weaken first (by omega) (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤10+t/1300)) 1)
  by_cases b : t<13000
  · exact weaken second (by omega) (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 11≤10+t/1300)) 1)
  by_cases d : t<35100
  · exact weaken third (by omega) (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 20≤10+t/1300)) 1)
  by_cases e : t<431600
  · have lower := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 37≤10+t/1300)
    exact weaken Suffix.bounded (by omega) (by omega)
  have lg : 341≤9+t/1300 := by omega
  have size : t≤(9+t/1300)*2^79 := by omega
  have hi := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 9+t/1300<10+t/1300)
  exact weaken (Suffix.long_gap lg size) (le_refl _) (by omega)

theorem test {t x h A L : ℕ} (ht : 0<t) (size : 2^L≤A)
    (room : 37*t+1000≤100*(L+h)) (hit : walk t x+1=3^h*A) :
    x+1≤A ↔ Gain t x (3^h) := by
  apply WholePath.test ht (distance t) _ hit
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^h) size) 65)
  rw [← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- No assumption on a logarithmic form or on the verified initial interval. -/
theorem mersenne {t x h L : ℕ} (ht : 0<t) (room : 37*t+1000≤100*(L+h))
    (hit : walk t x+1=3^h*2^L) : x+1<2^L ↔ 2^t*3^h<3^oddCount t x :=
  WholePath.mersenne ht (distance t) (by omega) hit

/-- The short row saves three bits in the margin at this size. -/
theorem bits71 {t x h A : ℕ} (ht : 0<t) (up : t≤173)
    (size : 2^71≤A) (hit : walk t x+1=3^h*A) :
    x+1≤A ↔ Gain t x (3^h) := by
  have g : GapThrough t (2^7-1) := weaken short (by omega) (by decide)
  apply WholePath.test ht g _ hit
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^h) size) 65)
  rw [← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-!
## An inverse word test

An inverse search starts with a proposed list of bits and a
desired endpoint. Here *both* requirements are tests on that
input alone. A congruence decides whether an integer inverse
exists. An inequality between powers decides whether it starts
below the specified reference. Neither test enumerates sources.
-/

theorem exact_path {t x h A L : ℕ} (ht : 0<t) (pa : 2≤A) (size : 2^L≤A)
    (room : t≤L+h ∨ 37*t+1000≤100*(L+h)) (hit : walk t x+1=3^h*A) :
    x+1≤A ↔ Gain t x (3^h) := by
  rcases room with a|a
  · have low : 2^t≤2^h*A := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ size)
      rw [← Nat.pow_add,Nat.add_comm]
      exact Nat.pow_le_pow_right (by decide) a
    exact WholePath.short power_gap ht pa low hit
  · exact test ht size a hit

open Coordinated IntegralWord

/-- These are tests on the word and the endpoint only. A source
realizing the word is quantified on just the left side. -/
theorem word {w : List Bool} {y h A L : ℕ} (ht : 0<w.length) (pa : 2≤A)
    (size : 2^L≤A) (room : w.length≤L+h ∨ 37*w.length+1000≤100*(L+h))
    (target : y+1=3^h*A) :
    (∃ x, 0<x ∧ x+1<A ∧ matchesWord x w ∧ walk w.length x=y) ↔
    Integral w y ∧ 2^w.length*3^h<3^rises w := by
  have py : 0<y := by
    have m := Nat.le_mul_of_pos_left A (Nat.pow_pos (n:=h) (by decide : 0<3))
    omega
  have test' (x : ℕ) (f : matchesWord x w) (e : walk w.length x=y) :
      x+1<A ↔ 2^w.length*3^h<3^rises w := by
    have hit : walk w.length x+1=3^h*A := by rw [e,target]
    rw [← (counts f).1]
    exact ⟨fun sm => (exact_path ht pa size room hit).mp (Nat.le_of_lt sm),small hit⟩
  constructor
  · rintro ⟨x,hx,sm,f,e⟩
    exact ⟨(integral_iff py).mpr ⟨x,hx,f,e⟩,(test' x f e).mp sm⟩
  · rintro ⟨d,g⟩
    obtain ⟨x,hx,f,e⟩ := (integral_iff py).mp d
    exact ⟨x,hx,(test' x f e).mpr g,f,e⟩

end CollatzAnalysis.Cofactor

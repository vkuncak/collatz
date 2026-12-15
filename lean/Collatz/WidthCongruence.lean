import Collatz.WidthPeriod

/-!
# One condition at each starting point

Take a word $u$ of length $p>0$ with $h$ odd inputs.
Put $P=3^h$, $Q=2^p$. In exact arithmetic the word
gives $Qy=Px+c$, where $c$ is its additive correction
(`ResidueProduct.C`). For $1111110$ we have
$P=729$, $Q=128$, $c=665$.

Return to the starting state on a $(b+1)$-bit
machine requires
$$
                 Px+c\equiv Qx\pmod{2^{b+1}}.
$$
Since $P-Q$ is odd, the solution is unique modulo
$2^{b+1}$. It must fit in the **lower half**,
$x<2^b$ (`Width.fits`). Put $d=|P-Q|$.

* When $P>Q$, ask for bit $b$ of $-c/d$ to be
  zero (`Width.fits_plus`).
* When $P<Q$, ask for bit $b$ of $-(c+d)/d$
  to be one (`Width.fits_minus`). Indeed the
  needed number $c/d$ is its bitwise complement.
  For a fixed width the complement of $z$ is
  $2^{b+1}-1-z$.

We must make this test for **every rotation**
of the word.
-/

namespace Collatz.Width

open WordGrowth

def agrees (P Q c w x : Nat) := (P*x+c)%2^w=Q*x%2^w

def fits (P Q c b : Nat) := ∃ x<2^b, agrees P Q c (b+1) x

variable {P Q c b w x y d m : Nat}

theorem cancel_add {a t : Nat} : (a+t)%m=a%m ↔ m∣t := by
  constructor
  · intro h
    have k : t + m*(a/m) = m*((a+t)/m) := by
      have := Nat.mod_add_div a m
      have := Nat.mod_add_div (a+t) m
      omega
    have f : m ∣ t+m*(a/m) := ⟨_,k⟩
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub f (Nat.dvd_mul_right m (a/m))
  rintro ⟨q,rfl⟩
  rw [Nat.add_mul_mod_self_left]

theorem plus : agrees (Q+d) Q c w x ↔ 2^w∣d*x+c := by
  unfold agrees
  rw [Nat.add_mul,Nat.add_assoc,cancel_add]

theorem minus (l : x<2^w) :
    agrees P (P+d) c w x ↔ 2^w∣d*(2^w-1-x)+(c+d) := by
  have a : (P+d)*x+(d*(2^w-1-x)+(c+d))=P*x+c+2^w*d := by
    have e : d*x+d*(2^w-1-x)+d=2^w*d := by
      rw [← Nat.mul_add,← Nat.mul_succ,Nat.mul_comm _ d]
      congr 1
      omega
    rw [Nat.add_mul]
    omega
  rw [← cancel_add (a:=(P+d)*x),a,Nat.add_mul_mod_self_left]
  rfl

theorem diff_odd (p : P%2=1) (q : Q%2=0) : (P-Q)%2=1 ∨ (Q-P)%2=1 := by
  omega

theorem agrees_unique (p : P%2=1) (q : Q%2=0)
    (a : x<2^w) (h : agrees P Q c w x) (v : y<2^w) (g : agrees P Q c w y) :
    x=y := by
  by_cases r : Q≤P
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le r
    exact residue_eq (by omega : u%2=1) a v (plus.mp h) (plus.mp g)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le r)
  have e := residue_eq (by omega : u%2=1) (by omega : 2^w-1-x<2^w)
    (by omega : 2^w-1-y<2^w) ((minus a).mp h) ((minus v).mp g)
  omega

theorem fits_plus (odd : d%2=1) : fits (Q+d) Q c b ↔ digit d c b=0 := by
  rw [← lower odd]
  constructor
  · rintro ⟨x,l,h⟩
    have size : x<2^(b+1) := by rw [Nat.pow_succ];omega
    rwa [(binaryRoot_eq odd size).mpr (plus.mp h)]
  intro h
  exact ⟨_,h,plus.mpr (binaryRoot_dvd odd c (b+1))⟩

theorem fits_minus (odd : d%2=1) : fits P (P+d) c b ↔ digit d (c+d) b=1 := by
  have d1 : digit d (c+d) b=1 ↔ ¬ digit d (c+d) b=0 := by unfold digit;omega
  rw [d1,← lower odd]
  have pow := Nat.pow_succ (n:=b) (m:=2)
  constructor
  · rintro ⟨x,l,h⟩
    have size : x<2^(b+1) := by omega
    rw [(binaryRoot_eq odd (by omega : 2^(b+1)-1-x<2^(b+1))).mpr ((minus size).mp h)]
    omega
  intro h
  let z := binaryRoot d (c+d) (b+1)
  have sz : z<2^(b+1) := binaryRoot_lt _ _ _
  change ¬z<2^b at h
  let x := 2^(b+1)-1-z
  refine ⟨x,by unfold x;omega,(minus (by unfold x;omega)).mpr ?_⟩
  rw [show 2^(b+1)-1-x=z by unfold x;omega]
  exact binaryRoot_dvd odd _ _

end Collatz.Width

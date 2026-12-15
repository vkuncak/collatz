import Collatz.InversePass

/-!
# No extra ternary address in the binary table

Cut after $a$ steps and let $y$ be the value there.
We want the next $b$ steps to be testable on **just the
low $b$ bits** of $y$. At each time $i$ after the cut let
$h_i$ be the number of odd steps since the cut. Limit
the rival to $\min(j,h_i)$ odd steps. This last
restriction makes the computation local.

Indeed changing $y$ by a multiple of $2^b$ leaves $h_i$
unchanged for $i\le b$ and changes $T^i y$ by a multiple
of $3^{h_i}$ (`walk_lift`). We now have all the ternary
digits we need (`Competitor.local_digits`). Define
the score required on entry (`Competitor.demand`) by
$$
 \max_{0\le i\le b}
 \{R_{\min(j,h_i)}(T^i y)+47468i-75235h_i\}.
$$
It includes zero at time zero. The incoming score has
to cover this maximum (`Competitor.need`). This can miss
some profitable rivals spanning the cut. It safely keeps
those starts for further work.

With $h$ odd steps before the cut, adding $2^a m$ to the
start adds $3^h m$ to $y$. The [cyclic lookup](Chapter49.html)
again advances by one slot for every new $m$. Only the
test behind each slot changes (`Competitor.rotated`).
-/

namespace Collatz.Competitor

open DropScan

variable {j a b y v i k m h x t : Nat}

def demand (j b y : Nat) := top (fun i =>
  reward (min j (oddCount i y)) (walk i y)+47468*i-75235*oddCount i y) b

theorem need (j a h b y : Nat) :
    demand j b y + 47468*a ≤ 75235*h ↔
    47468*a ≤ 75235*h ∧ ∀ i ≤ b,
      reward (min j (oddCount i y)) (walk i y)+47468*(a+i) ≤ 75235*(h+oddCount i y) := by
  have p := top_le (f:=fun i =>
    reward (min j (oddCount i y)) (walk i y)+47468*i-75235*oddCount i y)
    (n:=b) (b:=75235*h-47468*a)
  unfold demand
  constructor
  · intro z
    refine ⟨by omega,?_⟩
    have l := p.mp (by omega)
    intro i w
    have := l i w
    omega
  rintro ⟨g,u⟩
  have s := p.mpr (fun e l => by have := u e l;omega)
  omega

theorem reward_lift (j h y m : Nat) :
    reward (min j h) (y+3^h*m) = reward (min j h) y := by
  apply periodic
  have p : 3^(min j h) ∣ 3^h*m :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.min_le_right j h)) (Nat.dvd_mul_right _ _)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd p,Nat.add_zero,Nat.mod_mod]

theorem local_digits {y v b : Nat} (p : y%2^b=v%2^b) {i : Nat} (l : i≤b) (j : Nat) :
    oddCount i y=oddCount i v ∧
    reward (min j (oddCount i y)) (walk i y)=reward (min j (oddCount i v)) (walk i v) := by
  have each (y : Nat) :
      oddCount i y=oddCount i (y%2^i) ∧
      reward (min j (oddCount i y)) (walk i y)=
        reward (min j (oddCount i (y%2^i))) (walk i (y%2^i)) := by
    generalize z : y%2^i=r
    have a : y=r+2^i*(y/2^i) := z ▸ (Nat.mod_add_div y (2^i)).symm
    obtain ⟨u,w⟩ := walk_lift i r (y/2^i)
    rw [← a] at u w
    rw [u,w,reward_lift]
    exact ⟨rfl,rfl⟩
  have g := congrArg (·%2^i) p
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)] at g
  have w := each y
  rw [g] at w
  exact ⟨w.1.trans (each v).1.symm,w.2.trans (each v).2.symm⟩

theorem binary (j : Nat) (p : y%2^b=v%2^b) : demand j b y=demand j b v := by
  have mono (r s : Nat) (e : r%2^b=s%2^b) : demand j b r≤demand j b s := by
    unfold demand
    apply top_le.mpr
    intro i l
    obtain ⟨u,w⟩ := local_digits e l j
    rw [w,u]
    exact at_top (fun i => reward (min j (oddCount i s)) (walk i s)+47468*i-75235*oddCount i s) l
  exact Nat.le_antisymm (mono _ _ p) (mono _ _ p.symm)

def mask (j a h b r : Nat) : Bool :=
  decide (demand j b (3^h*r%2^b)+47468*a ≤ 75235*h)

theorem rotate (j a h b y m : Nat) :
    mask j a h b ((phase h b y+m)%2^b)=true ↔
    demand j b (y+3^h*m)+47468*a ≤ 75235*h := by
  rw [mask,decide_eq_true_eq,binary (v:=y+3^h*m) (b:=b) j (by
    rw [Nat.mod_mod,Nat.mul_mod_mod,Nat.mul_add,Nat.add_mod,phase_spec,← Nat.add_mod])]

theorem rotated (j a b x m : Nat) :
    mask j a (oddCount a x) b ((phase (oddCount a x) b (walk a x)+m)%2^b)=true ↔
    47468*a ≤ 75235*oddCount a (x+2^a*m) ∧ ∀ i≤b,
      Safe (min j (oddCount i (walk a (x+2^a*m)))) (a+i) (x+2^a*m) := by
  rw [rotate,← (walk_lift a x m).1,← (walk_lift a x m).2,need]
  simp only [Safe,oddCount_add,walk,orbit_add]

end Collatz.Competitor

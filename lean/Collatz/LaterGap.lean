import Collatz.LastTen

/-!
# Keeping the first two landings apart

A meeting at jump $j$ can hide an earlier one. Once the landing
values agree they have the same future. Suppose instead that the
second landings still differ. What changes in the sharp comparison
of starts?

Let $x>y$ be the two section starts, with a spaced word from $x$.
Measure the rival's excess time $d$ and excess rises $r$ up to the
common landing. We will show that
$$
  d\ge r+7,\qquad 3^r(y+1)\ge 2^r(128x+167).
$$
Here is where the constant comes from. For either exceptional row
of the ten-step test, write $v$ for the input to those ten steps.
Then $v=w+1024u$, where $w$ is 807 or 815, and the endpoint
equation gives $x=20+27u$. Thus
$$
  27(v+1)=8(128x+c),\qquad c=167\text{ or }194.
$$
The visit count rules out the second row. Since the first $r-3$
steps from $y$ are rises, this gives $3^r(y+1)=2^r(128x+167)$
exactly. Agreement is forced by the third landing.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces

private theorem climb_ten {r n y x : Nat} (hr : 3≤r) (eq : n=r-3)
    (rises : oddCount n y=n) (val : 8*(128*x+167)=27*(walk n y+1)) :
    2^r*(128*x+167)=3^r*(y+1) := by
  subst n
  have b := (PeakTail.climb ((no_falls (r-3) y).mp (by unfold falls; omega))).2
  calc
    _ = 2^(r-3)*(8*(128*x+167)) := by
      rw [← Nat.mul_assoc,show 8=2^3 from rfl,← Nat.pow_add,Nat.sub_add_cancel hr]
    _ = 2^(r-3)*(27*(walk (r-3) y+1)) := by rw [val]
    _ = 27*(3^(r-3)*(y+1)) := by rw [← b,Nat.mul_left_comm]
    _ = _ := by
      rw [← Nat.mul_assoc,show 27=3^3 from rfl,← Nat.pow_add,Nat.add_sub_of_le hr]

theorem VisitPair.seven_or_less {x j y d r : Nat}
    (v : VisitPair x (landingTime x j) y (landingTime x j+d))
    (p : Spaced (landingTime x j) x) (less : y<x) (many : 3≤j)
    (apart : orbit landing 2 x≠orbit landing 2 y)
    (h : oddCount (landingTime x j+d) y=oddCount (landingTime x j) x+r) (hi : d≤r+7) :
    d=r+7 ∧ 2^r*(128*x+167)=3^r*(y+1) ∧
      orbit landing 3 x=orbit landing 3 y ∧ landingTime y 3=landingTime x 3+d := by
  obtain ⟨more,_,delay⟩ := smaller_gap p v less
  obtain ⟨s,ps,c,miss⟩ := v.cut p (by omega) h
  obtain ⟨a,m⟩ := State.encode p miss.1 miss.2
  obtain ⟨n,rfl⟩ : ∃ n, d=n+10 := ⟨d-10,by omega⟩
  obtain ⟨w,u,sw,form⟩ : ∃ w u, w<1024 ∧ walk n y=w+1024*u :=
    ⟨_,_,Nat.mod_lt (walk n y) (by decide), (Nat.mod_add_div _ _).symm⟩
  have ep : walk (n+10) y=walk 10 (w+1024*u) := by rw [← form]; exact orbit_add _ _ _ _
  rw [oddCount_add,form] at c
  have small := split_count n y
  have test := ten_cases p v.left sw ps (by omega) (ep ▸ m :
    State.Fits ⟨s,a⟩ (landingTime x j) x (walk 10 (w+1024*u)))
  have z : walk (n+10) y+2^s=3^s*(x+1)+a := m.2.2
  rw [ep,(walk_lift 10 w u).1] at z
  rw [(walk_lift 10 w u).2] at c
  rcases test with ⟨b,mem,low⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact False.elim (apart (v.agree_at p mem m (by decide : 0<2) low (by omega)).1)
  · rw [show oddCount 10 807=7 by decide] at c z
    rw [show walk 10 807=1727 by decide] at z
    exact ⟨by omega,climb_ten (n:=n) (by omega) (by omega) (by omega) (by omega),
      v.agree_at (b:=3) p (by decide) m (by decide) (by decide) many⟩
  · rw [show oddCount 10 815=6 by decide] at c z
    have rises : oddCount n y=n := by omega
    obtain ⟨none,res⟩ := run_visits (.inl (show y%27=20 from v.right)) rises
    rw [form] at res
    have one := one_of_two res
    have count := p.landing_falls v.left
    have l := p.count (Nat.le_refl _)
    have two := missing_visits p v.left (by omega) m
    have both := v.visits
    rw [Nat.add_comm (landingTime x j),arrivals_add,arrivals_add n,form,none,one] at both
    omega

/-!
## Paying for more than seven falls

The ten-step test is no longer needed with eight or more extra
falls. Each fall costs at least $56/29$ in the earlier comparison
(`Spread.Safe.fall_cost`). Since $(56/29)^8>128+167/47$ and
$x\ge47$, the same bound holds strictly. In particular, staying
apart through the third landing costs **at least eight** extra
falls. This is a necessary condition only.
-/

theorem VisitPair.later_gap {x j y d r : Nat}
    (v : VisitPair x (landingTime x j) y (landingTime x j+d))
    (p : Spaced (landingTime x j) x) (less : y<x) (many : 3≤j)
    (apart : orbit landing 2 x≠orbit landing 2 y)
    (h : oddCount (landingTime x j+d) y=oddCount (landingTime x j) x+r) :
    r+7≤d ∧ 2^r*(128*x+167)≤3^r*(y+1) ∧
      (d=r+7 → orbit landing 3 x=orbit landing 3 y ∧ landingTime y 3=landingTime x 3+d) := by
  by_cases lo : d≤r+7
  · obtain ⟨eq,val,meet⟩ := v.seven_or_less p less many apart h lo
    exact ⟨by omega,Nat.le_of_eq val,fun _ => meet⟩
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (show r≤d by omega)
  have a := p.safe.fall_cost (b:=8) (v.far p (by omega) h) v.endpoint h (by omega)
  have b := Nat.mul_le_mul_left (2^r) (v.big p (by omega))
  have c : 0<2^r := Nat.two_pow_pos _
  refine ⟨by omega,Nat.le_of_lt ?_,by omega⟩
  rw [Nat.mul_add,Nat.mul_left_comm _ 128,Nat.mul_comm (2^r) 167]
  rw [Nat.mul_comm (2^r) 47] at b
  omega

theorem VisitPair.later_ratio {x j y d : Nat}
    (v : VisitPair x (landingTime x j) y (landingTime x j+d))
    (p : Spaced (landingTime x j) x) (less : y<x) (many : 3≤j)
    (apart : orbit landing 2 x≠orbit landing 2 y) :
    2^d*(2187*(x+1))<3^d*(y+1) := by
  obtain ⟨more,_,_⟩ := smaller_gap p v less
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (show
    oddCount (landingTime x j) x ≤ oddCount (landingTime x j+d) y by omega)
  obtain ⟨time,bound,_⟩ := v.later_gap p less many apart h
  apply extend_ratio time
  apply (fall_shift r 7 _ _).mpr
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) bound

theorem later_floor {d a b : Nat} (ab : b≤a) (test : 2^d*(2187*a)<3^d*b) : 19≤d := by
  by_cases l : 19≤d
  · exact l
  have table : ∀ i : Fin 19, 3^i.val≤2^i.val*2187 := by decide
  have h : 3^d≤2^d*2187 := table ⟨d,by omega⟩
  rw [← Nat.mul_assoc] at test
  exact False.elim ((Nat.not_le_of_gt test) (Nat.mul_le_mul h ab))

end Collatz.Spread

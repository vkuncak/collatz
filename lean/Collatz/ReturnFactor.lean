import Collatz.FiveFalls
import Collatz.BinaryRoot

/-!
# Solving the two congruences

We want examples where the estimate with five extra falls is
attained, for every number $r\ge3$ of extra rises. Write the
equation from the last section as
$$
  y+1=2^r w,\qquad 32x+35=3^r w.
$$
The only free parameter is now $w$. We need $y$ in the section,
so $2^r w\equiv21\pmod{27}$. The other section condition is
automatic. For $r\ge3$, the second equation forces $x\equiv20$
modulo 27.

The remaining job is to prescribe low bits of $3^r w$. Since
$2\cdot14\equiv1\pmod{27}$, take $d=21\cdot14^r\bmod27$.
Write $w=d+27k$. Any condition $3^r w+b\equiv0\pmod{2^l}$
now has odd coefficient $27\cdot3^r$ in $k$. We can solve it
bit by bit with `WordGrowth.binaryRoot`. The least representative
satisfies $0<w<27\cdot 2^l$ even if $r$ is huge.
-/

namespace Collatz.Spread

open WordGrowth

/-- Solve the section constraint and prescribe $3^rw$ modulo $2^l$.
The extra argument $n$ enumerates the arithmetic progression. -/
def returnFactor (r l b n : Nat) : Nat :=
  let d := 14^r*21%27
  d + 27*(binaryRoot (3^r*27) (3^r*d+b) l+2^l*n)

theorem return_factor (r l b n : Nat) :
    let w := returnFactor r l b n
    27*2^l*n<w ∧ w<27*2^l*(n+1) ∧ (2^r*w)%27=21 ∧ 2^l ∣ 3^r*w+b := by
  intro w
  let d := 14^r*21%27
  let k := binaryRoot (3^r*27) (3^r*d+b) l
  have form : w=d+27*(k+2^l*n) := rfl
  have sec : (2^r*d)%27=21 := by
    unfold d
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mul_pow,Nat.mul_mod,
        Nat.pow_mod,show 2*14%27=1 from rfl,Nat.one_pow]
  have pos : 0<d := by
    by_cases e : d=0
    · rw [e,Nat.mul_zero] at sec; omega
    omega
  have lo : k<2^l := binaryRoot_lt _ _ _
  have hi : d<27 := Nat.mod_lt _ (by decide)
  have odd : (3^r*27)%2=1 := by rw [Nat.mul_mod,odd_three_pow]
  have div : 2^l ∣ 3^r*27*k+(3^r*d+b) := binaryRoot_dvd odd _ _
  rw [form,Nat.mul_add 27, Nat.mul_succ (27*2^l),Nat.mul_assoc 27 (2^l)]
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [← Nat.mul_add 27,Nat.mul_add,Nat.mul_left_comm (2^r) 27,
        Nat.add_mul_mod_self_left,sec]
  · rw [← Nat.mul_add 27,Nat.mul_add,← Nat.mul_assoc (3^r) 27,Nat.mul_add (3^r*27)]
    rw [show 3^r*d+(3^r*27*k+3^r*27*(2^l*n))+b=
      3^r*27*k+(3^r*d+b)+(2^l*(3^r*27*n)) by
        rw [Nat.mul_left_comm (2^l)]; omega]
    exact Nat.dvd_add div (Nat.dvd_mul_right _ _)

/-!
## Two jumps for every surplus

We choose the reference word $1101101$. Its low seven bits are
$x\equiv123\pmod{128}$. For example $1019$ is the first section
value with these bits. The visits are at times 4 and 7. The other
inputs are $1019+3456k$, since $3456=27\cdot128$.

Multiply the bit condition by 32 and add 35. It becomes
$$
  3^r w\equiv3971\equiv-125\pmod{4096}.
$$
Thus $l=12$ and $b=125$ work for **every** $r$. The two familiar
examples now come from the same construction. With $n=0$, taking
$r=5$ gives $w=52017$, while $r=9$ gives $w=70881$.
-/

open VisitPieces

/-- The seven-step reference paths, including the two visits. -/
theorem seven_steps (m : Nat) :
    let x := 1019+3456*m
    Spaced 7 x ∧ InS x ∧ block 7 x=3 ∧ early 4 (walk 3 x) ∧
    arrivals 7 x=2 ∧ oddCount 7 x=5 ∧ walk 7 x=1937+6561*m ∧ InS (walk 7 x) := by
  intro x
  have p : Spaced 7 1019 := by
    have f : ∀ i : Fin 7, walk i.val 1019%2=0 → i.val=2 ∨ i.val=5 := by decide
    intro i l e
    have a : i=2 ∨ i=5 := f ⟨i,l⟩ e
    refine ⟨by omega,?_⟩
    intro j ij h g
    have b : j=2 ∨ j=5 := f ⟨j,h⟩ g
    omega
  have lift : x=1019+2^7*(27*m) := by unfold x; omega
  have fit : block 7 x=3 := by
    unfold block
    rw [lift,parity_lift (by decide : 2<7)]
    decide
  have later : early 4 (walk 3 x) := by
    rw [lift,walk_lift_section _ _ _ _ (by decide)]
    have eq : walk 3 1019+27*(3^(oddCount 3 1019)*(2^(7-3)*m))=
        1147+2^3*(486*m) := by
      change 1147+27*(3^2*(16*m))=_
      omega
    rw [eq]
    change 0<3-oddCount 3 _
    rw [(walk_lift _ _ _).2]
    decide
  have h : arrivals 7 1019=2 ∧ oddCount 7 1019=5 ∧ walk 7 1019=1937 := by decide
  refine ⟨lift.symm ▸ p.lift _,by unfold InS x; omega,fit,later,?_⟩
  rw [lift,arrivals_lift,(walk_lift _ _ _).1,(walk_lift _ _ _).2,h.1,h.2.1,h.2.2]
  unfold InS
  omega

/-- Recover the two input integers from the common factor. -/
theorem solve_seven {r w : Nat} (hr : 3≤r)
    (sec : 2^r*w%27=21) (bits : 2^12 ∣ 3^r*w+125) :
    ∃ m y, 32*(1019+3456*m)+35=3^r*w ∧ y+1=2^r*w ∧ InS y := by
  have div : 27 ∣ 3^r*w := Nat.dvd_trans (Nat.pow_dvd_pow 3 hr) (Nat.dvd_mul_right _ _)
  refine ⟨(3^r*w)/110592,2^r*w-1,?_,by omega,by unfold InS; omega⟩
  omega

/-!
## Reading the two clocks

If a pair of paths ends at a section value, the number of visits
determines the number of jumps for both paths. We can use
`VisitPieces.time_exact` separately for each of them. Nothing in
this step requires agreement of the balances.
-/

theorem VisitPair.landing_times {x t y u j : Nat} (v : VisitPair x t y u)
    (count : arrivals t x=j) (sec : InS (walk t x)) :
    landingTime x j=t ∧ landingTime y j=u ∧
    orbit landing j x=walk t x ∧ orbit landing j y=walk t x := by
  have a : x%27=20 := v.left
  have b : y%27=20 := v.right
  have mem : InS (walk u y) := by rw [v.endpoint]; exact sec
  obtain ⟨xt,xw⟩ := time_exact (by omega) sec
  obtain ⟨yt,yw⟩ := time_exact (by omega) mem
  rw [count] at xt xw
  rw [v.visits,count] at yt yw
  exact ⟨xt,yt,xw,yw.trans v.endpoint⟩

/-- Both time and size bounds are attained together, for every allowed
rise surplus. Increasing $n$ increases the two inputs without bound. -/
theorem equality_family (r n : Nat) (hr : 3≤r) :
    let w := returnFactor r 12 125 n
    ∃ x y, 32*x+35=3^r*w ∧ y+1=2^r*w ∧
      Spaced 7 x ∧ VisitPair x 7 y (r+12) ∧
      oddCount 7 x=5 ∧ oddCount (r+12) y=5+r ∧
      landingTime x 2=7 ∧ landingTime y 2=r+12 ∧
      orbit landing 2 x=orbit landing 2 y ∧ InS (orbit landing 2 x) := by
  intro w
  obtain ⟨_,_,sec,bits⟩ := return_factor r 12 125 n
  obtain ⟨m,y,ex,ey,a⟩ := solve_seven hr sec bits
  let x := 1019+3456*m
  obtain ⟨p,s,bl,ea,vis,odd,_,target⟩ := seven_steps m
  have eq : 3^r*(y+1)=2^r*(32*x+35) := by
    rw [ey,Nat.mul_left_comm]
    exact congrArg (2^r*·) ex.symm
  obtain ⟨v,h⟩ := make_five p s a eq bl ea
  rw [show 7+(r+5)=r+12 by omega] at v h
  obtain ⟨xt,yt,xw,yw⟩ := v.landing_times vis target
  exact ⟨x,y,ex,ey,p,v,odd,h.trans (congrArg (·+r) odd),xt,yt,
    xw.trans yw.symm,by rw [xw]; exact target⟩

/-!
## An unbounded ratio at the second return

We now know the full range of the size comparison. The second
return can agree even when the ratio of the starts exceeds any
prescribed power of two. For $r=9+2k$, use
$(3/2)^9>32$ and $(3/2)^2>2$. The slack in the first inequality
also pays for the constant 35. Given a cutoff $N$ on the smaller
start, choose $n=N+1$ in `Spread.returnFactor`.

There is no claim that the paths complete their second returns
at the same shortcut time. Their two clocks differ by $14+2k$
steps. At $k=0$ this proves sharpness for arbitrarily large inputs.
-/

theorem factor_gap {k x y : Nat}
    (eq : 3^(9+2*k)*(y+1)=2^(9+2*k)*(32*x+35)) :
    2^k*y<x := by
  have bound : 2^(2*k)*2^k≤3^(2*k) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have large := Nat.mul_le_mul_right (y+1) bound
  have pos := Nat.two_pow_pos (2*k)
  have low : 2^(2*k)≤2^(2*k)*2^k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [Nat.mul_add,Nat.mul_one] at large
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc 19683,Nat.mul_assoc 512] at eq
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2*k))
  rw [← Nat.mul_assoc]
  rw [Nat.mul_add (2^(2*k)),Nat.mul_left_comm _ 32,Nat.mul_comm (2^(2*k)) 35] at eq
  omega

theorem distant_pair (k N : Nat) :
    ∃ x y, N<y ∧ 2^k*y<x ∧ InS x ∧ InS y ∧ Spaced 7 x ∧
      landingTime x 2=7 ∧ landingTime y 2=21+2*k ∧
      orbit landing 2 x=orbit landing 2 y ∧ InS (orbit landing 2 x) := by
  let r := 9+2*k
  let w := returnFactor r 12 125 (N+1)
  obtain ⟨x,y,ex,ey,p,v,_,_,xt,yt,z,s⟩ := equality_family r (N+1) (by unfold r; omega)
  have eq : 3^r*(y+1)=2^r*(32*x+35) := by rw [ey,ex,Nat.mul_left_comm]
  have lower : 27*2^12*(N+1)<w := (return_factor r 12 125 (N+1)).1
  have big : w≤2^r*w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have size : N<y := by change y+1=2^r*w at ey; omega
  exact ⟨x,y,size,factor_gap eq,v.left,v.right,p,xt,by unfold r at yt; omega,z,s⟩

end Collatz.Spread

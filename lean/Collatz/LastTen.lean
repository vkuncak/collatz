import Collatz.AgreementLimit
import Collatz.RationalDigits

/-!
# Which cases can survive two jumps?

Suppose that the rival uses $r$ extra rises and $f$ extra falls,
with $f\le7$. Write $d=r+f$. The initial $d$ steps from the rival
contain $r+s$ rises and $f-s$ falls (`Spread.VisitPair.cut`).
Since the rival is smaller, $d\ge14$. The last ten steps of this
piece contain at least $s+3$ rises. By the [digit rule](results.html#r-rational-digits)
the last ten parity choices determine the final $s+3$ digits. This
is enough to recover the offset $a$ because $x$ is known modulo 27.

Use the input $w$ modulo $2^{10}$, so we need just 1024 rows.
After excluding impossible states, any row outside the following
two has a bound of at most two falls.

| $w$ | Last ten steps | $s$ | $a$ | Rises in these ten steps |
| --- | --- | --- | --- | --- |
| 807 | $1110110011$ | 4 | 42 | 7 |
| 815 | $1111010100$ | 3 | 22 | 6 |

Each exception has exactly $s+3$ rises. Thus $f$ must be seven,
all preceding steps in the initial piece are rises, and the
remaining bound is three falls.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces Padded

def byTwo (q : State) : Bool :=
  limits.any (fun row => decide (row.1=q ∧ row.2≤2))

def checkTen (w s : Nat) : Bool :=
  if s+3≤oddCount 10 w then
    let a := (walk 10 w + 2^s + 6*3^s) % (27*3^s)
    let q : State := ⟨s,a⟩
    if q.Valid then
      decide (q ∈ blocked) || byTwo q ||
        decide ((w=807 ∧ s=4 ∧ a=42) ∨ (w=815 ∧ s=3 ∧ a=22))
    else true
  else true

set_option maxRecDepth 16384 in
theorem ten_checked : ∀ w : Fin 1024, ∀ i : Fin 7, checkTen w.val (i.val+1)=true := by
  decide +kernel

/-- A parity word fixes the last $k$ digits as soon as it contains $k$ rises. -/
theorem fixed_suffix {n w k : Nat} (h : k≤oddCount n w) (u : Nat) :
    RationalDigits.digits k (walk n (w+2^n*u)) = RationalDigits.digits k (walk n w) := by
  rw [(walk_lift n w u).1, RationalDigits.digits_add_iff]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 3 h) (Nat.dvd_mul_right _ _)

theorem ten_cases {x t w u s a : Nat} (p : Spaced t x) (mem : InS x)
    (sw : w<1024) (ps : 0<s) (h : s+3≤oddCount 10 (w+1024*u))
    (m : State.Fits ⟨s,a⟩ t x (walk 10 (w+1024*u))) :
    within ⟨s,a⟩ 2 ∨ (w=807 ∧ s=4 ∧ a=42) ∨ (w=815 ∧ s=3 ∧ a=22) := by
  have v := State.valid p m
  have live : (⟨s,a⟩ : State) ∉ blocked := fun bad => State.reject blocked_closed bad p m
  have high : s+3≤oddCount 10 w := (walk_lift 10 w u).2 ▸ h
  have eq : walk 10 (w+2^10*u)+2^s=3^s*(x+1)+a := m.2.2
  have val := offset_mod mem v eq
  have md := (RationalDigits.digits_iff _ _ _).mp (fixed_suffix high u)
  rw [Nat.pow_add,Nat.mul_comm (3^s) (3^3),show 3^3=27 by decide] at md
  have suff : (walk 10 w + 2^s + 6*3^s) % (27*3^s)=a := by
    rw [Nat.add_assoc,Nat.add_mod,← md,← Nat.add_mod,← Nat.add_assoc]
    exact val
  have lim : s≤7 := by have := split_count 10 w; omega
  have tab : checkTen w s=true := by
    have row := ten_checked ⟨w,sw⟩ ⟨s-1,by omega⟩
    change checkTen w (s-1+1)=true at row
    rwa [Nat.sub_add_cancel ps] at row
  simp only [checkTen,high,↓reduceIte,suff,v,live,decide_false,Bool.false_or,
    Bool.or_eq_true,decide_eq_true_eq] at tab
  refine tab.imp_left ?_
  intro test
  obtain ⟨⟨q,c⟩,hs,hc⟩ := List.any_eq_true.mp test
  obtain ⟨rfl,lo⟩ := (of_decide_eq_true hc : q=⟨s,a⟩ ∧ c≤2)
  exact ⟨c,hs,lo⟩

/-!
## Accounting for the two missing visits

The second row can be ruled out by counting visits. At $(3,22)$
we have $z=27x+41$. Its first two reference blocks must be $110$
and $110$, and the next step must be a rise. These seven steps visit
the section twice from $x$ and zero times from $z$. Thereafter the
two values have the form $u,3u+2$ with $u\in S$, and the remaining
visit counts agree by `Spread.three_visits`. The ten-step word
starting at 815 modulo 1024 supplies only one of the missing visits.
-/

private theorem arith (n i l : Nat) (r : n%27=20) (e : n=3+8*i) (h : 4+9*i=3+8*l)
    (o : (4+9*l)%2=1) : n=1019+3456*(n/3456) := by
  have o1 : l=2*(l/2)+1 := by
    clear r h e
    rw [Nat.add_mod,Nat.mul_mod] at o
    have m : l%2=1 := by simpa using o
    omega
  have rn : n=20+27*(n/27) := by clear o e h o1; omega
  clear o r
  have e1 : 9*i+1=16*(l/2)+8 := by omega
  clear o1 h
  have e2 : i+16*(5*i)=15+16*(3+9*(l/2)) := by omega
  have shift : i=15+16*(i/16) := by
    clear e e1 rn
    have z : i%16=15 := by
      have m := congrArg (·%16) e2
      simpa using m
    omega
  clear e1 e2
  have bit : n=123+128*(i/16) := by omega
  clear e shift
  have iz : 23*n=23*20+27*(23*(n/27)) := by omega
  have j : i/16+27*(88+109*(i/16))=7+27*(23*(n/27)) := by omega
  have p : (i/16)%27=7 := by
    have z := congrArg (·%27) j
    simpa using z
  clear j iz rn
  have shape : n=1019+3456*(i/16/27) := by omega
  rw [shape,Nat.add_mul_div_left _ _ (by decide : 0<3456)]
  simp

theorem missing_visits {t x z : Nat} (p : Spaced t x) (mem : InS x)
    (len : 7≤t) (m : State.Fits ⟨3,22⟩ t x z) : arrivals t z+2=arrivals t x := by
  have pos : 0<t := by omega
  obtain ⟨q,e,fit⟩ := State.progress p pos m
  have tail := (p.next pos).2.2.2.1
  have b : block t x=3 := by
    rcases block_cases t x with a|a
    · rw [a,show (⟨3,22⟩:State).take 1=some ⟨2,11⟩ by decide] at e
      cases e
      exact False.elim (State.reject blocked_closed (by decide) tail fit)
    exact a
  rw [b] at fit tail
  rw [b,show (⟨3,22⟩:State).take 3=some ⟨2,5⟩ by decide] at e
  cases e
  have val : walk 3 z+4=9*(walk 3 x+1)+5 := fit.2.2
  have bb : block (t-3) (walk 3 x)=3 := by
    rcases (two_missing tail).mp ⟨fit.1,fit.2.1⟩ with a|a|a|a <;> omega
  obtain ⟨u,ux⟩ := State.block_lift p pos
  rw [b] at ux
  obtain ⟨v,vx⟩ := State.block_lift tail (by omega)
  rw [bb] at vx
  have next := (tail.next (by omega)).2.2.2.1
  rw [bb] at next
  have odd := next.head.1 (by omega)
  have ex : walk 3 x=4+9*u := by
    rw [ux,(walk_lift 3 3 u).1]; rfl
  have ey : walk 3 (walk 3 x)=4+9*v := by
    rw [vx,(walk_lift 3 3 v).1]; rfl
  have a : 27*x+41=z := by have t0 : z+8=27*(x+1)+22 := m.2.2; omega
  have cl : 4+9*u=3+8*v := ex.symm.trans vx
  rw [ey] at odd
  obtain ⟨k,eq⟩ : ∃ k, x=1019+3456*k := ⟨_,arith x u v mem ux cl odd⟩
  have xform : x=1019+2^7*(27*k) := by omega
  have zform : z=27554+2^7*(27*(27*k)) := by omega
  have data : arrivals 7 1019=2 ∧ walk 7 1019=1937 ∧ oddCount 7 1019=5 ∧
      arrivals 7 27554=0 ∧ walk 7 27554=5813 ∧ oddCount 7 27554=3 := by decide
  obtain ⟨ax,wx,cx,az,wz,cz⟩ := data
  have hit : walk 7 x%27=20 := by
    rw [xform,(walk_lift _ _ _).1,wx,cx]
    omega
  have link : walk 7 z=3*walk 7 x+2 := by
    rw [xform,zform,(walk_lift _ _ _).1,(walk_lift _ _ _).1,wx,cx,wz,cz]
    omega
  have rest := three_visits (p.safe.drop len) (.inl hit)
  rw [← Nat.add_sub_of_le len,arrivals_add,arrivals_add,link,rest,xform,zform,
    arrivals_lift,arrivals_lift,ax,az]
  omega

theorem one_of_two {u : Nat}
    (mem : (815+1024*u)%27=20 ∨ (815+1024*u)%27=17 ∨ (815+1024*u)%27=26) :
    arrivals 10 (815+1024*u)=1 := by
  have cases : ∃ k, u=3+27*k ∨ u=6+27*k ∨ u=21+27*k := ⟨u/27,by omega⟩
  obtain ⟨k,h|h|h⟩ := cases
  · rw [show 815+1024*u=3887+2^10*(27*k) by omega,arrivals_lift]; decide
  · rw [show 815+1024*u=6959+2^10*(27*k) by omega,arrivals_lift]; decide
  · rw [show 815+1024*u=22319+2^10*(27*k) by omega,arrivals_lift]; decide

end Collatz.Spread

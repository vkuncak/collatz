import Collatz.ArrivalScreen

/-!
# Matching the number of visits costs ten extra steps

Two competitors survived the prefix test (`Spread.short_prefixes`).
At the cut one stands at $3x+2$ and the other at $9x+10$. Each
has already made one visit to $S=20+27\mathbb N$. The question is
whether it can make **one fewer visit** than the reference during
the remaining $t$ steps (`VisitPieces.arrivals`).

The first competitor cannot. While the input $x$ rises, the input
$3x+2$ rises too, and the two new inputs still have that relation.
The possible reference residues are 20, 17 and 26. Neither path
enters $S$ on those rises. The first fall on each side goes to
$T(x)$ and $3T(x)+1$ respectively. Neither is a visit. If there
is another step, the spacing rule makes the reference rise and
the rival fall. The paths now coincide.
-/

namespace Collatz.Spread

open VisitPieces Padded

theorem three_visits {x t : Nat} (p : Safe t x)
    (a : x%27=20 ∨ x%27=17 ∨ x%27=26) :
    arrivals t (3*x+2)=arrivals t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [arrivals,arrivals]
    by_cases even : x%2=0
    · have eq : T (3*x+2)=3*T x+1 := by
        unfold T
        rw [ite_eq_left even,ite_eq_left (by omega)]
        omega
      have res : T x%27=10 ∨ T x%27=22 ∨ T x%27=13 := by
        unfold T
        rw [ite_eq_left even]
        omega
      unfold arriving
      rw [eq,ite_eq_right (by omega),ite_eq_right (by omega)]
      cases t with
      | zero => rfl
      | succ t =>
        have up : T x%2=1 := (p.first even).2.1 (by omega)
        have step : T (3*T x+1) = T (T x) := by
          conv => lhs; rw [T,ite_eq_left (by omega)]
          conv => rhs; rw [T,ite_eq_right (by omega)]
        rw [arrivals,arrivals,arriving,arriving,step]
    have eq : T (3*x+2)=3*T x+2 := by
      unfold T
      rw [ite_eq_right even,ite_eq_right (by omega)]
      omega
    have res : T x%27=17 ∨ T x%27=26 := by
      unfold T
      rw [ite_eq_right even]
      omega
    unfold arriving
    rw [eq,ite_eq_right (by omega),ite_eq_right (by omega),ih p.tail (.inr res)]

/-!
## Where a rival can lose a visit

For $9x+10$ to be a rival with two missing rises the reference
must begin $110$ and later have a fall followed by another step
(`Spread.two_missing`). Hence it begins $1101$. This is where
the two paths can differ by one visit. The residues are
$$
 \begin{array}{crrrrr}
 \text{reference}&20&17&26&13&20\\
 \text{rival}&1&2&1&14&8 .
 \end{array}
$$
At the end of this table, if the reference is at $w$, the
rival is at $3w+2$. From then on their visit counts agree by
the preceding argument.
-/

private theorem four_class {x z : Nat} (a : 8*z=9*x+5) (odd : z%2=1)
    (sec : x%27=20) : ∃ k, x=155+432*k := by
  exact ⟨76*(x/27)+55-5*(z/2),by omega⟩

theorem first_four {t x : Nat} (p : Spaced t x) (s : InS x)
    (b : block t x=3) (l : 4≤t) : ∃ k, x=155+432*k := by
  have u := p.head.1 (by omega)
  have v := p.head.2 (by omega)
  have w : T (T x)%2=0 := by
    unfold block at b
    split at b
    · rename_i h
      exact h.2
    omega
  have q : T (T (T x))%2=1 := (p.safe 2 (by omega) w).2.1 (by omega)
  have a : 2*T x=3*x+1 := by rw [T,ite_eq_right (by omega)]; omega
  have d : 2*T (T x)=3*T x+1 := by rw [T,ite_eq_right (by omega)]; omega
  have e : 2*T (T (T x))=T (T x) := by rw [T,ite_eq_left w]; omega
  apply four_class _ q s
  omega

theorem nine_visits {t x : Nat} (p : Spaced t x) (s : InS x)
    (b : block t x=3) (l : 4≤t) :
    arrivals t (9*x+10)+1=arrivals t x := by
  obtain ⟨k,rfl⟩ := first_four p s b l
  have base : walk 4 155=263 ∧ oddCount 4 155=3 ∧ arrivals 4 155=1 ∧
      walk 4 1405=791 ∧ oddCount 4 1405=2 ∧ arrivals 4 1405=0 := by decide
  obtain ⟨xw,xh,xv,yw,yh,yv⟩ := base
  have tail := p.safe.drop l
  have xx : 155+432*k=155+2^4*(27*k) := by omega
  have yy : 9*(155+432*k)+10=1405+2^4*(27*(9*k)) := by omega
  rw [xx,(walk_lift _ _ _).1,xw,xh,show 263+3^3*(27*k)=263+729*k by omega] at tail
  have agree := three_visits tail (.inl (by omega))
  rw [← Nat.add_sub_of_le l,arrivals_add,arrivals_add,yy,xx,arrivals_lift,arrivals_lift,
    (walk_lift _ _ _).1,(walk_lift _ _ _).1,xw,xh,xv,yw,yh,yv,
    show 791+3^2*(27*(9*k))=3*(263+729*k)+2 by omega,
    show 263+3^3*(27*k)=263+729*k by omega,agree]
  omega

/-!
## Exactly when ten steps work

The complete test below uses two pieces of the word. The first block
must be $110$ (`Spread.block`). After removing it the word must contain
a fall before its last step (`Spread.early`). There is also a condition
on the start. For some $k\ge0$ we must have
$$
       x=1343+6561k,\qquad y=5663+27648k.
$$
For these starts and precisely those words, the rival matches in
ten extra steps. Its path is allowed to have adjacent falls.
-/

private theorem left_impossible {t k : Nat} (p : Spaced t (5393+6561*k))
    (m : ArrivalMatch (5393+6561*k) t (22727+27648*k) (t+10)) : False := by
  have v := m.visits
  obtain ⟨ep,_,count⟩ := visit_prefix_left k
  have s : (5393+6561*k)%27=20 := m.start
  rw [Nat.add_comm,arrivals_add,count,ep,
    show 16181+19683*k=3*(5393+6561*k)+2 by omega,three_visits p.safe (.inl s)] at v
  omega

theorem ten_iff {t x y : Nat} (p : Spaced t x) :
    ArrivalMatch x t y (t+10) ↔
      (∃ k, x=1343+6561*k ∧ y=5663+27648*k) ∧
       block t x=3 ∧ early (t-3) (walk 3 x) := by
  constructor
  · intro m
    obtain ⟨_,k,c⟩ := short_prefixes (e:=5) p m (by decide) (by decide)
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (left_impossible p m)
    refine ⟨⟨k,rfl,rfl⟩,?_⟩
    obtain ⟨r,_,h,d⟩ := (extra_iff (e:=5) p).mp m.meet
    obtain ⟨ep,count,_⟩ := visit_prefix_right k
    change oddCount 10 _=5+r at h
    change Missing t _ (walk 10 _) r at d
    rw [count] at h
    rw [ep,show r=2 by omega] at d
    rcases (two_missing p).mp d with h|h|h|h
    · omega
    · omega
    · omega
    · exact h.2
  rintro ⟨⟨k,rfl,rfl⟩,b,a⟩
  have s : InS (1343+6561*k) := by unfold InS; omega
  have len : 4≤t := by
    by_cases l : 4≤t
    · exact l
    unfold early at a
    rw [show t-3=0 by omega] at a
    simp [WordGrowth.falls,oddCount] at a
  have h := nine_visits p s b len
  obtain ⟨ep,count,v⟩ := visit_prefix_right k
  have z : walk 10 (5663+27648*k)=9*(1343+6561*k)+10 := by rw [ep]; omega
  refine ⟨s,by unfold InS; omega,?_,?_⟩
  · apply (extra_iff (e:=5) p).mpr
    refine ⟨2,by decide,count,?_⟩
    exact (two_missing p).mpr (.inr (.inr (.inr ⟨.inr z,b,a⟩)))
  · rw [Nat.add_comm,arrivals_add,v,z,Nat.add_comm,h]

/-!
## The same gap in size and time

Substitution gives $243y=1024x+877$. Could a rival that takes
**more** time start closer? For twelve extra steps the general
price of time (`Spread.Safe.balance_price`) gives
$$ 4096(x+1)\le729(y+64). $$
This is already enough because any positive-length reference
starts at an odd member of $S$, so $x\ge47$. From fourteen extra
steps on we use the bound $64^7x\le51^7(y+1)$
(`Spread.Safe.after`). The two estimates are complementary.
The first has the better exponential factor, but its additive
allowance eventually gets too large.
-/

theorem beyond_ten {t x y u : Nat} (p : Spaced t x) (big : 47≤x)
    (m : Meets x t y u) (past : t+12≤u) :
    1024*x+877<243*y := by
  by_cases l : t+14≤u
  · have := p.safe.after (b:=7) (by omega) m l
    omega
  have diff := m.diff
  rw [show u=t+2*6 by omega] at m
  have := p.safe.balance_price m
  omega

/-- On any spaced path from the section, the earliest possible distinct
competitor matching endpoint, balance and visits is also the smallest.
The middle case is characterized by `ten_iff`. -/
theorem arrival_gap {t x y u : Nat} (p : Spaced t x) (m : ArrivalMatch x t y u) :
    (y=x ∧ u=t) ∨
    (t+10=u ∧ 1024*x+877=243*y) ∨
    (t+12≤u ∧ 1024*x+877<243*y) := by
  by_cases pos : 0<t
  · have big : 47≤x := by
      have s : x%27=20 := m.start
      have := p.head.1 pos
      omega
    rcases same_visits p (by omega) m.start m.rival m.meet m.visits with g|⟨l,_⟩
    · exact .inl g
    by_cases late : t+12≤u
    · exact .inr (.inr ⟨late,beyond_ten p big m.meet late⟩)
    have diff := m.meet.diff
    let e := (u-t)/2
    have time : u=t+2*e := by unfold e; omega
    have value := (short_prefixes (e:=e) p (time ▸ m)
      (by unfold e; omega) (by unfold e; omega)).1
    have mt : ArrivalMatch x t y (t+10) := (show u=t+10 by omega) ▸ m
    obtain ⟨⟨k,rfl,rfl⟩,_⟩ := (ten_iff p).mp mt
    exact .inr (.inl ⟨by omega,by omega⟩)
  have zero : t=0 := by omega
  subst t
  have ep : walk u y=x := m.meet.1
  by_cases l : 0<u
  · have v : arrivals u y=0 := m.visits
    have := positive_arrivals l (show InS (walk u y) by rw [ep]; exact m.start)
    omega
  have u0 : u=0 := by omega
  subst u
  exact .inl ⟨ep,rfl⟩

end Collatz.Spread

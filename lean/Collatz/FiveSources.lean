import Collatz.Index
import Collatz.VisitPieces
import Collatz.TwoDeficits
import Collatz.TwoRivals

/-!
# Bringing a competitor back to the section

Return to the section $S$ of numbers congruent to $20$ modulo 27 (`InS`).
Start at $x\in S$ with $x>26$ and take $t$ steps, with at least two rises
before every fall (`Spread.Spaced`). Consider all other starts $y$ from which
we can reach the same endpoint with the same balance, the number of rises
minus the number of falls (`Padded.Meets`).

How soon can such a rival itself belong to $S$? We first list all competitors,
from any residue class, up through four extra steps (`Spread.Menu`). A growth
bound on the part we cut off then shows that this list is also complete for
$9y\le16x$, even with no time limit (`Spread.FirstFive`).
-/

namespace Collatz.Spread

open WordGrowth Padded

theorem Spaced.prefix {t x i : Nat} (p : Spaced t x) (le : i≤t) :
    Spaced i x := by
  intro j lt f
  obtain ⟨a,b⟩ := p j (by omega) f
  exact ⟨a,fun k l h => b k l (by omega)⟩

theorem Spaced.fastest {t x y u : Nat} (p : Spaced t x)
    (m : Meets x t y u) (short : u≤t) : y=x ∧ u=t := by
  have ep := m.1
  have bal := m.2
  unfold Record.excess at bal
  have a := (earlier p.safe short ep).1
  have b := oddCount_add (t-u) u x
  rw [Nat.sub_add_cancel short] at b
  have := p.count (show t-u≤t by omega)
  have := split_count (t-u) x
  have e : u=t := by omega
  subst u
  exact ⟨(optimal p.safe).2 p.head y ep (by omega),rfl⟩

/-!
## Removing the extra steps

At $2e$ extra steps the rival has $e$ extra rises in total.
If its first $2e$ steps use $e+r$ rises, the remaining word
has exactly $r$ fewer rises than ours. Dominance gives $r\ge0$.
This reduces the question to the previous section for $e\le2$.
-/

theorem extra_iff {t x y e : Nat} (p : Spaced t x) :
    Meets x t y (t+2*e) ↔ ∃ r, r≤e ∧ oddCount (2*e) y=e+r ∧
      Missing t x (walk (2*e) y) r := by
  unfold Meets Record.excess
  rw [Nat.add_comm t,oddCount_add]
  have eq : walk (2*e+t) y=walk t (walk (2*e) y) := orbit_add _ _ _ _
  rw [eq]
  constructor
  · rintro ⟨ep,b⟩
    obtain ⟨r,c,_⟩ := (optimal p.safe).1 _ ep
    have := split_count (2*e) y
    exact ⟨r,by omega,by omega,ep,c⟩
  rintro ⟨r,_,h,ep,b⟩
  exact ⟨ep,by omega⟩

theorem zero_missing {t x z : Nat} (p : Spaced t x) :
    Missing t x z 0 ↔ z=x := by
  constructor
  · exact fun h => (optimal p.safe).2 p.head z h.1 h.2
  rintro rfl
  exact ⟨rfl,rfl⟩

private theorem pair (y : Nat) :
    (oddCount 2 y=0 ∧ 4*walk 2 y=y) ∨
    (oddCount 2 y=1 ∧ (4*walk 2 y=3*y+1 ∨ 4*walk 2 y=3*y+2)) ∨
    (oddCount 2 y=2 ∧ 4*walk 2 y=9*y+5) := by
  simp only [oddCount,walk,orbit]
  have a (x : Nat) : (x%2=0 ∧ 2*T x=x) ∨ (x%2=1 ∧ 2*T x=3*x+1) := by
    unfold T
    split <;> omega
  rcases a y with ⟨b,c⟩|⟨b,c⟩ <;>
    rcases a (T y) with ⟨d,e⟩|⟨d,e⟩ <;> omega

theorem extra_two {t x y : Nat} (p : Spaced t x) (a : InS x) :
    Meets x t y (t+2) ↔ 3*y+2=4*x ∨ (3*y=4*x+1 ∧ early t x) := by
  rw [show t+2=t+2*1 by rfl,extra_iff p,Nat.mul_one]
  unfold InS at a
  have b := pair y
  constructor
  · rintro ⟨r,le,h,d⟩
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · rw [zero_missing p] at d
      omega
    rw [one_missing p] at d
    rcases d with ⟨f,g⟩|⟨f,g⟩
    · have : 9*y+1=12*x := by omega
      have : 3*(3*y)+1=3*(4*x) := by omega
      omega
    exact .inr ⟨by omega,g⟩
  rintro (e|⟨e,f⟩)
  · refine ⟨0,by decide,by omega,(zero_missing p).2 ?_⟩
    omega
  refine ⟨1,by decide,by omega,(one_missing p).2 (.inr ⟨?_,f⟩)⟩
  omega

/-!
## Four extra steps

Only two four-letter prefixes survive. Both come straight
back to $x$, by $0101$ or $1100$. With three rises the prefix
would have to end at $3x+1$ or $3x+2$. The residue test fails.
With four rises its endpoint would be $-1$ modulo 9. That
would need the missing offset 8 of the previous section.
-/

private theorem four (y : Nat) :
    (oddCount 4 y≤1) ∨
    (oddCount 4 y=2 ∧ (16*walk 4 y=9*y+5 ∨ 16*walk 4 y=9*y+7 ∨
      16*walk 4 y=9*y+10 ∨ 16*walk 4 y=9*y+11 ∨
      16*walk 4 y=9*y+14 ∨ 16*walk 4 y=9*y+20)) ∨
    (oddCount 4 y=3 ∧ (16*walk 4 y=27*y+19 ∨ 16*walk 4 y=27*y+23 ∨
      16*walk 4 y=27*y+29 ∨ 16*walk 4 y=27*y+38)) ∨
    (oddCount 4 y=4 ∧ 16*walk 4 y=81*y+65) := by
  rw [show 4=2+2 by rfl,oddCount_add,show walk (2+2) y=walk 2 (walk 2 y) from orbit_add ..]
  rcases pair y with ⟨a,b⟩|⟨a,b|b⟩|⟨a,b⟩ <;>
    rcases pair (walk 2 y) with ⟨c,d⟩|⟨c,d|d⟩|⟨c,d⟩ <;> omega

theorem extra_four {t x y : Nat} (p : Spaced t x) (a : InS x) :
    Meets x t y (t+4) ↔ 9*y+14=16*x ∨ 9*y+5=16*x := by
  rw [show t+4=t+2*2 by rfl,extra_iff p,show 2*2=4 by rfl]
  unfold InS at a
  constructor
  · rintro ⟨r,le,h,d⟩
    have b := four y
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · rw [zero_missing p] at d
      omega
    · have := first_states p d.1 d.2
      omega
    have := second_states p d.1 d.2
    omega
  intro c
  have h (i : Nat) (v : i=2 ∨ i=3) (e : y=i+16*(x/9)) :
      oddCount 4 y=2 ∧ walk 4 y=x := by
    have d := walk_lift 4 i (x/9)
    rw [show 2^4=16 by rfl,← e,show walk 4 i=2 by rcases v with rfl|rfl <;> decide,
      show oddCount 4 i=2 by rcases v with rfl|rfl <;> decide] at d
    omega
  have f : oddCount 4 y=2 ∧ walk 4 y=x := by
    rcases c with l|l
    · exact h 2 (.inl rfl) (by omega)
    exact h 3 (.inr rfl) (by omega)
  exact ⟨0,by decide,f.1,(zero_missing p).2 f.2⟩

/-!
## A size bound independent of the remaining word

Let $z=T^{2e}(y)$ and let $r$ be the missing rise count on the
suffix. Then $z\ge3^r x$. If $x>26$, every state on the extra
prefix is at least 15 by the small closed set of §11.34.
Every fall can therefore increase the shifted correction factor
by at most $17/16$. There are at most $e$ falls on that prefix.

The resulting estimate $(64/51)^e x\le y+1$ works for any safe
word. In particular, the difference in arrival times has a
logarithmic bound in the ratio $(y+1)/x$.
-/

theorem Safe.delay {x t y e : Nat} (p : Safe t x) (big : 26<x)
    (m : Meets x t y (t+2*e)) : 64^e*x ≤ 51^e*(y+1) := by
  have ep := m.1
  rw [Nat.add_comm,walk,orbit_add] at ep
  obtain ⟨r,c,g⟩ := (optimal p).1 (walk (2*e) y) ep
  have q := m.2
  unfold Record.excess at q
  rw [Nat.add_comm t,oddCount_add] at q
  have h : oddCount (2*e) y=e+r := by omega
  have f : falls (2*e) y+r=e := by have := split_count (2*e) y; omega
  have z : 26<walk (2*e) y := Nat.lt_of_lt_of_le big
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) g)
  have bound (i : Nat) (hi : i<2*e) : 16≤walk i y+1 := by
    apply Padded.floor (t:=2*e-i)
    unfold walk
    rw [← orbit_add,Nat.add_sub_of_le (by omega : i≤2*e)]
    exact z
  have cost : 2^(2*e)*16^(falls (2*e) y)*(walk (2*e) y+1) ≤
      3^(oddCount (2*e) y)*17^(falls (2*e) y)*(y+1) :=
    LandingBalance.shifted_cost bound
  rw [Nat.pow_mul,h,Nat.pow_add] at cost
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^r from Nat.pow_pos (by decide))
  change (4*16)^e*x*3^r ≤ (3*17)^e*(y+1)*3^r
  rw [Nat.mul_pow,Nat.mul_pow 3]
  have px (n : Nat) : n^e=n^(falls (2*e) y)*n^r := by rw [← Nat.pow_add,f]
  rw [px 16,px 17]
  calc
    _ = 4^e*16^(falls (2*e) y)*(3^r*x)*16^r := by ac_rfl
    _ ≤ 4^e*16^(falls (2*e) y)*(walk (2*e) y+1)*16^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 3^e*3^r*17^(falls (2*e) y)*(y+1)*17^r :=
      Nat.mul_le_mul cost (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ac_rfl

theorem Safe.after {x t y u b : Nat} (p : Safe t x) (big : 26<x)
    (m : Meets x t y u) (late : t+2*b≤u) : 64^b*x≤51^b*(y+1) := by
  have := m.diff
  let d := (u-t)/2-b
  have time : u=t+2*(b+d) := by unfold d; omega
  rw [time] at m
  have g := p.delay big m
  rw [Nat.pow_add,Nat.pow_add, Nat.mul_right_comm,Nat.mul_right_comm (51^b)] at g
  apply Nat.le_of_mul_le_mul_right _ (show 0<64^d from Nat.pow_pos (by decide))
  exact Nat.le_trans g (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem Spaced.least {x t : Nat} (p : Spaced t x) (big : 26<x) : Least x t := by
  intro i hi y u m
  have h := p.prefix hi
  by_cases short : u≤i
  · obtain ⟨e,f⟩ := h.fastest m short
    exact .inl ⟨e.symm,f.symm⟩
  have := m.diff
  have := h.safe.after (b:=1) big m (by omega)
  omega

/-!
## The full list near the minimum

The four unavoidable sources are
$$
         x,\quad (4x-2)/3,\quad (16x-14)/9,\quad (16x-5)/9 .
$$
Insert $(4x+1)/3$ after the second one exactly when a fall
has been followed by a rise. These are the only meetings
with $u\le t+4$ **or** $y\le 16x/9$.
-/

/-- The candidate starts and times for meeting the reference within four extra
steps at equal balance. -/
def Menu (x t y u : Nat) : Prop :=
  (u=t ∧ y=x) ∨
  (u=t+2 ∧ (3*y+2=4*x ∨ (3*y=4*x+1 ∧ early t x))) ∨
  (u=t+4 ∧ (9*y+14=16*x ∨ 9*y+5=16*x))

/-- At every prefix the five formulas classify all equal-balance meetings within
either the time allowance or the source bound. -/
def FirstFive (x t : Nat) : Prop :=
  ∀ i, i≤t → ∀ y u, (u≤i+4 ∨ 9*y≤16*x) →
    (Meets x i y u ↔ Menu x i y u)

theorem Spaced.first_five {x t : Nat} (p : Spaced t x) (big : 26<x) (a : InS x) :
    FirstFive x t := by
  intro i hi y u b
  have h := p.prefix hi
  constructor
  · intro m
    by_cases l : u≤i
    · obtain ⟨f,g⟩ := h.fastest m l
      exact .inl ⟨g,f⟩
    have := m.diff
    by_cases over : i+6≤u
    · have := h.safe.after (b:=3) big m over
      omega
    rcases (show u=i+2 ∨ u=i+4 by omega) with rfl|rfl
    · exact .inr (.inl ⟨rfl,(extra_two h a).1 m⟩)
    exact .inr (.inr ⟨rfl,(extra_four h a).1 m⟩)
  rintro (⟨rfl,rfl⟩|⟨rfl,f⟩|⟨rfl,f⟩)
  · exact ⟨rfl,rfl⟩
  · exact (extra_two h a).2 f
  exact (extra_four h a).2 f

/-!
## The surviving return is one extra visit

Only the last formula can give a second source in $S$. It
does so exactly when $x=243m+209$, or when the index of $x$
is $7$ modulo 9. Moreover the new source makes a first return
in four steps to $x$ itself. In the index coordinate,
$$
                         F(16m+13)=9m+7 .
$$
Thus if we also fix the number of visits, the extra source
disappears.
-/

theorem section_list {t x y u : Nat} (p : Spaced t x) (big : 26<x) (a : InS x)
    (b : InS y) (limit : u≤t+4 ∨ 9*y≤16*x) :
    Meets x t y u ↔ (u=t ∧ y=x) ∨ (u=t+4 ∧ ∃ k, x=point (9*k+7) ∧ y=point (16*k+13)) := by
  rw [p.first_five big a _ (Nat.le_refl t) _ _ limit]
  unfold Menu point
  unfold InS at a b
  constructor
  · rintro (h|⟨h,d⟩|⟨h,d⟩)
    · exact .inl h
    · omega
    right
    exact ⟨h,x/243,by omega,by omega⟩
  rintro (h|⟨h,k,c,d⟩)
  · exact .inl h
  exact .inr (.inr ⟨h,.inr (by omega)⟩)

open VisitPieces

theorem section_return (k : Nat) :
    let y := point (16*k+13)
    gap y=4 ∧ landing y=point (9*k+7) ∧ indexStep (16*k+13)=9*k+7 ∧
      arrivals 4 y=1 := by
  intro y
  have a := landing_branch 13 k (by unfold InS; decide)
  dsimp only at a
  rw [show gap (27*13+20)=4 by decide,show landing (27*13+20)=209 by decide,
    show oddCount 4 (27*13+20)=2 by decide,show 2^4=16 by rfl,
    show 27*(13+16*k)+20=y by unfold y point; omega] at a
  have h : landing y=point (9*k+7) := by unfold point; rw [a.2.1]; omega
  refine ⟨a.1,h,?_,?_⟩
  · change landing y/27=9*k+7
    rw [h]
    unfold point
    omega
  have b (i : Nat) (l : 0<i) (m : i<4) : (walk i y)%27≠20 :=
    fun e => (gap_spec (x:=y) (by unfold y point; omega)).2.2.2 i l (by rw [a.1]; omega) (.inr e)
  have c : (walk 4 y)%27=20 := by
    unfold landing at h
    rw [a.1] at h
    rw [h]
    exact point_mem _
  change (if (walk 1 y)%27=20 then 1 else 0) +
    ((if (walk 2 y)%27=20 then 1 else 0) +
      ((if (walk 3 y)%27=20 then 1 else 0) +
        ((if (walk 4 y)%27=20 then 1 else 0) + 0))) = 1
  rw [ite_eq_right (b 1 (by decide) (by decide)),ite_eq_right (b 2 (by decide) (by decide)),
    ite_eq_right (b 3 (by decide) (by decide)),ite_eq_left c]

theorem same_visits {t x y u : Nat} (p : Spaced t x) (big : 26<x) (a : InS x)
    (b : InS y) (m : Meets x t y u) (v : arrivals u y=arrivals t x) :
    (y=x ∧ u=t) ∨ (t+6≤u ∧ 64^3*x≤51^3*(y+1)) := by
  by_cases l : u≤t+4
  · rcases (section_list p big a b (.inl l)).mp m with ⟨rfl,rfl⟩|⟨rfl,k,rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    obtain ⟨g,h,_,c⟩ := section_return k
    unfold landing at h
    rw [g] at h
    rw [Nat.add_comm,arrivals_add,c,h] at v
    omega
  have := m.diff
  exact .inr ⟨by omega,p.safe.after (b:=3) big m (by omega)⟩

end Collatz.Spread

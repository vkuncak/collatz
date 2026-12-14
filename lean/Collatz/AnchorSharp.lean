import Collatz.Anchor
import Collatz.BinaryRoot

/-!
# Can the coefficient two be reduced?

For a path from $x$ to $y$ in $t$ steps with $q$ rises, let
$$
  E=1-\frac{3^q x}{2^t y}.
$$
This is the fraction of the endpoint contributed by the plus
ones in the shortcut. On a first return to $20\bmod27$ with
minimum $m$, the previous result gives $(m+1)E<2$.
We will construct examples approaching two even when the
minimum is required to be arbitrarily large (`Anchor.sharp`).
For any rational bound below two the proof constructs a first
return exceeding that bound. The argument applies whether or
not a nontrivial cycle exists.

Read the parity word
$$
  0(10)^n 1^{2n+4}00,\qquad n\ge1.
$$
Start at $x=2(1+4^n c)$ with $c\equiv9\bmod27$.
The first fall enters residue 10. Each pair $10$ replaces
$4z+1$ by $3z+1$ and ends at residue 1. The minimum is
$m=1+3^n c$. From there the consecutive rises visit residues
2, 17 and 26, then stay at 26. The final two falls take us
through 13 and back to 20. We must choose $c$ to make the
rises and both final falls real.
-/

namespace Collatz.Anchor

open VisitPieces WordGrowth

/-- Keep the path data together, including a lower bound at
all positions up to and including the endpoint. -/
structure Span (x t y q j m : Nat) : Prop where
  last : walk t x=y
  rises : oddCount t x=q
  visits : arrivals t x=j
  low : ∀ i, i≤t → m≤walk i x

theorem Span.zero {x m : Nat} (lo : m≤x) : Span x 0 x 0 0 m :=
  ⟨rfl,rfl,rfl,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact lo⟩

theorem Span.add {x t y q j m u z p k : Nat} (a : Span x t y q j m)
    (b : Span y u z p k m) : Span x (t+u) z (q+p) (j+k) m := by
  have c : walk (t+u) x=walk u (walk t x) := orbit_add T _ _ _
  refine ⟨by rw [c,a.last,b.last],by rw [oddCount_add,a.last,a.rises,b.rises],
    by rw [arrivals_add,a.last,a.visits,b.visits],?_⟩
  intro i le
  rcases Nat.le_total i t with hit|late
  · exact a.low i hit
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le late
  have h : walk (t+r) x=walk r (walk t x) := orbit_add T _ _ _
  rw [h,a.last]
  exact b.low r (by omega)

theorem Span.lower {x t y q j m n : Nat} (a : Span x t y q j m) (le : n≤m) :
    Span x t y q j n :=
  ⟨a.last,a.rises,a.visits,fun i hi => Nat.le_trans le (a.low i hi)⟩

theorem one_step {x y b j m : Nat} (e : T x=y) (d : x%2=b)
    (v : (if y%27=20 then 1 else 0)=j) (l : m≤x) (u : m≤y) :
    Span x 1 y b j m := by
  refine ⟨e,by rw [oddCount,oddCount,d,Nat.add_zero],
    by rw [arrivals,arriving,e,v,arrivals,Nat.add_zero],?_⟩
  intro i h
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact l
  · change m≤T x; rw [e]; exact u

theorem contract {z : Nat} (v : (4*z+1)%27=10 ∨ (4*z+1)%27=1) :
    Span (4*z+1) 2 (3*z+1) 1 0 (3*z+1) ∧ (3*z+1)%27=1 := by
  have a : T (4*z+1)=6*z+2 := by unfold T; split <;> omega
  have b : T (6*z+2)=3*z+1 := by unfold T; split <;> omega
  have c : (6*z+2)%27=2 := by omega
  have d : (3*z+1)%27=1 := by omega
  have s := one_step (b:=1) (j:=0) (m:=3*z+1) a (by omega)
    (by rw [c]; decide) (by omega) (by omega)
  have f := one_step (b:=0) (j:=0) (m:=3*z+1) b (by omega)
    (by rw [d]; decide) (by omega) (by omega)
  exact ⟨s.add f,d⟩

theorem pairs {n c : Nat} (v : (4^n*c+1)%27=10 ∨ (4^n*c+1)%27=1) :
    Span (4^n*c+1) (2*n) (3^n*c+1) n 0 (3^n*c+1) ∧
    (0<n → (3^n*c+1)%27=1) := by
  induction n generalizing c with
  | zero => exact ⟨Span.zero (Nat.le_refl _),by omega⟩
  | succ n ih =>
    rw [show 4^(n+1)*c=4*(4^n*c) by rw [Nat.pow_succ',Nat.mul_assoc]] at v ⊢
    obtain ⟨a,d⟩ := contract v
    rw [Nat.mul_left_comm 3] at d a
    obtain ⟨b,h⟩ := ih (c:=3*c) (.inr d)
    have y : 3^n*(3*c)+1≤4^n*(3*c)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) _
    rw [Nat.pow_succ 3,Nat.mul_assoc,Nat.mul_succ,Nat.add_comm (2*n)]
    constructor
    · rw [Nat.add_comm n 1]
      exact (a.lower y).add b
    · intro _
      cases n with
      | zero => exact d
      | succ n => exact h (by omega)

def onRise (v : Nat) := v=1 ∨ v=2 ∨ v=17 ∨ v=26

theorem long_rise {x r b : Nat} (v : onRise (x%27)) (e : x+1=2^r*b) :
    Span x r (walk r x) r 0 x ∧ walk r x+1=3^r*b := by
  refine ⟨?_,odd_run_shift e⟩
  induction r generalizing x b with
  | zero => exact Span.zero (Nat.le_refl _)
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have a : x%2=1 := by omega
    have next : onRise (T x%27) := by
      rw [← Windows.residue_eq,a]
      rcases v with v|v|v|v <;> rw [v] <;> unfold onRise <;> decide
    have high : x≤T x := by unfold T; split <;> omega
    have f : T x+1=2^r*(3*b) := by
      rw [Nat.mul_left_comm]; unfold T; split <;> omega
    have r0 := one_step (b:=1) (j:=0) (m:=x) (x:=x) rfl a
      (by unfold onRise at next; split <;> omega) (Nat.le_refl x) high
    have d := r0.add ((ih next f).lower high)
    rw [Nat.add_comm 1 r] at d
    exact d

theorem exit {z m : Nat} (v : z%27=26) (d : z%4=0) (big : 4*m≤z) :
    Span z 2 (z/4) 0 1 m ∧ InS (z/4) := by
  have a : T z=z/2 := by unfold T; split <;> omega
  have b : T (z/2)=z/4 := by unfold T; split <;> omega
  have f := one_step (b:=0) (j:=0) (m:=m) a (by omega) (by split <;> omega) (by omega) (by omega)
  have g := one_step (b:=0) (j:=1) (m:=m) b (by omega) (by split <;> omega) (by omega) (by omega)
  exact ⟨f.add g,by unfold InS; omega⟩

/-!
## Choosing the parameter by binary lifting

Put $r=2n+4$. We want $m+1=2^r(4b+1)$, so the $r$ rises
end at $3^r(4b+1)-1$, divisible by four. Substituting
$c=9+27d$ gives a linear congruence in $d$ with odd leading
coefficient. The binary solver (`WordGrowth.binaryRoot`)
therefore supplies the requested digits.
-/

theorem choose (n r : Nat) :
    ∃ c b : Nat, c%27=9 ∧ 3^n*c+2=2^r*(4*b+1) := by
  let A := 3^n*27
  let B := 3^n*9+2+3*2^r
  have odd : A%2=1 := by
    unfold A
    rw [Nat.mul_mod,Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  let d := binaryRoot A B (r+2)
  obtain ⟨k,f⟩ := binaryRoot_dvd odd B (r+2)
  change A*d+B=2^(r+2)*k at f
  have pos : 0<k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [show k=0 by omega,Nat.mul_zero] at f
    unfold B at f
    omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
  refine ⟨9+27*d,b,by omega,?_⟩
  unfold A B at f
  rw [Nat.pow_add] at f
  grind

theorem first_bits (c n : Nat) (d : c%27=9) : (4^n*c+1)%27=10 := by
  induction n with
  | zero => simp; omega
  | succ n ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

theorem end_bits (b n : Nat) : (3^(2*n+4)*(4*b+1))%4=1 := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.mul_mod ((3^2)^n) (3^4),Nat.pow_mod ((3:Nat)^2),
    show 3^2%4=1 from rfl,Nat.one_pow,show (4*b+1)%4=1 by omega]

theorem fourfold {r : Nat} (rr : 4≤r) : 4*2^r ≤ 3^r := by
  induction rr with
  | refl => decide
  | step _ h => rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]; omega

/-- The two affine equalities record exactly what is lost on
each side of the minimum. -/
structure Sample (n x m y : Nat) : Prop where
  start : InS x
  stop : InS y
  span : Span x (4*n+7) y (3*n+4) 1 m
  atMin : walk (2*n+1) x=m
  big : 3^n+1≤m
  left : 3^n*x=2*(4^n*(m-1)+3^n)
  right : 2^(2*n+4)*(4*y+1)=3^(2*n+4)*(m+1)

theorem make {n c b : Nat} (pos : 0<n) (d : c%27=9)
    (solution : 3^n*c+2=2^(2*n+4)*(4*b+1)) :
    ∃ x m y, Sample n x m y := by
  let x := 2*(4^n*c+1)
  let m := 3^n*c+1
  let r := 2*n+4
  have v := first_bits c n d
  have start : InS x := by unfold InS x; omega
  have tx : T x=4^n*c+1 := by unfold T x; split <;> omega
  have sm : m≤4^n*c+1 := Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) _
  have s := one_step (b:=0) (j:=0) tx (by unfold x; omega)
    (by rw [v]; decide) (show m≤x by unfold x; omega) sm
  obtain ⟨a,mem⟩ := pairs (n:=n) (c:=c) (.inl v)
  have p : Span x (2*n+1) m n 0 m := by
    simpa only [Nat.add_comm 1 (2*n),Nat.zero_add] using s.add a
  have on : onRise (m%27) := .inl (mem pos)
  have hit : m+1=2^r*(4*b+1) := solution
  obtain ⟨u,z⟩ := long_rise on hit
  let w := walk r m
  change w+1=3^r*(4*b+1) at z
  have multiple : 27∣w+1 := by
    rw [z]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 3≤r by unfold r; omega))
      (Nat.dvd_mul_right _ _)
  have zw : w%27=26 := by omega
  have bits := end_bits b n
  change (3^r*(4*b+1))%4=1 at bits
  have high : 4*m≤w := by
    have k := Nat.mul_le_mul_right (4*b+1) (fourfold (show 4≤r by unfold r; omega))
    rw [Nat.mul_assoc,← hit,← z] at k
    omega
  obtain ⟨e,last⟩ := exit zw (by omega) high
  have a1 := (p.add u).add e
  rw [show 2*n+1+r+2=4*n+7 by unfold r; omega,
      show n+r+0=3*n+4 by unfold r; omega] at a1
  refine ⟨x,m,w/4,start,last,a1,p.last,?_,?_,?_⟩
  · exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega : 0<c)) _
  · unfold x m
    rw [Nat.add_sub_cancel]
    grind
  · have f : 4*(w/4)+1=w+1 := by omega
    change 2^r*(4*(w/4)+1)=3^r*(m+1)
    rw [f,z,hit,Nat.mul_left_comm]

theorem samples {n : Nat} (pos : 0<n) : ∃ x m y, Sample n x m y := by
  obtain ⟨c,b,d,h⟩ := choose n (2*n+4)
  exact make pos d h

theorem Sample.first {n x m y : Nat} (s : Sample n x m y) :
    arrivals (4*n+7-1) x=0 := by
  have f := s.span.visits
  have last : T (walk (4*n+6) x)%27=20 := by
    rw [← (powers (4*n+6) x).1,show 4*n+6+1=4*n+7 by omega,s.span.last]
    exact s.stop
  rw [show 4*n+7=4*n+6+1 by omega,count_one,arriving,ite_eq_left last] at f
  rw [show 4*n+7-1=4*n+6 by omega]
  omega

/-!
## Measuring how close we get

Write $a=(3/4)^n$, $b=(2/3)^{2n+4}$. The two affine
identities give exactly
$$
  E=\frac{2-a-b}{m+1-b}.
$$
Since $b\le a$, we obtain
$2(1-a)\le(m+1)E<2$. This already proves sharpness,
because $(3/4)^n$ tends to zero and $m\ge3^n+1$.
We check the two bounds with denominators cleared.
-/

theorem small_loss {r n : Nat} (le : n≤r) : 4^n*2^r≤3^n*3^r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc,
    ← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem lower_bound {m A B a b c d : Nat} (pm : 0<m) (ab : b≤a)
    (r : B+2*a*d=2*a*c*(m+1)) (l : A=2*c*(a*(m-1)+b)) (loss : a*d≤b*c) :
    2*(a-b)*B≤a*((m+1)*(B-A)) := by
  have h : A+4*c*(a-b)≤B := by
    have v : A+4*c*(a-b)+2*(b*c)=2*a*c*(m+1) := by
      rw [l,show m+1=m-1+2 by omega]
      have j := Nat.sub_add_cancel ab
      grind
    rw [← r, Nat.mul_assoc 2 a d] at v
    omega
  have cap := Nat.mul_le_mul_left (2*(a-b)) (show B≤2*a*c*(m+1) by omega)
  have paid := Nat.mul_le_mul_left (a*(m+1)) (show 4*c*(a-b)≤B-A by omega)
  rw [Nat.mul_assoc a _ (B-A)] at paid
  refine Nat.le_trans cap (Nat.le_trans (Nat.le_of_eq ?_) paid)
  rw [show 4=2*2 from rfl]
  ac_rfl

theorem Sample.lower {n x m y : Nat} (s : Sample n x m y) :
    2*(4^n-3^n)*(2^(4*n+7)*y) ≤
      4^n*((m+1)*(2^(4*n+7)*y-3^(3*n+4)*x)) := by
  let r := 2*n+4
  apply lower_bound (m:=m) (c:=3^r) (d:=2^r) (Nat.lt_of_lt_of_le (Nat.succ_pos _) s.big)
    (Nat.pow_le_pow_left (by decide) _)
  · have id : 2^(4*n+7)=8*4^n*2^r := by
      change 2^(4*n+7)=2^3*(2^2)^n*2^r
      rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
      congr 1
      unfold r
      omega
    rw [id]
    have e : 2^r*(4*y+1)=3^r*(m+1) := s.right
    have a := congrArg (fun k => 2*4^n*k) e
    grind
  · rw [show 3*n+4=r+n by unfold r; omega,Nat.pow_add,Nat.mul_assoc,s.left]
    ac_rfl
  · exact small_loss (by unfold r; omega)

theorem Sample.upper {n x m y : Nat} (s : Sample n x m y) :
    (m+1)*(2^(4*n+7)*y-3^(3*n+4)*x)<2*(2^(4*n+7)*y) := by
  have u := s.start
  unfold InS at u
  have f := fraction (m:=m) (x:=x) (t:=4*n+7) (by omega) (by omega)
    s.first (fun i le _ => s.span.low i (Nat.le_of_lt le))
  rw [s.span.last,s.span.rises] at f
  exact f

theorem decays (n : Nat) : (n+3)*3^n≤3*4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := Nat.mul_le_mul_right (3^n) (show (n+1+3)*3≤(n+3)*4 by omega)
    rw [Nat.mul_right_comm (n+3),Nat.mul_assoc (n+1+3),Nat.mul_comm 3 (3^n)] at a
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc 3]
    exact Nat.le_trans a (Nat.mul_le_mul_right 4 ih)

/-- Given any smaller rational constant and any starting threshold,
an actual first return with all values above the threshold violates
that proposed bound. -/
theorem sharp {a b : Nat} (less : a<2*b) (N : Nat) :
    ∃ x t m, InS x ∧ 0<t ∧ InS (walk t x) ∧ arrivals (t-1) x=0 ∧
      N<m ∧ (∀ i, i≤t → m≤walk i x) ∧
      a*(2^t*walk t x)<b*((m+1)*(2^t*walk t x-3^oddCount t x*x)) := by
  let n := 6*b+N+1
  obtain ⟨x,m,y,s⟩ := samples (show 0<n by unfold n; omega)
  have big : N<m := by
    have v := Nat.lt_two_pow_self (n:=n)
    have w := Nat.pow_le_pow_left (by decide : 2≤3) n
    have h := s.big
    unfold n at *
    omega
  have e : 2*b*3^n<4^n := by
    have u := Nat.mul_lt_mul_of_pos_right (show 3*(2*b)<n+3 by unfold n; omega)
      (Nat.pow_pos (n:=n) (by decide : 0<3))
    rw [Nat.mul_assoc] at u
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u (decays n))
  have r : 4^n*a<b*(2*(4^n-3^n)) := by
    have h := Nat.mul_le_mul_left (4^n) (Nat.succ_le_of_lt less)
    rw [Nat.mul_succ,Nat.mul_comm _ (2*b)] at h
    rw [← Nat.mul_assoc,Nat.mul_comm b 2,Nat.mul_sub]
    omega
  have py : 0<y := by have := s.stop; unfold InS at this; omega
  refine ⟨x,4*n+7,m,s.start,by omega,by rw [s.span.last]; exact s.stop,
    s.first,big,s.span.low,?_⟩
  rw [s.span.last,s.span.rises]
  have v := Nat.mul_lt_mul_of_pos_right r (Nat.mul_pos (Nat.pow_pos
    (n:=4*n+7) (by decide : 0<2)) py)
  have u := Nat.mul_le_mul_left b s.lower
  rw [Nat.mul_assoc,Nat.mul_assoc b] at v
  rw [Nat.mul_left_comm b (4^n)] at u
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le v u)

end Collatz.Anchor

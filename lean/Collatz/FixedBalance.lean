import Collatz.Rewind

/-!
# What does an extra pair of steps buy a rival?

Write the original path as $A>0$ initial rises followed by a tail of length
$\ell$ with $d$ falls. Among tails of that length with the same correction,
this one must minimize the number of falls (`Padded.Minimal`). Choose $b$ so
that
$$
A\ge3d+b,\qquad 3^b\mid x+1.
$$
These are the hypotheses collected in `Padded.Setup`. Only the original path
can reach its endpoint at the same balance in at most $A+\ell$ steps. Allow
two extra steps. If $b\ge1$, the smallest rival now starts at $(4x-2)/3$. More
generally, with **exactly** $2e$ extra steps and $0\le e\le b$, the minimum
(`Padded.exact_minimum`) is
$$
4^e(x+1)/3^e-2^e.
$$
We do not require the rival to start in a section.

The construction is short. Prepend $e$ halvings and then $e$
rises ending at $x$. The work is to exclude a smaller start at
the same time, even if its extra falls occur deep inside the
trajectory.
-/

namespace Collatz.Padded

open WordGrowth ShiftBridge Record

/-- A prefix of A rises. The tail need not begin with a fall. -/
structure Setup (x A l b : Nat) : Prop where
  pos : 0 < A
  initial : falls A x=0
  room : 3*falls (A+l) x + b ≤ A
  powers : 3^b ∣ x+1
  tail : Minimal l (walk A x)

theorem Setup.factor {x A l b : Nat} (s : Setup x A l b) :
    ∃ w : Nat, x+1=2^A*(3^b*w) := by
  have cop := ((show Nat.Coprime 2 3 by decide).pow_left A).pow_right b
  obtain ⟨z,eq⟩ := (no_falls A x).mp s.initial
  have d := s.powers
  rw [eq] at d
  obtain ⟨w,rfl⟩ := cop.symm.dvd_of_dvd_mul_left d
  exact ⟨w,eq⟩

theorem Setup.count {x A l b : Nat} (s : Setup x A l b) :
    oddCount (A+l) x=A+oddCount l (walk A x) ∧
    falls (A+l) x=falls l (walk A x) := by
  have i := s.initial
  have := split_count A x
  rw [oddCount_add,falls_add]
  omega

private theorem before_cut {x A l b y u : Nat} (s : Setup x A l b)
    (m : Meets x (A+l) y u) (cap : u≤A+l+2*b) :
    ∃ p r, u=p+l ∧ r+falls u y=falls (A+l) x+b ∧
      oddCount u y+r=oddCount (A+l) x+b ∧
      2*falls u y ≤ oddCount p y ∧ 0<oddCount p y := by
  have pos := s.pos
  have room := s.room
  have h := m.diff
  have := split_count (A+l) x
  have := split_count u y
  let p := u-l
  have eq : u=p+l := by unfold p; omega
  have add : falls u y=falls p y+falls l (walk p y) := by
    rw [← falls_add,← eq]
  have := split_count p y
  exact ⟨p,falls (A+l) x+b-falls u y,eq,by omega,by omega,by omega,by omega⟩

private theorem prefix_price {p y U : Nat} (low : 3^oddCount p y*U ≤ walk p y+1) :
    2^p*U ≤ y+2^(falls p y) := by
  have a := Nat.le_trans (Nat.mul_le_mul_left (2^p) low) (envelope p y)
  rw [Nat.mul_left_comm] at a
  exact Nat.le_of_mul_le_mul_left a (Nat.pow_pos (by decide))

private theorem same {x y A U : Nat} (h : x+1=2^A*U)
    (zero : falls A y=0) (eq : walk A y+1=3^oddCount A y * U) : y=x := by
  have := split_count A y
  obtain ⟨w,yw⟩ := (no_falls _ _).mp zero
  rw [odd_run_shift yw,show oddCount A y=A by omega] at eq
  have wu := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) eq
  rw [wu] at yw
  omega

/-- The rival cannot save any fall. If it spends e extra falls,
at most e of its falls can be before the common tail length. -/
theorem window {x A l b y u : Nat} (s : Setup x A l b)
    (m : Meets x (A+l) y u) (cap : u≤A+l+2*b) :
    ∃ e : Nat, e≤b ∧ u=A+l+2*e ∧ falls (A+2*e) y ≤ e ∧
      4^e*(x+1) ≤ 3^e*(y+2^e) ∧ (e=0 → y=x) := by
  obtain ⟨w,src⟩ := s.factor
  obtain ⟨p,r,time,diff,exp,long,pos⟩ := before_cut s m cap
  have meet := m.1
  rw [time,show walk (A+l) x=walk l (walk A x) from orbit_add T _ _ _] at meet
  rw [time] at exp long diff
  have align : 3^oddCount (p+l) y*(3^r*w)=3^oddCount l (walk A x)*(walk A x+1) := by
    rw [odd_run_shift src,← Nat.mul_assoc,← Nat.pow_add,exp,s.count.1,
      ← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.add_comm A]
  obtain ⟨low,equal⟩ := cut meet align long pos
  have ls : falls l (walk A x) ≤ falls l (walk p y) := by
    by_cases h : falls l (walk p y) ≤ falls l (walk A x)
    · exact s.tail _ (equal h).2
    omega
  let e := falls (p+l) y - falls (A+l) x
  have a := m.diff
  rw [time] at a
  have c := falls_add p l y
  have d := s.count.2
  have e1 : e+r=b := by unfold e; omega
  have e2 : p=A+2*e := by unfold e; omega
  have e3 : falls p y≤e := by unfold e; omega
  refine ⟨e,by omega,by omega,by rwa [← e2],?_,?_⟩
  · have u := Nat.le_trans (prefix_price low)
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) e3) y)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (3^e) u)
    rw [src,← e1,Nat.pow_add 3,e2,Nat.pow_add,Nat.pow_mul]
    change 4^e*(2^A*(3^e*3^r*w))=3^e*(2^A*4^e*(3^r*w))
    ac_rfl
  · intro h
    have pe : p=A := by omega
    have re : r=b := by omega
    have v := (equal (by omega)).1
    rw [pe,re] at v
    exact same src (by rw [← pe]; omega) v

theorem unique_shortest {x A l b y u : Nat} (s : Setup x A l b)
    (m : Meets x (A+l) y u) (cap : u≤A+l) : y=x ∧ u=A+l := by
  obtain ⟨e,_,time,_,_,h⟩ := window s m (by omega)
  exact ⟨h (by omega),by omega⟩

theorem halving (e w : Nat) :
    walk e (2^e*w)=w ∧ oddCount e (2^e*w)=0 := by
  induction e with
  | zero => simp [walk,orbit,oddCount]
  | succ e ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,oddCount,walk,orbit,
      show T (2*(2^e*w))=2^e*w by unfold T; split <;> omega]
    exact ⟨ih.1,by rw [ih.2]; omega⟩

/-- Prepending e halvings and e rises realizes the lower bound,
regardless of the rest of the walk. -/
theorem attain {x e : Nat} (pos : 0<x) (dvd : 3^e ∣ x+1) (t : Nat) :
    ∃ y : Nat, 0<y ∧ 3^e*(y+2^e)=4^e*(x+1) ∧
      walk (2*e) y=x ∧ Meets x t y (t+2*e) := by
  obtain ⟨w,eq⟩ := dvd
  have wp : 0<w := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at eq; omega)
  let z := 2^e*w-1
  have zz : z+1=2^e*w := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) wp)
  have zp : 0<z := by
    cases e with
    | zero => simp at eq zz; omega
    | succ e => rw [Nat.pow_succ',Nat.mul_assoc] at zz; omega
  let y := 2^e*z
  have add : y+2^e=4^e*w := by
    change 2^e*z+2^e=4^e*w
    rw [← Nat.mul_add_one,zz,← Nat.mul_assoc,← Nat.mul_pow]
  have a : walk (2*e) y=x := by
    have form := odd_run_shift zz
    rw [Nat.two_mul,walk,orbit_add]
    exact Nat.add_right_cancel (((congrArg (fun v => walk e v + 1) (halving e z).1).trans
      form).trans eq.symm)
  have b : excess (2*e) y=0 := by
    unfold excess y
    rw [Nat.two_mul,oddCount_add,(halving e z).1,(halving e z).2,Coordinated.initial_count zz]
    omega
  refine ⟨y,Nat.mul_pos (Nat.two_pow_pos _) zp,?_,a,?_,?_⟩
  · rw [add,eq,Nat.mul_left_comm]
  · rw [Nat.add_comm,walk,orbit_add]
    exact congrArg (walk t) a
  · rw [Nat.add_comm,excess_add,a,b,Int.zero_add]

theorem exact_minimum {x A l b e : Nat} (s : Setup x A l b) (le : e≤b) :
    ∃ y : Nat, 0<y ∧ 3^e*(y+2^e)=4^e*(x+1) ∧ Meets x (A+l) y (A+l+2*e) ∧
      ∀ z, Meets x (A+l) z (A+l+2*e) → y≤z := by
  have pos : 0<x := by
    have dx := (no_falls _ _).mp s.initial
    have p := Nat.one_lt_two_pow (Nat.ne_of_gt s.pos)
    have := Nat.le_of_dvd (Nat.succ_pos _) dx
    omega
  obtain ⟨y,py,form,_,meet⟩ := attain pos
    (Nat.dvd_trans (Nat.pow_dvd_pow _ le) s.powers) (A+l)
  refine ⟨y,py,form,meet,?_⟩
  intro z rival
  obtain ⟨j,_,time,_,lower,_⟩ := window s rival (by omega)
  rw [show j=e by omega,← form] at lower
  have := Nat.le_of_mul_le_mul_left lower (Nat.pow_pos (by decide : 0<3))
  omega

end Collatz.Padded

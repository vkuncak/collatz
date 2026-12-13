import Collatz.Dominance
import Collatz.FixedBalance

/-!
# An order on suffixes

Compare two paths from $x$ and $y$ of the same length $t$ to one endpoint.
Suppose that in every pair of suffixes of equal length the first path has at
least as many rises (`Spread.Ahead`). Let $r$ be its excess of rises over the
whole word. Then (`Spread.Ahead.price`)
$$
3^r(x+1)\le y+2^r .
$$
This comparison uses only the order on suffixes. No spacing condition on the
falls is needed.

The constant is sharp. When the first $r$ inputs of the winning
path are odd, start the rival with $r$ halvings down to the state
at time $r$. Even more, equality forces this pattern.
-/

namespace Collatz.Spread

open WordGrowth

/-- In every pair of equally long final segments the reference from $x$ has at
least as many rises as its rival from $y$. -/
def Ahead (t x y : Nat) : Prop :=
  ∀ i, i≤t → oddCount (t-i) (walk i y) ≤ oddCount (t-i) (walk i x)

theorem Safe.ahead {t x y : Nat} (ok : Safe t x)
    (ep : walk t y=walk t x) : Ahead t x y := by
  intro i hi
  obtain ⟨_,c,_⟩ := aligned_suffix ok ep hi
  omega

theorem Ahead.shorter {t x y : Nat} (h : Ahead (t+1) x y) : Ahead t (T x) (T y) := by
  intro i hi
  have g := h (i+1) (by omega)
  rw [Nat.succ_sub_succ] at g
  exact g

private theorem up {x : Nat} (p : x%2≠0) : 2*(T x+1)=3*(x+1) := by
  unfold T
  split <;> omega

private theorem down {x : Nat} (p : x%2=0) : 2*(T x+1)=x+2 := by
  unfold T
  split <;> omega

private theorem odd_odd {x y r : Nat} (a : x%2≠0) (b : y%2≠0)
    (cost : 3^r*(T x+1) ≤ T y+2^r) :
    3^r*(x+1) ≤ y+2^r := by
  have h := Nat.mul_le_mul_left 2 cost
  rw [Nat.mul_left_comm,up a,Nat.mul_add 2 (T y),Nat.mul_left_comm (3^r)] at h
  have := up b
  have : 0<2^r := Nat.two_pow_pos _
  omega

private theorem even_odd {x y r : Nat} (a : x%2=0) (b : y%2≠0)
    (cost : 3^(r+1)*(T x+1) ≤ T y+2^(r+1)) :
    3^r*(x+1) < y+2^r := by
  have h := Nat.mul_le_mul_left 2 cost
  rw [Nat.mul_left_comm,down a,Nat.mul_add 2 (T y),Nat.pow_succ',Nat.pow_succ',
    show x+2=x+1+1 by omega,Nat.mul_assoc 3,Nat.mul_add (3^r),
    Nat.mul_one] at h
  have := up b
  have le := Nat.pow_le_pow_left (by decide : 2≤3) r
  cases r with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at h ⊢; omega
  | succ r =>
    have pos := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤r+1 by omega)
    omega

private theorem even_even {x y r : Nat} (a : x%2=0) (b : y%2=0)
    (cost : 3^r*(T x+1) ≤ T y+2^r) :
    3^r*(x+1) ≤ y+2^r := by
  have h := Nat.mul_le_mul_left 2 cost
  rw [Nat.mul_left_comm,down a,Nat.mul_add 2 (T y),
    show x+2=x+1+1 by omega,Nat.mul_add,Nat.mul_one] at h
  have := down b
  have := Nat.pow_le_pow_left (by decide : 2≤3) r
  omega

private theorem odd_even {x y r : Nat} (a : x%2≠0) (b : y%2=0)
    (cost : 3^r*(T x+1) ≤ T y+2^r) :
    3^(r+1)*(x+1) ≤ y+2^(r+1) ∧
    (3^(r+1)*(x+1)=y+2^(r+1) → 3^r*(T x+1)=T y+2^r) := by
  rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,← up a,Nat.mul_left_comm]
  have := down b
  omega

/-- It suffices that the first path ends at least as low as
the other. The implication about equality uses only the first r
steps. -/
theorem Ahead.price {t x y r : Nat} (h : Ahead t x y)
    (ep : walk t x ≤ walk t y) (cnt : oddCount t x=oddCount t y+r) :
    3^r*(x+1) ≤ y+2^r ∧
      (3^r*(x+1)=y+2^r → falls r x=0 ∧ oddCount r y=0) := by
  induction t generalizing x y r with
  | zero =>
    change x≤y at ep
    simp only [oddCount] at cnt
    simp [show r=0 by omega,falls,oddCount,ep]
  | succ t ih =>
    have sub : oddCount t (T y) ≤ oddCount t (T x) := h.shorter 0 (Nat.zero_le t)
    obtain ⟨s,c⟩ := Nat.exists_eq_add_of_le sub
    obtain ⟨cost,tie⟩ := ih h.shorter ep c
    simp only [oddCount] at cnt
    have parity (eq : 3^r*(x+1)=y+2^r) (pos : 0<r) : ¬ x%2=y%2 := by
      have b := odd_three_pow r
      have e := Nat.dvd_trans (Nat.pow_dvd_pow 2 pos) (Nat.dvd_refl (2^r))
      change 2 ∣ 2^r at e
      rw [Nat.dvd_iff_mod_eq_zero] at e
      have u := congrArg (fun n => n%2) eq
      change (3^r*(x+1))%2=(y+2^r)%2 at u
      rw [Nat.mul_mod, Nat.add_mod y, b,e,Nat.one_mul] at u
      omega
    have same (p : x%2=y%2) (eq : 3^r*(x+1)=y+2^r) :
        falls r x=0 ∧ oddCount r y=0 := by
      have z : r=0 := Nat.eq_zero_of_not_pos (fun pos => parity eq pos p)
      rw [z]
      exact ⟨rfl,rfl⟩
    by_cases a : x%2=0
    · by_cases b : y%2=0
      · rw [show s=r by omega] at cost
        exact ⟨even_even a b cost,same (by omega)⟩
      rw [show s=r+1 by omega] at cost
      have lt := even_odd a b cost
      exact ⟨Nat.le_of_lt lt,fun eq => False.elim ((Nat.ne_of_lt lt) eq)⟩
    by_cases b : y%2=0
    · rw [show r=s+1 by omega]
      obtain ⟨le,imp⟩ := odd_even a b cost
      refine ⟨le,?_⟩
      intro eq
      obtain ⟨f,o⟩ := tie (imp eq)
      have c' := split_count (s+1) x
      have := split_count s (T x)
      rw [oddCount] at c' ⊢
      omega
    rw [show s=r by omega] at cost
    exact ⟨odd_odd a b cost,same (by omega)⟩

theorem first_halvings {x r t : Nat} (len : r≤t) (upwards : falls r x=0) :
    ∃ y, 3^r*(x+1)=y+2^r ∧ walk t y=walk t x ∧
      oddCount t x=oddCount t y+r := by
  let z := walk r x
  let y := 2^r*z
  obtain ⟨endpt,cnt⟩ := Padded.halving r z
  obtain ⟨u,ht⟩ := Nat.exists_eq_add_of_le len
  refine ⟨y,?_,?_,?_⟩
  · obtain ⟨w,form⟩ := (no_falls _ _).mp upwards
    unfold y z
    rw [← Nat.mul_add_one,odd_run_shift form,form,Nat.mul_left_comm]
  · rw [ht,walk,orbit_add,orbit_add T r u x]
    exact congrArg (walk u) endpt
  · rw [ht,oddCount_add,oddCount_add _ _ y]
    have a : walk r y=walk r x := endpt
    have b : oddCount r y=0 := cnt
    have := split_count r x
    rw [a,b]
    omega

theorem Safe.price {t x y r : Nat} (ok : Safe t x)
    (ep : walk t y=walk t x) (cnt : oddCount t x=oddCount t y+r) :
    3^r*(x+1)≤y+2^r :=
  ((ok.ahead ep).price (Nat.le_of_eq ep.symm) cnt).1

theorem Safe.exact_price {t x r : Nat} (ok : Safe t x) (len : r≤t) :
    (∃ y, 3^r*(x+1)=y+2^r ∧ walk t y=walk t x ∧
      oddCount t x=oddCount t y+r) ↔ falls r x=0 := by
  refine ⟨?_,first_halvings len⟩
  rintro ⟨y,form,ep,cnt⟩
  exact (((ok.ahead ep).price (Nat.le_of_eq ep.symm) cnt).2 form).1

/-!
## At equal balance

Suppose instead that the two paths have equal rise-minus-fall
counts. Allow the rival $2e$ more steps. Strip off its first
$2e$ steps, say $f$ falls and $e+r$ rises. By the suffix order
$r\ge0$ and $f+r=e$. The preceding theorem compares the two
remaining paths. The envelope for the removed prefix then gives
$$
                      4^e(x+1)\le3^e(y+2^e).
$$
This holds for **every** $e$. No factor of three is required
in advance. For equality, the inequality itself will tell us
exactly how much divisibility is needed.
-/

open Padded

theorem cut_longer {t x y e : Nat} (ok : Safe t x)
    (m : Meets x t y (t+2*e)) :
    ∃ r, falls (2*e) y+r=e ∧ oddCount (2*e) y=e+r ∧
      3^r*(x+1) ≤ walk (2*e) y+2^r := by
  have ep := m.1
  rw [Nat.add_comm,walk,orbit_add] at ep
  obtain ⟨r,c,_⟩ := (optimal ok).1 (walk (2*e) y) ep
  have b := m.2
  unfold Record.excess at b
  rw [Nat.add_comm t,oddCount_add] at b
  have := split_count (2*e) y
  exact ⟨r,by omega,by omega,ok.price ep c⟩

private theorem product {f r e : Nat} (s : f+r=e) :
    4^e ≤ 3^(e+r)*2^f := by
  have a := Nat.pow_le_pow_left (by decide : 4≤3*2) f
  have b := Nat.pow_le_pow_left (by decide : 4≤3*3) r
  rw [← s,Nat.pow_add]
  refine Nat.le_trans (Nat.mul_le_mul a b) (Nat.le_of_eq ?_)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_pow,Nat.mul_pow]
  ac_rfl

private theorem combine {f r e x y z : Nat} (s : f+r=e)
    (low : 3^r*(x+1)≤z+2^r) (high : 4^e*(z+1)≤3^(e+r)*(y+2^f)) :
    4^e*(x+1) ≤ 3^e*(y+2^e) := by
  have diff : 4^e*2^r+3^(e+r)*2^f ≤ 4^e+3^(e+r)*2^e := by
    have u := Nat.mul_le_mul_right (2^r-1) (product s)
    have one := Nat.two_pow_pos r
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_assoc (3^(e+r)),
      ← Nat.pow_add,s] at u
    have a := Nat.le_mul_of_pos_right (4^e) one
    have b := Nat.le_mul_of_pos_right (3^(e+r)*2^f) one
    rw [Nat.mul_assoc,← Nat.pow_add,s] at b
    omega
  have bound := Nat.mul_le_mul_left (4^e) low
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=r) (by decide))
  rw [Nat.mul_left_comm,← Nat.mul_assoc (3^r),← Nat.pow_add,Nat.add_comm r e,Nat.mul_add (3^(e+r))]
  rw [Nat.mul_add (4^e) z] at bound high
  rw [Nat.mul_one,Nat.mul_add (3^(e+r))] at high
  omega

theorem Safe.balance_price {t x y e : Nat} (ok : Safe t x)
    (m : Meets x t y (t+2*e)) : 4^e*(x+1) ≤ 3^e*(y+2^e) := by
  obtain ⟨r,s,c,low⟩ := cut_longer ok m
  have high := envelope (2*e) y
  rw [Nat.pow_mul,c] at high
  exact combine s low high

theorem Safe.exact_balance {t x e : Nat} (ok : Safe t x) (pos : 0<x) :
    (∃ y, 0<y ∧ 4^e*(x+1)=3^e*(y+2^e) ∧ Meets x t y (t+2*e) ∧
      ∀ z, Meets x t z (t+2*e) → y≤z) ↔ 3^e∣x+1 := by
  constructor
  · rintro ⟨y,_,form,_⟩
    have cop := ((show Nat.Coprime 3 4 by decide).pow_left e).pow_right e
    exact cop.dvd_of_dvd_mul_left ⟨_,form⟩
  intro dv
  obtain ⟨y,p,f,_,m⟩ := attain pos dv t
  refine ⟨y,p,f.symm,m,?_⟩
  intro z h
  have u := ok.balance_price h
  rw [← f] at u
  have := Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))
  omega

end Collatz.Spread

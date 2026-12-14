import Collatz.LandingCost

/-!
# A family for every number of falls

When can one jump attain the preceding bound? Fix its number $E=d+1$ of falls.
Equality forces the first $d$ falls into pairs `01`, followed by a long climb
of length $a$ and a final pair `01`. The input and output satisfy
$$
x=2+9\cdot4^d w,\qquad 2^a=1+3^{d+1}w,\qquad
4L(x)+1=3^{a+2}.
$$
The condition $x\equiv20\bmod27$ says $w\equiv2\bmod3$. For each $d$ the
possible lengths $a$ form one progression (`Extremal.length`),
$$
a=2\cdot3^d(3n+2),\qquad n=0,1,2,\ldots .
$$
These equations give a way to **generate** the starting points
(`Extremal.Family`). The companion theorem (`CollatzAnalysis.equality_iff`)
proves both directions, so the list is complete.

## Lifting one ternary digit

When we cube $1+3^{d+1}u$, the result is
$1+3^{d+2}v$ where $v$ has the same last ternary digit as $u$.
Raising it to a general power $j$ instead multiplies the leading
digit of the difference from one by $j$ modulo 3.
-/

namespace Collatz.Extremal

open LandingCost

/-- An admissible length of the long climb for $d+1$ falls. Vary $n$ to enumerate them. -/
def length (d n : Nat) := 2*3^d*(3*n+2)

theorem four_step (d : Nat) :
    ∃ u : Nat, 4^(3^d) = 1+3^(d+1)*u ∧ u%3=1 := by
  induction d with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨u,eq,md⟩ := ih
    let p := 3^d
    refine ⟨u+3*(p*u*u+p*p*u*u*u),?_,by omega⟩
    rw [Nat.pow_succ 3 d,Nat.pow_mul,eq,Nat.pow_succ 3 (d+1),Nat.pow_succ 3 d]
    unfold p
    grind

theorem four_block (d j : Nat) :
    ∃ w : Nat, 2^(2*3^d*j) = 1+3^(d+1)*w ∧ w%3=j%3 := by
  obtain ⟨u,eq,md⟩ := four_step d
  rw [Nat.pow_mul,Nat.pow_mul 2 2,show 2^2=4 from rfl,eq]
  induction j with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ j ih =>
    obtain ⟨w,e,m⟩ := ih
    refine ⟨w+u+3*(3^d*(u*w)),?_,by omega⟩
    rw [Nat.pow_succ _ j,e,Nat.pow_succ 3 d]
    grind

/-- Read the exponent and the next ternary digit from a return to one modulo $3^{d+1}$. -/
theorem order {a d w : Nat} (e : 2^a = 1+3^(d+1)*w) :
    ∃ j, a = 2*3^d*j ∧ w%3=j%3 := by
  have witness : ∃ j, a=2*3^d*j := by
    induction d generalizing w with
    | zero =>
      have even : a%2=0 := by
        have h : 2^a%3=1 := by rw [e]; omega
        rw [← Nat.mod_add_div a 2,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,
          Nat.pow_mod (2^2),show 2^2%3=1 from rfl,Nat.one_pow] at h
        by_cases z : a%2=0
        · exact z
        rw [show a%2=1 by omega] at h
        contradiction
      exact ⟨a/2,by omega⟩
    | succ d ih =>
      rw [Nat.pow_succ 3 (d+1),Nat.mul_assoc] at e
      obtain ⟨j,eq⟩ := ih e
      obtain ⟨v,b,c⟩ := four_block d j
      rw [eq,b] at e
      have z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3))
        (Nat.add_left_cancel e)
      have md : j%3=0 := by omega
      refine ⟨j/3,?_⟩
      rw [eq,Nat.pow_succ,← Nat.mul_assoc 2,Nat.mul_assoc (2*3^d),show 3*(j/3)=j by omega]
  obtain ⟨j,rfl⟩ := witness
  obtain ⟨v,b,c⟩ := four_block d j
  have z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3))
    (Nat.add_left_cancel (e.symm.trans b))
  exact ⟨j,rfl,by rwa [z]⟩

theorem lengths {a d w : Nat} (e : 2^a = 1+3^(d+1)*w) (md : w%3 = 2) :
    ∃ n, a = length d n := by
  obtain ⟨j,eq,b⟩ := order e
  exact ⟨j/3,by rw [length,show 3*(j/3)+2=j by omega,eq]⟩

theorem realize (d n : Nat) :
    ∃ w, 2^length d n = 1+3^(d+1)*w ∧ w%3=2 := by
  obtain ⟨w,e,md⟩ := four_block d (3*n+2)
  exact ⟨w,e,by omega⟩

/-!
## Reading the parameters back from an equality

The real inequality at equality and the terminal power of three
give an integer equation after denominators are cleared. The next
lemma shows why even this direction of the classification recovers
the **same** progression of lengths.
-/

/-- The start has the explicit power-of-two representation for equality with $d+1$ falls. -/
def Family (x d : Nat) : Prop :=
  ∃ n w, x = 2+9*4^d*w ∧ 2^length d n = 1+3^(d+1)*w ∧ w%3=2

theorem family_of_balance {x a d : Nat} (mem : InS x)
    (eq : 3^d*(x-2) = 3*4^d*(2^a-1)) :
    Family x d := by
  have z : x=2+9*(3*(x/27)+2) := by unfold InS at mem; omega
  let v := 3*(x/27)+2
  have id : 3^(d+1)*v = 4^d*(2^a-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    rw [← Nat.mul_assoc 3 (4^d),← eq,Nat.pow_succ]
    rw [show x-2=9*v by unfold v; omega]
    grind
  have cop : Nat.Coprime (4^d) (3^(d+1)) :=
    ((show Nat.Coprime 4 3 by decide).pow_left _).pow_right _
  have dv : 4^d ∣ v := cop.dvd_of_dvd_mul_left ⟨_,id⟩
  obtain ⟨w,hw⟩ := dv
  have h1 : 2^a = 1+3^(d+1)*w := by
    rw [hw,Nat.mul_left_comm] at id
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 4)) id
    have := Nat.two_pow_pos a
    omega
  have h2 : w%3 = 2 := by
    have t : (4^d*w)%3=2 := by rw [← hw]; unfold v; omega
    rw [Nat.mul_mod,Nat.pow_mod,show 4%3=1 from rfl,Nat.one_pow,Nat.one_mul,Nat.mod_mod] at t
    exact t
  obtain ⟨n,rfl⟩ := lengths h1 h2
  exact ⟨n,w,by rw [Nat.mul_assoc,← hw]; exact z,h1,h2⟩

theorem member {x d : Nat} (fam : Family x d) : InS x := by
  obtain ⟨n,w,rfl,_,md⟩ := fam
  have t : 4^d*w%3=2 := by
    rw [Nat.mul_mod,Nat.pow_mod,show 4%3=1 from rfl,Nat.one_pow,md]
  unfold InS
  rw [Nat.mul_assoc]
  omega

/-!
## Verifying every first-return guard

A pair `01` sends $x-2$ to $3(x-2)/4$. The first such pair
has residues $20,10,2$. Further pairs alternate between residues
2 and 1, always above the integer 1. After all $d$ pairs we get
$z+1=3\cdot2^a$. Because $a$ is even the last bit after the
climb and a fall is a rise.
-/

theorem passage {x d v : Nat} (p : 0 < v) (nine : 9 ∣ v)
    (e : x = 2+4^d*v) :
    let z := 2+3^d*v
    landing x = landing z ∧ gap x = gap z + 2*d ∧ count x = count z + d := by
  induction d generalizing x v with
  | zero => simp [e]
  | succ d ih =>
    let u := 4^d*v
    have up := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 4) (n:=d)) p
    have div : 9 ∣ u := Nat.dvd_trans nine (Nat.dvd_mul_left _ _)
    change 0 < u at up
    have f : x = 2+4*u := by rw [e,Nat.pow_succ',Nat.mul_assoc]
    have t : T x=1+2*u := by unfold T; split <;> omega
    have t' : T (T x) = 2+3*u := by rw [T]; split <;> omega
    have a := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
    have b := gap_continue (x:=T x) (by omega) (by unfold Stop InS; omega)
    have ae := (counts x).2 (by unfold Stop InS; omega) (by omega)
    have be := (counts (T x)).2 (by unfold Stop InS; omega) (by omega)
    have s := ih (x:=T (T x)) (v:=3*v) (by omega) (Nat.dvd_trans nine
      (Nat.dvd_mul_left _ _)) (by rw [t',Nat.mul_left_comm 3])
    dsimp only at s ⊢
    rw [Nat.pow_succ 3 d,Nat.mul_assoc]
    rw [fall,show x%2=0 by omega] at ae
    rw [fall,show T x%2=1 by omega] at be
    exact ⟨a.2.trans (b.2.trans s.1),by omega,by omega⟩

private theorem rise_end {v : Nat} (m : v%4=3) :
    WordGrowth.falls 2 (v-1) = 1 ∧ 4*walk 2 (v-1)+1 = 3*v := by
  have e : (v-1)%2=0 := by omega
  have a : T (v-1) = (v-1)/2 := by rw [T,ite_eq_left e]
  have f : WordGrowth.falls 2 (v-1)=1 := by
    rw [WordGrowth.falls,oddCount,e,oddCount,oddCount,a]
    omega
  have h := pair_value (v:=v) (by omega)
  exact h.resolve_right (by omega)

theorem climb_end {z a : Nat} (low : 2 ≤ a) (even : a%2=0)
    (eq : z+1 = 3*2^a) :
    gap z = a+2 ∧ count z = 1 ∧ 4*landing z+1 = 3^(a+2) := by
  have residue : z%9=2 := by
    have h : 2^a%3=1 := by
      rw [show a=2*(a/2) by omega,Nat.pow_mul,Nat.pow_mod,show 2^2%3=1 from rfl,Nat.one_pow]
    omega
  have m : (3^a*3)%4=3 := by
    rw [show a=2*(a/2) by omega,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,show 3^2%4=1 from rfl,Nat.one_pow]
  have e : z+1=4*(3*2^(a-2)) := by
    rw [eq,Nat.mul_left_comm,show 4=2^2 from rfl,← Nat.pow_add,Nat.add_sub_of_le low]
  have pos := Nat.two_pow_pos (a-2)
  have r1 : 2*T z=3*z+1 := by unfold T; split <;> omega
  have r2 : 2*T (T z)=3*T z+1 := by rw [T]; split <;> omega
  have first := gap_continue (x:=z) (by omega) (by unfold Stop InS; omega)
  have next := gap_continue (x:=T z) (by omega) (by unfold Stop InS; omega)
  have endpt := run26 (a-2) 27 (T (T z)) (by decide) (by omega)
    (by rw [Nat.mul_comm _ 27]; omega)
  have time : gap z = a+2 := by omega
  have tail : 3^(a-2)*27 = 3^a*3 := by
    rw [show 27 = 3^2*3 from rfl,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel low]
  have h := rise_end m
  refine ⟨time,?_,?_⟩
  · exact (tail_count time (eq.trans (Nat.mul_comm _ _))).trans h.1
  rw [first.2,next.2,endpt.2,tail,h.2,Nat.pow_add]
  omega

theorem jump {x d n w : Nat} (base : x = 2+9*4^d*w)
    (len : 2^length d n = 1+3^(d+1)*w) (md : w%3=2) :
    InS x ∧ gap x = length d n + 2 + 2*d ∧ count x = d+1 ∧
      4*landing x+1 = 3^(length d n+2) := by
  have m := member (x:=x) (d:=d) ⟨n,w,base,len,md⟩
  have start : x = 2+4^d*(9*w) := by rw [base]; ac_rfl
  have s := passage (by omega) (Nat.dvd_mul_right 9 w) start
  have e : 2+3^d*(9*w)+1 = 3*2^length d n := by
    rw [len,Nat.pow_succ]
    grind
  have a : 2 ≤ length d n ∧ length d n%2=0 := by
    have p := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n:=d))
      (show 0 < 3*n+2 by omega)
    rw [length,Nat.mul_assoc]
    omega
  obtain ⟨time,cnt,hit⟩ := climb_end a.1 a.2 e
  dsimp only at s
  rw [s.1,s.2.1,s.2.2,hit,time,cnt]
  exact ⟨m,rfl,Nat.add_comm _ _,rfl⟩

theorem balance {x d n w : Nat} (base : x = 2+9*4^d*w)
    (len : 2^length d n = 1+3^(d+1)*w) :
    3^d*(x-2) = 3*4^d*(2^length d n-1) := by
  rw [base,Nat.add_sub_cancel_left,len,Nat.add_sub_cancel_left,Nat.pow_succ]
  grind

theorem unbounded (d N : Nat) : ∃ x, N ≤ x ∧ Family x d := by
  obtain ⟨w,e,md⟩ := realize d N
  have size : 3^(d+1)*N ≤ length d N := by
    rw [length,Nat.pow_succ]
    grind
  have p : length d N < 2^length d N := Nat.lt_two_pow_self
  have q : N ≤ w :=
    Nat.le_of_mul_le_mul_left (by omega : 3^(d+1)*N ≤ 3^(d+1)*w)
      (Nat.pow_pos (by decide : 0 < 3))
  refine ⟨2+9*4^d*w,?_,N,w,rfl,e,md⟩
  have := Nat.le_mul_of_pos_left w (Nat.mul_pos (by decide : 0 < 9)
    (Nat.pow_pos (by decide : 0 < 4) (n:=d)))
  omega

/-!
## Can the missing third be enlarged?

Take $m=18n+11$ and $x=2^m-3$. The first three inputs have
parities `100` and lead to $z=3\cdot2^{m-3}-1$. We can reuse
the same climb, this time after the path has left the
equality cases. It will miss the two-thirds threshold by
a fixed additive amount.
-/

theorem near (n : Nat) :
    let m := 18*n+11
    let x := 2^m-3
    InS x ∧ gap x = m+2 ∧ count x = 3 ∧ 4*landing x+1 = 3^(m-1) := by
  let m := 18*n+11
  let x := 2^m-3
  have res : 2^m%27=23 := by
    rw [show m=18*n+11 from rfl,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,
      show 2^18%27=1 from rfl,Nat.one_pow]
  have high : 8 ≤ 2^(m-3) := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show 3 ≤ m-3 by unfold m; omega)
  have e : x+3=8*2^(m-3) := by
    have z : 2^m=8*2^(m-3) := by
      rw [show 8=2^3 from rfl,← Nat.pow_add,Nat.add_sub_of_le (by unfold m; omega)]
    unfold x
    omega
  have mem : InS x := by unfold InS; omega
  have r : 2*T x=3*x+1 := by rw [T]; split <;> omega
  have r' : 2*T (T x)=T x := by rw [T]; split <;> omega
  have r'' : 2*T (T (T x))=T (T x) := by rw [T]; split <;> omega
  have c := climb_end (a:=m-3) (z:=T (T (T x))) (by unfold m; omega)
    (by unfold m; omega) (by omega)
  unfold InS at mem
  have p := gap_continue (x:=x) (by omega) (by unfold Stop InS; omega)
  have q := gap_continue (x:=T x) (by omega) (by unfold Stop InS; omega)
  have s := gap_continue (x:=T (T x)) (by omega) (by unfold Stop InS; omega)
  have ep := (counts x).2 (by unfold Stop InS; omega) (by omega)
  have eq := (counts (T x)).2 (by unfold Stop InS; omega) (by omega)
  have es := (counts (T (T x))).2 (by unfold Stop InS; omega) (by omega)
  rw [fall,show x%2=1 by omega] at ep
  rw [fall,show T x%2=0 by omega] at eq
  rw [fall,show T (T x)%2=0 by omega] at es
  change InS x ∧ gap x = m+2 ∧ count x = 3 ∧ 4*landing x+1 = 3^(m-1)
  rw [p.2,q.2,s.2,c.2.2,show m-3+2=m-1 by unfold m; omega]
  exact ⟨mem,by unfold m at *; omega,by omega,rfl⟩

end Collatz.Extremal

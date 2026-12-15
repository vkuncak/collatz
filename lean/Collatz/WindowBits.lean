import Collatz.VisitPieces

/-!
# How can one binary tree check many trajectories?

A cycle visits $S=20\bmod27$. To bound the number of
visits we want to know how much the value can grow between
them, even when a long climb takes place at residue 26.
We may start measuring partway through one return, then
stop after one or more visits as soon as a useful bound holds.

The [bounds of 96 and 98](results.html#r-lap-length) both use
an external calculation on binary trees. We isolate its logic.
Why can we explore a whole family of possible starts using just
a few low bits? How do we account for steps between visits?
And what does it mean to restart the calculation?

We use integer scores for changes of a potential. On inputs
at least $2^{71}$ the intended potential is
$$
 1000\log_2((x+1)/27)+585h(x\bmod27).
$$
Taking a rise costs at most 585 in the logarithmic term.
A fall saves at least 999. The height change depends on just
the two residues. The next proof works with these **integer**
charges (`Windows.cost`). It allows any potential satisfying
the step bounds. The score (`Windows.score`) sums the charges
along an exact walk. The transition (`Windows.residue`)
needs only the current residue and the next parity bit.
-/

namespace Collatz.Windows

open VisitPieces

/-- Height table for this calculation. Compared with `levelOf`
on units modulo 27 only the height at 14 has changed. -/
def height (v : Nat) : Nat :=
  if v%3=0 then 1 else if v=14 then 3 else levelOf v

/-- Read the next residue from the current residue and one bit.
The inverse of two modulo 27 is 14. -/
def residue (v b : Nat) := 14*((1+2*b)*v+b)%27

def cost (v b : Nat) : Int :=
  (if b=0 then -999 else 585) + 585*((height (residue v b):Int)-height v)

/-- Sum the step bounds, starting before the first step. -/
def score : Nat → Nat → Int
  | 0,_ => 0
  | n+1,x => cost (x%27) (x%2) + score n (T x)

theorem residue_eq (x : Nat) : residue (x%27) (x%2)=T x%27 := by
  unfold residue T
  split
  · rename_i h
    rw [h]
    omega
  · rename_i h
    rw [show x%2=1 by omega]
    omega

theorem table (v b : Nat) (vr : v<27) (br : b<2) (unit : v%3≠0) :
    cost v b ≤ 1170*(if residue v b=20 then 1 else 0) +
      585*(if code v (residue v b)=3 then 1 else 0) := by
  have tab : ∀ v : Fin 27, ∀ b : Fin 2, v.val%3≠0 →
      cost v b ≤ 1170*(if residue v b=20 then 1 else 0) +
        585*(if code v (residue v b)=3 then 1 else 0) := by decide +kernel
  exact tab ⟨v,vr⟩ ⟨b,br⟩ unit

theorem score_add (m n x : Nat) :
    score (m+n) x = score m x + score n (walk m x) := by
  induction m generalizing x with
  | zero => simp [score,walk,orbit]
  | succ m ih =>
    rw [Nat.succ_add,score,score,ih,Int.add_assoc]
    rfl

theorem score_le (n x : Nat) (units : ∀ i, i<n → walk i x%3≠0) :
    score n x ≤ 1170*(arrivals n x:Int) + 585*(selfSteps n x:Int) := by
  induction n generalizing x with
  | zero => simp [score,arrivals,selfSteps]
  | succ n ih =>
    have nx : x%3≠0 := units 0 (by omega)
    have a := table (x%27) (x%2) (by omega) (by omega) (by omega)
    rw [residue_eq] at a
    have c := ih (T x) (fun i lt => units (i+1) (by omega))
    rw [score,arrivals,selfSteps,arriving,kind]
    split <;> split <;> omega

/-!
## The invariant at a node

The register width is 128. After $d$ divisions, at least
$128-d$ low bits remain reliable. The search has also exposed
some bits of an odd cofactor. Write $m$ for the integer
represented by the bits still hidden. A node stands for
all current values $x$ with
$$
  x\bmod27=v,\qquad x\equiv n+a m\pmod{2^{128-d}},
  \qquad 0\le m<2^{\text{bits}}.
$$
The slope $a$ lets us expose the next bit. For $m=2k+d'$
we replace $n$ by $n+d'a$. The parity of that value tells us
whether to rise or fall. After the division the new free
parameter is $k$. It has one fewer bit unless we already
knew the entire cofactor.
-/

structure Node where
  j : Nat
  g : Int
  v : Nat
  n : Nat
  a : Nat
  bits : Nat

/-- How many more times a register can be halved correctly is
recorded by `fuel`. The residue modulo 27 is stored separately. -/
def Covers (s : Node) (fuel x : Nat) : Prop :=
  x%27=s.v ∧ ∃ m, m<2^s.bits ∧ x%2^fuel=(s.n+s.a*m)%2^fuel

/-- Unsigned reduction to the size of the register. -/
def trim (n : Nat) := n%2^128

/-- Expose the low bit of the free parameter, then apply one
shortcut step. Only the choice zero is valid once `bits` is zero. -/
def next (s : Node) (d : Nat) : Node :=
  let w := trim (s.n+s.a*d)
  let b := w%2
  let z := residue s.v b
  let k := 1+2*b
  ⟨s.j+(if z=20 then 1 else 0),s.g+cost s.v b,z,trim (k*w+b)/2,
    trim (k*s.a),s.bits-1⟩

theorem trim_eq {i : Nat} (h : i≤128) (x : Nat) :
    trim x%2^i=x%2^i :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem halve {x n i : Nat} (e : x%2^(i+1)=n%2^(i+1)) :
    x/2%2^i=n/2%2^i := by
  rw [Nat.pow_succ'] at e
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,e]

theorem mod_add {x y a b m : Nat} (e : x%m=y%m) (f : a%m=b%m) :
    (x+a)%m=(y+b)%m := by
  rw [Nat.add_mod,Nat.add_mod y,e,f]

theorem mod_mul {x y a b m : Nat} (e : x%m=y%m) (f : a%m=b%m) :
    (x*a)%m=(y*b)%m := by
  rw [Nat.mul_mod,Nat.mul_mod y,e,f]

theorem at_bit {i x n a m : Nat} (room : i+1≤128)
    (e : x%2^(i+1)=(n+a*m)%2^(i+1)) :
    x%2^(i+1)=(trim (n+a*(m%2))+2*(a*(m/2)))%2^(i+1) := by
  have id : n+a*m=n+a*(m%2)+2*(a*(m/2)) := by
    have f := congrArg (fun v => n+a*v) (Nat.mod_add_div m 2)
    rw [Nat.mul_add,Nat.mul_left_comm a 2,← Nat.add_assoc] at f
    exact f.symm
  rw [e,id]
  exact mod_add (trim_eq room _).symm rfl

theorem parity {i x w a : Nat} (e : x%2^(i+1)=(w+2*a)%2^(i+1)) :
    x%2=w%2 := by
  have u := congrArg (fun v => v%2) e
  have d : 2∣2^(i+1) := Nat.pow_dvd_pow 2 (show 1≤i+1 by omega)
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d,Nat.add_mul_mod_self_left] at u
  exact u

/-- The factor of two in the hidden parameter cancels the division.
Reduction modulo the machine width is safe before halving. -/
theorem advance {i x w a k b m : Nat} (room : i+1≤128)
    (e : x%2^(i+1)=(w+2*(a*m))%2^(i+1)) :
    (k*x+b)/2%2^i=(trim (k*w+b)/2+trim (k*a)*m)%2^i := by
  have v : (k*x+b)%2^(i+1)=(k*(w+2*(a*m))+b)%2^(i+1) :=
    mod_add (mod_mul rfl e) rfl
  rw [Nat.mul_add k w,Nat.mul_left_comm k 2,Nat.add_right_comm,← Nat.mul_assoc k a] at v
  have d := halve v
  rw [Nat.add_mul_div_left _ _ (by decide : 0<2)] at d
  exact d.trans (mod_add (halve (trim_eq room _)).symm
    (mod_mul (trim_eq (by omega) _).symm rfl))

theorem bits_left {m bits : Nat} (lt : m<2^bits) :
    m/2<2^(bits-1) ∧ (m%2=0 ∨ (m%2=1 ∧ 0<bits)) := by
  cases bits with
  | zero => simp at lt; simp [lt]
  | succ k =>
    rw [Nat.pow_succ] at lt
    rw [Nat.succ_sub_one]
    omega

/-- Each actual input belongs to a legal child. Both the score
and the arrival count agree with the true shortcut step. -/
theorem cover_next {s : Node} {i x : Nat} (room : i+1≤128)
    (start : Covers s (i+1) x) :
    ∃ d, (d=0 ∨ (d=1 ∧ 0<s.bits)) ∧ Covers (next s d) i (T x) ∧
      (next s d).j=s.j+arriving x ∧
      (next s d).g=s.g+cost (x%27) (x%2) := by
  obtain ⟨v,m,lt,e⟩ := start
  obtain ⟨lt',choice⟩ := bits_left lt
  have a := at_bit room e
  have b := parity a
  have step : T x=((1+2*(x%2))*x+x%2)/2 := by
    unfold T
    split
    · rename_i h; simp [h]
    · rw [show x%2=1 by omega]
  refine ⟨m%2,choice,?_⟩
  simp only [next,← b,← v,residue_eq,arriving]
  refine ⟨⟨rfl,m/2,lt',?_⟩,trivial,trivial⟩
  rw [step]
  exact advance room a

/-!
## What a successful check guarantees

A table `limit` gives the allowed scores after $j$ visits.
At a node, stop if the score fits and the visit count is
between one and eight. Fail if we have gone too far, or if
a parity is needed and no reliable bits remain. Otherwise
visit both children if both are legal.

The theorem below quantifies over every integer represented
by the node. Each such integer can use its own stopping time.
The conclusion keeps track of the actual count, so windows of
different lengths may be joined.
-/

def finished (limit : Nat → Int) (s : Node) : Bool :=
  decide (0<s.j ∧ s.j≤8 ∧ s.g≤limit s.j)

def check (limit : Nat → Int) : Nat → Node → Bool
  | 0,s => finished limit s
  | i+1,s => finished limit s || (decide (s.j≤8) &&
    check limit i (next s 0) && (decide (s.bits=0) || check limit i (next s 1)))

def Result (limit : Nat → Int) (s : Node) (fuel x : Nat) : Prop :=
  ∃ t, t≤fuel ∧ 0<s.j+arrivals t x ∧ s.j+arrivals t x≤8 ∧
    s.g+score t x ≤ limit (s.j+arrivals t x)

theorem finish_here {limit : Nat → Int} {s : Node} (done : finished limit s)
    (fuel x : Nat) : Result limit s fuel x := by
  unfold finished at done
  refine ⟨0,Nat.zero_le _,?_⟩
  simpa [arrivals,score] using of_decide_eq_true done

theorem check_sound {limit : Nat → Int} {s : Node} {fuel x : Nat}
    (width : fuel≤128) (start : Covers s fuel x)
    (ok : check limit fuel s) : Result limit s fuel x := by
  induction fuel generalizing s x with
  | zero => exact finish_here ok _ _
  | succ i ih =>
    rw [check,Bool.or_eq_true] at ok
    rcases ok with done|go
    · exact finish_here done _ _
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at go
    obtain ⟨d,choice,child,j,g⟩ := cover_next width start
    have accept : check limit i (next s d) := by
      rcases choice with rfl|⟨rfl,pos⟩
      · exact go.1.2
      · exact go.2.resolve_left (Nat.ne_of_gt pos)
    obtain ⟨t,lt,low,high,v⟩ := ih (by omega) child accept
    rw [j] at low high
    rw [j,g,Int.add_assoc,Nat.add_assoc] at v
    refine ⟨t+1,by omega,?_⟩
    rw [arrivals,score]
    exact ⟨by omega,by omega,v⟩

/-!
## The forced fall

A climb at residue 26 starts at $27\cdot2^r u-1$ with
$u$ odd. After $r$ rises the value is $z=27\cdot3^r u-1$.
It is even. Its next residue is 13, and the free part of
$u=1+2m$ now multiplies $27\cdot3^r$. We can therefore
initialize the tree after one division, with 127 bits left.
-/

/-- The argument `g` bounds the score just before the forced fall. -/
def root (r w : Nat) (g : Int) : Node :=
  let a := 27*3^r
  ⟨0,g+cost 26 0,13,trim (a-1)/2,trim a,w-1⟩

theorem forced {z r u w : Nat} (hit : z+1=27*3^r*u)
    (odd : u%2=1) (small : u<2^w) (g : Int) :
    z%27=26 ∧ z%2=0 ∧ T z%27=13 ∧ Covers (root r w g) 127 (T z) := by
  have h : (z+1)%27=0 := by
    rw [hit,Nat.mul_assoc,Nat.mul_mod_right]
  have e : (z+1)%2=1 := by
    rw [hit,Nat.mul_mod,odd,Nat.mul_one,Nat.mod_mod,
      Nat.mul_mod,Nat.pow_mod,show 3%2=1 from rfl,Nat.one_pow]
  have a : z%27=26 := by omega
  have b : z%2=0 := by omega
  have d : T z%27=13 := by rw [← residue_eq,a,b]; decide
  refine ⟨a,b,d,d,u/2,(bits_left small).1,?_⟩
  let A := 27*3^r
  have s : z+1=A+2*(A*(u/2)) := by
    have f := congrArg (fun v => A*v) (Nat.mod_add_div u 2)
    rw [Nat.mul_add,odd,Nat.mul_one,Nat.mul_left_comm A 2] at f
    exact hit.trans f.symm
  have pos : 0<A := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have f : T z=(A-1)/2+A*(u/2) := by
    rw [T,ite_eq_left b,show z=A-1+2*(A*(u/2)) by omega,
      Nat.add_mul_div_left _ _ (by decide : 0<2)]
  rw [f]
  exact mod_add (halve (trim_eq (by decide) _)).symm
    (mod_mul (trim_eq (by decide) _).symm rfl)

/-- From the very start of the forced fall the claimed bound
is obtained after at most 128 shortcut steps. -/
theorem from_loop {limit : Nat → Int} {z r u w : Nat} {g : Int}
    (hit : z+1=27*3^r*u) (odd : u%2=1) (small : u<2^w)
    (ok : check limit 127 (root r w g)) :
    ∃ t, 0<t ∧ t≤128 ∧ 0<arrivals t z ∧ arrivals t z≤8 ∧
      g+score t z ≤ limit (arrivals t z) := by
  obtain ⟨a,b,d,start⟩ := forced hit odd small g
  obtain ⟨t,le,lo,hi,v⟩ := check_sound (by decide) start ok
  simp only [root,Nat.zero_add] at lo hi v
  refine ⟨t+1,Nat.succ_pos _,by omega,?_⟩
  have n : arriving z=0 := by rw [arriving,d]; decide
  rw [arrivals,n,Nat.zero_add,score,a,b,← Int.add_assoc]
  exact ⟨lo,hi,v⟩

end Collatz.Windows

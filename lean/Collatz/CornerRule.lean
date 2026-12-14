import Collatz.OnlyVisit
import Collatz.ThreeHigh

/-!
# Exactly when does the top row pass?

The previous section found a visible error on a particular
row. We can say exactly which patterns cause it on **any**
last row. Suppose the path from $x$ is first at time $t$
in the table of size $x+1$. No smaller start ties it and
no path in this range reaches its height earlier.

The profile test predicts this height if and only if
the word has one of the forms
$$
    1^a0^b\qquad\text{or}\qquad 1^a01\,0^b,
    \qquad a,b\ge0 .
$$
Here one denotes a rise and zero a fall. Equivalently,
after the first fall we may take one arbitrary step but
every step **after that** must be a fall
(`Multiplier.SimpleEnd`).

A quick way to see this is to track the difference
$$
    D=y+1-\frac{3^h}{2^t}(x+1)
$$
at the current height $y$. It starts at zero. A rise
takes $D$ to $3D/2$ and a fall to $(D+1)/2$. We need
$D<1$. After the first fall it is $1/2$. **Either**
next step takes it to $3/4$. Any more falls keep it
between $3/4$ and one, and a rise crosses one for good.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors Coordinated

variable {x y n i t : Nat} {w : Word}

def SimpleEnd : Word → Prop
  | [] => True
  | true::u => SimpleEnd u
  | [false] => True
  | false::_::v => ones v=0

def Beneath (a b : Nat) (w : Word) :=
  3^rises w*a + b*correction w < b*2^w.length

theorem beneath_rise (a b : Nat) (w : Word) :
    Beneath a b (true::w) ↔ Beneath (3*a) (2*b) w := by
  simp only [Beneath,rises,Bool.toNat_true,Nat.add_comm 1,correction,List.length_cons,
    Nat.pow_succ]
  rw [Nat.mul_assoc,Nat.mul_left_comm b 2,Nat.mul_assoc 2 b,Nat.mul_assoc 2 b,
    Nat.mul_comm (2^w.length),Nat.mul_left_comm b 2]

theorem beneath_fall (a b : Nat) (w : Word) :
    Beneath a b (false::w) ↔ Beneath (a+b) (2*b) w := by
  simp only [Beneath,rises,Bool.toNat_false,Nat.zero_add,correction,List.length_cons,
    Nat.pow_succ,Nat.mul_add]
  rw [Nat.mul_left_comm b 2, Nat.mul_comm b (3^rises w),Nat.mul_assoc 2 b,Nat.mul_assoc 2 b,
    Nat.mul_comm (2^w.length),Nat.mul_left_comm b 2,Nat.add_right_comm,Nat.add_assoc]

theorem beyond (w : Word) {a b : Nat} (h : b≤a) : ¬Beneath a b w := by
  induction w generalizing a b with
  | nil => simp [Beneath,rises,correction,h]
  | cons i w ih =>
    cases i
    · rw [beneath_fall];exact ih (by omega)
    rw [beneath_rise];exact ih (by omega)

theorem after_two (w : Word) {a b : Nat} (h : 3*b≤4*a) (k : a<b) :
    Beneath a b w ↔ ones w=0 := by
  induction w generalizing a b with
  | nil => simp [Beneath,rises,correction,k,ones]
  | cons i w ih =>
    cases i
    · rw [beneath_fall,ones_fall]
      exact ih (by omega) (by omega)
    rw [beneath_rise,ones_rise]
    simp [beyond w (by omega : 2*b≤3*a)]

theorem simple_iff (w : Word) : correction w<2^w.length ↔ SimpleEnd w := by
  induction w with
  | nil => simp [SimpleEnd,correction]
  | cons i w ih =>
    cases i
    · rcases w with _|⟨j,w⟩
      · simp [SimpleEnd,correction,rises]
      have h : Beneath 0 1 (false::j::w) ↔ ones w=0 := by
        rw [beneath_fall]
        cases j
        · rw [beneath_fall];exact after_two w (by decide) (by decide)
        rw [beneath_rise];exact after_two w (by decide) (by decide)
      simpa only [Beneath,Nat.mul_zero,Nat.zero_add,Nat.one_mul,SimpleEnd] using h
    rw [correction,List.length_cons,Nat.pow_succ',SimpleEnd,← ih]
    omega

theorem simple_edge (q : Line w x y) :
    2^w.length*y<(x+1)*3^ones w ↔ SimpleEnd w := by
  have h := shifted_path q
  rw [Nat.mul_succ] at h
  rw [← simple_iff,Nat.mul_comm (x+1)]
  omega

theorem first_prediction (p : First T (x+1) n x) :
    Predicted (x+1) n (walk n x) ↔ ¬Over (x+1) n x := by
  constructor
  · intro h
    obtain ⟨v,j,k,l,e,f⟩ := prediction_iff.mp h
    have b := p.2 j l v k e
    have t : x=v := by omega
    subst v
    rw [b.1] at f
    exact Nat.not_le_of_gt f
  intro h
  exact prediction_iff.mpr ⟨x,n,Nat.lt_succ_self _,Nat.le_refl _,rfl,Nat.lt_of_not_ge h⟩

theorem corner_rule (q : Line w x y) (p : First T (x+1) w.length x) :
    Predicted (x+1) w.length y ↔ SimpleEnd w := by
  have e := first_prediction p
  rw [Over,Nat.not_le,path_count q,walk,q.orbit_eq] at e
  exact e.trans (simple_edge q)

/-!
## A test for records

Suppose this first appearance also exceeds every
earlier value on its own row. Then the two forms
above simplify to a single possibility, all rises.
Indeed, after a fall, even one immediate rise fails
to get strictly above the value before the fall.

Consequently a strict record in the last row at
the last time is predicted exactly when the table
has a whole number of binary periods.
-/

def RowPeak (x n : Nat) := ∀ j<n, walk j x<walk n x

theorem no_ones (a : ones w=0) : C w=0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i
    · rw [ones_fall] at a
      simp [C,ih a]
    rw [ones_rise] at a
    omega

theorem simple_peak (q : Line w x y) (s : SimpleEnd w)
    (h : ∀ j<w.length, walk j x<y) : ones w=w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    cases i
    · have p : x<y := h 0 (by simp)
      rcases w with _|⟨b,w⟩
      · simp [Line,ones,C] at q
        omega
      have e : ones w=0 := s
      have c := no_ones e
      have bnd : y≤2^w.length*y := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      have m : 2^(w.length+1+1)*y=2*(2*(2^w.length*y)) := by
        rw [Nat.pow_succ',Nat.pow_succ'];ac_rfl
      cases b <;> simp [Line,ones_fall,ones_rise,e,c,C,m] at q <;> omega
    have a : Line ([true]++w) x y := q
    obtain ⟨v,b,t⟩ := a.split
    have e : T x=v := b.orbit_eq
    rw [← e] at t
    rw [ones_rise,List.length_cons,ih t s]
    exact fun j l => h (j+1) (by simp [l])

theorem corner_peak (p : First T (x+1) n x) (h : RowPeak x n) :
    Predicted (x+1) n (walk n x) ↔ 2^n ∣ x+1 := by
  constructor
  · intro a
    obtain ⟨w,rfl,f⟩ := path_word x n
    obtain ⟨d,b,_⟩ := f.full (simple_peak f ((corner_rule f p).mp a) h)
    exact ⟨d,b⟩
  rintro ⟨d,e⟩
  have q : walk n x ∈ seen T (x+1) n := all_seen.mpr ⟨x,n,p.1,Nat.le_refl _,rfl⟩
  rw [e,Nat.mul_comm] at q
  have a := (profile_exact n d _).mp q
  rw [Predicted,e,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)

/-!
## A peak beyond the initial climb can stay invisible

Suppose $x$ is the least nonnegative start **ever**
to reach its new row peak at time $n$. No arbitrarily
long search in the inverse profile can predict this
height below $x+1$ unless $2^n$ divides $x+1$.
Any later visit must be on the same row and the
inequality `Multiplier.Over` persists.

For example this applies if the peak beats the entire
trajectories of all smaller starts. No assumption that
the path from $x$ converges or never repeats is needed.
-/

def LeastSource (x y : Nat) := ∀ v, v<x → ∀ j, walk j v≠y

theorem least_peak (h : RowPeak x n) (l : LeastSource x (walk n x)) :
    (∃ t, Predicted (x+1) t (walk n x)) ↔ 2^n ∣ x+1 := by
  have u (v j : Nat) (p : v<x+1) (e : walk j v=walk n x) : v=x ∧ n≤j := by
    have b : v=x := Nat.le_antisymm (by omega) (Nat.le_of_not_gt (fun c => l v c j e))
    subst v
    exact ⟨rfl,Nat.le_of_not_gt (fun c => Nat.ne_of_lt (h j c) e)⟩
  have a : First T (x+1) n x := by
    refine ⟨Nat.lt_succ_self _,?_⟩
    intro j k v p e
    have := u v j p e
    omega
  refine ⟨?_,fun d => ⟨n,(corner_peak a h).mpr d⟩⟩
  rintro ⟨t,p⟩
  obtain ⟨v,j,b,_,e,k⟩ := prediction_iff.mp p
  obtain ⟨rfl,c⟩ := u v j b e
  apply (corner_peak a h).mp
  apply (first_prediction a).mpr
  intro r
  have q := r.later c
  rw [Over,e] at q
  exact Nat.not_lt_of_ge q k

/-!
## Inspect one further column

Suppose also that *every* row at step $n+1$ is below
this peak. Write $x+1=2^n m$ when the prediction is
positive. We can improve a whole number of periods
to **exactly one**.

If $m\ge2$, put $q=\lfloor m/2\rfloor$. The start
$2^{n+1}q-1$ is in range, and $n+1$ rises there give a
shifted height $3^{n+1}q$. But $3q\ge m$, contradicting
the extra observation. In particular a unique peak over
the entire table and all times can be predicted in its
least starting range only at the end of the climb from
$2^n-1$ to $3^n-1$.
-/

def NextBelow (x n : Nat) := ∀ v, v≤x → walk (n+1) v<walk n x

theorem one_period (a : 2^n ∣ x+1) (b : NextBelow x n) : x+1=2^n := by
  obtain ⟨m,e⟩ := a
  have h : 0<m := Nat.pos_of_ne_zero (by intro l;rw [l,Nat.mul_zero] at e;omega)
  by_cases q : m=1
  · simpa [q] using e
  have f : 0<m/2 := by omega
  have p := Nat.mul_pos (Nat.two_pow_pos (n+1)) f
  let z := 2^(n+1)*(m/2)-1
  have j : z+1=2^(n+1)*(m/2) := Nat.sub_add_cancel p
  have u : z≤x := by
    rw [Nat.pow_succ,Nat.mul_assoc] at j
    have d := Nat.mul_le_mul_left (2^n) (show 2*(m/2)≤m by omega)
    omega
  have d := Nat.add_lt_add_right (b z u) 1
  rw [odd_run_shift e,odd_run_shift j,Nat.pow_succ,Nat.mul_assoc] at d
  exact absurd d (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ (by omega)))

theorem peak_prediction (p : First T (x+1) n x) (h : RowPeak x n) (a : NextBelow x n) :
    Predicted (x+1) n (walk n x) ↔ x+1=2^n := by
  rw [corner_peak p h]
  exact ⟨fun e => one_period e a,fun e => e ▸ Nat.dvd_refl _⟩

theorem record_prediction (h : RowPeak x n) (l : LeastSource x (walk n x)) (a : NextBelow x n) :
    (∃ t, Predicted (x+1) t (walk n x)) ↔ x+1=2^n := by
  rw [least_peak h l]
  exact ⟨fun e => one_period e a,fun e => e ▸ Nat.dvd_refl _⟩

/-!
## Which all-time height records can be predicted?

Say $x>0$ sets a height record at time $n$ when it
first reaches its own all-time maximum then, and that
height strictly beats every value ever reached from
any smaller start (`Multiplier.HighRecord`). Under this
hypothesis a prediction at **some** deadline in the
smallest table containing $x$ is equivalent to
$x+1=2^n$.

In particular there is at most one candidate per bit
length. Even this possibility is rare. The earlier
[coordinated climbs](Chapter03.html) beat $3^k-1$
in almost every bit length $k$. The
[combined theorem](results.html#r-rare-records)
excludes every predicted record there. It makes no
assumption about the existence of all-time maxima on
arbitrary orbits. It applies whenever the record exists.
-/

def HighRecord (x n : Nat) :=
  0<x ∧ RowPeak x n ∧
  (∀ v, v<x → ∀ j, walk j v<walk n x) ∧
  (∀ j, walk j x≤walk n x)

theorem HighRecord.predicted (h : HighRecord x n) :
    (∃ t, Predicted (x+1) t (walk n x)) ↔ x+1=2^n := by
  refine record_prediction h.2.1 (fun v p j => Nat.ne_of_lt (h.2.2.1 v p j)) ?_
  intro v a
  rcases Nat.lt_or_eq_of_le a with l|rfl
  · exact h.2.2.1 v l _
  have q := h.2.2.2 (n+1)
  have p := walk_pos h.1 n
  have e : walk (n+1) v=T (walk n v) := orbit_succ ..
  rw [e] at q ⊢
  unfold T at *
  split at q <;> split <;> omega

theorem HighRecord.cap (h : HighRecord x n) (p : ∃ t, Predicted (x+1) t (walk n x)) :
    x+1=2^n ∧ walk n x+1=3^n ∧ ∀ v, v<2^n → ∀ j, walk j v<3^n := by
  have e := h.predicted.mp p
  have t := odd_run_shift (show x+1=2^n*1 by rw [e,Nat.mul_one])
  rw [Nat.mul_one] at t
  refine ⟨e,t,?_⟩
  intro v b j
  rw [← t]
  rcases Nat.lt_or_eq_of_le (show v≤x by omega) with l|rfl
  · exact Nat.lt_succ_of_lt (h.2.2.1 v l j)
  exact Nat.lt_succ_of_le (h.2.2.2 j)

end Collatz.Multiplier

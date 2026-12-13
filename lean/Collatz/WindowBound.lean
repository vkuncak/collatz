import Collatz.WindowBits

/-!
# Can we check the potential without real logarithms?

Suppose we want the potential in the preceding section to be
at most an integer $g$. Exponentiating both sides in base two
gives the inequality
$$
  (x+1)^{1000} 2^{585 h(x\bmod27)} \le 27^{1000}2^g.
$$
This is our definition of the bound (`Bound`). If $g$ is
negative, move its power of two to the other side. Everything
is an integer. In particular a long sequence of updates cannot
accumulate any rounding errors from a logarithm calculation.

The factor $1000$ lets us use small integer charges. A rise
costs 585 because $3^{1000}<2^{1585}$. At an even input
above 2047 the ratio $(x+2)/(x+1)$ is so close to one that
raising it to the thousandth power still gives less than two.
Hence a fall saves at least 999.
-/

namespace Collatz.Windows

open VisitPieces

set_option exponentiation.threshold 2000

/-- Write a signed exponent as a difference of natural numbers.
The choice of representation will not matter. -/
def Scaled (u v : Nat) (g : Int) : Prop :=
  ∃ a b : Nat, g=(a:Int)-b ∧ 2^b*u≤2^a*v

theorem Scaled.compare {u v a b : Nat} (s : Scaled u v ((a:Int)-b)) :
    2^b*u≤2^a*v := by
  obtain ⟨i,j,e,h⟩ := s
  have t := Nat.mul_le_mul_left (2^b) h
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm b j,Nat.pow_add,
    ← Nat.mul_assoc (2^b),← Nat.pow_add 2 b i,show b+i=j+a by omega,Nat.pow_add,
    Nat.mul_assoc,Nat.mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.pow_pos (by decide))

theorem Scaled.trans {u v w : Nat} {g h : Int}
    (s : Scaled u v g) (r : Scaled v w h) : Scaled u w (h+g) := by
  obtain ⟨a,b,e,s⟩ := s
  obtain ⟨i,j,d,r⟩ := r
  refine ⟨a+i,b+j,by omega,?_⟩
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^b),Nat.mul_assoc,Nat.mul_assoc]
  have p := Nat.mul_le_mul_left (2^j) s
  rw [Nat.mul_left_comm (2^j) (2^a)] at p
  exact Nat.le_trans p (Nat.mul_le_mul_left _ r)

theorem Scaled.weaken {u v : Nat} {g h : Int}
    (s : Scaled u v g) (lo : g≤h) : Scaled u v h := by
  obtain ⟨a,b,e,s⟩ := s
  refine ⟨a+(h-g).toNat,b,by omega,?_⟩
  exact Nat.le_trans s (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _)))

theorem scaled_nat {u v a : Nat} :
    Scaled u v (a:Int) ↔ u≤2^a*v := by
  constructor
  · intro h
    have h' : Scaled u v ((a:Int)-(0:Nat)) := by simpa using h
    simpa using h'.compare
  · exact fun h => ⟨a,0,by simp,by simpa using h⟩

def weight (x : Nat) := 2^(585*height (x%27))*(x+1)^1000
def Bound (x : Nat) (g : Int) := Scaled (weight x) (27^1000) g

theorem even_ratio {x : Nat} (big : 2048≤x) :
    (x+2)^1000≤2*(x+1)^1000 := by
  have a := Nat.pow_le_pow_left (show 2049*(x+2)≤2050*(x+1) by omega) 1000
  rw [Nat.mul_pow,Nat.mul_pow] at a
  have b := Nat.mul_le_mul_right ((x+1)^1000)
    (show 2050^1000≤2049^1000*2 by decide +kernel)
  rw [Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a b) (Nat.pow_pos (by decide))

/-- Pay for one step before adjusting for the two residue heights. -/
theorem unweighted {x : Nat} (big : 2048≤x) :
    2^1000*(T x+1)^1000≤2^(if x%2=0 then 1 else 1585)*(x+1)^1000 := by
  rw [← Nat.mul_pow]
  by_cases e : x%2=0
  · rw [ite_eq_left e,T,ite_eq_left e,show 2*(x/2+1)=x+2 by omega]
    exact even_ratio big
  · rw [ite_eq_right e,T,ite_eq_right e,
      show 2*((3*x+1)/2+1)=3*(x+1) by omega,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (by decide +kernel)

theorem weighted {x : Nat} (big : 2048≤x) :
    Scaled (weight (T x)) (weight x) (cost (x%27) (x%2)) := by
  let a := 585*height (T x%27)
  let b := 585*height (x%27)
  let e := if x%2=0 then 1 else 1585
  refine ⟨a+e,b+1000,?_,?_⟩
  · unfold a b e cost
    rw [residue_eq]
    split <;> omega
  change 2^(b+1000)*(2^a*(T x+1)^1000)≤2^(a+e)*(2^b*(x+1)^1000)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc (2^a),
    Nat.mul_left_comm (2^1000) (2^a),Nat.mul_left_comm (2^e) (2^b),
    Nat.mul_left_comm (2^a) (2^b)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (unweighted big))

/-- The assumptions along the orbit. A cycle above the verified
threshold has both properties. -/
def Large (x : Nat) := ∀ t, 2048≤walk t x ∧ walk t x%3≠0

theorem Large.after {x : Nat} (l : Large x) (n : Nat) : Large (walk n x) := by
  intro t
  change 2048≤orbit T t (orbit T n x) ∧ orbit T t (orbit T n x)%3≠0
  rw [← orbit_add]
  exact l _

theorem Bound.after {x : Nat} {g : Int} (b : Bound x g) (l : Large x) (t : Nat) :
    Bound (walk t x) (g+score t x) := by
  induction t generalizing x g with
  | zero => simpa [score,walk,orbit] using b
  | succ t ih =>
    have a : Bound (T x) (g+cost (x%27) (x%2)) :=
      (weighted (show 2048≤x from (l 0).1)).trans b
    rw [score,← Int.add_assoc]
    exact ih a (l.after 1)

theorem Bound.weaken {x : Nat} {g h : Int} (b : Bound x g) (d : g≤h) :
    Bound x h :=
  Scaled.weaken b d

/-!
## How many unknown bits can there be?

At a start $x+1=27\cdot2^r u$ the residue is 26 and the
height is zero. At budget $B$ the test becomes
$2^{1000r}u^{1000}\le2^B$. In particular $1000r\le B$
and $u$ fits in $\lceil(B-1000r)/1000\rceil$ bits,
with at least one bit allowed for $u=1$. The possible equality
at the next power of two is excluded because $u$ is odd.
-/

def width (B r : Nat) := max 1 ((B-1000*r+999)/1000)

theorem root_width {x r u B : Nat} (a : x+1=27*2^r*u) (odd : u%2=1)
    (b : Bound x (B:Int)) : 1000*r≤B ∧ u<2^width B r := by
  have v : x%27=26 := by rw [Nat.mul_assoc] at a; omega
  have h : height (x%27)=0 := by rw [v]; decide
  have d := scaled_nat.mp b
  rw [weight,h,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,a,
    Nat.mul_assoc,Nat.mul_pow,Nat.mul_comm (2^B)] at d
  have z := Nat.le_of_mul_le_mul_left d (Nat.pow_pos (by decide))
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm r] at z
  have u1 : 0<u^1000 := Nat.pow_pos (by omega)
  have lo := Nat.le_trans (Nat.le_mul_of_pos_right _ u1) z
  have first := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lo
  refine ⟨first,?_⟩
  have span : B≤1000*r+1000*width B r := by unfold width; omega
  have up := Nat.le_trans z (Nat.pow_le_pow_right (by decide : 0<2) span)
  rw [Nat.pow_add,Nat.mul_comm 1000 (width B r),Nat.pow_mul 2 (width B r)] at up
  have order := Nat.le_of_mul_le_mul_left up (Nat.pow_pos (by decide))
  have p : 1≤width B r := Nat.le_max_left _ _
  have e : 2^width B r%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 p)
  have le : u≤2^width B r := Nat.le_of_not_gt (fun bad =>
    Nat.not_le_of_gt (Nat.pow_lt_pow_left bad (by decide : 1000≠0)) order)
  omega

/-!
## Starting from a small cut

If a section contains a value below $19\cdot2^{71+s}$ before
its climb, we can start a window there. The largest height is
three, and $19^{1000}2^{505}<27^{1000}$. The budget required is
therefore at most $72250+1000s$. In particular the four levels
$s=0,4,8,15$ fit in the first four rows of the table.
-/

theorem ht_le (v : Nat) : height v≤3 := by
  unfold height levelOf
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem cut_bound {x s B : Nat} (small : x<19*2^(71+s)) (room : 72250+1000*s≤B) :
    Bound x B := by
  have a := Nat.pow_le_pow_left (show x+1≤19*2^(71+s) by omega) 1000
  have h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 585*height (x%27)≤1755 from Nat.mul_le_mul_left 585 (ht_le _))
  apply scaled_nat.mpr
  refine Nat.le_trans (Nat.mul_le_mul h a) ?_
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_left_comm,← Nat.pow_add,
    show 1755+(71+s)*1000=505+(72250+1000*s) by omega,Nat.pow_add,
    ← Nat.mul_assoc,Nat.mul_comm (2^B)]
  exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_right (by decide) room)

end Collatz.Windows

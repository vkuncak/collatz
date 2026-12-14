import Collatz.ProfileVolume

/-!
# Can we check a large union without listing its elements?

At time 12 the exact formula asks for a sum over $3^{12}$
residues. Many consecutive choices of **ternary digits**, read
from the low end, have the same answer no matter what comes
next. A tree (`FirstRows.Chart`) can store the function of a
residue with a single leaf for all such choices. A node reads
one digit. A leaf returns the same integer for every input
(`FirstRows.Chart.run`).

We work with the integer profile $P_t$ of the preceding
lessons. If the root branches are the functions $a,b,c$, the
arguments $2y$ and $2y+1$ rearrange them. For instance,
$2(3j+2)=3(2j+1)+1$. On input digit 2, doubling therefore asks
branch $b$ to use $2j+1$. Only one bit of carry is needed.
This is the meaning of the Boolean in `FirstRows.Chart.twice`.
-/

namespace Collatz.FirstRows

inductive Chart where
  | leaf (v : Nat)
  | node (a b c : Chart)

open Chart

def Chart.run : Chart → Nat → Nat
  | leaf a, _ => a
  | node a b c, y => if y%3=0 then a.run (y/3)
    else if y%3=1 then b.run (y/3) else c.run (y/3)

def Chart.pack : Chart → Chart → Chart → Chart
  | leaf a, leaf b, leaf c => if a=b ∧ a=c then leaf a else node (leaf a) (leaf b) (leaf c)
  | a,b,c => node a b c

def Chart.digit (p : Chart) (i : Nat) := match p with
  | leaf v => leaf v
  | node a b c => if i=0 then a else if i=1 then b else c

def Chart.twice : Chart → Bool → Chart
  | leaf x, _ => leaf x
  | node a b c,false => node (a.twice false) (c.twice false) (b.twice true)
  | node a b c,true => node (b.twice false) (a.twice true) (c.twice true)

def Chart.scale (b : Nat) : Chart → Chart
  | leaf v => leaf (b*v)
  | node a c d => node (a.scale b) (c.scale b) (d.scale b)

def Chart.floorAt (v : Nat) : Chart → Chart
  | leaf u => leaf (max v u)
  | node a b c => pack (a.floorAt v) (b.floorAt v) (c.floorAt v)

def Chart.join : Chart → Chart → Chart
  | leaf v, q => q.floorAt v
  | p, leaf v => p.floorAt v
  | node a b c,node d e f => pack (a.join d) (b.join e) (c.join f)

/-!
## One more step

`FirstRows.Chart.next` takes the maximum of the empty path,
the last halving and the possible last rise. For $y=3j+2$
the odd predecessor is $2j+1$. The other two residue classes
have no such term. After any comparison, `FirstRows.Chart.pack`
folds three equal constant branches into one leaf. Compression
only changes the representation.
-/

def Chart.next (p : Chart) (v : Nat) :=
  let d := p.twice false
  pack ((d.digit 0).floorAt v) ((d.digit 1).floorAt v)
    (((d.digit 2).floorAt v).join ((p.twice true).scale 3))

def Chart.build : Nat → Chart
  | 0 => leaf 1
  | t+1 => (build t).next (2^(t+1))

def Chart.total : Chart → Nat → Nat
  | p,0 => p.run 0
  | leaf a,k+1 => a * 3^(k+1)
  | node a b c,k+1 => a.total k + b.total k + c.total k

theorem Chart.run_pack (a b c : Chart) (y : Nat) :
    (pack a b c).run y = (node a b c).run y := by
  cases a <;> cases b <;> cases c <;> try rfl
  rw [pack]
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := e
    simp [run]
  rfl

theorem Chart.run_digit (p : Chart) (y : Nat) :
    (p.digit (y%3)).run (y/3) = p.run y := by
  cases p with
  | leaf v => rfl
  | node a b c => simp only [digit,run]; split <;> first | rfl | split <;> rfl

theorem Chart.run_twice (p : Chart) (b : Bool) (y : Nat) :
    (p.twice b).run y = p.run (2*y+b.toNat) := by
  induction p generalizing b y with
  | leaf v => simp [twice,run]
  | node u v w ih jh kh =>
    cases b <;> simp only [twice,run,ih,jh,kh,Bool.toNat_true,Bool.toNat_false]
    all_goals split <;> (try split) <;> (try split) <;> (try split) <;>
      first | omega | congr 1; omega

theorem Chart.run_scale (p : Chart) (n y : Nat) :
    (p.scale n).run y = n*p.run y := by
  induction p generalizing y with
  | leaf v => rfl
  | node a b c i j k =>
    simp only [scale,run,i,j,k]
    split <;> first | rfl | split <;> rfl

theorem Chart.run_floor (p : Chart) (v y : Nat) :
    (p.floorAt v).run y = max v (p.run y) := by
  induction p generalizing y with
  | leaf a => rfl
  | node a b c i j k =>
    simp only [floorAt,run_pack,run,i,j,k]
    split <;> first | rfl | split <;> rfl

theorem Chart.run_join (p q : Chart) (y : Nat) :
    (p.join q).run y = max (p.run y) (q.run y) := by
  induction p generalizing q y with
  | leaf v => simp [join,run_floor, run]
  | node a b c i j k =>
    cases q with
    | leaf v => simp [join,run_floor,run,Nat.max_comm]
    | node d e f =>
      simp only [join,run_pack,run,i,j,k]
      split <;> first | rfl | split <;> rfl

theorem Chart.run_next (p : Chart) (v y : Nat) :
    (p.next v).run y = max v (max (p.run (2*y))
      (if y%3=2 then 3*p.run (prior y) else 0)) := by
  have d := run_digit (p.twice false) y
  rw [run_twice,Bool.toNat_false,Nat.add_zero] at d
  simp only [next,run_pack,run,run_join,run_floor,run_scale,run_twice,
    Bool.toNat_true,prior]
  rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with a|a|a <;>
    rw [a] at d ⊢ <;> rw [d] <;> simp <;> omega

theorem Chart.correct (t y : Nat) : (build t).run y = profile t y := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih => simp only [build,run_next,profile,ih]

/-!
## Reading the sum from the tree

At a leaf with $k$ digits to spare, multiply its value by
$3^k$. At a node add three sums with one fewer digit.
`FirstRows.Chart.mass_eq` relates this algorithm to the original
list formula. The last calculation runs in the kernel.
-/

theorem Chart.triple (a b c : Chart) (n : Nat) :
    ((List.range (n*3)).map (node a b c).run).sum =
    ((List.range n).map a.run).sum + ((List.range n).map b.run).sum +
      ((List.range n).map c.run).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have r (p : Chart) (k : Nat) :
        ((List.range (k+1)).map p.run).sum =
          ((List.range k).map p.run).sum + p.run k := by
      simp [List.range_succ]
    rw [Nat.succ_mul,r,r,r,ih,r,r,r]
    rw [run,run,run]
    simp only [show n*3%3=0 by omega,show (n*3+1)%3=1 by omega,show (n*3+2)%3=2 by omega,
      show (n*3)/3=n by omega,show (n*3+1)/3=n by omega,show (n*3+2)/3=n by omega]
    simp
    omega

theorem Chart.total_correct (p : Chart) (k : Nat) :
    p.total k = ((List.range (3^k)).map p.run).sum := by
  induction k generalizing p with
  | zero => simp [total]
  | succ k ih =>
    cases p with
    | leaf v =>
      have h (n : Nat) : ((List.range n).map (leaf v).run).sum = v*n := by
        induction n with
        | zero => simp
        | succ n j =>
          rw [List.range_succ,List.map_append,List.sum_append,j,Nat.mul_succ]
          simp [run]
      rw [total,h]
    | node a b c => rw [total,Nat.pow_succ,triple,ih,ih,ih]

theorem Chart.mass_eq (t : Nat) : mass t=(build t).total t := by
  have e : (build t).run = profile t := funext (correct t)
  rw [mass,total_correct,e]

def Chart.leaves : Chart → Nat
  | leaf _ => 1
  | node a b c => a.leaves+b.leaves+c.leaves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem Chart.compute :
    (build 12).total 12 = 3265634232 ∧ (build 12).leaves = 923 := by decide +kernel

theorem mass_twelve : mass 12=3265634232 :=
  (mass_eq _).trans Chart.compute.1

theorem count_twelve : volume T 2176782336 12=3265634232 := by
  have h := aligned_volume 12 1
  rw [mass_twelve,Nat.one_mul,Nat.one_mul] at h
  exact h

end Collatz.FirstRows

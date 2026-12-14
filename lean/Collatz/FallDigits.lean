import Collatz.PadClimbs

/-!
# Chapter overview

Two neighbors can disagree until the very last step.
For instance, start the shortcut map at 12 and 13 and
read each row from left to right.
$$
\begin{aligned}
 12&\to6\to3\to5,\\
 13&\to20\to10\to5 .
\end{aligned}
$$
We count two starts, one final height and two witnesses
to that height. Both paths have two falls and one rise.
Where else in the same column do repetitions occur?

We will vary the number of rises, keeping the number
of falls fixed. For each rise record the number of
earlier falls (`Fibers.levels`). These short lists
determine the final heights (`Fibers.output`). We can
count the witnesses (`Fibers.multiplicity`) without
constructing the starts. This turns an orbit question
into a question about lists. In particular, long blocks
of equal digits will explain why [a single polynomial](results.html#r-fiber-poly)
eventually predicts each count exactly.
-/

/-!
# When do different starts give the same height?

Take the shortcut map for exactly $t$ steps. Write $h$ for
the number of rises and $d=t-h$ for the number of falls.
Look at all the $(t+1)$-bit starts with these counts. There
are $\binom td$ of them. How many **different** numbers do
we see in the final column? How many appear twice, three
times, or more?

The [previous chapter](Chapter15.html) gives a proportion
approaching one for unique heights near the top of the column.
Here we want the **exact** counts. With two falls, for example,
the answer for the number of distinct heights is
$$
  \binom{h+2}2-h .
$$
The loss $h$ is small compared with the total. It is still
unbounded. To explain the formula we will find a finite test
for repetitions.

## One digit for each rise

For each rise, write down how many falls have already happened.
Read those numbers from the **last** rise to the first
(`Fibers.levels`). The digits are weakly decreasing, and each
lies between zero and $d$ (`Fibers.legal`). For example the
parity word $1101001$ has chronological counts $0,0,1,3$,
so its digit list is $3,1,0,0$. The total $d$ must also be
known, since the last rise need not be the last step.
-/

namespace Collatz.Fibers

open ResidueProduct Neighbors

def readBack : Word → List Nat
  | [] => []
  | false::w => readBack w
  | true::w => w.count false :: readBack w

def levels (w : Word) := readBack w.reverse

def legal (d : Nat) : List Nat → Prop
  | [] => True
  | a::v => a≤d ∧ legal a v

def assemble (d : Nat) : List Nat → Word
  | [] => List.replicate d false
  | a::v => (assemble a v ++ [true]) ++ List.replicate (d-a) false

theorem read_example :
    levels [true,true,false,true,false,false,true] = [3,1,0,0] ∧
    assemble 3 [3,1,0,0] = [true,true,false,true,false,false,true] := by decide +kernel

theorem totals (w : Word) : ones w + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp [ones] at * <;> omega

theorem more_rise (w : Word) :
    levels (w++[true]) = w.count false :: levels w := by
  simp [levels,readBack]

theorem more_fall (w : Word) :
    levels (w++[false]) = levels w := by simp [levels,readBack]

theorem final_falls (w : Word) (n : Nat) :
    levels (w++List.replicate n false) = levels w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show List.replicate (n+1) false=List.replicate n false ++ [false] by
      simpa using (List.replicate_append_replicate (n:=n) (m:=1) (a:=false)).symm,
      ← List.append_assoc,more_fall,ih]

theorem all_falls (d : Nat) : ones (List.replicate d false)=0 := by
  have h := totals (List.replicate d false)
  simp only [List.count_replicate_self,List.length_replicate] at h
  omega

theorem assembled {d : Nat} {u : List Nat} (p : legal d u) :
    ones (assemble d u)=u.length ∧ (assemble d u).count false=d ∧
      levels (assemble d u)=u := by
  induction u generalizing d with
  | nil =>
    rw [assemble]
    have h := final_falls [] d
    simp only [List.nil_append] at h
    exact ⟨all_falls d,by simp,by simpa [levels,readBack] using h⟩
  | cons a u ih =>
    rw [legal] at p
    obtain ⟨r,f,v⟩ := ih p.2
    rw [assemble,final_falls,more_rise,f,v]
    rw [ones_append,ones_append,r,all_falls,List.count_append,List.count_append,f]
    simp [ones]
    omega

theorem levels_assemble {d : Nat} {u : List Nat} (p : legal d u) :
    levels (assemble d u)=u := (assembled p).2.2

theorem assemble_more {d : Nat} {u : List Nat} (p : legal d u) :
    assemble (d+1) u=assemble d u ++ [false] := by
  have add (n : Nat) : List.replicate (n+1) false=List.replicate n false ++ [false] := by
    simpa using (List.replicate_append_replicate (n:=n) (m:=1) (a:=false)).symm
  cases u with
  | nil => exact add d
  | cons a u =>
    rw [legal] at p
    rw [assemble,assemble,show d+1-a=d-a+1 by omega,add]
    simp only [List.append_assoc]

theorem legal_more {d : Nat} {u : List Nat} (p : legal d u) : legal (d+1) u := by
  cases u with
  | nil => trivial
  | cons a v =>
    rw [legal] at *
    exact ⟨Nat.le_succ_of_le p.1,p.2⟩

theorem normal (w : Word) : legal (w.count false) (levels w) ∧
    assemble (w.count false) (levels w)=w := by
  rw [← List.reverse_reverse w]
  generalize w.reverse = v
  induction v with
  | nil => exact ⟨trivial,rfl⟩
  | cons b v ih =>
    rw [List.reverse_cons]
    generalize v.reverse=w at *
    cases b with
    | false =>
      rw [more_fall,List.count_append,show [false].count false=1 by decide]
      exact ⟨legal_more ih.1,by rw [assemble_more ih.1,ih.2]⟩
    | true =>
      rw [more_rise,List.count_append,show [true].count false=0 by decide,Nat.add_zero]
      exact ⟨⟨Nat.le_refl _,ih.1⟩,by rw [assemble,ih.2,Nat.sub_self]; simp⟩

theorem levels_length (w : Word) : (levels w).length=ones w := by
  have f := (assembled (normal w).1).1
  rwa [(normal w).2,eq_comm] at f

/-!
## The number that determines the height

Recall the [affine numerator](results.html#r-source-digits)
$2^t T^t(x)=3^h x+C(w)$. If the last rise is preceded by
$a$ falls, its position is $h-1+a$, counting from zero.
All earlier contributions to $C$ gain a factor of three.
The falls at the end add nothing. Thus we can evaluate $C$
from the digit list alone (`Fibers.value`).

For equal counts, two words give the same height from their
respective $(t+1)$-bit starts exactly when their two values
of $C$ agree **modulo** $3^h$. Indeed a word gives the least
endpoint residue on the first period of starts and that
residue plus $3^h$ on the second period. The second period
is our starting band.
-/

def value : List Nat → Nat
  | [] => 0
  | a::v => 3*value v + 2^(v.length+a)

theorem zero_C (n : Nat) : C (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,C,ih]

theorem digits_value {d : Nat} {v : List Nat} (p : legal d v) :
    C (assemble d v) = value v := by
  induction v generalizing d with
  | nil => exact zero_C d
  | cons a v ih =>
    rw [legal] at p
    have l := totals (assemble a v)
    rw [(assembled p.2).1,(assembled p.2).2.1] at l
    rw [assemble,C_append,all_falls,zero_C,C_append,ih p.2,← l,value]
    simp [ones,C]

theorem col_value (w : Word) : C w=value (levels w) := by
  have h := digits_value (normal w).1
  rwa [(normal w).2] at h

theorem same_residue {w v : Word} (l : w.length=v.length) (h : ones w=ones v) :
    residue w=residue v ↔ C w%3^ones w=C v%3^ones w := by
  constructor
  · intro p
    have a := root_residue w
    have b := root_residue v
    unfold Root at a b
    rw [l,h,p] at a
    rw [h,← a,b]
  · intro p
    rw [residue,residue,l,h,Nat.mul_mod,Nat.mul_mod _ (C v)]
    rw [h] at p
    rw [p]

def output (d : Nat) (u : List Nat) :=
  walk (u.length+d) (upperStart (assemble d u))

theorem output_value {d : Nat} {u : List Nat} (p : legal d u) :
    output d u = residue (assemble d u) + 3^u.length := by
  have e := (upper_path (assemble d u)).orbit_eq
  have l := totals (assemble d u)
  rw [(assembled p).1,(assembled p).2.1] at l
  rw [← l,(assembled p).1] at e
  exact e

theorem output_eq {d : Nat} {u v : List Nat} (a : legal d u) (b : legal d v)
    (l : u.length=v.length) :
    output d u=output d v ↔ value u%3^u.length=value v%3^u.length := by
  have h := (assembled a).1.trans (l.trans (assembled b).1.symm)
  have t := totals (assemble d u)
  have s := totals (assemble d v)
  rw [h,(assembled a).2.1] at t
  rw [(assembled b).2.1] at s
  rw [output_value a,output_value b,← l,Nat.add_right_cancel_iff,
    same_residue (t.symm.trans s) h,digits_value a,digits_value b,(assembled a).1]

/-!
## Exercise 16.1

**Statement.** Find two words of length three with one rise
and two falls that give the same height. Compute the two starts
in the four-bit band.

<details class="proof" markdown="1">
<summary>Solution</summary>

Take $100$ and $001$. Their digits are $0$ and $2$, so the
values of $C$ are $1$ and $4$. These agree modulo three.
Solving $8y=3x+C$ in the band gives $x=13$ and $x=12$,
respectively, with $y=5$.

</details>
-/

theorem two_sources : upperStart (assemble 2 [0])=13 ∧ upperStart (assemble 2 [2])=12 ∧
    output 2 [0]=5 ∧ output 2 [2]=5 := by decide +kernel

end Collatz.Fibers

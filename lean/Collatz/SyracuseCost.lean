import Collatz.ArrivalGaps
import Collatz.Rank

/-!
# The same question for the odd map

When **both** endpoints are odd, the time measured in
shortcut steps is exactly the total number of divisions by
two in the odd-to-odd map. For a positive odd $x$ write
$$
\begin{aligned}
 a(x)&=\nu_2(3x+1),\\
 S(x)&=(3x+1)/2^{a(x)} .
\end{aligned}
$$
Here $\nu_2$ (`twos`) counts factors of two. The map $S$
is often called the Syracuse map. In Lean these functions
are `InverseTime.divisions` and `InverseTime.S`. Write
$A_h(x)$ for the sum of $a$ along the first $h$ steps
of $S$ (`InverseTime.totalCost`).

For instance $7\to11\to17$ takes two steps of either
map. From 29 the shortcut path is
$29\to44\to22\to11\to17$. The odd map takes two steps
again but now their costs are three and one.

This is a different compression from [counting falls](results.html#r-fall-clock).
One step of $S$ uses a single rise and all the immediately
following falls up to the next odd number.
-/

namespace Collatz.InverseTime

def divisions (x : Nat) := twos (3*x+1)

def S (x : Nat) := (3*x+1)/2^divisions x

def totalCost : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, x => divisions x + totalCost h (S x)

theorem twos_split {a w : Nat} (o : w%2=1) : twos (2^a*w)=a := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,twos]
    split
    · rfl
    · split <;> omega
  | succ a ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos a) (show 0<w by omega)
    rw [Nat.pow_succ',Nat.mul_assoc,twos,ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.mul_div_cancel_left _ (by decide),ih]

theorem split_eq {x a y : Nat} (e : 3*x+1=2^a*y) (o : y%2=1) :
    divisions x=a ∧ S x=y := by
  have f : divisions x=a := by rw [divisions,e,twos_split o]
  exact ⟨f,by rw [S,e,f,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]⟩

theorem odd_map (x : Nat) :
    3*x+1=2^divisions x*S x ∧ S x%2=1 := by
  obtain ⟨a,y,e,o⟩ := split_twos_odd (show 0<3*x+1 by omega)
  rw [(split_eq e o).1,(split_eq e o).2]
  exact ⟨e,o⟩

theorem divisions_pos {x : Nat} (o : x%2=1) : 0<divisions x := by
  obtain ⟨e,r⟩ := odd_map x
  cases f : divisions x with
  | zero => rw [f,Nat.pow_zero,Nat.one_mul] at e; omega
  | succ => omega

theorem skip_halves (a y : Nat) : walk a (2^a*y)=y ∧ oddCount a (2^a*y)=0 := by
  induction a with
  | zero => simp [walk,orbit,oddCount]
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have e : T (2*(2^a*y))=2^a*y := by rw [T];split <;> omega
    rw [walk,orbit,e,oddCount,e,ih.2]
    exact ⟨ih.1,by simp⟩

theorem division_step {x a y : Nat} (o : x%2=1) (z : 0<a) (e : 3*x+1=2^a*y) :
    walk a x=y ∧ oddCount a x=1 := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  have q : T x=2^k*y := by rw [T,ite_eq_right (by omega),e];omega
  rw [walk,orbit,oddCount,q,o,(skip_halves k y).2]
  exact ⟨(skip_halves k y).1,rfl⟩

theorem one_jump {x : Nat} (o : x%2=1) :
    walk (divisions x) x=S x ∧ oddCount (divisions x) x=1 :=
  division_step o (divisions_pos o) (odd_map x).1

theorem odd_clock {x : Nat} (o : x%2=1) (h : Nat) :
    walk (totalCost h x) x=orbit S h x ∧ oddCount (totalCost h x) x=h ∧
      orbit S h x%2=1 := by
  induction h generalizing x with
  | zero => exact ⟨rfl,rfl,o⟩
  | succ h ih =>
    obtain ⟨e,r⟩ := one_jump o
    rw [totalCost,oddCount_add,e,r,walk,orbit_add,show orbit T _ x=_ from e,
      Nat.add_comm 1]
    obtain ⟨f,g,b⟩ := ih (odd_map x).2
    exact ⟨f,by rw [g],b⟩

/-!
## Why the two clocks agree here

After $h$ odd-map jumps we are at an odd number with $h$
rises behind us. This point in time is unique. Moving even
one step further would consume the next rise. Therefore
recording $h$ and an odd destination also identifies the
total cost when the start is fixed.
-/

theorem next_rise {x i j : Nat} (o : walk i x%2=1) (l : i<j) :
    oddCount i x<oddCount j x := by
  obtain ⟨k,rfl⟩ : ∃ k, j=i+(k+1) := ⟨j-i-1,by omega⟩
  rw [oddCount_add,oddCount,o]
  omega

theorem cost_iff {x y t h : Nat} (p : x%2=1) (q : y%2=1) :
    (walk t x=y ∧ oddCount t x=h) ↔ (orbit S h x=y ∧ totalCost h x=t) := by
  obtain ⟨e,r,o⟩ := odd_clock p h
  constructor
  · rintro ⟨a,b⟩
    have v : totalCost h x=t := by
      rcases Nat.lt_trichotomy (totalCost h x) t with l|l|l
      · have := next_rise (x:=x) (i:=totalCost h x) (by rw [e,o]) l
        omega
      · exact l
      · have := next_rise (x:=x) (i:=t) (by rw [a,q]) l
        omega
    rw [v] at e
    exact ⟨e.symm.trans a,v⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨e,r⟩

theorem odd_map_cost {h t y : Nat} (q : y%2=1) :
    OddStart h y t ↔ ∃ x, x%2=1 ∧ orbit S h x=y ∧ totalCost h x=t := by
  unfold OddStart
  exact exists_congr fun x => and_congr_right fun p => cost_iff p q

theorem unit_map_cost {h t y : Nat} (q : y%2=1) :
    UnitStart h y t ↔ ∃ x, x%2=1 ∧ x%3≠0 ∧ orbit S h x=y ∧ totalCost h x=t := by
  unfold UnitStart
  exact exists_congr fun x => and_congr_right fun p => and_congr_right fun _ => cost_iff p q

theorem syracuse_spectrum {h y : Nat} (b : 2≤h) (q : y%2=1) (u : y%3≠0) :
    ∃ m, h≤m ∧ m≤4*h ∧ ∀ t,
      (∃ x, x%2=1 ∧ orbit S h x=y ∧ totalCost h x=t) ↔
      m≤t ∧ ¬(specialTarget h y ∧ (t=m+1 ∨ t=m+3)) := by
  obtain ⟨m,a,d,p⟩ := odd_spectrum b u
  exact ⟨m,a,d,fun t => (odd_map_cost q).symm.trans (p t)⟩

/-!
## Minimum costs and exact costs

[Alhawarat and Schimmelpfennig, §3](https://doi.org/10.5281/zenodo.24998185)
minimize the cost with the ancestor required to be prime to
three. Their $E_h$ can depend on $y$ modulo $3^{h+1}$.
Here the theorem about two gaps allows every odd ancestor.
The bound on the change of minimum (`InverseTime.unit_nearby`)
alone gives no information about which larger costs have
a source prime to three.
-/

end Collatz.InverseTime

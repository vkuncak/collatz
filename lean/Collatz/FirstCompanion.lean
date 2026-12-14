import Collatz.LastGap

/-!
# The larger neighbor of a shortest path

Fix the destination and number of rises. Can we see the
actual sources that explain why so many arrival times work?

The [adjacent runs argument from Chapter 3](Chapter03.html)
compares the starts $(x-1)/2$, $x$ and $2x+1$ when
$x$ is odd. Let $r$ count the initial rises, so that
$x+1=2^r w$ with $w$ odd. After these rises comes a
fall. One more step determines a merger
(`adjacent_merger`). We will need the **same rise count**
on both paths, so we also check the step counts in the
two possible mergers. The underlying equality of paths is
[Hercher’s Lemma 9](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html).
Here we use the minimum time to decide which neighbor
must provide the meeting.

* If the fall is followed by a fall, deleting the last
  binary one brings us to the same place one step earlier.
  Even if this other start is even, we can remove leading
  falls and get an odd source by that earlier deadline.
* If the fall is followed by a rise, appending a binary
  one brings us to the same place one step later.

Thus a shortest path long enough for the comparison
forces the second possibility. This is the opposite
choice to the one that gives a smaller source for a
descent argument.
-/

namespace Collatz.InverseTime

open WordGrowth Coordinated

theorem after_two {x r w : Nat} (e : x+1=2^r*w) (o : w%2=1) :
    oddCount (r+2) x=r+((3^r*w)/2)%2 := by
  obtain ⟨f,q⟩ := after_first e o
  have a := split_count (r+1) x
  rw [last_count,show oddCount (r+1) x=r by omega,
    show walk (r+1) x=3^r*w/2 by omega]

theorem lower_count {x r w : Nat} (e : x+1=2^r*w) (o : w%2=1) (p : 0<r)
    (a : (3^r*w)%4=1) :
    oddCount (r+1) ((x-1)/2)=oddCount (r+2) x := by
  rw [after_two e o]
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have b : (x-1)/2+1=2^r*w := by omega
    rw [after_two b o,Nat.pow_succ',Nat.mul_assoc]
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    omega

theorem upper_count {x r w : Nat} (e : x+1=2^r*w) (o : w%2=1) (a : (3^r*w)%4=3) :
    oddCount (r+3) (2*x+1)=oddCount (r+2) x := by
  have b : 2*x+1+1=2^(r+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc];omega
  rw [after_two b o,after_two e o,Nat.pow_succ',Nat.mul_assoc]
  omega

theorem keep_suffix {x z t s : Nat} (a : walk t x=walk s z) (b : oddCount t x=oddCount s z)
    (n : Nat) : walk (t+n) x=walk (s+n) z ∧ oddCount (t+n) x=oddCount (s+n) z := by
  constructor
  · unfold walk at *
    rw [orbit_add,orbit_add,a]
  · rw [oddCount_add,oddCount_add,b,a]

theorem comparison_fits {x y h t r w : Nat}
    (ns : ¬specialTarget h y) (p : walk t x=y) (q : oddCount t x=h)
    (e : x+1=2^r*w) (o : w%2=1) : r+2≤t := by
  by_cases b : t≤r
  · have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 b) (show 2^r ∣ x+1 from ⟨_,e⟩)
    obtain ⟨v,a⟩ := d
    rw [initial_count a] at q
    exact False.elim (ns (Or.inl ⟨v,by rw [← q,← p,odd_run_shift a]⟩))
  by_cases l : t=r+1
  · subst t
    obtain ⟨f,k⟩ := after_first e o
    have := split_count (r+1) x
    exact False.elim (ns (Or.inr ⟨w,by rw [show h=r by omega];omega⟩))
  omega

theorem companion {h t y x : Nat} (z : 0<h) (m : First h y t) (ns : ¬specialTarget h y)
    (a : x%2=1) (p : walk t x=y) (q : oddCount t x=h) :
    walk (t+1) (2*x+1)=y ∧ oddCount (t+1) (2*x+1)=h := by
  obtain ⟨r,w,e,o⟩ := split_twos_odd (show 0<x+1 by omega)
  have d : 0<r := by
    cases r with
    | zero => simp at e;omega
    | succ r => omega
  have l := comparison_fits ns p q e o
  obtain ⟨n,rfl⟩ : ∃ n, t=r+2+n := ⟨t-(r+2),by omega⟩
  rcases adjacent_merger e o d with f|f
  · have b := lower_count e o d ((adjacent_lower_iff e o d).mp f)
    obtain ⟨u,v⟩ := keep_suffix f.symm b n
    have g : AnyStart h y (r+1+n) := ⟨_,u.trans p,v.trans q⟩
    have := (m.deadline z _).mp g
    omega
  · have b := upper_count e o ((adjacent_upper_iff e o).mp f)
    obtain ⟨u,v⟩ := keep_suffix f.symm b n
    rw [show r+2+n+1=r+3+n by omega]
    exact ⟨u.trans p,v.trans q⟩

/-!
## The first six witnesses

Let $m$ be the least odd-source time and assume the
target is outside the two exceptional classes
(`InverseTime.specialTarget`). We now know that for every
source $x$ at $m$ the number $2x+1$ is a source at $m+1$.
Use the old operation $L(v)=4v+1$ twice on each.
`InverseTime.Arrives` records a particular odd witness.

| Delay | Source | Residue modulo three |
| ---: | --- | --- |
| 0 | $x$ | $x$ |
| 1 | $2x+1$ | $1-x$ |
| 2 | $4x+1$ | $x+1$ |
| 3 | $8x+5$ | $2-x$ |
| 4 | $16x+5$ | $x+2$ |
| 5 | $32x+21$ | $-x$ |

Read the table from the top and from the bottom. The
residues in matching rows add to zero modulo three.
The rows with a multiple of three therefore form a pair.
A different witness may still work in either of these rows.
-/

def Arrives (h y t x : Nat) := x%2=1 ∧ walk t x=y ∧ oddCount t x=h

theorem Arrives.odd {h y t x : Nat} (u : Arrives h y t x) : OddStart h y t :=
  ⟨x,u⟩

theorem Arrives.unit {h y t x : Nat} (u : Arrives h y t x) (v : x%3≠0) : UnitStart h y t :=
  ⟨x,u.1,v,u.2⟩

theorem Arrives.two {x y t h : Nat} (u : Arrives h y t x) (z : 0<h) :
    Arrives h y (t+2) (4*x+1) := by
  have l := u.odd.any.bound
  cases t with
  | zero => omega
  | succ t =>
    have q := lift_odd u.1 t
    exact ⟨by omega,q.1.trans u.2.1,q.2.trans u.2.2⟩

theorem Arrives.first_six {x h y m : Nat} (p : Arrives h y m x) (z : 0<h)
    (a : First h y m) (ns : ¬specialTarget h y) :
    Arrives h y (m+1) (2*x+1) ∧ Arrives h y (m+2) (4*x+1) ∧
    Arrives h y (m+3) (8*x+5) ∧ Arrives h y (m+4) (16*x+5) ∧
    Arrives h y (m+5) (32*x+21) := by
  have q : Arrives h y (m+1) (2*x+1) :=
    ⟨by omega,companion z a ns p.1 p.2.1 p.2.2⟩
  rw [show 8*x+5=4*(2*x+1)+1 by omega,show 16*x+5=4*(4*x+1)+1 by omega,
    show 32*x+21=4*(4*(2*x+1)+1)+1 by omega]
  exact ⟨q,p.two z,q.two z,(p.two z).two z,(q.two z).two z⟩

theorem Arrives.failed_row {x h y m : Nat} (p : Arrives h y m x) (z : 0<h)
    (a : First h y m) (ns : ¬specialTarget h y) {i : Nat} (b : i<6)
    (f : ¬UnitStart h y (m+i)) :
    (x%3=0 ∧ (i=0 ∨ i=5)) ∨ (x%3=1 ∧ (i=1 ∨ i=4)) ∨
      (x%3=2 ∧ (i=2 ∨ i=3)) := by
  obtain ⟨p1,p2,p3,p4,p5⟩ := p.first_six z a ns
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · have := mt p.unit f;omega
  · have := mt p1.unit f;omega
  · have := mt p2.unit f;omega
  · have := mt p3.unit f;omega
  · have := mt p4.unit f;omega
  · have := mt p5.unit f;omega

end Collatz.InverseTime

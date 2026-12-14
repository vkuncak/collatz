import Collatz.MissingValues
import Collatz.ThreeHigh

/-!
# How the last four steps can force a rise

Return to the **first block**, $0\le x<2^t$. Different
rise counts can now give the same height. For instance,
at $t=7$ the even start $8$ and the odd start $3$ both
give $1$. The first path has two rises and the second
has three. So the [earlier classification](results.html#r-zero-digit)
gives candidates for the missing values. To decide whether
they really disappear we need to compare different layers.

Here is a useful restriction on paths that begin with a
rise. Every value from then on is prime to three. A rise
always ends at $2\bmod 3$, and halving cannot introduce
a factor of three. Work backwards from any value
$y\equiv-1\bmod9$ at step four or later.

* Suppose the last step was a fall. Its input $2y$
  is $1\bmod3$, so the preceding step was also a fall.
* Could the next earlier step have been a rise? Its
  input would be $(8y-1)/3$, a multiple of three.
  This input is at step one or later, so that is impossible.
* Hence the three most recent steps were falls.
  But $8y\equiv1\bmod3$, forcing a fourth fall.

With only three falls available in all (`WordGrowth.falls`),
we conclude that the final step was a rise.
-/

namespace Collatz.Fibers

open ResidueProduct WordGrowth Neighbors

theorem last_input (x t : Nat) :
    (walk t x%2=0 ∧ 2*walk (t+1) x=walk t x) ∨
    (walk t x%2=1 ∧ 2*walk (t+1) x=3*walk t x+1) := by
  unfold walk
  rw [orbit_succ]
  unfold T
  split <;> omega

theorem falls_end (x t : Nat) :
    falls (t+1) x=falls t x+(1-walk t x%2) := by
  rw [falls_add]
  simp [falls,oddCount]

theorem after_odd {x : Nat} (o : x%2=1) (n : Nat) : walk (n+1) x%3≠0 := by
  induction n with
  | zero =>
    have e := last_input x 0
    change walk 0 x%2=1 at o
    omega
  | succ n ih =>
    have := last_input x (n+1)
    omega

theorem rise_mod (x n : Nat) (o : walk n x%2=1) : walk (n+1) x%3=2 := by
  have := last_input x n
  omega

theorem prev_fall (x n : Nat) (p : walk (n+1) x%3≠2) : walk n x=2*walk (n+1) x := by
  have := last_input x n
  have := mt (rise_mod x n) p
  omega

theorem times_two_mod {y r : Nat} (h : y%9=r) : (2*y)%9=(2*r)%9 := by
  rw [Nat.mul_mod,h,show 2%9=2 by decide]

theorem from_five {x n : Nat} (h : walk (n+1) x%9=5) (p : walk n x%3≠0) :
    walk n x=2*walk (n+1) x := by
  have q := times_two_mod h
  rcases last_input x n with t|t
  · exact t.2.symm
  · rw [t.2] at q
    have o := congrArg (· % 9) (show 3*walk n x+1=2*walk (n+1) x from t.2.symm)
    rw [Nat.add_mod,Nat.mul_mod_mul_left 3 (walk n x) 3] at o
    omega

theorem from_one {x n : Nat} (h : walk (n+1) x%9=1) : walk n x=2*walk (n+1) x := by
  apply prev_fall
  have q := congrArg (· % 3) h
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at q
  omega

theorem four_falls_or_rise {x : Nat} (o : x%2=1) (n : Nat)
    (p : (walk (n+4) x+1)%9=0) :
    walk (n+3) x%2=1 ∨ falls (n+4) x=falls n x+4 := by
  by_cases r : walk (n+3) x%2=1
  · exact Or.inl r
  have d : walk (n+3) x=2*walk (n+4) x := by
    rcases last_input x (n+3) with t|t
    · exact t.2.symm
    · exact False.elim (r t.1)
  have hc : walk (n+3) x%9=7 := by
    rw [d,times_two_mod (show walk (n+4) x%9=8 by omega)]
  have c := prev_fall x (n+2) (by
    have q := congrArg (· % 3) hc
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at q
    change walk (n+3) x%3≠2
    omega)
  have hb : walk (n+2) x%9=5 := by rw [c,times_two_mod hc]
  have b := from_five hb (after_odd o n)
  have ha : walk (n+1) x%9=1 := by rw [b,times_two_mod hb]
  have a := from_one ha
  right
  rw [falls_end x (n+3),falls_end x (n+2),falls_end x (n+1),falls_end x n,a,b,c,d]
  simp

theorem fourth_residue {x : Nat} (o : x%2=1) : walk 4 x%9≠5 := by
  intro p
  have d := from_five p (after_odd o 2)
  have k : walk 3 x%9=1 := by rw [d,times_two_mod p]
  have c := from_one k
  have u : walk 2 x%9=2 := by rw [c,times_two_mod k]
  have a := rise_mod x 0 (show walk 0 x%2=1 from o)
  rcases last_input x 1 with b|b
  · have f := times_two_mod u
    rw [b.2] at f
    have q := congrArg (· % 3) f
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),a] at q
    contradiction
  · have f := times_two_mod u
    rw [b.2,Nat.add_mod,Nat.mul_mod_mul_left 3 (walk 1 x) 3,a] at f
    contradiction

/-!
## Following a power of three backwards

A final rise replaces $u+1$ by $3(u+1)/2$. If the endpoint
plus one contains a high power of three, we can repeat the
preceding test. The conclusion is an identity back at a
specified earlier step. It works for **every** odd start,
with no bound on its size.
-/

theorem peel_rise {t x m : Nat} (a : walk (t+1) x+1=3*m) (b : walk t x%2=1) :
    walk t x+1=2*m ∧ falls (t+1) x=falls t x := by
  have u := last_input x t
  rw [falls_end]
  omega

theorem only_rise {t x : Nat} (p : falls (t+2) x≤1)
    (a : (walk (t+2) x+1)%3=0) : walk (t+1) x%2=1 := by
  rcases last_input x (t+1) with b|b
  · have z := prev_fall x t (by
      rw [← b.2,Nat.mul_mod,show walk (t+1+1) x%3=2 by change walk (t+2) x%3=2; omega]
      decide)
    rw [falls_end x (t+1),falls_end x t,b.1,z] at p
    simp at p
  · exact b.1

theorem one_back {x h w : Nat} (p : falls (h+1) x≤1)
    (e : walk (h+1) x+1=3^h*w) :
    walk 1 x+1=2^h*w := by
  induction h generalizing w with
  | zero => simpa using e
  | succ h ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have f := only_rise p (by rw [e,Nat.mul_mod_right])
    obtain ⟨r,s⟩ := peel_rise e f
    rw [Nat.mul_left_comm] at r
    rw [Nat.pow_succ,Nat.mul_assoc]
    rw [s] at p
    exact ih p r

theorem three_back {x h w : Nat} (o : x%2=1) (p : falls (h+4) x≤3)
    (e : walk (h+4) x+1=3^(h+1)*w) :
    walk 4 x+1=3*2^h*w := by
  induction h generalizing w with
  | zero => simpa using e
  | succ h ih =>
    have m : (walk (h+1+4) x+1)%9=0 := by
      rw [e,Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc 3 3, Nat.mul_assoc,Nat.mul_mod_right]
    have f := (four_falls_or_rise o (h+1) m).resolve_right (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    obtain ⟨r,s⟩ := peel_rise e f
    rw [Nat.mul_left_comm] at r
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_assoc]
    rw [s] at p
    exact ih p r

/-!
## The two earlier times

At step one, from an odd start, the height plus one
is divisible by three. At step four the height cannot
be $5\bmod9$ (`Fibers.fourth_residue`). Indeed the only
possible predecessors at steps three and two are
$1$ and $2\bmod9$, respectively. Neither way of
arriving at that second value permits the first value
to be $2\bmod3$.

We can use these two facts after stripping off the final
rises. Suppose $y=3^h-1$ and $0\le x<2^{t+1}$.
There must be at least $h$ rises to reach $y$ at time
$t$. Fewer would give a strict upper bound
$2\cdot3^{h-1}$ when $h\ge1$. This argument even
allows twice as much room for the starting numbers as
we need for the first block.
-/

theorem enough_rises {t h x : Nat} (l : x<2^(t+1)) (e : walk t x+1=3^h) :
    h≤oddCount t x := by
  obtain ⟨w,rfl,p⟩ := path_word x t
  rw [Nat.pow_succ] at l
  have b : walk w.length x < 3^ones w * 2 := p.bound l
  rw [path_count p]
  apply Nat.le_of_not_gt
  intro f
  have q := Nat.pow_le_pow_right (n:=3) (by decide) f
  rw [Nat.pow_succ] at q
  have : 0<3^ones w := Nat.pow_pos (by decide)
  omega

theorem cannot_one {x h : Nat} (l : x<2^(h+1+1)) (o : x%2=1) :
    walk (h+1) x+1 ≠ 3^h := by
  intro e
  have := enough_rises l e
  have r := one_back (w:=1) (h:=h) (x:=x) (by unfold falls; omega) (by simpa using e)
  rw [Nat.mul_one] at r
  have f := rise_mod x 0 (show walk 0 x%2=1 from o)
  have q := two_at_three h
  rw [← r,Nat.add_mod,f] at q
  omega

theorem cannot_three {x h : Nat} (l : x<2^(h+4+1)) (o : x%2=1) (b : h%2=1) :
    walk (h+4) x+1 ≠ 3^(h+1) := by
  intro e
  have := enough_rises l e
  have r := three_back (w:=1) (h:=h) o (by unfold falls; omega) (by simpa using e)
  rw [Nat.mul_one] at r
  have z : (walk 4 x+1)%9=6 := by
    rw [r,Nat.mul_mod_mul_left 3 _ 3,two_at_three,b]
  exact fourth_residue o (by omega)

end Collatz.Fibers

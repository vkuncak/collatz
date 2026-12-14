import Collatz.BinaryWords
import Collatz.SourceDigits

/-!
# Chapter overview

If two neighbors usually reach the same value, how much
difference can the exceptions make? Imagine drawing the graph
of the height after $t$ shortcut steps (`walk`) against the
starting number. Count the horizontal segments. Then add the
**squares** of all the vertical changes (`Neighbors.differences`).
One question tells us how often the graph changes, the other
how large the changes are.

Our graph uses starts from 0 to $2^t$, so there are $2^t$
segments. Almost all become horizontal in the sense of
[the earlier density theorem](statements.html#guide-D10).
Yet the sum of squared changes stays large compared with
the sum of squared heights. To see why, we will [multiply
each height by the next](results.html#r-neighbor-products)
(`Neighbors.products`) and ask when two paths can meet on
a whole class of starts (`Neighbors.Met`).

The last chapter counted each distinct value once. Here a
repeated value contributes at every occurrence. We will use
one idea from that chapter again. Choosing rows in proportion
to a power of three leads to a [uniform fraction](results.html#r-source-uniform)
even when rises are much more likely than falls.
-/

/-!
# When do neighboring rows agree?

Hold the shortcut time $t$ fixed. Put the outputs $Y_x=T^t(x)$
(`walk`) for $0\le x<2^t$ in a list **in order of their starts**.
Chapter 14 counted a value once even if it occurred many times.
Here every row matters. We keep the first and second copies of
a value because we want to know when neighbors agree.

For instance 4 and 5 give
$$
 \begin{aligned}
  4&\to 2\to1\to2,\\
  5&\to 8\to4\to2.
 \end{aligned}
$$
By the third step both are at 2. They also have the same
number of rises, one (`oddCount`). This extra condition makes
the meeting persist if we add the same multiple of eight to
both starts. The two endpoints both increase by three times
that multiple.

We call agreement of the outputs **and** the rise counts a
balanced meeting (`Neighbors.Met`). The gap $d$ between starts
can be any natural number. Gap one gives ordinary neighbors.
-/

namespace Collatz.Neighbors

def Met (d t x : Nat) : Prop :=
  walk t x = walk t (x+d) ∧ oddCount t x = oddCount t (x+d)

instance (d t x : Nat) : Decidable (Met d t x) := by unfold Met; infer_instance

theorem four_five : Met 1 3 4 ∧ ¬ Met 1 2 4 := by decide +kernel

theorem Met.lift {d t x : Nat} (p : Met d t x) (j : Nat) : Met d t (x+2^t*j) := by
  rw [Met,Nat.add_right_comm x _ d,(walk_lift ..).1,(walk_lift t (x+d) j).1,
    (walk_lift ..).2,(walk_lift t (x+d) j).2,p.1,p.2]
  exact ⟨rfl,rfl⟩

theorem met_mod (d t x : Nat) : Met d t x ↔ Met d t (x%2^t) := by
  constructor
  · intro p
    generalize h : x%2^t = r
    have e : x=r+2^t*(x/2^t) := by rw [← h,Nat.mod_add_div]
    let j := x/2^t
    have q : Met d t (r+2^t*j) := e ▸ p
    rw [Met,Nat.add_right_comm r _ d,(walk_lift ..).1,(walk_lift t (r+d) j).1,
      (walk_lift ..).2,(walk_lift t (r+d) j).2] at q
    have v := q.1
    rw [q.2] at v
    exact ⟨Nat.add_right_cancel v,q.2⟩
  intro p
  simpa only [Nat.mod_add_div] using p.lift (x/2^t)

theorem Met.later {d t x n : Nat} (p : Met d t x) (h : t≤n) : Met d n x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Met,oddCount_add,oddCount_add,walk,orbit_add,orbit_add,p.2]
  simp only [show orbit T t x=orbit T t (x+d) from p.1,and_self]

/-!
## A meeting at one lift can be accidental

The starts 1 and 4 both reach 2 in a single step, with
different rise counts. If we add two to both starts,
3 and 6 reach 5 and 3. Equality on two consecutive lifts
of a binary class forces the slopes to agree. This explains
the two tests in `Neighbors.Met`.
-/

theorem two_lifts (d t x : Nat) :
    Met d t x ↔ walk t x = walk t (x+d) ∧
      walk t (x+2^t) = walk t (x+d+2^t) := by
  have a := (walk_lift t x 1).1
  have b := (walk_lift t (x+d) 1).1
  simp only [Nat.mul_one] at a b
  rw [Met,a,b]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,by rw [p,q]⟩
  rintro ⟨p,q⟩
  rw [p] at q
  exact ⟨p,(Nat.pow_right_inj (by decide : 1<3)).mp (Nat.add_left_cancel q)⟩

/-!
## What does agreement on parity tell us?

At time $t$ the parities agree (`Neighbors.Same`) exactly
when they also agree after adding $2^t$ to the two starts.
That addition flips both parities. At earlier times the two
parities are unchanged.

We use `Neighbors.Quiet` for agreement at every input time
from $k$ up to but excluding $n$. The next section will use
a long such run to constrain the low digits of the two values
at time $k$.
-/

def Same (d t x : Nat) : Prop := walk t x % 2 = walk t (x+d) % 2

instance (d t x : Nat) : Decidable (Same d t x) := by unfold Same; infer_instance

def Quiet (d k n x : Nat) : Prop := ∀ j, k ≤ j → j < n → Same d j x

theorem same_lift {j n : Nat} (l : j<n) (d x : Nat) :
    Same d j (x+2^n) ↔ Same d j x := by
  have h : j+1≤n := l
  obtain ⟨b,r⟩ := Nat.exists_eq_add_of_le h
  have eq : 2^n = 2^j*(2*2^b) := by rw [r,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  rw [Same,Same,eq,Nat.add_right_comm x _ d,(walk_lift ..).1,
    (walk_lift j (x+d) _).1,← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_right_comm _ 2,
    Nat.mul_right_comm (3^oddCount j (x+d)) 2]
  omega

theorem quiet_step {k n : Nat} (h : k≤n) (d x : Nat) :
    Quiet d k (n+1) x ↔ Quiet d k n x ∧ Same d n x := by
  constructor
  · exact fun p => ⟨fun j l r => p j l (by omega),p n h (by omega)⟩
  rintro ⟨p,q⟩ j l r
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with e | a
  · exact e ▸ q
  exact p j l a

theorem quiet_lift (d k n x : Nat) : Quiet d k n (x+2^n) ↔ Quiet d k n x := by
  exact ⟨fun p j a b => (same_lift b d x).mp (p j a b),
    fun p j a b => (same_lift b d x).mpr (p j a b)⟩

theorem same_next (d n x : Nat) : Same d n (x+2^n) ↔ Same d n x := by
  have p (a : Nat) : walk n (a+2^n)%2 = 1-(walk n a%2) := by
    have u := (walk_lift n a 1).1
    have v : 3^oddCount n a%2=1 := by rw [Nat.pow_mod]; simp
    rw [Nat.mul_one] at u
    rw [u]
    omega
  rw [Same,Same,Nat.add_right_comm x _ d,p,p]
  omega

end Collatz.Neighbors

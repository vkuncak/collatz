import Collatz.StreamCountWords

/-!
# Chapter overview

Work backwards from 1 under the shortcut map. At step $n$
which binary strings have we found? Allow any number of leading
zeros. The word 00101 is another name for 5, and all the names of
5 must give the same answer. The goal is that every word containing
a 1 eventually appears.

There are two questions here. Is the value **at** 1 at time $n$
(`Basin.Exact`)? Has it **visited** 1 by time $n$
(`Basin.Within`)? Only the second collection grows at each step.
We will compute both languages using the same operation on graphs.

The machines read the least significant bit first. This puts
the padding at the end of the input stream. It also makes every
old graph available inside the next one. We can count all the
accepted integers, find the least one still missing and compare
the states at different deadlines.
-/

/-!
# One step back

Let $E_n$ be the set of values with $T^n(x)=1$ and $B_n$ the
set with $T^i(x)=1$ for some $i\le n$. Both start at $\{1\}$.
The predecessors of $y$ are $2y$ and, when $y\equiv2\bmod 3$,
$(2y-1)/3$. Thus the first five exact levels are
$$
 \{1\},\quad\{2\},\quad\{1,4\},\quad\{2,8\},\quad\{1,4,5,16\}.
$$
For example 1 disappears from the second set. The shortcut
continues $1\to2\to1$. A value which has hit 1 is at 1 at
one of the last two times, and cannot be at 1 at both.
Therefore $B_{n+1}=E_n\sqcup E_{n+1}$.

For cumulative search take one initial step separately, giving
$B_1=\{1,2\}$. From then on taking all predecessors is enough.
-/

namespace Collatz.Basin

def Exact (n x : Nat) := walk n x=1
def Within (n x : Nat) := ∃ i, i≤n ∧ Exact i x

variable {x y n t i : Nat}

theorem previous (x y : Nat) :
    T x=y ↔ x=2*y ∨ (y%3=2 ∧ 3*x+1=2*y) := by
  unfold T
  split <;> omega

theorem successor (n x : Nat) : Exact (n+1) x ↔ Exact n (T x) := Iff.rfl

theorem at_two (n x : Nat) : Exact (n+1) x ↔ walk n x=2 := by
  rw [Exact,walk,orbit_succ,previous]
  simp

theorem alternates (yes : Exact n x) : Exact (n+2) x ∧ ¬Exact (n+1) x := by
  unfold Exact at yes
  rw [at_two,at_two,show walk (n+1) x=T (walk n x) from orbit_succ ..,yes]
  decide

theorem adjacent (n x : Nat) : Within (n+1) x ↔ Exact n x ∨ Exact (n+1) x := by
  constructor
  · rintro ⟨i,l,e⟩
    induction n with
    | zero =>
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [e]
    | succ n ih =>
      by_cases a : i≤n+1
      · exact (ih a).elim (fun h => .inr (alternates h).1) Or.inl
      · exact .inr (by rwa [show n+1+1=i by omega])
  · exact fun e => e.elim (fun h => ⟨n,by omega,h⟩) (fun h => ⟨n+1,by omega,h⟩)

theorem within_one (x : Nat) : Within 1 x ↔ x=1 ∨ x=2 := by
  rw [adjacent,at_two]
  rfl

theorem within_next (n x : Nat) : Within (n+2) x ↔ Within (n+1) (T x) := by
  rw [adjacent,adjacent,successor (n+1),successor n x]

theorem extend_time (e : Within n x) (le : n≤t) : Within t x := by
  obtain ⟨i,l,a⟩ := e
  exact ⟨i,Nat.le_trans l le,a⟩

theorem consume (t : Nat) (p : 0<n) (x : Nat) :
    Within (t+n) x ↔ Within n (walk t x) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.add_comm 1 a] at *
  induction t generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih =>
    rw [show t+1+(a+1)=t+a+2 by omega,within_next]
    exact ih (T x)

theorem double (n x : Nat) : Within (n+1) (2*x) ↔ Within n x := by
  cases n with
  | zero =>
    rw [within_one]
    simp [Within,Exact,walk,orbit]
    omega
  | succ n =>
    rw [within_next,show T (2*x)=x by simp [T]]

end Collatz.Basin

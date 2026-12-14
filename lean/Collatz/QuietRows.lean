import Collatz.BalancedRows

/-!
# Long runs of matching parities

An initial sequence of $m$ parities determines the starting
residue modulo $2^m$. The same observation applies starting
in the **middle** of a path. If two rows make identical choices
between times $k$ and $n$, the two values at time $k$ must
agree modulo $2^{n-k}$ (`Neighbors.Quiet.congruent`).

Here is a way to recover the digits. Suppose the known part
is $r$ and the start is $r+2^m j$. After $m$ steps, the new
value is $T^m(r)+3^h j$ (`walk_lift`). Its parity reveals the
low bit of $j$, since $3^h$ is odd. This gives the next digit.
-/

namespace Collatz.Neighbors

theorem mod_digit (x m : Nat) :
    x%(m*2) = (x%m + m*(x/m%2))%(m*2) := by
  have h := Nat.mod_add_div (x/m) 2
  have u : x = x%m+m*(x/m%2) + m*2*(x/m/2) := by
    rw [Nat.mul_assoc m 2,Nat.add_assoc,← Nat.mul_add,h,Nat.mod_add_div]
  conv => lhs; arg 1; rw [u]
  exact Nat.add_mul_mod_self_left ..

theorem read_bit (m x : Nat) :
    walk m x % 2 = (walk m (x%2^m) + x/2^m)%2 := by
  have h := (walk_lift m (x%2^m) (x/2^m)).1
  rw [Nat.mod_add_div] at h
  have u : 3^oddCount m (x%2^m)%2=1 := by rw [Nat.pow_mod]; simp
  rw [h,Nat.add_mod,Nat.mul_mod,u,Nat.one_mul,← Nat.add_mod,Nat.add_mod_mod]

theorem parity_prefix {m x y : Nat}
    (p : ∀ j, j<m → walk j x%2=walk j y%2) : x%2^m=y%2^m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have r := ih fun j h => p j (by omega)
    have q := p m (by omega)
    rw [read_bit,read_bit m y,r] at q
    have v : x/2^m%2=y/2^m%2 := by omega
    rw [Nat.pow_succ,mod_digit,mod_digit y,r,v]

theorem Quiet.congruent {d k n x : Nat} (p : Quiet d k n x) :
    walk k x%2^(n-k) = walk k (x+d)%2^(n-k) := by
  apply parity_prefix
  intro j h
  have u := p (k+j) (by omega) (by omega)
  rwa [Same,walk,orbit_add,orbit_add] at u

/-!
## Why long agreement without a balanced meeting is rare

Fix the start $r$ modulo $2^k$. At time $k$ the two values
on lifts $r+2^k j$ have the form
$$
 A+3^a j,\qquad B+3^b j.
$$
Put $M=2^{n-k}$ and $0\le j<M$. Suppose the two remainders
modulo $M$ agree. If $a=b$, then $A$ and $B$ agree modulo
$M$. Once $M$ exceeds both, the rows have already had a
balanced meeting.

If $a\ne b$, record the two quotients on division by $M$.
These and the equality of remainders determine the difference
of the two values. Two lines of different slopes have this
difference at most once. The number of possible quotient pairs
is bounded independently of $n$. That will let us estimate
all the rows still in doubt.
-/

theorem cancel_common {x y b M : Nat} (a : x<M) (c : y<M)
    (e : (x+b)%M=(y+b)%M) : x=y := by
  have u := Nat.mod_lt b (show 0<M by omega)
  have f (j : Nat) : ((j+b)%M + (M-b%M))%M=j%M := by
    rw [← Nat.add_mod_mod j b M, Nat.mod_add_mod,Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt u),Nat.add_mod_right]
  have p := (f x).symm.trans ((congrArg (fun s => (s+(M-b%M))%M) e).trans (f y))
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c] at p

theorem Quiet.equal_counts {d k n x : Nat} (p : Quiet d k n x)
    (a : walk k (x%2^k) < 2^(n-k)) (b : walk k (x%2^k+d) < 2^(n-k))
    (h : oddCount k x = oddCount k (x+d)) : Met d k x := by
  have e := p.congruent
  have r := (walk_lift k (x%2^k) (x/2^k)).1
  rw [Nat.mod_add_div] at r
  have f := walk_lift k (x%2^k+d) (x/2^k)
  rw [Nat.add_right_comm _ d,Nat.mod_add_div] at f
  have g := (Modification.binary_odd_mod x k).trans (h.trans f.2)
  rw [r,f.1,g] at e
  have eq : walk k (x%2^k) = walk k (x%2^k+d) := by
    exact cancel_common a b e
  exact ⟨by rw [r,f.1,g,eq],h⟩

/-!
## Exercise 15.1

**Statement.** Can a run of matching parities be arbitrarily
long if the two rows have yet to meet? Let the gap between the
two starts depend on the required length.

<details class="proof" markdown="1">
<summary>Solution</summary>

Take $x=0$ and gap $2^m$. Both paths make $m$ falls.
Their outputs then differ by one. One can also take any
positive $x$ with this gap. The counts through time $m$
are equal and the outputs differ by $3^h$ by `walk_lift`.
Our count of the rows in doubt keeps the gap fixed.

</details>
-/

end Collatz.Neighbors

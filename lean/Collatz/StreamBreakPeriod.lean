import Collatz.StreamCobham

/-!
# Turning periodicity on a tail into a true period

Return to $g(n)=S(3n+1)$ for a question invariant under $T$.
Two identities hold without assuming regularity.
$$
                g(4n+1)=g(n),\qquad g(2n)=g(6n+1).
$$
For the first, $3(4n+1)+1=4(3n+1)$, and doubling does not
change the answer. For the second, $6n+1$ maps to $9n+2$
and doubling the latter gives $3(6n+1)+1$.

If $p$ is a period on a tail, compare $4n+1$ with
$4n+1+4p$. This makes the period valid one step further
back. Repeating gives a period everywhere.

Now shorten the period. If $p$ is even, $p/2$ also works
by the same identity. With an odd period, every integer
has an even representative. So the second identity gives
$g(3n+1)=g(n)$ for **all** $n$, by replacing an odd $n$
by $n+p$. This new identity removes factors of three from
the period.
-/

namespace Collatz.TwoBases

open Basin

def Period (g : Question) (p : Nat) := ∀ x, g (x+p) ↔ g x

def Fixed (g : Question) (a : Nat) := ∀ n, g (a*n+1) ↔ g n

def EvenRule (g : Question) := ∀ n, g (6*n+1) ↔ g (2*n)

variable {g : Question} {S : Question} {p : Nat}

theorem rules (a : Invariant S) : Fixed (third S) 4 ∧ EvenRule (third S) := by
  have e (n : Nat) : third S n=S (3*n+1) := by
    change S (1+3*n)=_
    rw [Nat.add_comm]
  constructor
  · intro n
    rw [e,e,show 3*(4*n+1)+1=2*(2*(3*n+1)) by omega,a.double,a.double]
  · intro n
    rw [e,e,show 3*(6*n+1)+1=2*(9*n+2) by omega,
      show 3*(2*n)+1=6*n+1 by omega,a.double]
    have k := a (6*n+1)
    rwa [show T (6*n+1)=9*n+2 by unfold T;split <;> omega] at k

theorem Period.many (a : Period g p) (x t : Nat) : g (x+t*p) ↔ g x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul,← Nat.add_assoc,a _,ih]

theorem from_tail (four : Fixed g 4) (a : Eventual g) : ∃ p, 0<p ∧ Period g p := by
  obtain ⟨p,L,pos,h⟩ := a
  refine ⟨p,pos,?_⟩
  induction L with
  | zero => exact fun x => h x (Nat.zero_le _)
  | succ L ih =>
    apply ih
    intro x l
    rw [← four (x+p),← four x,show 4*(x+p)+1=4*x+1+p+p+p+p by omega]
    rw [h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Period.three (a : Period g p) (u : p%2≠0) (rule : EvenRule g) : Fixed g 3 := by
  have e (x : Nat) (l : x%2=0) : g (3*x+1) ↔ g x := by
    simpa only [show 6*(x/2)+1=3*x+1 by omega,show 2*(x/2)=x by omega] using rule (x/2)
  intro x
  by_cases b : x%2=0
  · exact e x b
  · have f := e (x+p) (by omega)
    rwa [show 3*(x+p)+1=3*x+1+3*p by omega,a.many,a x] at f

theorem reduce (four : Fixed g 4) (rule : EvenRule g) (z : 0<p) (a : Period g p) :
    ∃ q, 0<q ∧ Period g q ∧ q%2≠0 ∧ q%3≠0 ∧ Fixed g 3 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases u : p%2=0
    · apply ih (p/2) (by omega) (by omega)
      intro x
      rw [← four (x+p/2),← four x,show 4*(x+p/2)+1=4*x+1+2*p by omega,a.many]
    have three := a.three u rule
    by_cases v : p%3=0
    · apply ih (p/3) (by omega) (by omega)
      intro x
      rw [← three (x+p/3),← three x,show 3*(x+p/3)+1=3*x+1+p by omega,a _]
    exact ⟨p,z,a,u,v,three⟩

end Collatz.TwoBases

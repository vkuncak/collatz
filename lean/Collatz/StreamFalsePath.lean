import Collatz.StreamPadding
import Collatz.OneClimb

/-!
# The machine can keep a path known to reach one

Take any finite automaton that covers the surviving prefixes.
Choose $d$ at least its number of states and set $h=d+1$.
Use the [one-climb family](results.html#r-one-climb) from
Chapter 3 with $e=3^d$ halvings. The start $x$ satisfies
$$
           x+1=2^h\frac{2^e+1}{3^h}.
$$
The quotient is an integer. The actual orbit reaches 1 in
$h+e$ steps. Yet the automaton accepts **every finite prefix**
of the digits of $x$, including all the subsequent zeros.
We can make $d$ arbitrarily large. This gives false paths
independently of any conjecture.

To rule out escape one must use something beyond a fixed regular
overapproximation containing all surviving finite prefixes.
One could use information about which paths extend forever. Or
one could let the abstraction grow with the length and prove
a property of that family.
-/

namespace Collatz.Coverage.Reader

variable {Q : Type} (m : Reader Q) (states : List Q)

def Keeps (x : Nat) := ∀ n, m.accept (m.run m.initial n (x%2^n))

theorem kept (fin : ∀ i, m.state i ∈ states) (cover : m.Covers)
    {d x : Nat} (late : states.length≤d+1) (last : 2^d ∣ x+1) : m.Keeps x := by
  intro n
  have sm := Nat.mod_lt x (Nat.two_pow_pos n)
  rcases Nat.le_total n d with le|le
  · refine cover n _ sm ?_
    intro bad
    have hit := (contract_lift (Nat.le_refl n) _ (x/2^n)).mpr bad
    rw [Nat.mod_add_div] at hit
    obtain ⟨i,k,p⟩ := hit
    have high := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_trans k le)) last
    rw [all_ones high] at p
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (by decide) _) p
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨a,t,l,fit,eq⟩ := Pairs.unpack (d:=d) (j:=r) sm
  have ma : a=x%2^d := by
    have eq' := congrArg (·%2^d) eq
    rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_add_right d r)),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l] at eq'
    exact eq'.symm
  have a1 : a=mask d := by
    obtain ⟨j,e⟩ := last
    cases j with
    | zero => simp at e
    | succ j =>
      rw [Nat.mul_succ] at e
      have p := Nat.two_pow_pos d
      rw [ma,show x=2^d-1+2^d*j by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      rfl
  rw [eq,a1]
  exact m.cylinder states fin cover late fit

theorem false_path (fin : ∀ i, m.state i ∈ states) (cover : m.Covers)
    {d : Nat} (late : states.length≤d) :
    ∃ x, 2^(d+1)≤x+1 ∧ m.Keeps x ∧ walk (d+1+3^d) x=1 ∧ ¬Forever x := by
  obtain ⟨t,ht⟩ := WordShape.minus_one d
  have pos : 0<t := by cases t with
    | zero => simp at ht
    | succ => omega
  let x := 2^(d+1)*t-1
  have l : 2≤2^(d+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega
  have high := Nat.le_mul_of_pos_right (2^(d+1)) pos
  have p : 0<x := by unfold x; omega
  have e : x+1=2^(d+1)*t := by unfold x; omega
  have eq : 3^(d+1)*(x+1)=2^(d+1)*(2^(3^d)+1) := by rw [e,ht,Nat.mul_left_comm]
  have stop := ((WordShape.one_climb p _ _).mp eq).1
  refine ⟨x,by omega,m.kept states fin cover (d:=d+1) (by omega) ⟨_,e⟩,stop,?_⟩
  intro path
  apply (escapes_iff_no_repeat T x).mp (escapes p path)
  let i := d+1+3^d
  exact ⟨i,i+2,by omega,by rw [orbit_add T i 2,show orbit T i x=1 from stop];rfl⟩

end Collatz.Coverage.Reader

/-!
## Exercise 72.1

**Statement.** Suppose a machine has at most two states and
accepts every surviving word, with the low bit read first.
Show that the machine accepts every finite initial part of
the ordinary binary digits of 151 continued with zeros, yet
the shortcut reaches 1.

<details class="proof" markdown="1">
<summary>Solution</summary>

Use $d=2$, giving $h=3$ and $e=9$. Since
$2^9+1=27\cdot19$, we get $x=8\cdot19-1=151$.
The low three ones force all further continuations to be
accepted. Shorter prefixes survive as well. The actual path
starts $151,227,341,512$ and takes nine more steps to reach 1.

</details>

**Open question.** Is every positive integer eventually ruled
out by the **exact** prefix test? This is equivalent to the
absence of an escaping orbit. The theorem just proved concerns
what a fixed finite approximation cannot establish.
-/

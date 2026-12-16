import Collatz.StreamNormalize

/-!
# Two halvings and a cyclic shift

Suppose $r+1$ bits still matter, and start with the coordinate
$a$ of the previous section. We may choose the input bit $b$.
It selects a fall if $b=a\bmod2$, a rise otherwise. Write
$v_j$ for the inverse of $3^j$ modulo $2^{r+1}$, an odd
number. The successor coordinates modulo $2^r$ are
$$
 \begin{array}{ll}
 \text{fall} & \lceil a/2\rceil,\\
 \text{rise} & \lfloor a/2\rfloor+(1+v_{h+1})/2.
 \end{array}
$$
To see this, the new value before halving is congruent to
$3^h(a+b)$ for a fall and to $3^{h+1}(a+b)+1$ for a rise.
After taking out the new power of three the two numerators
are $a+b$ and $a+b+v_{h+1}$. Both are even on their
respective branches. Division by two consumes one bit of
precision. The identities below use only natural numbers.
-/

namespace Collatz.Survival

def shift (r j : Nat) := (1+inverse (r+1) j)/2

variable {r h a b c x y : Nat}

theorem adjust (e : 3^h*a%2^(r+1)=c%2^(r+1)) (b : Nat) :
    3^h*(b+a)%2^(r+1)=(3^h*b+c)%2^(r+1) := by
  rw [Nat.mul_add,← Nat.add_mod_mod,e,Nat.add_mod_mod]

theorem halve (p : 2*x%2^(r+1)=2*y%2^(r+1)) : x%2^r=y%2^r := by
  rw [Nat.pow_succ',Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at p
  omega

theorem even_side (e : 3^h*a%2^(r+1)=c%2^(r+1)) :
    let z := 3^h*(a%2)+c
    z%2=0 ∧ offset r h (T z)=(a/2+a%2)%2^r := by
  intro z
  have ev : z%2=0 := by
    rw [parity (adjust e (a%2))]; omega
  refine ⟨ev,offset_eq.mpr (halve ?_)⟩
  have t : 2*T z=z := by unfold T; split <;> omega
  rw [Nat.mul_left_comm,show 2*(a/2+a%2)=a%2+a by omega,t]
  exact adjust e _

theorem odd_side (e : 3^h*a%2^(r+1)=c%2^(r+1)) :
    let z := 3^h*(1-a%2)+c
    z%2=1 ∧ offset r (h+1) (T z)=(a/2+shift r (h+1))%2^r := by
  intro z
  have od : z%2=1 := by
    rw [parity (adjust e (1-a%2))];omega
  refine ⟨od,offset_eq.mpr (halve ?_)⟩
  have t : 2*T z=3*z+1 := by unfold T; split <;> omega
  have m := parity (a:=inverse (r+1) (h+1)) (c:=1) (inv (r+1) (h+1))
  have j : 2*(a/2+shift r (h+1))=(1-a%2+a)+inverse (r+1) (h+1) := by
    unfold shift;omega
  have p := congr_times (adjust e (1-a%2)) 3
  rw [← Nat.mul_assoc,← Nat.pow_succ'] at p
  rw [Nat.mul_left_comm,j,Nat.mul_add,t,Nat.add_mod,p,inv,← Nat.add_mod]

theorem successors (r h c : Nat) :
    let a := offset (r+1) h c
    let u := 3^h*(a%2)+c
    let v := 3^h*(1-a%2)+c
    (u%2=0 ∧ offset r h (T u)=(a/2+a%2)%2^r) ∧
    (v%2=1 ∧ offset r (h+1) (T v)=(a/2+shift r (h+1))%2^r) :=
  ⟨even_side (unscale ..),odd_side (unscale ..)⟩

end Collatz.Survival

/-!
## What happened at 64 steps? [NoLean]

The two families of reachable coordinates with a given rise
count can be merged after a rotation, or combined as sets of
bits once the modulus is small. For $k=64$ the largest layer
is at $d=37$. The programs counted **487,802,019** states
having at least one successful continuation, plus one rejecting
state. Thus the minimum storage with a free clock and unrestricted
logic is 29 bits. A conventional single automaton checking the
input length has 2,411,472,709 states and needs 32 bits to name
a state. Both totals are computations. The independent
[23-bit lower bound](results.html#r-survival-storage) is a
theorem checked by Lean.

These numbers say little about circuit speed. The
[hardware examples](https://github.com/vkuncak/collatz/tree/main/research_directions/binary-transducers-2026-12-16/hardware)
include two designs reading **the same bits at the same rate**.
One uses 100 register bits and 1,822 AND gates. Buffering
the first 32 bits gives 47 register bits and 45,619 gates with
a deeper path per clock. The all-at-once circuit has 64 input
wires, 54,181 AND gates and no internal state. Supplying the
parities instead of the input digits lets us use a 20-bit
machine with 159 AND gates. It excludes the cost of producing
the parities.

**Open question.** Can a circuit with a linear number of gates
per transition and logarithmic depth get close to the minimum
number of register bits for a large deadline?
-/

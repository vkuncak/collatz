import Collatz.WordAddress

/-!
# Four short lists of numbers

For two successive words $u,v$, composition gives
$$
 C(uv)=3^{h_v}C(u)+2^{|u|}C(v).
$$
Suppose we fix the lengths and the numbers of odd inputs
in four successive pieces. Then each piece has its own
fixed coefficient. Multiply $C$ of a piece by a power of
two for the preceding length and a power of three for
the following odd inputs. Finally multiply by $-3^{-h}$
for the total $h$ (`DropScan.part`).

Adding these four numbers modulo $2^t$ gives the address
(`DropScan.four_address`). This lets us generate four
short lists separately. Every choice of one word from
each list gives a different address (`DropScan.unique_join`),
provided each list has no repeats. We will arrange to
process the choices two lists at a time.
-/

namespace Collatz.DropScan

open WordGrowth ResidueProduct Coordinated

variable {a b x t h k f : Nat} {u v w z : Word}

def part (f a h : Nat) (w : Word) := f*(2^a*(3^h*C w))

def joinFour (u v w z : Word) := (u++v)++(w++z)

def fourSum (f : Nat) (u v w z : Word) :=
  (part f 0 (ones v+ones w+ones z) u + part f u.length (ones w+ones z) v) +
  (part f (u.length+v.length) (ones z) w + part f (u.length+v.length+w.length) 0 z)

theorem four_exact (f : Nat) (u v w z : Word) :
    fourSum f u v w z=f*C (joinFour u v w z) := by
  unfold fourSum part joinFour
  simp only [C_append,ones_append,List.length_append,Nat.pow_add,Nat.pow_zero,
    Nat.one_mul,Nat.mul_add]
  ac_rfl

theorem four_address (u v w z : Word) :
    let r := joinFour u v w z
    address r=fourSum (factor r.length (ones r)) u v w z%2^r.length := by
  intro r
  rw [four_exact,factor_eq]

theorem four_match (e : (joinFour u v w z).length=t)
    (p : x<2^t) (h : ones (joinFour u v w z)=a) :
    fourSum (factor t a) u v w z%2^t=x ↔ matchesWord x (joinFour u v w z) := by
  subst t a
  rw [four_exact,← factor_eq,address_iff p]

theorem unique_join
    {u' v' w' z' : Word}
    (a1 : u.length=u'.length) (a2 : v.length=v'.length)
    (a3 : w.length=w'.length) (a4 : z.length=z'.length)
    (p : address (joinFour u v w z)=address (joinFour u' v' w' z')) :
    u=u' ∧ v=v' ∧ w=w' ∧ z=z' := by
  have e := address_inj (by simp [joinFour,a1,a2,a3,a4]) p
  unfold joinFour at e
  obtain ⟨f,g⟩ := List.append_inj e (by simp [a1,a2])
  obtain ⟨i,j⟩ := List.append_inj f a1
  exact ⟨i,j,List.append_inj g a3⟩

end Collatz.DropScan

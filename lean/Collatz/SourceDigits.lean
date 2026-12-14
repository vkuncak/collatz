import Collatz.PrefixOrder
import Collatz.BinaryRoot
import Collatz.PowerLift

/-!
# Reading the high bits of a start

Every word of length $i$ specifies exactly one starting
point below $2^i$. Call it $X(w)$ (`ResidueProduct.firstSource`).
The endpoint $Y(w)$ from that start is the least permitted
residue (`ResidueProduct.residue`). These two descriptions
come from the **same** affine equation
$$
 2^i Y(w) = 3^{h(w)} X(w) + C(w).
$$

For the word $110$ we have $X=3$, $Y=4$. For the word
$10$ we have $X=1$, $Y=1$. Now ask for the least start
of $11010$. The bottom three bits have to give 3. So
the start must be $3+8j$ with $0\le j<4$. After the first
three steps we will be at $4+9j$. This must be 1 modulo 4,
so $j=1$ and the answer is 11.
-/

namespace Collatz.ResidueProduct

open WordGrowth Coordinated

def firstSource (w : Word) := binaryRoot (3^ones w) (C w) w.length

theorem source_lt (w : Word) : firstSource w < 2^w.length := binaryRoot_lt ..

theorem Line.source {w : Word} {x y : Nat} (e : Line w x y) :
    firstSource w = x % 2^w.length := by
  have h : 3^ones w%2=1 := by rw [Nat.pow_mod]; simp
  apply (binaryRoot_eq h (Nat.mod_lt x (Nat.pow_pos (by decide : 0<2)))).mpr
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod_mod,
    ← Nat.add_mod,← show 2^w.length*y=3^ones w*x+C w from e]
  simp

theorem source_path (w : Word) : Line w (firstSource w) (residue w) := by
  obtain ⟨x,p⟩ := (root_residue w).line
  have l : x<2^w.length := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^ones w)
    have u := Nat.mul_lt_mul_of_pos_left (residue_lt w)
      (Nat.pow_pos (n:=w.length) (by decide : 0<2))
    rw [Nat.mul_comm (3^ones w) (2^w.length)]
    unfold Line at p
    omega
  rw [p.source,Nat.mod_eq_of_lt l]
  exact p

theorem source_inj {v w : Word} (l : v.length=w.length)
    (h : firstSource v=firstSource w) : v=w := by
  have a := (source_path v).matches
  have b := (source_path w).matches
  rw [h] at a
  generalize firstSource w=x at a b
  clear h
  induction v generalizing x w with
  | nil => cases w <;> simp_all
  | cons t v ih =>
    cases w with
    | nil => simp at l
    | cons z w =>
      rw [matchesWord] at a b
      have t₀ : t=z := by cases t <;> cases z <;> simp_all
      rw [t₀,ih (by simpa using l) (T x) a.2 b.2]

/-!
## An affine permutation on the remaining bits

If $u$ is the first part and $v$ the rest, then
$$
 X(uv)=X(u)+2^{|u|}j,\qquad
 Y(u)+3^{h(u)}j\equiv X(v)\pmod{2^{|v|}}.
$$
The prefix decides the shift $Y(u)$ and the odd multiplier
$3^{h(u)}$. The inverse multiplier exists because the modulus
is a power of two. This reduces the distribution of the high
bits to a question about multiplying and translating a list
of residues (`ResidueProduct.source_join`).
-/

theorem source_join (u v : Word) :
    ∃ j<2^v.length, firstSource (u++v)=firstSource u+2^u.length*j ∧
      (residue u+3^ones u*j)%2^v.length=firstSource v := by
  obtain ⟨y,l,r⟩ := (source_path (u++v)).split
  let j := firstSource (u++v)/2^u.length
  have f : firstSource (u++v)=firstSource u+2^u.length*j := by
    rw [l.source]
    exact (Nat.mod_add_div _ _).symm
  have p := (source_path u).periods j
  rw [← f] at p
  have q : y=residue u+3^ones u*j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=u.length) (by decide : 0<2))
    exact Eq.trans l (Eq.symm p)
  refine ⟨j,?_,f,by rw [← q,r.source]⟩
  have z := source_lt (u++v)
  rw [List.length_append,Nat.pow_add] at z
  exact Nat.lt_of_mul_lt_mul_left (a:=2^u.length) (by omega)

theorem source_example :
    firstSource [true,true,false,true,false]=11 ∧
    residue [true,true,false,true,false]=10 := by decide +kernel

end Collatz.ResidueProduct

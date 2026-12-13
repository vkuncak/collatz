import Std

/-!
# Products of odd-numerator residue codes

For a word $u$ of parities, let $h(u)$ count odd inputs
(`ResidueProduct.ones`). The constant $C(u)$ (`ResidueProduct.C`) satisfies
$2^{|u|}y=3^{h(u)}x+C(u)$. Here we use the original coordinate $x$.
Concatenating $u$ and $v$ in execution order gives

$$
C(uv)=3^{h(v)}C(u)+2^{|u|}C(v).
$$

Suppose a family of words has the same odd count $h$, and the residues of
their constants modulo $3^h$ distinguish them (`ResidueProduct.Code`). We can
combine two such families when the first family also has a common **length**
(`ResidueProduct.Code.product`). Reduce first modulo $3^{h(v)}$ to identify
the second word. Subtract its contribution and divide by $3^{h(v)}$ to
identify the first.
-/

namespace Collatz.ResidueProduct

/-- A list of parities in execution order. A true entry denotes an odd input. -/
abbrev Word := List Bool

/-- The number of odd inputs, which determines the power of three in the affine numerator. -/
def ones (w : Word) : Nat := w.count true

/-- Each true letter at zero-based position p contributes 2^p times
3 to the number of true letters strictly after it. -/
def C : Word → Nat
  | [] => 0
  | b::w => (if b then 3^ones w else 0) + 2*C w

theorem ones_append (u v : Word) : ones (u ++ v) = ones u + ones v :=
  List.count_append

theorem C_append (u v : Word) :
    C (u ++ v) = 3^ones v * C u + 2^u.length * C v := by
  induction u with
  | nil => simp [C]
  | cons b u ih =>
    simp only [List.cons_append,C,ones_append,ih,List.length_cons,Nat.pow_add,Nat.pow_succ]
    cases b <;> simp <;> grind

private theorem add_cancel {a b c M : Nat} (e : (a+c)%M = (b+c)%M) : a%M = b%M := by
  have lift : a + M*((b+c)/M) = b + M*((a+c)/M) := by
    have := Nat.mod_add_div (a+c) M
    have := Nat.mod_add_div (b+c) M
    omega
  simpa only [Nat.add_mul_mod_self_left] using congrArg (·%M) lift

private theorem cancel_two {a b M : Nat} (odd : M%2 = 1)
    (e : (2*a)%M = (2*b)%M) : a%M = b%M := by
  let u := M/2+1
  have inv : u*2 = M+1 := by unfold u; omega
  have lift (x : Nat) : u*((2*x)%M)%M = x%M := by
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,inv,Nat.succ_mul,Nat.add_comm,Nat.add_mul_mod_self_left]
  rw [← lift a,e,lift]

private theorem cancel_pow {a b M : Nat} (odd : M%2 = 1) (n : Nat)
    (e : (2^n*a)%M = (2^n*b)%M) : a%M = b%M := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at e
    exact ih (cancel_two odd e)

/-- Read the suffix residue first. The prefix terms vanish modulo 3^q,
and the common power of two is invertible. -/
theorem suffix_mod {u u' v v' : Word} {h q : Nat}
    (len : u.length = u'.length) (hv : ones v = q) (hv' : ones v' = q)
    (e : C (u ++ v) % 3^(h+q) = C (u' ++ v') % 3^(h+q)) :
    C v % 3^q = C v' % 3^q := by
  have dvd : 3^q ∣ 3^(h+q) := Nat.pow_dvd_pow _ (by omega)
  have eq := congrArg (· % 3^q) e
  rw [Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod_of_dvd _ dvd,C_append,C_append,hv,hv',len,
      Nat.add_comm (3^q*C u),Nat.add_comm (3^q*C u'),Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left] at eq
  exact cancel_pow (by rw [Nat.pow_mod]; simp) _ eq

/-- Once the suffix itself is identified, cancel its contribution and
the common factor 3^q to recover the prefix residue. -/
theorem prefix_mod {u u' v : Word} {h q : Nat}
    (len : u.length = u'.length) (hv : ones v = q)
    (e : C (u ++ v) % 3^(h+q) = C (u' ++ v) % 3^(h+q)) :
    C u % 3^h = C u' % 3^h := by
  rw [C_append,C_append,len,hv,Nat.add_comm h q,Nat.pow_add] at e
  have eq := add_cancel e
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at eq
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) eq

universe u v

/-- One word for each index, with a common odd count and pairwise
distinct unshifted numerator residues. -/
structure Code {ι : Type u} (words : ι → Word) (h : Nat) : Prop where
  weight : ∀ i, ones (words i) = h
  separate : Function.Injective (fun i => C (words i) % 3^h)

/-- Product injection. In particular, taking indices Fin m and Fin n
produces m*n distinct residues. Only prefix lengths need to agree. -/
theorem Code.product {ι : Type u} {κ : Type v} {U : ι → Word} {V : κ → Word}
    {h q n : Nat} (a : Code U h) (b : Code V q) (size : ∀ i, (U i).length = n) :
    Code (fun p : ι × κ => U p.1 ++ V p.2) (h+q) := by
  constructor
  · rintro ⟨i,j⟩
    simp only [ones_append,a.weight,b.weight]
  · rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    have len := (size i).trans (size i').symm
    have same : j = j' := b.separate (suffix_mod len (b.weight j) (b.weight j') eq)
    subst j'
    exact Prod.ext (a.separate (prefix_mod len (b.weight j) eq)) rfl

/-- Finite cardinal form. The suffix length need not be fixed. -/
theorem Code.mul {m n h q d : Nat} {U : Fin m → Word} {V : Fin n → Word}
    (a : Code U h) (b : Code V q) (size : ∀ i, (U i).length = d) :
    ∃ W : Fin (m*n) → Word, Code W (h+q) := by
  let split (i : Fin (m*n)) : Fin m × Fin n :=
    have pos : 0 < n := Nat.pos_of_ne_zero (fun e => by
      have hi := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      rw [e,Nat.mul_zero] at hi
      omega)
    (⟨i.val/n,(Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩,⟨i.val%n,Nat.mod_lt _ pos⟩)
  have recover (i : Fin (m*n)) : (split i).2.val + n*(split i).1.val = i.val :=
    Nat.mod_add_div _ _
  have prod := a.product b size
  refine ⟨fun i => U (split i).1 ++ V (split i).2,fun i => prod.weight (split i),?_⟩
  intro i j eq
  have e : split i = split j := prod.separate eq
  exact Fin.ext (by rw [← recover i,← recover j,e])

end Collatz.ResidueProduct

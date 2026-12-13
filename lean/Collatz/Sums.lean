module

/-!
# Can the digits of a start limit an excursion?

Can the digits of $x$ predict how high its trajectory goes before it has
visited $20\bmod27$ more than $J$ times? A single climb from $2^k-1$ can
attain the exponent $\kappa=\log_2 3$. Add two to the start. For $x=2^k+1$,
any fixed $J$ and any $\epsilon>0$, every such endpoint is at most
$x^{1+\epsilon}$ once $k$ is large enough
(`CollatzAnalysis.two_power_plus_one`). This conclusion uses an explicit
Subspace Theorem assumption (`CollatzAnalysis.SubspaceHeight`).

The difference is the availability of a short **positive** sum. Write $x$ as a
bounded number of terms $2^a3^b c$ (`CollatzAnalysis.Column`). Powers of two
and three are free. We pay $u$ bits for a cofactor $c$ when $1\le c\le2^u$.
Add the costs, keeping a separate term for the extra one in $x+1$
(`CollatzAnalysis.Expansion.cost`). The resulting budget limits the time
available for long climbs. Here we develop the arithmetic used in the analytic
proof.

For example $104=2^3\cdot13=2^5\cdot3+2^3$. The first expression
costs four bits. The second costs zero bits, but requires two terms.
The number of terms matters. Allowing an arbitrary number of terms
would let every number get cost zero simply by using binary digits.
-/

@[expose] public section

namespace CollatzAnalysis

/-- A positive summand written as powers of two and three times a cofactor, with a
declared cost in bits. -/
structure Column where
  two : Nat
  three : Nat
  core : Nat
  cost : Nat

/-- The integer represented by this term, including both prime powers. -/
def Column.val (a : Column) : Nat := 2^a.two * 3^a.three * a.core

/-- The cofactor is positive and at most two to the declared cost. -/
def Column.valid (a : Column) : Prop := 0 < a.core ∧ a.core ≤ 2^a.cost

/-!
## Carrying a sum through an affine word

We work with the shifted value $x+1$. If $x$ is given as a sum,
we can take the extra 1 as a distinguished term. Each rise
contributes a power of three to every earlier term, just as in
the formula for the height of a word. To compare with the end
of a word, we can also clear $a$ powers of two in advance and
write $2^a(x+1)$ as our sum.

The distinguished term is written as $u3^h$. Any powers of two
in $u$ contribute to its cost. All other terms have the ordinary
form. This distinction is needed in the arithmetic theorem.
-/

/-- A leading multiple of a power of three followed by a list of additional terms,
each with its own bit allowance. -/
structure Expansion where
  u : Nat
  h : Nat
  bits : Nat
  terms : List Column

/-- Add the leading term and the values of all the additional terms. -/
def Expansion.val (e : Expansion) : Nat := e.u*3^e.h + (e.terms.map Column.val).sum

/-- The leading coefficient and every cofactor are positive and fit their declared
bit allowances. -/
def Expansion.valid (e : Expansion) : Prop :=
  0 < e.u ∧ e.u ≤ 2^e.bits ∧ ∀ a ∈ e.terms, a.valid

/-- Add all the bit allowances, charging nothing for the displayed powers of two and three. -/
def Expansion.cost (e : Expansion) : Nat := e.bits + (e.terms.map Column.cost).sum

/-- Form one plus the sum of these terms by using 1 as the leading term. -/
def Expansion.shift (w : List Column) : Expansion := ⟨1,0,0,w⟩

theorem Expansion.shift_val (w : List Column) :
    (shift w).val = (w.map Column.val).sum+1 := by
  simp [val,shift,Nat.add_comm]

theorem Expansion.shift_cost (w : List Column) :
    (shift w).cost = (w.map Column.cost).sum := by
  simp [cost,shift]

theorem Expansion.shift_valid {w : List Column} (h : ∀ a ∈ w, a.valid) :
    (shift w).valid := ⟨Nat.zero_lt_one,Nat.le_refl 1,h⟩

/-- Increase the exponents of two and three without changing the cofactor or its cost. -/
def Column.bump (p q : Nat) (a : Column) : Column :=
  {a with two:=p+a.two, three:=q+a.three}

theorem Column.bump_val (p q : Nat) (a : Column) :
    (a.bump p q).val = 2^p*3^q*a.val := by
  simp only [bump,val,Nat.pow_add]
  ac_rfl

theorem Column.bump_sum (p q : Nat) (w : List Column) :
    ((w.map (bump p q)).map Column.val).sum = 2^p*3^q*(w.map Column.val).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,bump_val,ih,Nat.mul_add]

/-- Multiply the old expansion by $3^h$ and add the new terms
multiplied by $2^p$. -/
def Expansion.join (e : Expansion) (h p : Nat) (w : List Column) : Expansion :=
  ⟨e.u,e.h+h,e.bits,e.terms.map (Column.bump 0 h) ++ w.map (Column.bump p 0)⟩

theorem Expansion.join_val (e : Expansion) (h p : Nat) (w : List Column) :
    (e.join h p w).val = 3^h*e.val + 2^p*(w.map Column.val).sum := by
  simp only [val,join,List.map_append,List.sum_append,Column.bump_sum,
    Nat.pow_add,Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.mul_add]
  ac_rfl

theorem Expansion.join_cost (e : Expansion) (h p : Nat) (w : List Column) :
    (e.join h p w).cost = e.cost + (w.map Column.cost).sum := by
  simp only [cost,join,List.map_append,List.sum_append,List.map_map,Nat.add_assoc]
  rfl

theorem Expansion.join_length (e : Expansion) (h p : Nat) (w : List Column) :
    (e.join h p w).terms.length = e.terms.length + w.length := by
  simp [join]

theorem Expansion.join_valid {e : Expansion} (he : e.valid) (h p : Nat)
    {w : List Column} (hw : ∀ a ∈ w, a.valid) : (e.join h p w).valid := by
  refine ⟨he.1,he.2.1,?_⟩
  intro a mem
  rcases List.mem_append.mp mem with l|r
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp l
    exact he.2.2 b hb
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp r
    exact hw b hb

end CollatzAnalysis

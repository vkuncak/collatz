import Collatz.ModScreen

/-!
# Can we store less than the full table?

Take a lookahead of $d+b$ steps and write its index
as $r+2^d q$. Evaluate the first $d$ steps on
$y=3^h r$. If this part fails, the answer is zero
for all $q$. Otherwise put $j=h+h_d(y)$.

1. If $3^j>2^{a+d+b}$, all answers are one.
2. In the remaining positions, store $j$ and the
   offset $3^{-j}T^d y\bmod 2^b$.

The second lookup is the **same** modular problem,
now on only $b$ bits. Indeed the next state on
the full input differs from $T^d y$ by $3^j q$.
This proves the exact identity
(`DropScan.compact_eq`). Many positions can share
the second table, one per odd count at that split.

Splitting approximately in half replaces the
exponential factor $2^{d+b}$ in the table size
by $2^d+2^b$, with extra work to decode a
group of bits. We can also store the actual bits
just for the undecided positions and keep fast
whole-word operations.
-/

namespace Collatz.DropScan

open WordGrowth WordComparison BandRecord

variable {a b d h i j x y q r : Nat}

theorem open_split (a h d b y : Nat) :
    OpenSuffix a h (d+b) y ↔ OpenSuffix a h d y ∧
      OpenSuffix (a+d) (h+oddCount d y) b (walk d y) := by
  constructor
  · intro p
    refine ⟨fun j l f => p _ (by omega) f,?_⟩
    intro j l f
    rw [Nat.add_assoc,Nat.add_assoc h,← oddCount_add]
    exact p _ (by omega) (by omega)
  rintro ⟨p,u⟩ j l f
  by_cases z : j≤d
  · exact p j z f
  have c := u (j-d) (by omega) (by omega)
  rwa [Nat.add_assoc,Nat.add_assoc h,← oddCount_add,Nat.add_sub_of_le (by omega : d≤j)] at c

theorem split_screen (a h d b r q : Nat) :
    let y := 3^h*r
    let j := h+oddCount d y
    screen a h (d+b) (r+2^d*q) = true ↔
      OpenSuffix a h d y ∧ screen (a+d) j b ((phase j b (walk d y)+q)%2^b) = true := by
  intro y j
  rw [screen_spec,screen,decide_eq_true_eq]
  rw [same_suffix (v:=3^h*(r+2^d*q)) (Nat.mod_mod _ _)]
  rw [Nat.mul_add,Nat.mul_left_comm (3^h) (2^d) q,open_split,
    (walk_lift d y (3^h*q)).2,(walk_lift d y (3^h*q)).1]
  have eq : 3^oddCount d y*(3^h*q)=3^j*q := by
    rw [show j=h+oddCount d y from rfl,Nat.pow_add]
    ac_rfl
  rw [same_suffix (v:=y) (Nat.add_mul_mod_self_left y (2^d) (3^h*q)),eq]

theorem forced (e : 2^(a+b)<3^h) (y : Nat) : OpenSuffix a h b y := by
  intro i l _
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left l a))
    (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))

def compact (a h d b r q : Nat) : Bool :=
  let y := 3^h*r
  let j := h+oddCount d y
  if OpenSuffix a h d y then
    if 2^(a+d+b)<3^j then true
    else screen (a+d) j b ((phase j b (walk d y)+q)%2^b)
  else false

theorem compact_eq (a h d b r q : Nat) :
    compact a h d b r q=screen a h (d+b) (r+2^d*q) := by
  apply Bool.eq_iff_iff.mpr
  apply Iff.trans _ (split_screen a h d b r q).symm
  unfold compact
  dsimp only
  split
  next e =>
    rw [and_iff_right e]
    split
    next w => exact iff_of_true rfl (by rw [screen,decide_eq_true_eq]; exact forced w _)
    exact Iff.rfl
  next e => simp [e]

end Collatz.DropScan

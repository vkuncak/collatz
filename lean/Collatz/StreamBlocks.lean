import Collatz.StreamGates

/-!
# Appending one trit on every rise

Instead of storing the multiplier, write $c$ with exactly $h$
ternary digits, including leading zeros. Divide it into groups
from the high end (`Hardware.Block`). A group of $j$ digits
storing $a$ represents the function $u\mapsto 3^j u+a$.
Composing them gives the function represented by the whole carry.

For input bit $b$, each group divides $a+3^j b$ by two.
It keeps the quotient and passes the remainder to the next
group. Since $3^j$ is odd, the passed bit is just $b$ XOR the
low bit of $a$. The entering bits of all groups can be computed
in parallel by a tree of prefix XORs.

Write $z=3^h b+c$, $w=\lfloor z/2\rfloor$. The groups now hold
$w$. For an odd step while time remains, the new carry must be
$(3z+1)/2=3w+2$. So **append the trit 2** at the right end.
For example, after reading two ones with time still on the clock
the carry is $22$ in base three. A further 1 turns it into $222$.
-/

namespace Collatz.Hardware

structure Block where
  len : Nat
  val : Nat
deriving DecidableEq, Repr

def Block.ok (a : Block) := a.val<3^a.len
def Block.eval (a : Block) (u : Nat) := 3^a.len*u+a.val
def Block.half (a : Block) (b : Nat) : Block := ⟨a.len,a.eval b/2⟩
def Block.pass (a : Block) (b : Nat) := a.eval b%2
def Block.push (a : Block) : Block := ⟨a.len+1,3*a.val+2⟩
def Block.join (a d : Block) : Block := ⟨a.len+d.len,d.eval a.val⟩

theorem compose (a d : Block) (b : Nat) :
    (a.join d).eval b=d.eval (a.eval b) := by
  simp only [Block.eval,Block.join,Nat.pow_add,Nat.mul_add]
  rw [Nat.mul_comm (3^a.len),Nat.mul_assoc,Nat.add_assoc]

theorem local_parity (a : Block) (b : Nat) :
    a.pass b=(b+a.val)%2 := by
  unfold Block.pass Block.eval
  rw [Nat.add_mod,Nat.mul_mod,WordGrowth.odd_three_pow,Nat.one_mul,← Nat.add_mod]
  omega

theorem half_ok {a : Block} (valid : a.ok) {b : Nat} (bit : b<2) :
    (a.half b).ok := by
  simp only [Block.ok,Block.half,Block.eval] at *
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> simp <;> omega

theorem push_ok {a : Block} (valid : a.ok) : a.push.ok := by
  simp only [Block.ok,Block.push,Nat.pow_succ] at *
  omega

theorem split (a d : Block) (b : Nat) :
    (a.join d).half b=(a.half b).join (d.half (a.pass b)) ∧
    (a.join d).pass b=d.pass (a.pass b) := by
  have e : (a.join d).eval b =
      d.eval (a.pass b)+2*(3^d.len*(a.eval b/2)) := by
    rw [compose]
    conv =>
      lhs
      arg 2
      rw [← Nat.mod_add_div (a.eval b) 2]
    unfold Block.pass
    simp only [Block.eval,Nat.mul_add]
    rw [Nat.mul_left_comm (3^d.len) 2]
    omega
  constructor
  · unfold Block.half
    rw [e,Nat.add_mul_div_left _ _ (by decide)]
    simp [Block.join,Block.eval,Nat.add_comm]
  · unfold Block.pass
    rw [e,Nat.add_mul_mod_self_left]
    rfl

theorem push_join (a d : Block) : (a.join d).push=a.join d.push := by
  simp only [Block.join,Block.push,Block.eval,Nat.pow_succ',Nat.mul_assoc,Nat.mul_add,
    Nat.add_assoc]

def whole : List Block → Block
  | [] => ⟨0,0⟩
  | a::as => a.join (whole as)

def cascade : List Block → Nat → List Block × Nat
  | [], b => ([],b)
  | a::as, b =>
    let z := cascade as (a.pass b)
    (a.half b::z.1,z.2)

theorem grouped (as : List Block) {b : Nat} (bit : b<2) :
    whole (cascade as b).1=(whole as).half b ∧
    (cascade as b).2=(whole as).pass b := by
  induction as generalizing b with
  | nil =>
    simp [whole,cascade,Block.half,Block.pass,Block.eval,Nat.mod_eq_of_lt bit,
      Nat.div_eq_of_lt bit]
  | cons a as ih =>
    obtain ⟨p,e⟩ := ih (b:=a.pass b) (Nat.mod_lt _ (by decide))
    simp only [cascade,whole,p,e,(split a (whole as) b).1,(split a (whole as) b).2]
    exact ⟨trivial,trivial⟩

end Collatz.Hardware

import Collatz.StreamBlocks

/-!
# One transition and the end of the input

At each clock take one bit. In a terminal multiplication component,
output the passed bit. Before then a rise consumes one shortcut step
or two ordinary steps. When only one ordinary step remains, a rise
writes a low zero immediately. Because the emitted digit may be zero,
the circuit has a separate signal saying when a digit is present.

At the end of the actual input we keep clocking with zero bits.
Finish when time is exhausted and the entire carry is zero. The
registers are then stable on more zero bits. There is no lookup
table for the answer remaining in a state.

The following lemma identifies the group operation with the
[original transducer](Chapter64.html) at every transition. It
therefore applies during both the input and the final drain.
-/

namespace Collatz.Hardware

open Collatz.Stream

def groupedStep (slow : Bool) (r : Nat) (as : List Block) (b : Nat) : Edge :=
  let (groups,p) := cascade as b
  let a := whole groups
  if r=0 then ⟨1,p,⟨0,a.len,a.val⟩⟩
  else if p=0 then ⟨0,0,⟨r-1,a.len,a.val⟩⟩
  else ⟨if slow && r==1 then 1 else 0,0,⟨if slow then r-2 else r-1,a.push.len,a.push.val⟩⟩

theorem grouped_correct (slow : Bool) (r : Nat) (as : List Block) {b : Nat} (bit : b<2) :
    groupedStep slow r as b=read slow ⟨r,(whole as).len,(whole as).val⟩ b := by
  obtain ⟨h,p⟩ := grouped as bit
  have odd : ∀ z : Nat, z%2≠0 → 3*(z/2)+2=(3*z+1)/2 := by intros; omega
  simp only [groupedStep,h,p,Block.half,Block.pass,Block.push,Block.eval,Stream.read]
  split
  · rfl
  split
  · rfl
  rename_i nz
  rw [odd _ nz]
  cases slow <;> simp

def zeros (slow : Bool) (s : State) : Nat → State
  | 0 => s
  | n+1 => zeros slow (read slow s 0).dest n

theorem finishes (slow : Bool) (s : State) (n : Nat) (l : s.r≤n) :
    (zeros slow s n).r=0 := by
  induction n generalizing s with
  | zero => simp [zeros]; omega
  | succ n ih =>
    rw [zeros]
    apply ih
    unfold Stream.read
    dsimp only
    split
    · simp
    split
    · dsimp; omega
    split <;> dsimp <;> omega

theorem zero_tail (slow : Bool) (h c n : Nat) :
    zeros slow ⟨0,h,c⟩ n = ⟨0,h,c/2^n⟩ := by
  induction n generalizing c with
  | zero => simp [zeros]
  | succ n ih =>
    simp only [zeros,Stream.read,Nat.mul_zero,Nat.zero_add,ite_true,ih,
      Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem zero_append (slow : Bool) (n m : Nat) (s : State) :
    zeros slow s (n+m)=zeros slow (zeros slow s n) m := by
  induction n generalizing s with
  | zero => simp [zeros]
  | succ n ih => rw [Nat.succ_add,zeros,zeros,ih]

theorem drained {slow : Bool} {k : Nat} {s : State} (a : Available slow k s)
    {w : Nat} (l : 3^(lastRise slow k) ≤ 2^w) :
    let t := zeros slow s (s.r+w)
    t.r=0 ∧ t.c=0 := by
  have keep : ∀ n v, Available slow k v → Available slow k (zeros slow v n) := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun _ h => ih _ (available_read h (by decide : 0<2))
  have live := keep s.r s a
  have z := finishes slow s s.r (Nat.le_refl _)
  have le : (zeros slow s s.r).h ≤ lastRise slow k := by
    rcases exact_list.mp live with init|⟨_,q,_⟩
    · exact False.elim (Nat.ne_of_gt init.1 z)
    · cases slow <;> simp [budget,lastRise] at * <;> omega
  have fit : (zeros slow s s.r).c < 2^w := Nat.lt_of_lt_of_le (available_valid live)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) le) l)
  intro t
  unfold t
  rw [zero_append]
  generalize zeros slow s s.r=v at z fit ⊢
  cases v with
  | mk r h c =>
    change r=0 at z
    subst r
    rw [zero_tail]
    exact ⟨rfl,Nat.div_eq_of_lt fit⟩

theorem top_bank (slow : Bool) (k : Nat) {c : Nat} (l : c<3^(lastRise slow k)) :
    Available slow k ⟨0,lastRise slow k,c⟩ := by
  apply full_component _ l
  cases slow <;> simp [budget,lastRise] <;> omega

theorem bank_rule (slow : Bool) (h c b : Nat) :
    (Stream.read slow ⟨0,h,c⟩ b).dest=⟨0,h,next (3^h) c b⟩ := by
  simp [Stream.read,next,Nat.add_comm]

/-!
# How large is the circuit? [NoLean]

For a shortcut power $k$, put $m=k$. On the ordinary clock use
$m=\lceil k/2\rceil$. Choose $L=\lceil\sqrt m\rceil$ trits per
group for $m>0$. A full group needs $\lceil L\log_2 3\rceil$
bits. There is one cursor pointing at the first group with space
and a second one recording how much of it is used. Only this group
has a variable multiplier. A single table for its $L$ possibilities
costs $O(L^2)$ gates. All other multipliers are fixed.

The resulting circuit has $m\log_2 3+O(\sqrt m+\log(k+2))$ registers
and $O(k+1)$ two-input gates with sharing. Parallel prefix trees
keep its depth logarithmic. For example the generated network
for $T^{1024}$ uses 1,708 registers and 52,471 two-input ANDs
with free inversion. These are counts of the generated network,
before technology mapping. For the [construction and checks](results.html#r-circuit-upper)
the gate accounting and generator are separate from the Lean
arithmetic, gate lower bound and drain bound.

## Exercise 68.1

**Statement.** Why does this particular grouping need logarithmic
depth even if every individual group can produce its outgoing
parity immediately?

<details class="proof" markdown="1">
<summary>Solution</summary>

In the largest bank the low bits of all nonempty groups can
be varied independently by choosing each stored number to be
0 or 1. The output bit depends on their XOR and the input bit.
At depth $d$ a circuit with fan-in two can depend on at most
$2^d$ inputs. There are at least $\sqrt m/2$ groups for $m>0$.
This argument depends on the encoding.

</details>
-/

end Collatz.Hardware

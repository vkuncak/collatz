import Collatz.StreamCounter

/-!
# From the shift register to actual drops

The [count circuit](Chapter70.html) can keep its multiplier
and carry in registers of the same width $w$, provided
$3^{s-w}\le2^w$. Every shorter prefix is then also computed
correctly with that width. Test each new count against the
integer counter, and latch failure permanently. There is no
need to expose the high digits of the actual start.

The first statement below gives the arithmetic specification
using all prefix counts. The hardware can use a single pass
since the updates of the arithmetic registers are independent
of the number of future digits. Equivalently it can read the
parities from an external source, dispensing with those
registers entirely.

For an actual start $X\ge 2^k$ the test detects whether the
orbit stays at least $X$ **through** step $k$. As in Chapter 70
the elementary development takes a power separation hypothesis.
The [Mathlib theorem](https://github.com/vkuncak/collatz/blob/main/lean-mathlib/CollatzAnalysis/StreamApply.lean)
supplies its already verified proof.
-/

namespace Collatz.Survival

open Coverage

def Monitor (k w x : Nat) :=
  let s := lastBit k
  let (p,q) := price s
  ∀ i, 0<i → i≤s → q*i<p*Bands.count w i 1 0 x

variable {k d x y w : Nat}

theorem trim (p : 0<k) : (¬Contracts k x) ↔ ¬Contracts (lastBit k) x := by
  rw [← whole,← whole,spec,spec]
  exact cut (d:=0) (lastBit_spec p) (Nat.zero_le _)

theorem monitor (p : 0<k) (limit : 3^(lastBit k-w)≤2^w) :
    Monitor k w x ↔ ¬Contracts k x := by
  unfold Monitor
  dsimp only
  rw [trim p,(optimum (lastBit_spec p).dates.1).correct]
  unfold Pass
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun l => ?_
  rw [Bands.exact_count (Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (show i-w≤lastBit k-w by omega)) limit)]

theorem actual_drop (sep : PowerGap.Separation) (big : 2^k≤x) :
    Drops k x ↔ Contracts k x := by
  refine ⟨Coverage.necessary,?_⟩
  rintro ⟨i,l,e⟩
  exact ⟨i,l,(Bands.descent sep (Nat.le_trans (Nat.pow_le_pow_right (by decide) l) big)).mpr e⟩

theorem through (sep : PowerGap.Separation) (p : 0<k)
    (limit : 3^(lastBit k-w)≤2^w) (big : 2^k≤x) :
    Monitor k w (x%2^(lastBit k)) ↔ ¬Drops k x := by
  rw [monitor p limit,actual_drop sep big,trim p,trim p (x:=x)]
  have h := contract_lift (Nat.le_refl (lastBit k)) (x%2^(lastBit k)) (x/2^(lastBit k))
  rw [Nat.mod_add_div] at h
  exact not_congr h.symm

theorem full_state (sep : PowerGap.Separation) (p : 0<k) (l : d≤k) :
    (∀ u, u<2^(k-d) → (Drops k (x+2^d*u+2^k) ↔ Drops k (y+2^d*u+2^k))) ↔
      state k (lastBit k) d x=state k (lastBit k) d y := by
  rw [← fixed (lastBit_spec p) l]
  have a (u x : Nat) : Drops k (x+2^d*u+2^k) ↔ Contracts k (x+2^d*u) := by
    rw [actual_drop sep (Nat.le_add_left _ _)]
    simpa using contract_lift (Nat.le_refl k) (x+2^d*u) 1
  exact forall_congr' fun u => forall_congr' fun _ => by
    rw [a,a,query,query]
    exact ⟨not_congr,fun h => by simpa using not_congr h⟩

theorem sixty_four :
    lastBit 64=64 ∧ price 64=(46,29) ∧ 3^(lastBit 64-40)≤2^40 := by decide +kernel

end Collatz.Survival

/-!
## Exercise 76.1

**Statement.** Does the circuit have to inspect the sixth
input bit to check survival through the sixth step? What
pair of increments does the construction give?

<details class="proof" markdown="1">
<summary>Solution</summary>

We have $3^3=27<64<81=3^4$. The last possible first
contraction is step 5 since $16<27<32$. Once a word has
survived five steps it has at least four rises. The sixth
bit is irrelevant for this decision. The largest fraction
$h/t$ with $t\le5$ and $3^h<2^t$ is $3/5$, giving
increments $+2$ and $-3$. In contrast, the test of the
endpoint alone can still depend on the sixth bit.

</details>
-/

import Collatz.StreamSize

/-!
# The minimum for each clock

Every deterministic machine supplies a list of future functions,
one per state. A function gives the value written from that state
on the canonical representation of any positive high part $u$,
including the final output. The list covers the problem (`Stream.Covers`)
if every prefix can be handled by emitting a fixed block and
delegating the rest to one function on the list.

For the lower bound we even let the competitor pick a different
block independently at every prefix. It still needs at least as
many entries as our machine (`Stream.minimum`). This formulation avoids
imposing any schedule on a competitor.
-/

namespace Collatz.Stream

def Covers (slow : Bool) (k : Nat) (fs : List (Nat → Nat)) : Prop :=
  ∀ d x, x<2^d → ∃ g ∈ fs, Front (request slow k d x) g

def functions (slow : Bool) (k : Nat) :=
  (states slow k).map (fun s => s.value slow)

theorem covers_functions (slow : Bool) (k : Nat) :
    Covers slow k (functions slow k) := by
  intro d x l
  have f := scan_front slow k d x
  rw [Nat.mod_eq_of_lt l] at f
  exact ⟨_,List.mem_map.mpr ⟨_,(states_mem slow k _).mpr
    (available_iff.mpr ⟨d,x,rfl⟩),rfl⟩,f⟩

/-- The state a future function can serve, if it serves any. -/
def Serves (slow : Bool) (g : Nat → Nat) (s : State) : Prop :=
  ∃ f, Front f (s.value slow) ∧ Front f g

noncomputable def decode (slow : Bool) (g : Nat → Nat) : State := by
  classical
  exact if h : ∃ s, Serves slow g s then Classical.choose h else start 0

theorem decode_eq {slow : Bool} {g : Nat → Nat} {s : State} (p : Serves slow g s) :
    decode slow g=s := by
  unfold decode
  split
  · rename_i h
    obtain ⟨_,f,b⟩ := Classical.choose_spec h
    obtain ⟨_,f',b'⟩ := p
    exact no_merge f f' b b'
  · exact False.elim (by apply ‹¬∃ t, Serves slow g t›; exact ⟨s,p⟩)

theorem minimum {slow : Bool} {k : Nat} {fs : List (Nat → Nat)}
    (ok : Covers slow k fs) : size slow k ≤ fs.length := by
  have sub : states slow k ⊆ fs.map (decode slow) := by
    intro s mem
    obtain ⟨d,x,l,our⟩ := (states_mem _ _ _).mp mem
    obtain ⟨g,hg,their⟩ := ok d x l
    exact List.mem_map.mpr ⟨g,hg,decode_eq ⟨_,our,their⟩⟩
  simpa only [List.length_map,states_size] using
    (states_nodup slow k).length_le_of_subset sub

theorem exact_size (slow : Bool) (k : Nat) :
    Covers slow k (functions slow k) ∧ (functions slow k).length = size slow k ∧
      ∀ fs, Covers slow k fs → size slow k ≤ fs.length :=
  ⟨covers_functions slow k, by rw [functions,List.length_map,states_size],
    fun _ => minimum⟩

/-!
## Finishing on a leading one

The arithmetic equations count an output string by its width and
its value. We also have to rule out an extra high zero. On the last
input bit, which is 1, the residual input $3^h+c$ is positive.
The last edge emits at most one bit before the final word. So even
if the final word is empty, the last edge must then write a 1.
The bound below says that the full output needs at least as many
bits as we have already written.
-/

theorem positive (slow : Bool) (r : Nat) {x : Nat} (p : 0<x) :
    0<orbit (rule slow) r x := by
  induction r generalizing x with
  | zero => exact p
  | succ r ih =>
    rw [orbit]
    apply ih
    cases slow <;> simp [rule,T,ordinary] <;> split <;> omega

theorem canonical (slow : Bool) (k x d : Nat) (last : x/2^d%2=1) :
    let e := scan slow k x (d+1)
    2^e.width ≤ 2*e.value slow 0 := by
  let a := scan slow k x d
  let b := read slow a.dest 1
  have p : 0 < a.dest.value slow (1+2*0) :=
    positive _ _ (by simp; have := Nat.pow_pos (n:=a.dest.h) (by decide : 0<3); omega)
  rw [read_value] at p
  have pb : 1≤b.value slow 0 := p
  have l : b.width ≤ 1 := by
    unfold b read
    dsimp only
    split
    · exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    split
    · split <;> simp
    · exact Nat.zero_le _
  have lw : 2^b.width ≤ 2*b.value slow 0 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (by omega)
  rw [scan,last]
  change 2^(a.width+b.width) ≤ 2*(a.thenEdge b).value slow 0
  rw [then_value,Nat.pow_add]
  have h := Nat.mul_le_mul_left (2^a.width) lw
  rw [Nat.mul_left_comm (2^a.width) 2] at h
  omega

/-!
## The first sizes

| Steps | Shortcut | Ordinary |
|---|---|---|
| 1 | 5 | 5 |
| 2 | 16 | 6 |
| 3 | 47 | 17 |
| 4 | 135 | 20 |
| 5 | 390 | 51 |

For eight shortcut steps, [composing copies of the five-state machine](https://github.com/vkuncak/collatz/blob/main/research_directions/binary-transducers-2026-12-16/README.md)
gave 65,791 reachable states. Only 9,995 survive minimization. A
single multiplier, $3^8$, still requires 6,561 carries. You can
compute the result without allocating any of these tables by
storing the current clock, multiplier and carry. The number of
bits of working storage grows only linearly with $k$.

[Caucal and Rispal](related-work.html#ref-caucal2025) study powers
using a different digit order and base. The reverse binary rule
here permits a final word and uses a state chosen by the bits
already seen.

## Exercise 64.1

**Statement.** Why are there 47 states for the third shortcut power
and only 17 for the third ordinary power?

<details class="proof" markdown="1">
<summary>Solution</summary>

The shortcut has $1+2+4$ states before the last tick and
$1+3+9+27$ after it. The ordinary clock has one initial
state and two after one input bit. Of the two-bit prefixes,
only the two halvings leave time on the clock. The carry
components have sizes $1,3,9$. Thus the counts are $7+40$
and $4+13$.

</details>
-/

end Collatz.Stream

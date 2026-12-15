import Collatz.Wrapped

/-!
# Exactly which inputs exit at zero?

An odd numerator may be **exactly** $2^w$. For example
$3\cdot 1\,431\,655\,765+1=2^{32}$. Are there other ways
to reach zero in several steps? Work backwards.

For $0\le y<L$ the even parent is $2y$. An odd parent
satisfies $3x+1=2y+k2^w$ with $k=0,1,2$. For the even
widths 32 and 64, $2^w$ leaves remainder 1 modulo 3, so
$k=(y+1)\bmod 3$. Exactly one odd parent works
(`Wrap.oddParent`). A value $y\ge L$ has no parents.
Here and below parents are sought among **all** $w$-bit
inputs, including the upper half.

Start with the list $[0]$. In one round replace every entry
by all its parents (`Wrap.basin`). Because zero itself maps to
zero, round $n$ contains all inputs reaching zero **by** time
$n$. An unchanged list is a proof that the count is final
(`Wrap.exact_basin`). Continuing a trace past 1 cannot create
a spurious zero here, since $1\to2\to1$ at these widths.
-/

namespace Collatz.Wrap

def oddParent (w y : Nat) :=
  (2 * y + ((y+1)%3)*2^w - 1) / 3

def parents (w y : Nat) : List Nat :=
  if y < 2^(w-1) then [2*y, oddParent w y] else []

theorem parent_iff {w x y : Nat} (bits : w=32 ∨ w=64) (size : x < 2^w) :
    x ∈ parents w y ↔ step w x = y := by
  unfold parents
  split
  · rw [List.mem_cons, List.mem_singleton]
    simp only [step, T, oddParent]
    rcases bits with rfl|rfl <;> split <;> omega
  · simp only [List.not_mem_nil, false_iff]
    intro eq
    subst y
    exact ‹¬ step w x < _› lower

def basin (w : Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => (basin w n).flatMap (parents w)

theorem basin_iff {w x : Nat} (bits : w=32 ∨ w=64) (size : x < 2^w) (n : Nat) :
    x ∈ basin w n ↔ orbit (step w) n x = 0 := by
  induction n generalizing x with
  | zero => simp [basin, orbit]
  | succ n ih =>
    have sz : step w x < 2^w := by
      have a := lower (w:=w) (x:=x)
      rcases bits with rfl|rfl <;> omega
    rw [basin, List.mem_flatMap, orbit, ← ih sz]
    simp only [parent_iff bits size]
    exact ⟨fun ⟨_,a,e⟩ => e.symm ▸ a,fun a => ⟨_,a,rfl⟩⟩

theorem exact_basin {w x n : Nat} (bits : w=32 ∨ w=64) (size : x < 2^w)
    (stable : basin w (n+1) = basin w n) :
    Reaches (step w) x 0 ↔ x ∈ basin w n := by
  refine ⟨?_,fun p => ⟨_, (basin_iff bits size n).mp p⟩⟩
  rintro ⟨t,e⟩
  induction t generalizing x with
  | zero =>
    change x = 0 at e
    subst x
    rw [basin_iff bits (by assumption)]
    clear stable
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | succ t ih =>
    have sz : step w x < 2^w := by
      have a := lower (w:=w) (x:=x)
      rcases bits with rfl|rfl <;> omega
    rw [← stable, basin, List.mem_flatMap]
    exact ⟨_,ih sz e,(parent_iff bits size).mpr rfl⟩

/-!
## Two small reverse trees

| Width | Inputs reaching 0, including 0 | Last new input appears in round |
| --- | --- | --- |
| 32 | 4 | 2 |
| 64 | 52 | 16 |

For 32 bits the list is $0$, $1\,431\,655\,765$,
$2\,863\,311\,530$ and $3\,817\,748\,707$ (`Wrap.zeros32`).
For 64 bits it includes $6\,148\,914\,691\,236\,517\,205$,
which goes directly to zero. One input,
$17\,585\,974\,000\,541\,428\,159$, needs all 16 steps.
Lean checks the closure, the absence of duplicates and the
witness (`Wrap.zeros64` and `Wrap.count64`). This backward
calculation does not classify trajectories outside the list.
-/

theorem zeros32 {x : Nat} (size : x < 2^32) :
    Reaches (step 32) x 0 ↔ x ∈ [0,1431655765,2863311530,3817748707] :=
  exact_basin (n:=2) (.inl rfl) size (by decide)

theorem zeros64 {x : Nat} (size : x < 2^64) :
    Reaches (step 64) x 0 ↔ x ∈ basin 64 16 :=
  exact_basin (.inr rfl) size (by decide +kernel)

theorem count64 :
    (basin 64 16).length = 52 ∧ (basin 64 16).Nodup ∧
    (∀ x ∈ basin 64 16, x < 2^64 ∧ x ≠ 1) ∧
    orbit (step 64) 15 17585974000541428159 ≠ 0 ∧
    orbit (step 64) 16 17585974000541428159 = 0 := by decide +kernel

end Collatz.Wrap

import Collatz.WrapMod
import Collatz.WordGrowth

/-!
# When does an entire column fit?

Return to the table of [Chapter 1](Chapter01.html).
Take all starts with exactly $n>0$ bits
(`WordGrowth.bits`). The largest exact value at
time $i$ is $M(n,i)$ (`WordGrowth.M`). Assume the
original inputs fit. How long do we get the right
answer in **every** row before any overflow?

**Theorem.** All rows of $R_k$ agree with exact
$T$ through step $t$ (`Wrap.Agrees`) precisely when
$$
                M(n,i)<2^k\quad(1\le i\le t).
$$
A correct positive-time column must fit in $k$ bits.
Conversely if a column fits and the previous one
agrees, reduction changes nothing (`Wrap.via_maximum`).
In that case the two maxima also agree
(`Wrap.same_maximum`). We compare iterations of
the maps, continuing past 1 as in Chapter 1.

For $1\le t\le n$ we can decide this without making
the table. The largest start $2^n-1$ follows $n$ odd
steps. The sharp growth bound in
[Chapter 3](Chapter03.html) gives
$M(n,i)+1=3^i2^{n-i}$ for $i\le n$. This increases
with $i$, so the whole test becomes (`Wrap.first_steps`)
$$
                  3^t2^{n-t}\le2^k .
$$

**Example.** In the 64-bit program take $k=63$ and
$n=40$. Every 40-bit input agrees with exact arithmetic
through step 39. At step 40 the input $2^{40}-1$ would
give $3^{40}-1$. The actual result is smaller by
$2^{63}$ (`Wrap.forty`). There is no claim that the
program fails to terminate from this input.
-/

namespace Collatz.Wrap

open WordGrowth

def Agrees (k n t : Nat) : Prop :=
  ∀ x, bits n x → ∀ i≤t, orbit (reduced k) i x=walk i x

variable {k n t : Nat}

theorem via_maximum (p : 0<n) :
    Agrees k n t ↔ ∀ i, 0<i → i≤t → M n i<2^k := by
  constructor
  · intro h i q l
    obtain ⟨x,s,m⟩ := (maximum p i).1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt q)
    rw [m,← h x s _ l,orbit_succ,reduced]
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  intro m x s i l
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := Nat.lt_of_le_of_lt ((maximum p (i+1)).2 x s) (m _ (by omega) l)
    rw [orbit_succ,ih (by omega),reduced]
    rw [walk,orbit_succ T] at g ⊢
    exact Nat.mod_eq_of_lt g

theorem same_maximum (p : 0<n) (h : Agrees k n t) :
    bandMax n (orbit (reduced k) t)=M n t := by
  obtain ⟨⟨x,d,r⟩,f⟩ := band_spec p (orbit (reduced k) t)
  obtain ⟨⟨y,s,m⟩,g⟩ := maximum p t
  apply Nat.le_antisymm
  · rw [r,h x d _ (Nat.le_refl _)]
    exact g x d
  rw [m,← h y s _ (Nat.le_refl _)]
  exact f y s

theorem first_steps (q : 0<t) (l : t≤n) :
    Agrees k n t ↔ 3^t*2^(n-t)≤2^k := by
  have p : 0<n := by omega
  rw [via_maximum p]
  constructor
  · intro h
    rw [← before_cut p l]
    exact h _ q (Nat.le_refl _)
  intro h i _ s
  have z : 3^i*2^(n-i)≤3^t*2^(n-t) := by
    rw [show n-i=(t-i)+(n-t) by omega,Nat.pow_add,← Nat.mul_assoc]
    refine Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left (3^i)
      (Nat.pow_le_pow_left (by decide : 2≤3) (t-i))) ?_)
    rw [← Nat.pow_add,Nat.add_sub_of_le s]
    exact Nat.le_refl _
  rw [← before_cut p (by omega)] at z
  exact Nat.le_trans z h

theorem forty :
    Agrees 63 40 39 ∧ ¬Agrees 63 40 40 ∧
    walk 40 (2^40-1)=3^40-1 ∧ orbit (reduced 63) 40 (2^40-1)=3^40-1-2^63 := by
  rw [first_steps (by decide : 0<39) (by decide : 39≤40),
    first_steps (by decide : 0<40) (by decide : 40≤40)]
  decide +kernel

end Collatz.Wrap

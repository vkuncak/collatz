import Collatz.WrapShare

/-!
# When can a machine cycle be an exact cycle?

Call a segment **clear** (`Wrap.clear`) if none of the
numerators wraps. The number $r$ of actual rises then
equals the number $h$ of odd inputs (`Wrap.no_wrap`).
A clear segment follows the exact shortcut at every step
(`Wrap.true_path`). A positive exact cycle of length $t$
must have $3^h<2^t$ (`Wrap.contracting`).

We seek a converse at width 64. An odd step that wraps
still counts in $h$, but contributes nothing to $r$.
Suppose we can prove
$$
                11\cdot2^t < 30\cdot3^r
$$
on one lap. If it wraps even once, then $h\ge r+1$.
It follows that $3^h/2^t>11/10$ (`Wrap.expanding`).
We call the two alternatives **separation** (`Wrap.Separated`).
They decide whether a proposed machine cycle also follows
the exact map.

Why will one lap suffice? Count odd steps over a common
multiple of two periods (`Wrap.sign_transfer`). If one
of the multipliers exceeds 1, so does the other. If the
shorter lap stays clear then so do all repetitions.
A wrapping lap can never pass through 0 or 1 (`Wrap.no_exit`).
-/

namespace Collatz.Wrap

def clear (t x : Nat) : Prop :=
  ∀ i < t, T (orbit (step 64) i x) < 2^63

theorem no_wrap {x t : Nat} (size : x < 2^63) :
    clear t x ↔ rises t x = odds 64 t x := by
  induction t generalizing x with
  | zero => exact ⟨fun _ => rfl,fun _ i h => by omega⟩
  | succ t ih =>
    have less : rises t (step 64 x) ≤ odds 64 t (step 64 x) := (weight lower).1
    have cap := (up_le size).1
    rw [rises,odds_succ]
    have e : T x < 2^63 ↔ up x = x%2 := by
      unfold up
      split
      · omega
      · by_cases h : x%2=0
        · simp [T,h];omega
        omega
    constructor
    · intro h
      have a := e.mp (h 0 (by omega))
      have b := (ih (x:=step 64 x) lower).mp (fun i p => h (i+1) (by omega))
      omega
    · intro h i u
      cases i with
      | zero => exact e.mpr (by omega)
      | succ i => exact (ih (x:=step 64 x) lower).mpr (by omega) i (by omega)

theorem true_path {x t : Nat} (ok : clear t x) :
    orbit (step 64) t x = walk t x ∧ odds 64 t x = oddCount t x := by
  induction t generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have e : step 64 x = T x := Nat.mod_eq_of_lt (ok 0 (by omega))
    obtain ⟨a,b⟩ := ih (x:=step 64 x) (fun i h => ok (i+1) (by omega))
    rw [orbit,odds_succ,a,b,e,oddCount]
    exact ⟨rfl,rfl⟩

theorem contracting {x t : Nat} (pos : 0 < x) (size : x < 2^63)
    (p : 0 < t) (lap : orbit (step 64) t x = x) (ok : clear t x) :
    3^odds 64 t x < 2^t := by
  have e := (no_wrap size).mp ok
  have l := (weight (t:=t) size).2 e
  rw [lap,e] at l
  have a := Nat.le_of_mul_le_mul_right l pos
  have b : 3^odds 64 t x%2=1 := by rw [Nat.pow_mod];simp
  have d : 2^t%2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 p)
  omega

theorem expanding {x t : Nat} (size : x < 2^63)
    (cost : 11*2^t < 30*3^rises t x) (cross : ¬ clear t x) :
    11*2^t < 10*3^odds 64 t x := by
  have l : rises t x ≤ odds 64 t x := (weight size).1
  have e := mt (no_wrap size).mpr cross
  have a := Nat.pow_le_pow_right (n:=3) (by decide) (show rises t x+1 ≤ odds 64 t x by omega)
  rw [Nat.pow_succ] at a
  omega

theorem repeat_odd {x t w : Nat} (lap : orbit (step w) t x = x) (k : Nat) :
    odds w (t*k) x = odds w t x*k := by
  induction k with
  | zero => simp [odds,parities,ResidueProduct.ones]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,odds_add,lap,ih,Nat.mul_succ,Nat.add_comm]

theorem sign_transfer {x p t w : Nat} (len : 0<t)
    (a : orbit (step w) p x = x) (b : orbit (step w) t x = x)
    (grow : 2^p < 3^odds w p x) : 2^t < 3^odds w t x := by
  have e := (repeat_odd a t).symm
  rw [Nat.mul_comm p,repeat_odd b] at e
  have h := Nat.pow_lt_pow_left grow (Nat.ne_of_gt len)
  rw [← Nat.pow_mul,← Nat.pow_mul,e,Nat.mul_comm p,Nat.pow_mul,Nat.pow_mul] at h
  exact Nat.lt_of_not_ge fun u => Nat.not_lt_of_ge (Nat.pow_le_pow_left u _) h

theorem repeats_clear {x p : Nat} (pos : 0 < p) (lap : orbit (step 64) p x = x)
    (ok : clear p x) (t : Nat) : clear t x := by
  intro i _
  suffices ∀ i, T (orbit (step 64) i x) < 2^63 from this i
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < p
    · exact ok _ h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [orbit_add,lap]
    exact ih k (by omega)

theorem no_exit {x p : Nat} (pos : 0 < p) (lap : orbit (step 64) p x = x)
    (cross : ¬ clear p x) : ¬ Stops 64 x := by
  rintro ⟨i,h⟩
  have small (y : Nat) (s : y ≤ 2) (j : Nat) : orbit (step 64) j y ≤ 2 := by
    induction j with
    | zero => exact s
    | succ j ih =>
      rw [orbit_succ]
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      unfold T
      split <;> omega
  obtain ⟨a,e⟩ := Periodic.back (show Periodic (step 64) x from ⟨p,pos,lap⟩) i
  have l : x ≤ 2 := e ▸ small (orbit (step 64) i x) (by omega) a
  apply cross
  intro j _
  have u := small x l j
  unfold T
  split <;> omega

def Separated : Prop :=
  ∀ x t : Nat, 0 < t → orbit (step 64) t x = x →
    (clear t x ∨ 2^t < 3^odds 64 t x)

/-!
## The estimate holds at every period

**Theorem.** On a single lap of an unsigned 64-bit cycle
above 1, exactly one of the following happens.

* There is no wrap. The same numbers form an exact cycle
  with $3^h/2^t<1$.
* There is a wrap. The exact parity multiplier is
  $3^h/2^t>11/10$.

The sign relative to 1 persists for any number of laps.
[The Mathlib proof](results.html#r-wrap-sign) relies on
the compiled check for the exact height of starts through
$2^{32}$. It uses no enumeration of cycles and no upper
bound on their periods.

<details class="proof" markdown="1">
<summary>Why the additions cannot mask a wrap</summary>

Add $1/x$ over the distinct states of one lap to get $S$.
Let $O$ include only odd states. The next reciprocal doubles
on even steps. On odd steps it is at least $3/5$ of the old
one. The successors give the same sum in a different order,
so $S\ge2(S-O)+3O/5$ and $S\le7O/5$.

Mark an odd state if at least 20 of the next 32 inputs
are odd, including itself. There are 301,766,029 marked
low parts modulo $2^{32}$. The
[sum over possible high parts](results.html#r-wrap-reciprocal)
limits the marked weight to 1.83. On all other odd states
`Wrap.light` shows that the reciprocal 32 steps later
is at least $40/11$ times the current one. Rotate by 32
places to get
$$
                 O\le 1.83 + 11S/40 .
$$
Together the inequalities give $O<3$. This is where we
need distinct states. For several laps the sum would
accumulate the same payments several times.

An unwrapped odd step has $2W_{64}(x)/x=3+1/x$.
Taking natural logarithms, its excess over $\log 3$ is
at most $1/(3x)$. On every other step $2W_{64}(x)/x\le1$.
The product over the lap is $2^t$. Thus
$t\log2\le r\log3+O/3<r\log3+1$.
Since $e<30/11$ we get the required inequality.

</details>

The multiplier above refers to the **word of parities**.
The machine itself has returned to the starting value.
An expanding word can close on the machine by losing
multiples of the modulus.
-/

end Collatz.Wrap
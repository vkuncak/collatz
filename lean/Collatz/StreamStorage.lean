import Collatz.StreamSlots

/-!
# A lower bound without enumerating the states

Divide the number of surviving prefixes at each fall count
by the number of available tags. Round **up** within each
group before adding. We may discard the group for which every
continuation works. That costs at most one state.

For $k=64$ and $d=31$ the resulting sum is **5,687,369**.
Since $2^{22}=4,194,304$, even with 33 input bits to come,
any exact one-pass low-first machine must have at least
**23 bits** of storage. This concerns the decision through
step 64. The [counts](Chapter75.html) answer a different
question.

We charge for every bit of persistent information about the
input. We allow any encoding, any complexity of combinational
logic and even a different transition function at every step.
-/

namespace Collatz.Survival

open BandRecord

def bill (k s d e : Nat) :=
  let h := d-e
  let b := capacity s d h
  if 3^h<2^k then ((row d)[e]?.getD 0+b-1)/b else 0

def cost (k s d : Nat) : Nat → Nat
  | 0 => 0
  | e+1 => cost k s d e+bill k s d e

variable {k s d e H n : Nat} {code : Nat → Nat}

theorem bill_le (date : Date k H s) (l : d≤k) (two : 2≤d) (safe : Faithful k d code)
    (L : List Nat) (has : ∀ x, x ∈ pool d e → code x ∈ L) : bill k s d e≤L.length := by
  simp only [bill,row_spec]
  split
  · next h =>
    have pos : 0<capacity s d (d-e) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [Nat.div_le_iff_le_mul pos]
    have := pack date l two safe h L has
    omega
  · omega

theorem split_length (L : List Nat) (p : Nat → Bool) :
    (L.filter p).length+(L.filter fun u => !(p u)).length=L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem cost_le (date : Date k H s) (l : d≤k) (two : 2≤d) (safe : Faithful k d code)
    (L : List Nat) (has : ∀ e, e<n → 3^(d-e)<2^k → ∀ x, x ∈ pool d e → code x ∈ L) :
    cost k s d n≤L.length := by
  classical
  induction n generalizing L with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [cost]
    by_cases wait : 3^(d-n)<2^k
    · let p := fun u => decide (∃ x, x ∈ pool d n ∧ code x=u)
      rw [← split_length L p,Nat.add_comm (List.length _)]
      apply Nat.add_le_add
      · apply ih
        intro e j pending x hx
        refine List.mem_filter.mpr ⟨has _ (by omega) pending _ hx,?_⟩
        simp only [p,Bool.not_eq_true',decide_eq_false_iff_not]
        rintro ⟨y,r,eq⟩
        exact Nat.ne_of_lt j (recorded date l safe hx r pending eq.symm).1
      · apply bill_le date l two safe
        intro x hx
        exact List.mem_filter.mpr ⟨has _ (by omega) wait _ hx,decide_eq_true ⟨x,hx,rfl⟩⟩
    simp only [bill,ite_eq_right wait,Nat.add_zero]
    exact ih L (fun e j => has e (by omega))

theorem storage (date : Date k H s) (l : d≤k) (two : 2≤d) (safe : Faithful k d code)
    (bound : ∀ x, x<2^d → code x<n) : cost k s d (d+1)≤n := by
  simpa using cost_le (n:=d+1) date l two safe (List.range n)
    (fun _ _ _ _ hx => List.mem_range.mpr (bound _ (in_pool.mp hx).1))

theorem price64 : cost 64 64 31 32=5687369 := by decide +kernel

theorem storage64 (safe : Faithful 64 31 code) (bound : ∀ x, x<2^31 → code x<n) :
    5687369≤n := by
  have est := storage (lastBit_spec (k:=64) (by decide)) (d:=31) (by decide) (by decide) safe bound
  rwa [sixty_four.1,price64] at est

theorem bits64 (safe : Faithful 64 31 code) (bound : ∀ x, x<2^31 → code x<2^n) :
    23≤n := by
  have high := storage64 safe bound
  have lt : 2^22<2^n := Nat.lt_of_lt_of_le (by decide) high
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt

end Collatz.Survival

import Collatz.BitViews

/-!
# How the problem fits into 17 bits

Number binary positions from zero. Suppose the maximum
$H$ lies in
$$
                       2^b\le H<2^{b+12}.
$$
This is precisely the condition that position $b$
is among the leading 12 positions. Suppose bit $b$
never appears.

If we started below $2^b$, we would set the bit
on the first crossing, since a step at most doubles
its input (`Overflow.crossed`). If we are above it,
we cannot pass below it with the bit clear. Indeed,
a value at least $2^b$ with bit $b$ clear is at least
$2^{b+1}$, and its next value is at least half as large (`Digit.ZeroRun.high`).

So **all 14 values** would be at least $2^{b+1}$
and below $2^{b+12}$, missing bit $b$. For $b\ge5$,
discard $b-5$ low bits. What remains is always a
17-bit row $u$ satisfying
$$
       64\le u<131072,\qquad
       \lfloor u/32\rfloor\bmod 2=0 .
$$
The same small graph works for **every** $b\ge5$
(`Gap.topView`, `Gap.coarse`). For $b<5$
we can test the exact starts directly.
-/

namespace Collatz.Gap

open Digit

def topView : View := ⟨131072,fun u => 64≤u && u/32%2==0,id⟩

def between (b x : Nat) : Prop := 2^b≤x ∧ x<2^(b+12) ∧ bit b x=0

def absent (b n x : Nat) : Prop := ∀ i≤n, between b (walk i x)

def insideTop (b x : Nat) := decide (2^b≤x ∧ x<2^(b+12) ∧ bit b x=0)

def avoidsTop (b : Nat) : Nat → Nat → Bool
  | 0,x => insideTop b x
  | n+1,x => insideTop b x && avoidsTop b n (T x)

def lowBands : Bool :=
  (List.range 5).all fun b =>
    (List.range (2^(b+12))).all fun x => !avoidsTop b 13 x

def highBands : Bool :=
  let A := topView.table 13
  (List.range topView.size).all fun u => !look A u

def verifiedTop := lowBands && highBands

variable {b n x a : Nat}

theorem row_top (h : between (a+5) x) : topView.valid (row a x)=true := by
  have p := Nat.two_pow_pos a
  have e : 2^a*2^5 ≤ x ∧ x < 2^a*2^17 ∧ x/(2^a*2^5)%2=0 := by
    rw [← Nat.pow_add,← Nat.pow_add]
    exact h
  have l : 2^5≤row a x := (Nat.le_div_iff_mul_le p).mpr
    (by rw [Nat.mul_comm];exact e.1)
  have u : row a x < topView.size := (Nat.div_lt_iff_lt_mul p).mpr
    (by rw [Nat.mul_comm];exact e.2.1)
  have r : row a x/32%2=0 := by rw [row,Nat.div_div_eq_div_mul];exact e.2.2
  have v : 64≤row a x := by omega
  exact (Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true u,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true v,beq_iff_eq.mpr r⟩⟩

theorem coarse (h : absent (a+5) n x) : topView.reaches n (row a x)=true := by
  induction n generalizing x with
  | zero => exact row_top (h 0 (by omega))
  | succ n ih =>
    have v := ih (x:=T x) (fun i d => h (i+1) (by omega))
    apply View.extend (row_top (h 0 (by omega))) v
    by_cases z : x%2=0
    · exact .inl (half z)
    exact .inr (triple z)

theorem direct (h : absent b n x) : avoidsTop b n x=true := by
  induction n generalizing x with
  | zero => exact decide_eq_true (h 0 (by omega))
  | succ n ih =>
    rw [avoidsTop,ih (x:=T x) (fun i v => h (i+1) (by omega)),Bool.and_true]
    exact decide_eq_true (h 0 (by omega))

theorem stop_top (ok : verifiedTop=true) : ¬absent b 13 x := by
  intro h
  obtain ⟨s,g⟩ := (Bool.and_eq_true _ _).mp ok
  by_cases l : b<5
  · have e : between b x := h 0 (by omega)
    have a := List.all_eq_true.mp s b (List.mem_range.mpr l)
    have c := List.all_eq_true.mp a x (List.mem_range.mpr e.2.1)
    simp [direct h] at c
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Nat.add_comm 5] at h
  have p := coarse h
  have u : row a x<topView.size :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (View.valid_of p)).1
  have c := List.all_eq_true.mp g _ (List.mem_range.mpr u)
  simp [View.correct,p] at c

end Collatz.Gap

import Collatz.DigitSpan
import Collatz.DigitCharge
import Collatz.DigitDensity

/-!
# Chapter overview

Take any exact shortcut trajectory. Count, among
its first $t$ inputs, how often it is odd ($h$,
`oddCount`) and how often bit $b$ is set
($H_b$, `Digit.hits`). Both counts
include the start and omit the time-$t$ endpoint.
On exact inputs 7, 11, 17, 26 we have $h=3$ and
$H_3=2$, since the bit worth 8 is set at 11 and 26.

How much can $5h-3t$ grow while one specified
bit stays clear? We will see that the following two
questions have **the same answer** for every $b>0$.

* Is the score bounded above on those segments,
  uniformly over all positive starts and lengths?
* Does the unsigned program in
  [Chapter 1A](Chapter01A.html) stop for every
  $(b+1)$-bit input?

All the numbers in the first question are ordinary
positive integers and the iterations use the full
numerator. In the second question the numerator
wraps before division. We will also explain how
to allow interruptions and why at bit 31 the sharp
answer is 104. For bit 63 even the existence of
such a bound is open here.
-/

/-!
# The transfer works both ways

Fix nonnegative integers $m,\ell,B$. We compare
three inequalities.

1. On the lower-half unsigned machine, $mh\le\ell t+B$
   (`Digit.Cap`).
2. On exact paths with $H_b=0$, the same inequality
   (`Digit.Missing`).
3. On every positive exact path,
   $mh\le\ell t+B(H_b+1)$ (`Digit.ChargeBound`).

[Chapter 52](Chapter52.html) gives 1 to 3 by
restarting a comparison when the observed bit is
set. Taking $H_b=0$ gives 3 to 2. To go from 2
back to 1, prescribe the finite machine path in
the low bits of an exact integer as in
[Chapter 53](Chapter53.html). We get an entire class
of positive starts. All their input parities agree
with the machine and bit $b$ stays clear
(`Digit.copy_all`). Thus the three conditions are
equivalent for the **same** $B$ (`Digit.transfer_iff`,
`Digit.missing_iff`).
-/

namespace Collatz.Digit

def ChargeBound (b m l B : Nat) : Prop :=
  ∀ x > 0, ∀ t, m*oddCount t x ≤ l*t+B*(hits b T t x+1)

def Missing (b m l B : Nat) : Prop :=
  ∀ x > 0, ∀ t, hits b T t x=0 → m*oddCount t x ≤ l*t+B

variable {b m l B x r i t : Nat}

theorem quiet {x r t b : Nat} (s : r<2^b) (z : shadow (b+1) t r x) :
    ZeroRun b t x := by
  intro j k
  have u : orbit (Wrap.step (b+1)) j r < 2^b := by
    cases j with
    | zero => exact s
    | succ j => rw [orbit_succ];exact Wrap.lower
  rw [← z j k] at u
  have h := Nat.div_eq_of_lt u
  rw [Nat.pow_succ,Nat.mod_mul_right_div_self] at h
  exact h

theorem ZeroRun.absent (h : ZeroRun b t x) : hits b T t x=0 := by
  apply Nat.eq_zero_of_not_pos
  intro v
  obtain ⟨i,l,e⟩ := positive_hits.mp v
  exact Nat.zero_ne_one ((h _ (Nat.le_of_lt l)).symm.trans e)

theorem ZeroRun.shorter (h : ZeroRun b t x) (lim : i≤t) : ZeroRun b i x :=
  fun _ a => h _ (Nat.le_trans a lim)

theorem copy_all (s : r<2^b) (t k : Nat) :
    let y := seed b r t + 2^(b+1+t)*k
    ZeroRun b t y ∧ ∀ i ≤ t, oddCount i y=Wrap.odds (b+1) i r := by
  have w := realize (b:=b) (r:=r) (Nat.lt_of_lt_of_le s
    (Nat.pow_le_pow_right (by decide) (by omega))) t k
  exact ⟨quiet s w,fun _ a => shadow_count (fun _ d => w _ (Nat.le_trans d a))⟩

theorem Cap.bound (p : 0<b) (c : Cap b m l B) : ChargeBound b m l B := by
  intro x _ t
  rw [← exact_count]
  exact transfer p (exact_match b) c t x

theorem ChargeBound.missing (a : ChargeBound b m l B) : Missing b m l B := by
  intro x p t h
  simpa only [h,Nat.zero_add,Nat.mul_one] using a x p t

theorem Missing.cap (c : Missing b m l B) : Cap b m l B := by
  intro r s t
  have p : 0<seed b r t + 2^(b+1+t)*1 :=
    Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  obtain ⟨z,o⟩ := copy_all s t 1
  have h := c _ p t z.absent
  rwa [o t (Nat.le_refl _)] at h

theorem transfer_iff (p : 0<b) : Cap b m l B ↔ ChargeBound b m l B :=
  ⟨Cap.bound p,fun h => h.missing.cap⟩

theorem missing_iff (p : 0<b) : Missing b m l B ↔ ChargeBound b m l B :=
  ⟨fun h => h.cap.bound p,ChargeBound.missing⟩

end Collatz.Digit

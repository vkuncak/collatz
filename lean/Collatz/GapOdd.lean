import Collatz.GapWindow

/-!
# The graph that refuses to empty

For ten of the eleven gaps the table of possible
starts empties after at most 33 updates. With six
positions of separation there is a surprise. After
five updates, 20 rows remain. **No even step** from
any of them can lead to another of these 20 rows.
Thus any input with six more steps still in the
band must be odd (`Gap.forced`).

For any map agreeing with $T$ modulo $2^b$,
$n\le b+1$ successive odd inputs force
$2^n\mid x+1$ at the first input $x$
(`Gap.initial_ones`). This is because each odd
step multiplies the shifted value by $3/2$ up
to the available binary precision. With $b+1$
odd inputs we would have bit $b$ **set**.

So $b+6$ steps in the band are impossible, even
though our graph admits arbitrarily long walks.
The first $b+1$ inputs would all be odd
(`Gap.escape`).
-/

namespace Collatz.Gap

open Digit Wrap

variable {j a b x n i : Nat}

theorem Stays.tail (h : Stays a j n x) {k : Nat} (d : i+k≤n) :
    Stays a j k (orbit (program a j) i x) := by
  intro t s
  rw [← orbit_add]
  exact h _ (by omega)

theorem forced (ok : good=true) (h : Stays a 6 6 x) : x%2≠0 := by
  have start : live 6 (bound 6) (row a x)=true := path (fun k s => h k (by omega) :
    Stays a 6 5 x)
  have v := (restriction ok (by decide) (by decide) start).2
  intro p
  have q : High a 6 x := h 0 (by omega)
  rw [← even_row q.2.1 p] at v
  have l := path (x:=program a 6 x) (n:=5) (fun k e => h (k+1) (by omega))
  exact Bool.noConfusion (v.symm.trans l)

theorem initial_ones {f : Nat → Nat} (c : Matches b f) (lim : n≤b+1)
    (p : ∀ i<n, orbit f i x%2≠0) : 2^n ∣ x+1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have g := ih (x:=f x) (by omega) (fun i u => p (i+1) (by omega))
    have eq : f x%2^n=T x%2^n := by
      have d : 2^n ∣ 2^b := Nat.pow_dvd_pow 2 (by omega)
      have r : f x%2^b=T x%2^b := c x
      rw [← Nat.mod_mod_of_dvd (f x) d,r,Nat.mod_mod_of_dvd _ d]
    have q : 2^n∣T x+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,← eq,← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd g
    have w := Nat.mul_dvd_mul_left 2 q
    have v : x%2≠0 := p 0 (by omega)
    have e : 2*(T x+1)=3*(x+1) := by unfold T;split <;> omega
    rw [← Nat.pow_succ',e] at w
    exact (Nat.Coprime.pow_left _ (show Nat.Coprime 2 3 by decide)).dvd_of_dvd_mul_left w

theorem no_all_odd {f : Nat → Nat} (c : Matches b f) (z : bit b x=0)
    (p : ∀ i<b+1, orbit f i x%2≠0) : False := by
  have h := initial_ones c (Nat.le_refl _) p
  have u := erase z
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,u] at h
  have t := Nat.mod_lt x (Nat.two_pow_pos b)
  have e := Nat.two_pow_pos b
  rw [Nat.pow_succ, Nat.mod_eq_of_lt (show 1<2^b*2 by omega),
      Nat.mod_eq_of_lt (by omega)] at h
  omega

def delay (b j : Nat) := if j=6 then b+6 else bound j

theorem escape (ok : good=true) (gap : 0<j) (limit : j≤11) :
    ¬Stays a j (delay (a+3) j) x := by
  intro h
  by_cases s : j=6
  · subst j
    have v : High a 6 x := h 0 (by omega)
    apply no_all_odd (f:=program a 6) (machine_match (by omega)) v.2.2
    intro k l
    exact forced ok (h.tail (by rw [delay,ite_eq_left rfl];omega))
  rw [delay,ite_eq_right s] at h
  exact s (restriction ok gap limit (path h)).1

end Collatz.Gap

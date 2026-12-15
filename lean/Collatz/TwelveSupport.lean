import Collatz.TwelveTransfer

/-!
# At most two widths in twenty-five

A word of length $p$ with $h$ ones is expanding
when $3^h>2^p$. The width $b+1$ admits the word
(`Width.Lap`) when the machine returns after those
$p$ input parities. Expansion forces an overflow
on that lap.

**Theorem.** If an expanding word works at two
widths twelve apart, its full list of widths is
$$
           13,\ 26,\ 38,\ 51,\ 63,\ 76,\ \ldots
$$
(`Twelve.support`). Indeed, the upper machine must
omit the lower machine's top bit by `Width.compare`.
The seven-step result applies, and [Chapter 61](Chapter61.html)
has already classified that word. In particular
the smaller omitted bit must be a positive multiple
of 25 (`Twelve.pairs`).

Every two admissible widths are at least twelve
apart. Consecutive gaps of twelve are impossible,
so **at most two** widths in any 25 consecutive
ones admit an expanding word fixed in advance
(`Twelve.three`). The seven-step example attains
this for every block starting at width two or
higher. This says nothing about using different
words at different widths.
-/

namespace Collatz.Twelve

open Digit Wrap Overflow Width ResidueProduct

variable {B b c d p x : Nat} {u : Word}

theorem occurs : Lap b Width.seven ↔ 0<b ∧ special b := by
  by_cases a : 0<b
  · exact (accepted a).trans ⟨fun h => ⟨a,h⟩,And.right⟩
  have s : b=0 := by omega
  rw [s,works (by decide)]
  decide +kernel

theorem tighter (h : orbit (machine (b+12)) p x=x) (l : 0<p)
    (q : 0<Overflow.count (b+12) p x) (m : Five.missing b (b+12) p x) (d : Nat) :
    Lap d (parities (b+12+1) p x) ↔ 0<d ∧ special d := by
  obtain ⟨i,j,w⟩ := rigid h l q m
  have t := exchange (D:=d) h l (i:=i) (by decide : 0<7) j
  rwa [w,occurs] at t

theorem grows (g : scale u<mult u) (h : orbit (machine B) u.length x=x)
    (w : parities (B+1) u.length x=u) : 0<u.length ∧ 0<Overflow.count B u.length x := by
  have p : 0<u.length := by
    cases u with
    | nil => exact False.elim (Nat.lt_irrefl 1 g)
    | cons => simp
  refine ⟨p,Nat.pos_of_ne_zero fun e => ?_⟩
  have a := (no_loss p h e).1
  rw [odds,w] at a
  exact Nat.lt_asymm a g

theorem support (g : scale u<mult u) (f : Lap b u) (r : Lap (b+12) u) (d : Nat) :
    Lap d u ↔ 0<d ∧ special d := by
  obtain ⟨x,h,w⟩ := r
  obtain ⟨l,q⟩ := grows g h w
  have m := (Width.compare (by omega : b≤b+12) l h).mp (by rwa [w])
  have e := tighter h l q m d
  rwa [w] at e

theorem pairs : Pair b ↔ 0<b ∧ b%25=0 := by
  constructor
  · rintro ⟨x,p,l,h,q,m⟩
    have e := (tighter h l q m b).mp ((Width.compare (by omega : b≤b+12) l h).mpr m)
    have f := (tighter h l q m (b+12)).mp ⟨x,by rwa [letters],by rw [letters]⟩
    unfold special at *
    omega
  rintro ⟨l,s⟩
  have e : Lap b Width.seven := occurs.mpr ⟨l,.inl s⟩
  have f : Lap (b+12) Width.seven := occurs.mpr ⟨by omega,.inr (by omega)⟩
  obtain ⟨x,h,w⟩ := f
  obtain ⟨p,q⟩ := grows (by decide : scale Width.seven<mult Width.seven) h w
  exact ⟨x,_,p,h,q,(Width.compare (by omega : b≤b+12) p h).mp (by rwa [w])⟩

theorem three (g : scale u<mult u) (a : b<c) (l : c<d)
    (f : Lap b u) (r : Lap c u) (s : Lap d u) : b+25≤d := by
  have k := spacing a g f r
  have z := spacing l g r s
  by_cases t : c=b+12
  · subst c
    have m := (support g f r _).mp f
    have n := (support g f r _).mp r
    have o := (support g f r _).mp s
    unfold special at *
    omega
  omega

end Collatz.Twelve

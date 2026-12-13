import Collatz.DeleteEight

/-!
# Removing positive multiples of four from index induction

Enlarge the omitted set to all positive multiples of four. For each such $k$,
either $F(k)<k$ or some $j$ with $4\nmid j$ satisfies $j\le24k+19$ and
$F(j)=F(k)$ (`DeleteFour.replace_index`). We remove more indices at the cost
of a larger bound for the replacement.

In the original coordinates, one case begins with $x=4u$ for odd $u$. After
the two halvings, the block $1000$ can be followed by many repeats of $10$.
Each repeat maps its input $v$ to $(3v+1)/4$, strictly smaller for $v>1$. This
handles a variable number of repeats in one argument.
-/

namespace Collatz.DeleteFour

private def Goal (x z : Nat) : Prop :=
  z < x ∨ ∃ y, InS y ∧ y%4 ≠ 0 ∧ y ≤ 24*x+53 ∧ landing y = z

private theorem even {n v : Nat} (e : n = 2*v) : T n = v := by simp [e,T]

private theorem odd {n v : Nat} (e : 3*n+1 = 2*v) : T n = v := by
  unfold T
  split <;> omega

private theorem move {n v x : Nat} (e : T n = v) (hn : 1 < n) (s : n%27 ≠ 20)
    (h : Goal x (entry v)) : Goal x (entry n) := by
  rwa [entry_step hn s,e]

private theorem back {m n x : Nat} (e : T m = n) (hm : 1 < m) (s : m%27 ≠ 20)
    (h : Goal x (entry m)) : Goal x (entry n) := by
  rwa [entry_step hm s,e] at h

private theorem endAt {m n x : Nat} (e : T m = n) (s : m%27 = 20) (r : m%4 ≠ 0)
    (bound : m ≤ 24*x+53) : Goal x (entry n) :=
  .inr ⟨m,s,r,bound,congrArg entry e⟩

private theorem down {n x : Nat} (h : InS n) (le : n < x) : Goal x (entry n) :=
  .inl (by rw [entry_inS h]; exact le)

-- 000 with O.
private theorem v000 (u m : Nat) (bound : 568+648*m ≤ u) :
    Goal (4*u) (entry (568+648*m)) := by
  apply move (v := 284+324*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 142+162*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 71+81*m) (even (by omega)) (by omega) (by omega)
  apply endAt (m := 47+54*m) (odd (by omega)) (by omega) (by omega)
  omega

-- 001 with EEEEEEOE.
private theorem v001 (u m : Nat) (bound : 244+648*m ≤ u) :
    Goal (4*u) (entry (244+648*m)) := by
  apply move (v := 122+324*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 61+162*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 92+243*m) (odd (by omega)) (by omega) (by omega)
  apply back (m := 184+486*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 368+972*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 736+1944*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 1472+3888*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 2944+7776*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 5888+15552*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 3925+10368*m) (odd (by omega)) (by omega) (by omega)
  apply endAt (m := 7850+20736*m) (even (by omega)) (by omega) (by omega)
  omega

-- 0100 with OE.
private theorem v0100 (u m : Nat) (bound : 730+1296*m ≤ u) :
    Goal (4*u) (entry (730+1296*m)) := by
  apply move (v := 365+648*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 548+972*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 274+486*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 137+243*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 91+162*m) (odd (by omega)) (by omega) (by omega)
  apply endAt (m := 182+324*m) (even (by omega)) (by omega) (by omega)
  omega

-- 0101 with D.
private theorem v0101 (u m : Nat) (bound : 82+1296*m ≤ u) :
    Goal (4*u) (entry (82+1296*m)) := by
  apply move (v := 41+648*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 62+972*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 31+486*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 47+729*m) (odd (by omega)) (by omega) (by omega)
  exact down (by unfold InS; omega) (by omega)

-- 011 with EEEEEEO.
private theorem v011 (u m : Nat) (bound : 406+648*m ≤ u) :
    Goal (4*u) (entry (406+648*m)) := by
  apply move (v := 203+324*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 305+486*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 458+729*m) (odd (by omega)) (by omega) (by omega)
  apply back (m := 916+1458*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 1832+2916*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 3664+5832*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 7328+11664*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 14656+23328*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 29312+46656*m) (even (by omega)) (by omega) (by omega)
  apply endAt (m := 19541+31104*m) (odd (by omega)) (by omega) (by omega)
  omega

-- 11 with EEEEOE.
private theorem v11 (u m : Nat) (bound : 163+324*m ≤ u) :
    Goal (4*u) (entry (163+324*m)) := by
  apply move (v := 245+486*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 368+729*m) (odd (by omega)) (by omega) (by omega)
  apply back (m := 736+1458*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 1472+2916*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 2944+5832*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 5888+11664*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 3925+7776*m) (odd (by omega)) (by omega) (by omega)
  apply endAt (m := 7850+15552*m) (even (by omega)) (by omega) (by omega)
  omega

-- 10 with R.
private theorem v10 (u m : Nat) (bound : 1+324*m ≤ u) (gt : 1 < 1+324*m)
    (ih : ∀ z, z < 1+324*m → z%81 = 1 → z ≤ u → Goal (4*u) (entry z)) :
    Goal (4*u) (entry (1+324*m)) := by
  apply move (v := 2+486*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 1+243*m) (even (by omega)) (by omega) (by omega)
  exact ih _ (by omega) (by omega) (by omega)

set_option maxHeartbeats 600000 in
private theorem loop (u v : Nat) (hv : v%81 = 1) (le : v ≤ u) (hu : 0 < u) :
    Goal (4*u) (entry v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases eq : v = 1
    · subst v
      left
      rw [show entry 1 = 1 by decide +kernel]
      omega
    have casesOnly : (∃ m, v = 568+648*m) ∨
        (∃ m, v = 244+648*m) ∨
        (∃ m, v = 730+1296*m) ∨
        (∃ m, v = 82+1296*m) ∨
        (∃ m, v = 406+648*m) ∨
        (∃ m, v = 163+324*m) ∨
        (∃ m, v = 1+324*m) := by
      let q := v/81
      have c : q%16 = 0 ∨
          q%16 = 1 ∨
          q%16 = 2 ∨
          q%16 = 3 ∨
          q%16 = 4 ∨
          q%16 = 5 ∨
          q%16 = 6 ∨
          q%16 = 7 ∨
          q%16 = 8 ∨
          q%16 = 9 ∨
          q%16 = 10 ∨
          q%16 = 11 ∨
          q%16 = 12 ∨
          q%16 = 13 ∨
          q%16 = 14 ∨
          q%16 = 15 := by omega
      unfold q at c
      rcases c with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
      · right; right; right; right; right; right; exact ⟨v/324,by omega⟩
      · right; right; right; left; exact ⟨v/1296,by omega⟩
      · right; right; right; right; right; left; exact ⟨v/324,by omega⟩
      · right; left; exact ⟨v/648,by omega⟩
      · right; right; right; right; right; right; exact ⟨v/324,by omega⟩
      · right; right; right; right; left; exact ⟨v/648,by omega⟩
      · right; right; right; right; right; left; exact ⟨v/324,by omega⟩
      · left; exact ⟨v/648,by omega⟩
      · right; right; right; right; right; right; exact ⟨v/324,by omega⟩
      · right; right; left; exact ⟨v/1296,by omega⟩
      · right; right; right; right; right; left; exact ⟨v/324,by omega⟩
      · right; left; exact ⟨v/648,by omega⟩
      · right; right; right; right; right; right; exact ⟨v/324,by omega⟩
      · right; right; right; right; left; exact ⟨v/648,by omega⟩
      · right; right; right; right; right; left; exact ⟨v/324,by omega⟩
      · left; exact ⟨v/648,by omega⟩
    rcases casesOnly with ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩
    · subst v
      exact v000 u m le
    · subst v
      exact v001 u m le
    · subst v
      exact v0100 u m le
    · subst v
      exact v0101 u m le
    · subst v
      exact v011 u m le
    · subst v
      exact v11 u m le
    · subst v
      exact v10 u m le (by omega) ih

-- 11 with EEEEEEO.
private theorem u11 (m : Nat) :
    Goal (4*(59+108*m)) (entry (59+108*m)) := by
  apply move (v := 89+162*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 134+243*m) (odd (by omega)) (by omega) (by omega)
  apply back (m := 268+486*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 536+972*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 1072+1944*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 2144+3888*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 4288+7776*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 8576+15552*m) (even (by omega)) (by omega) (by omega)
  apply endAt (m := 5717+10368*m) (odd (by omega)) (by omega) (by omega)
  omega

-- 101 with D.
private theorem u101 (m : Nat) :
    Goal (4*(113+216*m)) (entry (113+216*m)) := by
  apply move (v := 170+324*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 85+162*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 128+243*m) (odd (by omega)) (by omega) (by omega)
  exact down (by unfold InS; omega) (by omega)

-- 1001 with EEEEOE.
private theorem u1001 (m : Nat) :
    Goal (4*(221+432*m)) (entry (221+432*m)) := by
  apply move (v := 332+648*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 166+324*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 83+162*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 125+243*m) (odd (by omega)) (by omega) (by omega)
  apply back (m := 250+486*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 500+972*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 1000+1944*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 2000+3888*m) (even (by omega)) (by omega) (by omega)
  apply back (m := 1333+2592*m) (odd (by omega)) (by omega) (by omega)
  apply endAt (m := 2666+5184*m) (even (by omega)) (by omega) (by omega)
  omega

-- 1000 with R.
private theorem u1000 (m : Nat) :
    Goal (4*(5+432*m)) (entry (5+432*m)) := by
  apply move (v := 8+648*m) (odd (by omega)) (by omega) (by omega)
  apply move (v := 4+324*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 2+162*m) (even (by omega)) (by omega) (by omega)
  apply move (v := 1+81*m) (even (by omega)) (by omega) (by omega)
  exact loop _ _ (by omega) (by omega) (by omega)

set_option maxHeartbeats 600000 in
private theorem first (u : Nat) (hu : u%27 = 5) (h : u%2 = 1) :
    Goal (4*u) (entry u) := by
  have casesOnly : (∃ m, u = 59+108*m) ∨
      (∃ m, u = 113+216*m) ∨
      (∃ m, u = 221+432*m) ∨
      (∃ m, u = 5+432*m) := by
    let q := u/27
    have c : q%16 = 0 ∨
        q%16 = 1 ∨
        q%16 = 2 ∨
        q%16 = 3 ∨
        q%16 = 4 ∨
        q%16 = 5 ∨
        q%16 = 6 ∨
        q%16 = 7 ∨
        q%16 = 8 ∨
        q%16 = 9 ∨
        q%16 = 10 ∨
        q%16 = 11 ∨
        q%16 = 12 ∨
        q%16 = 13 ∨
        q%16 = 14 ∨
        q%16 = 15 := by omega
    unfold q at c
    rcases c with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
    · right; right; right; exact ⟨u/432,by omega⟩
    · omega
    · left; exact ⟨u/108,by omega⟩
    · omega
    · right; left; exact ⟨u/216,by omega⟩
    · omega
    · left; exact ⟨u/108,by omega⟩
    · omega
    · right; right; left; exact ⟨u/432,by omega⟩
    · omega
    · left; exact ⟨u/108,by omega⟩
    · omega
    · right; left; exact ⟨u/216,by omega⟩
    · omega
    · left; exact ⟨u/108,by omega⟩
    · omega
  rcases casesOnly with ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩
  · subst u
    exact u11 m
  · subst u
    exact u101 m
  · subst u
    exact u1001 m
  · subst u
    exact u1000 m


private theorem two {x : Nat} (hs : InS x) (h : x%8 = 4) : Goal x (landing x) := by
  unfold InS at hs
  let u := x/4
  have hu : u%27 = 5 := by unfold u; omega
  have f : T x = 2*u := even (by unfold u; omega)
  rw [← entry_T,f]
  have e : x = 4*u := by unfold u; omega
  apply move (v := u) (even rfl) (by omega) (by omega)
  rw [e]
  exact first u hu (by omega)

/-- Every multiple of four in the section descends or has a bounded
same-landing representative outside all multiples of four. -/
theorem replace {x : Nat} (hs : InS x) (d : x%4 = 0) :
    landing x < x ∨ ∃ y, InS y ∧ y%4 ≠ 0 ∧ y ≤ 24*x+53 ∧ landing y = landing x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%8 = 4
    · exact two hs h
    have prior (y : Nat) (lt : y < x) (sy : InS y) (e : landing y = landing x) :
        Goal x (landing x) := by
      by_cases dy : y%4 = 0
      · rcases ih y lt sy dy with down | ⟨z,sz,nz,le,eq⟩
        · exact .inl (by omega)
        · exact .inr ⟨z,sz,nz,by omega,eq.trans e⟩
      · exact .inr ⟨y,sy,dy,by omega,e⟩
    by_cases four : x%16 = 0
    · obtain ⟨y,_,lt,sy,eq|eq⟩ := FourHalves.first hs four
      · exact .inl (eq.symm ▸ lt)
      · exact prior y lt sy eq.symm
    obtain ⟨y,sy,_,cost,r|lt,eq⟩ := DeleteEight.replace_strong hs (by omega)
    · exact .inr ⟨y,sy,r,by omega,eq⟩
    · exact prior y lt sy eq

theorem replace_index {k : Nat} (h : k%4 = 0) (pos : 0 < k) :
    indexStep k < k ∨ ∃ j, j%4 ≠ 0 ∧ j ≤ 24*k+19 ∧ indexStep j = indexStep k := by
  rcases replace (point_mem k) (by unfold point; omega) with lt | ⟨y,sy,r,cost,eq⟩
  · left
    have stop := (gap_spec (x := point k) (by unfold point; omega)).2.2.1
    change Stop (landing (point k)) at stop
    have hp : point k = 27*k+20 := rfl
    unfold Stop InS at stop
    unfold indexStep
    omega
  · right
    refine ⟨y/27,?_,?_,?_⟩
    · unfold InS at sy
      omega
    · unfold point at cost
      unfold InS at sy
      omega
    · unfold indexStep
      rw [point_index sy,eq]

end Collatz.DeleteFour

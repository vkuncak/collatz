import Collatz.TwelveMask

/-!
# Which positions can accompany a gap of twelve?

For any fixed list containing $b$ and $b+12$ we
now have a complete test for unbounded exact gains.
Every position must be positive and congruent to
0 or 12 modulo 25, and this suffices
(`Twelve.at_twelve`). In particular the pair
alone works exactly for $b=25,50,75,\ldots$
(`Twelve.pair_exact`).

We may prescribe any finite upper position and
get all the indicated omissions at once, with
every other bit below that limit actually seen
(`Twelve.every_limit`). The starting value can vary.
No single exact trajectory has been shown to
grow forever.

**Unsigned consequence.** On a 64-bit machine lap
with an overflow, include the always clear bit 63
among the missing positions. A gap of twelve would
force a return of the seven-step word at width 64,
which is impossible. Thus the gaps are at least
thirteen (`Twelve.sixty_four`). Any omitted usable
bit is between 16 and 50 (`Twelve.margin`).
-/

namespace Collatz.Twelve

open Digit Wrap Overflow Width ResidueProduct

variable {a b c d B x p t : Nat} {S : Nat → Prop}

theorem interval (top : S B) (g : Gains B S)
    (l : a<b) (r : b<c) (e : c≤B) (f : S a) (h : S b) (k : S c) : a+25≤c := by
  obtain ⟨u,_,v,z⟩ := (criterion top e k).mp g
  exact three v l r (z a (by omega) f) (z b (by omega) h) (z c e k)

theorem at_twelve (top : S B) (e : b+12≤B) (f : S b) (h : S (b+12)) :
    Gains B S ↔ ∀ d≤B, S d → 0<d ∧ special d := by
  constructor
  · intro g d l k
    obtain ⟨u,_,v,z⟩ := (criterion top e h).mp g
    exact (support v (z b (by omega) f) (z _ e h) d).mp (z d l k)
  intro r
  apply (criterion top e h).mpr
  refine ⟨Width.seven,Nat.le_trans (by decide : Width.seven.length≤2^3)
    (Nat.pow_le_pow_right (by decide) (by omega)),by decide,?_⟩
  exact fun d l k => occurs.mpr (r d l k)

theorem pair_exact : Gap.LargeGain b 12 ↔ 0<b ∧ b%25=0 := by
  let S (d : Nat) := d=b ∨ d=b+12
  have t := at_twelve (S:=S) (B:=b+12) (b:=b) (.inr rfl) (Nat.le_refl _) (.inl rfl) (.inr rfl)
  constructor
  · intro h
    have g : Gains (b+12) S := by
      intro K
      obtain ⟨x,s,k,a,r,v⟩ := h K
      exact ⟨x,s,k,v,fun d _ y => y.elim (fun w => w.symm ▸ a) (fun w => w.symm ▸ r)⟩
    have f := t.mp g b (by omega) (.inl rfl)
    have m := t.mp g (b+12) (by omega) (.inr rfl)
    unfold special at *
    omega
  rintro ⟨l,a⟩ K
  have g : Gains (b+12) S := t.mpr (by
    intro d _ h
    unfold S at h
    unfold special
    omega)
  obtain ⟨x,p,k,v,f⟩ := g K
  exact ⟨x,p,k,f b (by omega) (.inl rfl),f (b+12) (by omega) (.inr rfl),v⟩

theorem every_limit (B K : Nat) :
    ∃ x>0, ∃ t, K*x<walk t x ∧ ∀ b≤B, ZeroRun b t x ↔ 0<b ∧ special b := by
  let D := 25*(B+1)
  have z : 0<D ∧ special D := ⟨by unfold D;omega,.inl (by unfold D;omega)⟩
  have v : Common D (fun d => 0<d ∧ special d) Width.seven :=
    ⟨by decide,fun _ _ m => occurs.mpr m⟩
  obtain ⟨x,s,t,q,h⟩ := realize z v K
  exact ⟨x,s,t,q,fun b l => (h b (by unfold D;omega)).trans occurs⟩

theorem two_in_each (l : 0<a) :
    ∃ b c, a≤b ∧ b<c ∧ c<a+25 ∧ 0<b ∧ special b ∧ special c := by
  unfold special
  by_cases h : a%25=0
  · exact ⟨a,a+12,by omega⟩
  by_cases k : a%25≤12
  · exact ⟨25*(a/25)+12,25*(a/25)+25,by omega⟩
  exact ⟨25*(a/25)+25,25*(a/25)+37,by omega⟩

theorem sixty_four (l : 0<p) (h : orbit (step 64) p x=x) (q : 0<Overflow.count 63 p x)
    (m : Five.missing b 63 p x) (n : Five.missing c 63 p x)
    (u : b<c) (v : c≤63) : b+13≤c := by
  have s : b+12≤c := by
    rcases Nat.eq_or_lt_of_le v with rfl|k
    · exact Five.far l h q m u
    exact Five.apart l h q m n u k
  apply Nat.le_of_not_gt
  intro no
  have e : c=b+12 := by omega
  subst c
  rcases Nat.eq_or_lt_of_le v with eq|k
  · rw [show b=51 by omega] at m
    exact (by decide : ¬(0<51 ∧ 51%25=0)) (pairs.mp ⟨x,p,l,h,q,m⟩)
  obtain ⟨r,g⟩ := Five.projects_wrap h l k n q
  have t : Five.missing b (b+12) p (x%2^(b+12+1)) := by
    intro i j
    rw [Five.projected h l k n,Gap.bit_mod (by omega)]
    exact m i j
  have a : Lap 63 (parities (b+12+1) p (x%2^(b+12+1))) := by
    rw [show parities (b+12+1) p (x%2^(b+12+1))=parities 64 p x
      from Five.same_word h l k n p 0]
    exact ⟨x,by rwa [letters],by rw [letters]⟩
  exact Width.boundary.2.1 (occurs.mpr ((tighter r l g t 63).mp a))

theorem margin (l : 0<p) (h : orbit (step 64) p x=x) (q : 0<Overflow.count 63 p x)
    (m : Five.missing b 63 p x) (u : b<63) : 16≤b ∧ b≤50 := by
  have r : Five.missing 63 63 p x :=
    (Width.compare (Nat.le_refl _) l h).mp ⟨x,by rwa [letters],by rw [letters]⟩
  have := sixty_four l h q m r u (Nat.le_refl _)
  exact ⟨(Five.middle l h q m u).1,by omega⟩

end Collatz.Twelve

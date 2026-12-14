import Collatz.ReturnFactor

/-!
# Keeping the same threshold at later returns

Our example uses two jumps. What if we decide in advance that the
meeting must occur at jump $j$, for some large $j$? The word
$(110)^j1$ has the right number of visits. To see how to realize it,
look at a single block $110$ (`Spread.triple_block`).

The input $x$ must be 3 modulo 8, and its output $z$ satisfies
$$
   8z=9x+5,\qquad 8(z+5)=9(x+5).
$$
The shift comes from the negative cycle $-5\to-7\to-10\to-5$
in [Stérin and Woods, arXiv Example 47](related-work.html#ref-sterinwoods2020).
The positive path follows the same parity choices for a finite time.
Each block uses three factors of two from $x+5$. Keep one more
factor of two for the last rise. It suffices that
$2^{3j+1}$ divide $x+5$. This explains why the seven-bit condition
for two returns was $x\equiv-5$.

To count visits, start the first block at 20 modulo 27. The residues
after the steps are $17,26,13$. Every later block starts at 13 or
22, and goes through $20,17,22$. The final rise also gives 20. Thus
the $j-1$ later blocks and the final rise make $j$ visits in all
(`Spread.repeat_block`).
-/

namespace Collatz.Spread

open VisitPieces WordGrowth

theorem triple_block {x l : Nat} (bits : 2^(3+l) ∣ x+5) :
    x%2=1 ∧ T x%2=1 ∧ T (T x)%2=0 ∧
    8*(walk 3 x+5)=9*(x+5) ∧ 2^l ∣ walk 3 x+5 := by
  obtain ⟨k,h⟩ := bits
  rw [Nat.pow_add,Nat.mul_assoc] at h
  have a : x%2=1 := by omega
  have b : 2*T x=3*x+1 := by rw [T,ite_eq_right (by omega)]; omega
  have c : 2*T (T x)=3*T x+1 := by rw [T,ite_eq_right (by omega)]; omega
  have d : 2*T (T (T x))=T (T x) := by rw [T,ite_eq_left (by omega)]; omega
  change _ ∧ _ ∧ _ ∧ 8*(T (T (T x))+5)=_ ∧ 2^l ∣ T (T (T x))+5
  refine ⟨a,by omega,by omega,by omega,9*k,?_⟩
  rw [Nat.mul_left_comm]
  omega

theorem repeat_block {x j : Nat} (bits : 2^(3*j+1) ∣ x+5) :
    let t := 3*j+1
    (∀ i, i<t → (walk i x%2=0 ↔ i%3=2)) ∧ oddCount t x=2*j+1 ∧
    (x%27=13 ∨ x%27=22 → arrivals t x=j+1 ∧ InS (walk t x)) ∧
    (InS x → 0<j → arrivals t x=j ∧ InS (walk t x)) := by
  dsimp only
  induction j generalizing x with
  | zero =>
    have a : x%2=1 := by omega
    have b : 2*T x=3*x+1 := by rw [T,ite_eq_right (by omega)]; omega
    refine ⟨?_,?_,?_,by omega⟩
    · intro i l
      have e : i=0 := by omega
      rw [e]; change x%2=0 ↔ _
      omega
    · change x%2+0=1
      omega
    · intro c
      have eq : T x%27=20 := by omega
      exact ⟨by change arriving x+0=1; rw [arriving,ite_eq_left eq],eq⟩
  | succ j ih =>
    rw [show 3*(j+1)+1=3+(3*j+1) by omega] at bits ⊢
    obtain ⟨a,b,c,eq,more⟩ := triple_block bits
    obtain ⟨word,oc,rest,_⟩ := ih more
    have f : oddCount 3 x=2 := by
      change x%2+(T x%2+(T (T x)%2+0))=2
      omega
    have step1 : 2*T x=3*x+1 := by rw [T,ite_eq_right (by omega)]; omega
    have step2 : 2*T (T x)=3*T x+1 := by rw [T,ite_eq_right (by omega)]; omega
    have endpt : walk (3+(3*j+1)) x=walk (3*j+1) (walk 3 x) := orbit_add _ _ _ _
    refine ⟨?_,by rw [oddCount_add,f,oc]; omega,?_,?_⟩
    · intro i l
      by_cases low : i<3
      · have cases : i=0 ∨ i=1 ∨ i=2 := by omega
        rcases cases with rfl|rfl|rfl
        · change x%2=0 ↔ _; omega
        · change T x%2=0 ↔ _; omega
        · change T (T x)%2=0 ↔ _; omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤i by omega)
      rw [show walk (3+i) x=walk i (walk 3 x) from orbit_add _ _ _ _,word i (by omega)]
      omega
    · intro mem
      obtain ⟨n,last⟩ := rest (.inr (by omega))
      have count : arrivals 3 x=1 := by
        change arriving x+(arriving (T x)+(arriving (T (T x))+0))=1
        have e : T x%27=20 := by omega
        have g : T (T x)%27≠20 := by omega
        have h : T (T (T x))%27≠20 := by change walk 3 x%27≠20; omega
        unfold arriving
        rw [ite_eq_left e,ite_eq_right g,ite_eq_right h]
      rw [arrivals_add,count,n,endpt]
      exact ⟨by omega,last⟩
    · intro mem _
      unfold InS at mem
      obtain ⟨n,last⟩ := rest (.inl (by omega))
      have count : arrivals 3 x=0 := by
        change arriving x+(arriving (T x)+(arriving (T (T x))+0))=0
        have e : T x%27≠20 := by omega
        have g : T (T x)%27≠20 := by omega
        have h : T (T (T x))%27≠20 := by change walk 3 x%27≠20; omega
        unfold arriving
        rw [ite_eq_right e,ite_eq_right g,ite_eq_right h]
      rw [arrivals_add,count,n,endpt]
      exact ⟨by omega,last⟩

theorem reference_chain {x j : Nat} (many : 2≤j) (sec : InS x) (bits : 2^(3*j+1) ∣ x+5) :
    let t := 3*j+1
    Spaced t x ∧ block t x=3 ∧ early (t-3) (walk 3 x) ∧
      oddCount t x=2*j+1 ∧ arrivals t x=j ∧ InS (walk t x) := by
  obtain ⟨word,oc,_,meet⟩ := repeat_block bits
  intro t
  refine ⟨?_,?_,?_,oc,meet sec (by omega)⟩
  · intro i l e
    have := (word i l).mp e
    refine ⟨by omega,?_⟩
    intro k ik h f
    have := (word k h).mp f
    omega
  · unfold block t
    rw [ite_eq_left ⟨by omega,(word 2 (by omega)).mpr rfl⟩]
  · unfold early t
    have p : 2^(3+(3*j+1-3)) ∣ x+5 := by rwa [Nat.add_sub_of_le (by omega : 3≤3*j+1)]
    have y := (triple_block p).2.2.2.2
    have a : 8 ∣ walk 3 x+5 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3≤3*j+1-3)) y
    apply Nat.pos_of_ne_zero
    intro e
    have b : 8 ∣ walk 3 x+1 := Nat.dvd_trans
      (Nat.pow_dvd_pow 2 (by omega : 3≤3*j+1-3-1)) ((no_falls _ _).mp e)
    omega

/-!
## Paying for the bits

We do not have to solve a new problem at every return. In the
factor equation $32x+35=3^rw$, the quantity $32(x+5)$ equals
$3^rw+125$. Keep the same $b=125$ as before. Only the number of
bits changes, from 12 to $3j+6$ (`Spread.solve_chain`). The result
(`Spread.chained`) gives two integer paths for each $j\ge2$ and
$r\ge3$. They meet at their $j$th return. One path uses $r$
more rises and five more falls.
-/

theorem solve_chain {r t w : Nat} (hr : 3≤r) (ht : 3≤t)
    (sec : 2^r*w%27=21) (bits : 2^(5+t) ∣ 3^r*w+125) :
    ∃ x y, 32*x+35=3^r*w ∧ y+1=2^r*w ∧ InS x ∧ InS y ∧ 2^t ∣ x+5 := by
  obtain ⟨k,eq⟩ := bits
  rw [Nat.pow_add,Nat.mul_assoc] at eq
  have div : 27 ∣ 3^r*w := Nat.dvd_trans (Nat.pow_dvd_pow 3 hr) (Nat.dvd_mul_right _ _)
  have a : 8 ∣ 2^t*k := Nat.dvd_trans (Nat.pow_dvd_pow 2 ht) (Nat.dvd_mul_right _ _)
  refine ⟨2^t*k-5,2^r*w-1,by omega,by omega,?_,?_,k,by omega⟩ <;> unfold InS <;> omega

/-- Sharpness for simultaneous choices of the visitor count and rise surplus. -/
theorem chained (j r n : Nat) (many : 2≤j) (hr : 3≤r) :
    let t := 3*j+1
    let w := returnFactor r (5+t) 125 n
    ∃ x y, 32*x+35=3^r*w ∧ y+1=2^r*w ∧
      Spaced t x ∧ VisitPair x t y (t+(r+5)) ∧
      oddCount t x=2*j+1 ∧ oddCount (t+(r+5)) y=2*j+1+r ∧
      landingTime x j=t ∧ landingTime y j=t+(r+5) ∧
      orbit landing j x=orbit landing j y ∧ InS (orbit landing j x) := by
  intro t w
  obtain ⟨_,_,sec,bits⟩ := return_factor r (5+t) 125 n
  obtain ⟨x,y,ex,ey,s,a,d⟩ := solve_chain hr (by unfold t; omega) sec bits
  obtain ⟨p,bl,ea,oc,count,last⟩ := reference_chain many s d
  have eq : 3^r*(y+1)=2^r*(32*x+35) := by rw [ey,ex,Nat.mul_left_comm]
  obtain ⟨v,h⟩ := make_five p s a eq bl ea
  obtain ⟨xt,yt,xw,yw⟩ := v.landing_times count last
  exact ⟨x,y,ex,ey,p,v,oc,h.trans (congrArg (·+r) oc),xt,yt,
    xw.trans yw.symm,by rw [xw]; exact last⟩

end Collatz.Spread

import Collatz.ThirdReturn

/-!
# The second sharp threshold

Fix a landing number $j$, a delay $d$ in shortcut steps and a
rational target $R=a/b\ge1$. We ask for arbitrarily large starts
$x,y$ in $S$, with $(x+1)/(y+1)>R$. Keep the usual spacing condition
on the walk from $x$ through its $j$-th landing. The smaller start
$y$ must make the same $j$-th landing in exactly $d$ more steps.

| Additional condition | Exact test | First delay when $R=1$ |
| --- | --- | --- |
| None (`Spread.all_returns_iff`) | $j\ge2$ and $(3/2)^d>243 R$ | 14 |
| Second landings differ (`Spread.later_returns_iff`) | $j\ge3$ and $(3/2)^d>2187 R$ | 19 |

Two extra compulsory falls reduce the available ratio by a factor
of **nine**. The proof of sharpness chooses $r=d-7$ extra rises.
In the construction the shifted starts satisfy
$$
 128\bigl(b(x+1)-a(y+1)\bigr)=(b3^r-128a2^r)w-39b.
$$
The test makes the coefficient of $w$ a positive integer. Take
$w>39b$ and large enough to clear the input cutoff $N$.

At $j=3$ the second row says exactly when a **first** agreement
at jump three is possible. For $j>3$ the same examples already
agree at jump three. Prescribing the first agreement at a later
jump poses a different problem.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces

theorem later_returns_iff {a b : Nat} (ab : b≤a) (j d N : Nat) :
    (∃ x y, InS x ∧ InS y ∧ N<y ∧ a*(y+1)<b*(x+1) ∧
      Spaced (landingTime x j) x ∧ landingTime y j=landingTime x j+d ∧
      orbit landing 2 x≠orbit landing 2 y ∧
      orbit landing j x=orbit landing j y ∧ InS (orbit landing j x)) ↔
    3≤j ∧ 2^d*(2187*a)<3^d*b := by
  constructor
  · rintro ⟨x,y,s,h,_,beats,p,delay,apart,meet,sec⟩
    have v := VisitPair.of_landings s h meet sec
    rw [delay] at v
    have less : y<x := Nat.lt_of_not_ge fun bad =>
      (Nat.not_le_of_gt beats) (Nat.mul_le_mul ab (by omega))
    have many : 3≤j := by
      have := two_needed s h p meet less
      exact Nat.lt_of_le_of_ne this (fun e => apart (e.symm ▸ meet))
    exact ⟨many,compare_ratio (by decide) (v.later_ratio p less many apart) beats⟩
  · rintro ⟨many,test⟩
    have min := later_floor ab test
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 7≤d by omega)
    rw [Nat.add_comm] at e
    subst d
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le many
    let n := N+39*b+1
    let w := returnFactor (r+6) (19+3*k) 146673 n
    obtain ⟨x,y,ex,ey,s,h,apart,tx,ty,common,time,p,sec⟩ := third_family r k n (by omega)
    obtain ⟨meet,delay⟩ := shared_tail (d:=r+7) common (by omega) k
    have bound : 27*2^(19+3*k)*n<w := (return_factor _ _ _ n).1
    have low : n≤27*2^(19+3*k)*n :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    have huge : w≤2^r*w := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have large : N+39*b<w := by unfold n at low bound; omega
    change y+1=2^r*w at ey
    change 128*x+167=3^r*w at ex
    exact ⟨x,y,s,h,by omega,gain_of_error (c:=128) (e:=39) (by omega) ey
      (by omega) ((fall_shift _ 7 _ _).mp test),by rw [time]; exact p,
      delay,Nat.ne_of_lt apart,meet,sec⟩

/-!
## Reading the test on the integer map

At a positive number of jumps, a spaced path from $27i+20$ ends
strictly higher than it started. Its index is positive. Thus equality
with a second index really does mean equality of landing values, even
though index zero can stand for either 1 or 20.
-/

theorem Spaced.index_meeting {i k j u : Nat}
    (p : Spaced (landingTime (point i) j) (point i)) (pos : 0<u) (le : u≤j) :
    orbit indexStep u i=orbit indexStep u k ↔
      orbit landing u (point i)=orbit landing u (point k) := by
  have high : 0<orbit indexStep u i := by
    rw [index_orbit,landing_sample]
    have len : landingTime (point i) u ≤ landingTime (point i) j := by
      rcases Nat.eq_or_lt_of_le le with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_of_lt (landingTime_strict _ h)
    have := p.above (Nat.lt_of_lt_of_le pos (landingTime_ge _ _)) len
    have sec := p.mark (point_mem _) le
    rw [landing_sample,InS] at sec
    unfold point at *
    omega
  constructor
  · intro eq
    exact (positive_index high rfl).trans (positive_index high eq.symm).symm
  · intro eq
    rw [index_orbit,index_orbit,eq]

theorem later_indices_iff {a b : Nat} (ab : b≤a) (j d N : Nat) :
    (∃ i k, N<k ∧ a*(9*k+7)<b*(9*i+7) ∧
      Spaced (landingTime (point i) j) (point i) ∧
      landingTime (point k) j=landingTime (point i) j+d ∧
      orbit indexStep 2 i≠orbit indexStep 2 k ∧ orbit indexStep j i=orbit indexStep j k) ↔
    3≤j ∧ 2^d*(2187*a)<3^d*b := by
  constructor
  · rintro ⟨i,k,l,h,p,delay,apart,meet⟩
    have many := ((all_indices_iff ab j d N).mp ⟨i,k,l,h,p,delay,meet⟩).1
    have eq := (p.index_meeting (by omega : 0<j) (Nat.le_refl _)).mp meet
    exact (later_returns_iff ab j d (point N)).mp
      ⟨point i,point k,point_mem _,point_mem _,by unfold point; omega,
       (point_ratio _ _ _ _).mpr h,p,delay,fun e => apart ((p.index_meeting (by decide) many).mpr e),
       eq,p.mark (point_mem _) (Nat.le_refl _)⟩
  · intro test
    obtain ⟨x,y,s,h,l,beats,p,delay,apart,meet,_⟩ := (later_returns_iff ab j d (point N)).mpr test
    have px := point_index s
    have py := point_index h
    have good : Spaced (landingTime (point (x/27)) j) (point (x/27)) := by rwa [px]
    have many := test.1
    refine ⟨x/27,y/27,?_,?_,good,?_,?_,?_⟩
    · unfold point at py l
      omega
    · apply (point_ratio _ _ _ _).mp; rwa [px,py]
    · rwa [px,py]
    · intro e
      have bad := (good.index_meeting (by decide) (by omega)).mp e
      rw [px,py] at bad
      exact apart bad
    · rw [index_orbit,index_orbit,px,py,meet]

/-- The exact delay threshold for a smaller start. -/
theorem later_time_iff (j d N : Nat) :
    (∃ x y, InS x ∧ InS y ∧ N<y ∧ y<x ∧
      Spaced (landingTime x j) x ∧ landingTime y j=landingTime x j+d ∧
      orbit landing 2 x≠orbit landing 2 y ∧
      orbit landing j x=orbit landing j y ∧ InS (orbit landing j x)) ↔ 3≤j ∧ 19≤d := by
  have test : 2^d*(2187*1)<3^d*1 ↔ 19≤d :=
    ⟨later_floor (Nat.le_refl _),fun h => extend_ratio h (by decide)⟩
  have eq := later_returns_iff (Nat.le_refl 1) j d N
  rw [test] at eq
  simpa only [Nat.one_mul,Nat.add_lt_add_iff_right] using eq

end Collatz.Spread

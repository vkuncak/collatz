import Collatz.LaterGap

/-!
# First agreement at jump three

We will attain the new bound using the first exceptional row.
Require
$$
        128x+167=3^rw,\qquad y+1=2^rw.
$$
The rival's first $r$ steps are rises ending at $128x+166$.
We can therefore compare just **two fixed words**, of lengths
12 and 19, for every surplus $r$. To arrange these words take
$x=108263+27\cdot2^{12}m$. Increasing $m$ by one preserves
each word and all its residues modulo 27 (`walk_lift_section`).

| Start | Word after any initial climb | Times of visits within this word |
| --- | --- | --- |
| $x$ | $1110\,1110\,1101$ | $5,9,12$ |
| $128x+166$ | $0110011010101001100$ | $2,9,19$ |

Both words have nine rises. At the second visit the values are
different, while at the third both are $520256+27\cdot3^9m$.
The explicit computations below give that comparison for all $m$.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces

theorem third_words (m : Nat) :
    let x := 108263+110592*m
    let z := 128*x+166
    InS x ∧ Spaced 8 x ∧ arrivals 8 x=1 ∧ walk 8 x=308299+314928*m ∧
    arrivals 9 x=2 ∧ InS (walk 9 x) ∧ arrivals 9 z=2 ∧ InS (walk 9 z) ∧
      walk 9 x<walk 9 z ∧ arrivals 12 x=3 ∧ arrivals 19 z=3 ∧
      walk 19 z=walk 12 x ∧ InS (walk 12 x) := by
  intro x z
  have lx : x=108263+2^12*(27*m) := by unfold x; omega
  have lz : z=13857830+2^19*(27*m) := by unfold z x; omega
  have base : Spaced 8 108263 := by
    have f : ∀ i : Fin 8, walk i.val 108263%2=0 → i.val=3 ∨ i.val=7 := by decide
    intro i l e
    have a : i=3 ∨ i=7 := f ⟨i,l⟩ e
    refine ⟨by omega,?_⟩
    intro j ij h g
    have b : j=3 ∨ j=7 := f ⟨j,h⟩ g
    omega
  have sx : Spaced 8 x := by
    rw [show x=108263+2^8*(432*m) by unfold x; omega]
    exact base.lift _
  have lifts (u v b n : Nat) (e : u=v+2^b*(27*m)) (h : n≤b) :
      arrivals n u=arrivals n v := by
    rw [e,show 2^b*(27*m)=2^n*(27*(2^(b-n)*m)) by
      rw [Nat.mul_left_comm 27,← Nat.mul_assoc (2^n),← Nat.pow_add,Nat.add_sub_of_le h],arrivals_lift]
  have small : arrivals 8 108263=1 ∧ arrivals 9 108263=2 ∧ arrivals 12 108263=3 ∧
      arrivals 9 13857830=2 ∧ arrivals 19 13857830=3 := by decide +kernel
  obtain ⟨h8,h9,h12,g9,g19⟩ := small
  refine ⟨by unfold InS x; omega,sx,?_⟩
  rw [lifts _ _ _ 8 lx (by decide), lifts _ _ _ 9 lx (by decide),
    lifts _ _ _ 12 lx (by decide),lifts _ _ _ 9 lz (by decide),
    lifts _ _ _ 19 lz (by decide),h8,h9,h12,g9,g19]
  have a : walk 8 108263=308299 ∧ oddCount 8 108263=6 ∧
      walk 9 108263=462449 ∧ oddCount 9 108263=7 ∧
      walk 9 13857830=6577058 ∧ oddCount 9 13857830=5 ∧
      walk 12 108263=520256 ∧ oddCount 12 108263=9 ∧
      walk 19 13857830=520256 ∧ oddCount 19 13857830=9 := by decide +kernel
  obtain ⟨v8,c8,v9,c9,u9,b9,v12,c12,u19,b19⟩ := a
  rw [lx,lz,walk_lift_section _ 12 _ 8 (by decide),walk_lift_section _ 12 _ 9 (by decide),
    walk_lift_section _ 19 _ 9 (by decide),walk_lift_section _ 12 _ 12 (by decide),
    walk_lift_section _ 19 _ 19 (by decide),v8,c8,v9,c9,u9,b9,v12,c12,u19,b19]
  unfold InS
  omega

/-!
## Generating the starts and continuing the path

To get $j=3+k$ visits we want $k$ additional copies of the
block $110$. After eight steps the reference is at $v$ with
$v\equiv13\pmod{27}$. Its remaining word should be
$(110)^{k+1}1$. By `Spread.repeat_block` this needs just
$2^{3k+4}\mid v+5$.

We can force *both* the initial words and their continuation
by choosing the same factor $w$ as before, with new parameters.
Indeed $256v=729x+817$, so
$$
  2^{15}(v+5)=3^{r+6}w+146673.
$$
Require the right side to be divisible by $2^{19+3k}$.
Together with $27\mid 3^r w$, its first 19 bits force
$x=108263+110592m$. We need $2^r w\equiv21\pmod{27}$
for the other start. Multiplication by $2^6$ fixes 21 modulo 27
and is invertible there, so we can pass $r+6$ as the exponent
to `Spread.returnFactor` in both congruences.
-/

theorem solve_third {r w k : Nat} (hr : 3≤r)
    (sec : 2^(r+6)*w%27=21) (bits : 2^(19+3*k) ∣ 3^(r+6)*w+146673) :
    ∃ m y, 128*(108263+110592*m)+167=3^r*w ∧ y+1=2^r*w ∧ InS y ∧
      2^(3*(k+1)+1) ∣ (308299+314928*m)+5 := by
  have div : 27 ∣ 3^r*w := Nat.dvd_trans (Nat.pow_dvd_pow 3 hr) (Nat.dvd_mul_right _ _)
  rw [Nat.pow_add,Nat.mul_comm (2^r),Nat.mul_assoc] at sec
  rw [Nat.pow_add (3:Nat),Nat.mul_comm (3^r),Nat.mul_assoc] at bits
  have low : 2^19 ∣ 3^6*(3^r*w)+146673 := Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : 19≤19+3*k)) bits
  let m := 3^r*w/14155776
  have eq : 128*(108263+110592*m)+167=3^r*w := by unfold m; omega
  refine ⟨m,2^r*w-1,eq,by omega,by unfold InS; omega,?_⟩
  have factor : 3^6*(3^r*w)+146673=2^15*((308299+314928*m)+5) := by omega
  rw [factor,show 19+3*k=15+(3*(k+1)+1) by omega,Nat.pow_add] at bits
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2^15) bits

theorem Spaced.join {x a b : Nat} (p : Spaced a x) (q : Spaced b (walk a x)) :
    Spaced (a+b) x := by
  intro i l f
  by_cases small : i<a
  · obtain ⟨first,rest⟩ := p i small f
    refine ⟨first,?_⟩
    intro j ij h g
    by_cases low : j<a
    · exact rest j ij low g
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a≤j by omega)
    rw [walk,orbit_add] at g
    have := (q n (by omega) g).1
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
  rw [walk,orbit_add] at f
  obtain ⟨first,rest⟩ := q n (by omega) f
  refine ⟨by omega,?_⟩
  intro j ij h g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a≤j by omega)
  rw [walk,orbit_add] at g
  have := rest k (by omega) (by omega) g
  omega

/-- A common landing keeps both its equality and its time difference
at every later landing. -/
theorem shared_tail {x y i d : Nat} (meet : orbit landing i x=orbit landing i y)
    (delay : landingTime y i=landingTime x i+d) (k : Nat) :
    orbit landing (i+k) x=orbit landing (i+k) y ∧
      landingTime y (i+k)=landingTime x (i+k)+d := by
  rw [orbit_add,orbit_add,landingTime_add,landingTime_add,meet,delay]
  exact ⟨rfl,by omega⟩

theorem third_family (r k n : Nat) (hr : 3≤r) :
    let w := returnFactor (r+6) (19+3*k) 146673 n
    ∃ x y, 128*x+167=3^r*w ∧ y+1=2^r*w ∧ InS x ∧ InS y ∧
      orbit landing 2 x<orbit landing 2 y ∧
      landingTime x 3=12 ∧ landingTime y 3=r+19 ∧
      orbit landing 3 x=orbit landing 3 y ∧
      landingTime x (3+k)=12+3*k ∧ Spaced (12+3*k) x ∧ InS (orbit landing (3+k) x) := by
  intro w
  obtain ⟨_,_,sec,bits⟩ := return_factor (r+6) (19+3*k) 146673 n
  obtain ⟨m,y,ex,ey,mem,shape⟩ := solve_third hr sec bits
  let x := 108263+110592*m
  obtain ⟨s,p,c8,v8,c9,s9,d9,b9,apart,c12,d19,ep,last⟩ := third_words m
  have dvd : 2^r ∣ y+1 := ⟨w,ey⟩
  have h : oddCount r y=r := by
    have := (no_falls r y).mpr dvd
    have := split_count r y
    omega
  have visits := (run_visits (.inl (show y%27=20 from mem)) h).1
  have start : walk r y=128*x+166 := by
    have eq := (PeakTail.climb dvd).2
    rw [ey,Nat.mul_left_comm,← ex] at eq
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
    unfold x
    omega
  have vy (i : Nat) : arrivals (r+i) y=arrivals i (128*x+166) := by
    rw [arrivals_add,visits,start,Nat.zero_add]
  have ty (i : Nat) : walk (r+i) y=walk i (128*x+166) := by
    rw [walk,orbit_add]; exact congrArg (walk i) start
  have v : VisitPair x 12 y (r+19) :=
    ⟨s,mem,(ty 19).trans ep,(vy 19).trans (d19.trans c12.symm)⟩
  obtain ⟨xt,yt,xw,yw⟩ := v.landing_times c12 last
  have px : 0<x := by unfold x; omega
  have py : 0<y := by unfold InS at mem; omega
  have x2 := (time_exact px s9).2
  have y2 := (time_exact (t:=r+9) py (by rw [ty]; exact b9)).2
  rw [c9] at x2
  rw [vy,d9,ty] at y2
  refine ⟨x,y,ex,ey,s,mem,by rw [x2,y2]; exact apart,xt,yt,xw.trans yw.symm,?_⟩
  have mem8 : walk 8 x%27=13 := by rw [v8]; omega
  have more : 2^(3*(k+1)+1) ∣ walk 8 x+5 := by rw [v8]; exact shape
  obtain ⟨word,_,rest,_⟩ := repeat_block more
  obtain ⟨count,fin⟩ := rest (.inl mem8)
  have len : 12+3*k=8+(3*(k+1)+1) := by omega
  have done : InS (walk (12+3*k) x) := by rw [len,walk,orbit_add]; exact fin
  have hits : arrivals (12+3*k) x=3+k := by rw [len,arrivals_add,c8,count]; omega
  obtain ⟨time,arr⟩ := time_exact px done
  rw [hits] at time arr
  refine ⟨time,?_,by rw [arr]; exact done⟩
  rw [len]
  apply p.join
  intro i h e
  have := (word i h).mp e
  refine ⟨by omega,?_⟩
  intro j ij l f
  have := (word j l).mp f
  omega

end Collatz.Spread

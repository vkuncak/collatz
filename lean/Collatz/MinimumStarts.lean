import Collatz.LaterRatio
import Collatz.LapArrivals

/-!
# What the meetings exclude

Suppose every positive start through $B$ reaches 1. We state this
hypothesis explicitly (`Spread.CheckedThrough`). Which larger starts
are covered by the comparisons in this chapter?

* A trajectory that meets a convergent one also converges. This
  rules out a least failure whenever a smaller source exists. When
  the smaller source is in $S$, it also rules out a least failure
  **among members of the section**.
* A periodic orbit may have a smaller source **outside** the orbit.
  Its least value need not be the least failure. The time differences
  in this chapter are therefore no lower bounds on the period.

Every $y=27k+20$ has the four-step source $m=16k+11$
(`Arrivals.to_point`). Since $16y=27m+23$, a nonconverging
section point satisfies $16y\ge27B+50$. Apply this to the smaller
member of a pair with five extra falls. The earlier equality forces
$2^r(32x+35)=3^r(y+1)$ with $r\ge9$. It follows that
$$
     2^{18}x\ge 3^{12}B+1012358.
$$
With [Barina’s published verification](related-work.html#ref-barina2025)
and the power of two itself, we may put $B=2^{71}$. This gives
$x\ge531441\cdot2^{53}+4>2^{72}$ **for these starts**. Numbers
between the two powers of two without the specified comparison
remain outside this argument.
-/

namespace Collatz.Spread

open WordGrowth VisitPieces

def CheckedThrough (B : Nat) : Prop :=
  ∀ n, 0<n → n≤B → Reaches T n 1

theorem section_floor {B y : Nat} (base : CheckedThrough B) (s : InS y)
    (fails : ¬ Reaches T y 1) : 27*B+50≤16*y := by
  obtain ⟨k,rfl⟩ : ∃ k, point k=y := ⟨_,point_index s⟩
  have high : B<16*k+11 := by
    apply Nat.lt_of_not_ge
    intro low
    have h := reaches_one_after (base _ (by omega) low) 4
    rw [Arrivals.to_point] at h
    exact fails h
  unfold point
  omega

theorem VisitPair.five_floor {x t y u B : Nat} (v : VisitPair x t y u)
    (p : Spaced t x) (small : y<x) (five : falls u y=falls t x+5)
    (base : CheckedThrough B) (fails : ¬ Reaches T x 1) :
    531441*B+1012358≤262144*x := by
  have floor := section_floor base v.right (fun good =>
    fails (reaches_one_of_merger v.endpoint.symm good))
  have extra := (smaller_gap p v small).1
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (show oddCount t x≤oddCount u y by omega)
  have a := split_count t x
  have b := split_count u y
  have eq : 3^r*(y+1)=2^r*(32*x+35) := by
    rcases surplus_gap p v (by omega) h with c|c
    · exact c.2.1
    omega
  have low : 3^9*(y+1)≤2^9*(32*x+35) := by
    apply Nat.le_of_not_gt
    intro bad
    exact (Nat.ne_of_gt (extend_ratio (by omega : 9≤r) bad)) eq
  omega

theorem five_floor_71 {x t y u : Nat} (v : VisitPair x t y u)
    (p : Spaced t x) (small : y<x) (five : falls u y=falls t x+5)
    (base : CheckedThrough (2^71)) (fails : ¬ Reaches T x 1) :
    531441*2^53+4≤x ∧ 2^72<x := by
  have := v.five_floor p small five base fails
  omega

/-!
## A shorter reason in the seven-fall case

For different second landings at seven extra falls, the comparison
forces $2^r(128x+167)=3^r(y+1)$. But
$128(x+7)=(128x+167)+729$. Hence $x+7$ is divisible by $243$,
and the shortest branch in Chapter 2 already supplies
$$
     216k+209 \ \xrightarrow{101}\ 243k+236=x.
$$
This is why the new first-meeting theorem adds no exclusion for
a least section failure in this case. The three-step predecessor
visits $x$ itself. The other comparison goes forward from $x$ and
meets it only at a later landing.
-/

theorem VisitPair.seven_predecessor {x j y r : Nat}
    (v : VisitPair x (landingTime x j) y (landingTime x j+(r+7)))
    (p : Spaced (landingTime x j) x) (less : y<x) (many : 3≤j)
    (apart : orbit landing 2 x≠orbit landing 2 y)
    (h : oddCount (landingTime x j+(r+7)) y=oddCount (landingTime x j) x+r) :
    ∃ z, InS z ∧ z<x ∧ gap z=3 ∧ landing z=x ∧ 9*z+7=8*x := by
  have extra := (smaller_gap p v less).1
  have eq := (v.seven_or_less p less many apart h (Nat.le_refl _)).2.1
  have div : 243 ∣ 2^r*(128*x+167) := by
    rw [eq]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 5≤r by omega)) (Nat.dvd_mul_right _ _)
  have cop : Nat.Coprime 243 (2^r) := Nat.Coprime.pow_right _ (by decide)
  have low := cop.dvd_of_dvd_mul_left div
  have add : 243 ∣ 128*(x+7) := by omega
  have root := (show Nat.Coprime 243 128 by decide).dvd_of_dvd_mul_left add
  obtain ⟨k,hx⟩ : ∃ k, x=243*k+236 := ⟨x/243,by omega⟩
  obtain ⟨short,land⟩ := short_branch (8*k+7)
  have mod : (8*k+7)%8=7 := by omega
  refine ⟨point (8*k+7),point_mem _,?_,short.mpr mod,?_,?_⟩
  · unfold point; omega
  · unfold point; rw [land mod]; omega
  · unfold point; omega

theorem seven_floor {x z B : Nat} (s : InS z) (eq : landing z=x) (size : 9*z+7=8*x)
    (base : CheckedThrough B) (fails : ¬ Reaches T x 1) :
    243*B+562≤128*x := by
  have bad : ¬ Reaches T z 1 := by
    intro good
    have := reaches_one_after good (gap z)
    change Reaches T (landing z) 1 at this
    rw [eq] at this
    exact fails this
  have := section_floor base s bad
  omega

/-!
## An explicit progression crossing the verified interval

Lift the pair that attained the fourteen-step delay. The larger
word has five rises and the smaller word has fourteen. To match
the endpoint increments, include $3^9$ in the first stride.
Increasing both inputs by the resulting strides preserves both
section residues. At the smaller input $y$ there is a further
saving, since we may start four steps earlier at $(16y-23)/27$.

For any $n<2^{46}$ that four-step source is
$21505819+2^{25}n<2^{71}$. Consequently the published input covers
every member of
$$
       43598459+68024448n,\qquad 0\le n<2^{46}.
$$
For example $n=2^{46}-1$ gives a start above $2^{72}$. This is
an arithmetic progression with gaps. It does not extend the
verified initial interval.
-/

theorem extended_pair (n : Nat) :
    walk 7 (43598459+68024448*n)=walk 25 (21505819+2^25*n) := by
  obtain ⟨_,v,_,_,hx,hy⟩ := lower_start
  have a : walk 4 (21505819+2^25*n)=36291071+56623104*n := by
    have e : 21505819+2^25*n=16*(1344113+2^21*n)+11 := by omega
    rw [e,Arrivals.to_point]
    unfold point
    omega
  rw [show 25=4+21 by decide,show walk (4+21) (21505819+2^25*n)=
    walk 21 (walk 4 (21505819+2^25*n)) from orbit_add _ _ _ _,a,
    show 43598459+68024448*n=43598459+2^7*(531441*n) by omega,
    show 36291071+56623104*n=36291071+2^21*(27*n) by omega,
    (walk_lift _ _ _).1,(walk_lift _ _ _).1,hx,hy,v.endpoint]
  omega

theorem progression_71 (base : CheckedThrough (2^71)) {n : Nat} (low : n<2^46) :
    Reaches T (43598459+68024448*n) 1 :=
  reaches_one_of_merger (extended_pair n) (base _ (by omega) (by omega))

theorem beyond_72 (base : CheckedThrough (2^71)) :
    let x := 43598459+68024448*(2^46-1)
    2^72<x ∧ Reaches T x 1 :=
  ⟨by decide,progression_71 base (by decide)⟩

end Collatz.Spread

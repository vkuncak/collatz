import Collatz.CleanReturn
import Collatz.Lift
import Collatz.Peaks
import Collatz.FallLengths

/-!
# Two optimal steps can lose to a different pair

It need not. Call a chain greedy (`CleanReturn.Greedy`) here when each return
has just one fall and starts at the least source for its own endpoint.
Consider two returns with word $1101$ on each, two rises followed by a fall
and one rise. The upper line below can be reconstructed by choosing the
smallest predecessor twice, from right to left.

$$
\begin{aligned}
11475803&\longrightarrow19365419\longrightarrow32679146,\\
8491007&\longrightarrow275419298\longrightarrow32679146.
\end{aligned}
$$

The lower line starts smaller. A much larger middle value allows
a long initial climb. The next few proofs turn this example into
an infinite family. All arrows in the diagram denote genuine
first returns to $S$, with no skipped visits.

## First, a common endpoint

For $x=1883+6912t$ the two four-step words give the endpoint
$z=(729x+989)/256$. Set $q=24x+26$. The eleven-step word
`01010011100` from $q$ gives $(243q+1594)/2048=z$.
We check the base points and lift these three returns together,
preserving their first-return guards.
-/

namespace Collatz.CleanReturn

theorem fork (t : Nat) :
    let x := 1883+6912*t
    let y := 3179+11664*t
    let z := 5366+19683*t
    let q := 24*x+26
    Single x ∧ Single y ∧ landing x = y ∧ landing y = z ∧
      InS q ∧ landing q = z ∧ gap x = 4 ∧ gap y = 4 ∧ gap q = 11 := by
  have first := landing_lift (x := 1883) (by decide) (by decide +kernel) (16*t)
  have second := landing_lift (x := 3179) (by decide) (by decide +kernel) (27*t)
  have rival := landing_lift (x := 45218) (by decide) (by decide +kernel) (3*t)
  dsimp only at *
  rw [show gap 1883 = 4 by decide +kernel,show oddCount 4 1883 = 3 by decide +kernel,
      show landing 1883 = 3179 by decide +kernel,
      show 1883+2^4*(27*(16*t))=1883+6912*t by omega] at first
  rw [show gap 3179 = 4 by decide +kernel,show oddCount 4 3179 = 3 by decide +kernel,
      show landing 3179 = 5366 by decide +kernel,
      show 3179+2^4*(27*(27*t))=3179+11664*t by omega] at second
  rw [show gap 45218 = 11 by decide +kernel,show oddCount 11 45218 = 5 by decide +kernel,
      show landing 45218 = 5366 by decide +kernel,
      show 45218+2^11*(27*(3*t))=24*(1883+6912*t)+26 by omega] at rival
  unfold Single InS WordGrowth.falls
  rw [first.1,second.1]
  omega

/-!
## Turning the larger intermediate into a saving

Choose $a=12+6144j$ and set
$$
 32x+35=691\cdot3^a,\qquad p+1=2073\cdot 2^a.
$$
The first equation gives a start in the progression above. The
step in $a$ is a multiple of both 6 and the period of powers of
three modulo $8192$. This preserves the required residues.
The second start $p$ belongs to $S$. After $a$ rises and two
halvings it reaches exactly $q=24x+26$.
-/

/-- The number of rises in the competing first climb, chosen in a progression that
keeps the required residues fixed. -/
def run (j : Nat) := 12+6144*j

set_option exponentiation.threshold 6200 in
theorem scale (j : Nat) :
    ∃ t, 32*(1883+6912*t)+35 = 691*3^(run j) := by
  have step : 3^6144%8192 = 1 := by decide +kernel
  have cong : 3^(run j)%8192 = 3^12%8192 := by
    rw [run,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod _ j,step,Nat.one_pow]
  have dvd : 27 ∣ 3^run j := Nat.pow_dvd_pow 3 (by unfold run; omega : 3 ≤ run j)
  obtain ⟨b,hb⟩ := dvd
  refine ⟨(691*b-2233)/8192,?_⟩
  rw [hb] at cong ⊢
  omega

theorem via_burst {a x : Nat} (ha : 2 ≤ a) (six : 6 ∣ a)
    (eq : 32*x+35 = 691*3^a) :
    ∃ p, p+1 = 2073*2^a ∧ InS p ∧ landing p = 24*x+26 ∧ gap p = a+2 := by
  let p := 2073*2^a-1
  have cp : p+1 = 2073*2^a := by unfold p; have := Nat.two_pow_pos a; omega
  have md : 2^a%9=1 := by
    obtain ⟨b,rfl⟩ := six
    rw [Nat.pow_mul,Nat.pow_mod,show 2^6%9=1 from rfl,Nat.one_pow]
  have mem : InS p := by unfold InS; omega
  have h := landing_burst mem (a-2) 2073 (by decide)
    (by rw [Nat.sub_add_cancel ha,cp,Nat.mul_comm])
  rw [Nat.sub_add_cancel ha,show a-2+4 = a+2 by omega] at h
  refine ⟨p,cp,mem,?_,h.1⟩
  rw [h.2]
  change T (T (3^a*2073-1)) = _
  unfold T
  split <;> split <;> omega

/-!
## The gap between the two choices is unbounded

Increasing $j$ increases the run length by $6144$. For every
two extra rises the leading ratio $x/p$ gains a factor $9/4>2$.
The following integer bound saves a factor $2^{3072j}$ and holds
even at $j=0$. The comparison only needs a smaller rival, so the
proof makes no assumption about which rival is globally best.
-/

theorem improvement {j x p : Nat} (eq : 32*x+35 = 691*3^run j)
    (cp : p+1 = 2073*2^run j) :
    2^(3072*j)*(p+1) < x := by
  let d := 3072*j
  have ha : run j = 12+2*d := by unfold run d; omega
  have lower : 8^d ≤ 9^d := Nat.pow_le_pow_left (by decide) _
  have p8 := Nat.pow_pos (n := d) (by decide : 0 < 8)
  rw [ha,Nat.pow_add,Nat.pow_mul] at eq
  change 32*x+35 = 691*(3^12*9^d) at eq
  rw [cp,ha,Nat.pow_add 2 12,Nat.pow_mul 2 2 d]
  change 2^d*(2073*(2^12*4^d)) < x
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^d),← Nat.mul_pow]
  change 2073*(2^12*8^d) < x
  omega

theorem greedy_gap (j : Nat) :
    ∃ x y z p q, Least x y ∧ Least y z ∧ Single x ∧ Single y ∧
      InS p ∧ landing p = q ∧ InS q ∧ landing q = z ∧
      y < q ∧ 2^(3072*j)*(p+1) < x ∧
      gap x = 4 ∧ gap y = 4 ∧ gap p = run j+2 ∧ gap q = 11 ∧
      8192*z = 691*3^(run j+6)+6133 := by
  obtain ⟨t,eq⟩ := scale j
  obtain ⟨sx,sy,lx,ly,hq,lq,gx,gy,gq⟩ := fork t
  obtain ⟨p,cp,hp,lp,gp⟩ := via_burst (a:=run j)
    (by unfold run; omega) (by unfold run; omega) eq
  have x := single_least sx
  have y := single_least sy
  rw [lx] at x
  rw [ly] at y
  refine ⟨_,_,_,p,_,x,y,sx,sy,hp,lp,hq,lq,by omega,improvement eq cp,gx,gy,gp,gq,?_⟩
  rw [Nat.pow_add 3 (run j) 6]
  omega

/-!
## Preserving the gap for any fixed number of returns

We can prescribe the low bits of $z$ by changing $j$. Indeed
$8192z=691\cdot3^{a+6}+6133$. Apply the exponent digit lemma
from Chapter 5 and require the change in $a$ to be divisible by
three as well as $2048$. The free higher digits allow this extra
condition. To append $h$ more growing jumps, require $8^h$ to
divide $z+7$. By Chapter 2 these are all shortest returns.
Thus greedy inversion can be arbitrarily bad at **every** fixed
depth of at least two, even with one fall on every greedy jump.
-/

theorem select_end (C L b : Nat) :
    ∃ j, C ≤ j ∧ ∀ z, 8192*z = 691*3^(run j+6)+6133 → 2^L ∣ z+b := by
  obtain ⟨_,_,z,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := greedy_gap C
  have hit : 2^(10+3) ∣ 691*3^(run C+6)+(6133+8192*b) := ⟨z+b,by omega⟩
  obtain ⟨d,_,lift⟩ := WordGrowth.choose_digits (by decide) hit L
  let u := 2^L
  have unit : (u*u)%3 = 1 := by
    unfold u
    rw [← Nat.mul_pow,Nat.pow_mod,show 2*2%3=1 from rfl,Nat.one_pow]
  have three : 3 ∣ d+u*(u*(2*d)) := by
    rw [← Nat.mul_assoc,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,unit]
    omega
  obtain ⟨m,em⟩ := three
  have h := lift (u*(2*d))
  have shift : run C+6+2^(10+1)*d+2^(10+1+L)*(u*(2*d)) = run (C+m)+6 := by
    rw [Nat.pow_add 2 (10+1),Nat.mul_assoc]
    unfold run u at *
    omega
  rw [shift,Nat.pow_add 2 (10+3)] at h
  refine ⟨C+m,by omega,?_⟩
  intro y ey
  have dvs : 8192*2^L ∣ 8192*(y+b) := by
    rw [show 8192*(y+b)=691*3^(run (C+m)+6)+(6133+8192*b) by omega]
    exact h
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8192)).mp dvs

theorem shortest_single {x : Nat} (hx : InS x) (h : gap x = 3) : Single x := by
  have parity := (gap_three_iff hx).mp h
  have val := (landing_gap_three hx h).1
  refine ⟨hx,?_,?_⟩
  · unfold InS at *
    omega
  · rw [h,WordGrowth.falls]
    have e : T x % 2 = 0 := by unfold T; split <;> omega
    have o : T (T x) % 2 = 1 := by rw [T,ite_eq_left e]; unfold T; split <;> omega
    simp only [oddCount,e,o]
    omega

/-- Each of the first $h$ landings uses one fall and starts at the least possible
predecessor of its target. -/
def Greedy (x h : Nat) : Prop :=
  ∀ i, i < h → Single (orbit landing i x) ∧
    Least (orbit landing i x) (orbit landing (i+1) x)

theorem shortest_greedy {x h : Nat} (hx : InS x) (dv : 8^h ∣ x+7) :
    Greedy x h := by
  induction h generalizing x with
  | zero => intro i hi; omega
  | succ h ih =>
    rw [Nat.pow_succ'] at dv
    obtain ⟨d,hd⟩ := dv
    have three := (gap_three_iff hx).mpr (by rw [Nat.mul_assoc] at hd; omega)
    have single := shortest_single hx three
    have eq := (landing_gap_three hx three).2.1
    rw [hd,Nat.mul_assoc,Nat.mul_left_comm] at eq
    have next := ih single.2.1 ⟨9*d,by rw [Nat.mul_left_comm]; omega⟩
    rintro (_ | i) hi
    · exact ⟨single,single_least single⟩
    · exact next i (by omega)

theorem all_depths (h C : Nat) :
    ∃ x p, Greedy x (h+2) ∧ InS p ∧
      orbit landing (h+2) p = orbit landing (h+2) x ∧ 2^C*(p+1) < x := by
  obtain ⟨j,hj,select⟩ := select_end C (3*h) 7
  obtain ⟨x,y,z,p,q,mx,my,sx,sy,hp,lp,hq,lq,_,small,_,_,_,_,ez⟩ := greedy_gap j
  have tail := select z ez
  rw [Nat.pow_mul] at tail
  have follow := shortest_greedy my.2.1 tail
  refine ⟨x,p,?_,hp,?_,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : C ≤ 3072*j))) small⟩
  · rintro (_ | _ | i) hi
    · exact ⟨sx,single_least sx⟩
    · change Single (landing x) ∧ Least (landing x) (landing (landing x))
      rw [mx.2.2.1]
      exact ⟨sy,single_least sy⟩
    · change Single (orbit landing i (landing (landing x))) ∧
        Least (orbit landing i (landing (landing x))) (orbit landing (i+1) (landing (landing x)))
      rw [mx.2.2.1,my.2.2.1]
      exact follow i (by omega)
  · change orbit landing h (landing (landing p)) = orbit landing h (landing (landing x))
    rw [lp,lq,mx.2.2.1,my.2.2.1]

end Collatz.CleanReturn

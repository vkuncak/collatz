import Collatz.BinaryRoot

/-!
# Gaining height at many different starting lengths

To produce many large gains, let the positions of the falls vary. Begin with
$m$ rises. The rest of the word starts with a fall and $P-1$ rises
(`SharedPrefix.lead`), followed by any suffix of length $L$. Each such
continuation specifies a residue $R$ for the shifted input $T^m(x)+1$ modulo
$Q=2^{L+P}$ (`SharedPrefix.root`). The shared prefix forces every one of these
residues to be $-1$ modulo $B=2^P$.

Put $D=2^L$. For each $m$ multiply all the roots by $3^{-m}$
modulo $Q$. If a residue $z$ lies strictly between $2D$ and $4D$,
then $x=2^m z-1$ has $k=m+L+2$ bits, and the specified word is
realized at $x$. The endpoint is at time $k+P-2$.

We can see why a common prefix is useful in the counting argument.
Add a temporary shift $b=Dj+c$ with $0\le c<D$ and replace the
multiplier $a$ by $a+Dj$. Then
$$
  (a+Dj)R+b\equiv aR+c\pmod Q
$$
for **all** these roots. If the translated point is in $[3D,4D)$,
the unshifted product $aR$ is in the desired window. The companion
Mathlib project counts how often many products hit at once.
-/

namespace Collatz.SharedPrefix

open Coordinated WordGrowth

/-- The $P$-step common prefix for $P>0$, consisting of a fall followed by $P-1$ rises. -/
def lead (P : Nat) := false :: List.replicate (P-1) true

/-- The residue of the shifted start $x+1$ modulo $2^{|w|}$ required to realize the word $w$. -/
def root (w : List Bool) := binaryRoot (3^rises w) (correction w) w.length

theorem root_size (w : List Bool) :
    root w < 2^w.length ∧ 2^w.length ∣ 3^rises w*root w+correction w :=
  ⟨binaryRoot_lt _ _ _,binaryRoot_dvd (odd_three_pow _) _ _⟩

theorem leading {P : Nat} (p : 0 < P) :
    (lead P).length=P ∧ rises (lead P)=P-1 ∧ correction (lead P)=3^(P-1) := by
  have ones (n : Nat) : correction (List.replicate n true) = 0 ∧
      rises (List.replicate n true) = n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,correction,rises,ih,Nat.add_comm]
  simp [lead,rises,correction,ones,Nat.sub_add_cancel p]

theorem family {L P : Nat} (p : 0 < P) {w : List Bool} (len : w.length=L) :
    let R := root (lead P ++ w)
    R < 2^(L+P) ∧ 2^P ∣ R+1 ∧ R%2=1 := by
  let R := root (lead P ++ w)
  obtain ⟨lp,hp,cp⟩ := leading p
  obtain ⟨bound,dv⟩ := root_size (lead P ++ w)
  rw [List.length_append,lp,len,Nat.add_comm] at bound dv
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show P ≤ L+P by omega)) dv
  have eq : 3^rises (lead P ++ w)*R + correction (lead P ++ w) =
      3^rises (lead P ++ w)*(R+1) + 2^P*correction w := by
    rw [correction_append,lp,cp,rises_append,hp,Nat.pow_add]
    grind
  rw [show root (lead P ++ w)=R from rfl,eq] at d
  have cop : Nat.Coprime (2^P) (3^rises (lead P ++ w)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have common : 2^P ∣ R+1 := cop.dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr d)
  have odd := Nat.dvd_trans (Nat.pow_dvd_pow 2 p) common
  change 2 ∣ R+1 at odd
  exact ⟨bound,common,show R%2=1 by omega⟩

theorem unique_word {u v : List Bool} {x : Nat} (same : u.length = v.length)
    (a : matchesWord x u) (b : matchesWord x v) : u=v := by
  induction u generalizing v x with
  | nil => cases v <;> simp_all
  | cons i u ih =>
    cases v with
    | nil => simp at same
    | cons j v =>
      rw [matchesWord] at a b
      have t : i=j := by
        have h := a.1.symm.trans b.1
        cases i <;> cases j <;> simp_all
      have tail := ih (v:=v) (Nat.succ.inj same) a.2 b.2
      rw [t,tail]

theorem root_inj {P : Nat} (p : 0 < P) {u v : List Bool} (same : u.length=v.length)
    (hit : root (lead P ++ u) = root (lead P ++ v)) : u=v := by
  have ok (w : List Bool) : matchesWord (root (lead P ++ w)-1) (lead P ++ w) := by
    have h := (family p (w:=w) rfl).2.2
    apply (word_iff _ _).mpr
    rw [numerator,Nat.sub_add_cancel (by omega)]
    exact (root_size _).2
  have m := ok u
  rw [hit] at m
  have eq := unique_word (by simp [same] : (lead P ++ u).length=(lead P ++ v).length)
    m (ok v)
  exact List.append_cancel_left eq

/-!
## From a hit to an actual trajectory

The condition on $a$ is the inverse relation $3^m a=1$ modulo
the whole power of two. No further congruence or parity assumptions
on the input are needed.
-/

theorem transfer {H m z a : Nat} {w : List Bool} (len : w.length=H)
    (inv : (3^m*a)%2^H=1) (eq : z=a*root w%2^H) (pos : 0 < z) :
    let x := 2^m*z-1
    matchesWord (walk m x) w ∧ oddCount (m+H) x=m+rises w := by
  let x := 2^m*z-1
  have xp : x+1=2^m*z := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos m) pos)
  have mod : 3^m*z%2^H = root w%2^H := by
    rw [eq,Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod,inv,Nat.one_mul,Nat.mod_mod]
  have h := (root_size w).2
  rw [len] at h
  have dv : 2^w.length ∣ numerator (walk m x) w := by
    rw [len,numerator,odd_run_shift xp,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,
      Nat.mul_mod,mod,← Nat.mul_mod (3^rises w),← Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp h
  have count := word_count dv
  rw [len] at count
  exact ⟨(word_iff _ _).mpr dv,by rw [oddCount_add,initial_count xp,count]⟩

theorem size {L m z : Nat} (lo : 2*2^L < z) (hi : z < 4*2^L) :
    bits (m+L+2) (2^m*z-1) := by
  have p := Nat.two_pow_pos m
  have low := Nat.mul_lt_mul_of_pos_left lo p
  have high := Nat.mul_lt_mul_of_pos_left hi p
  rw [Nat.mul_left_comm,← Nat.pow_add] at low high
  rw [bits,show m+L+2-1=m+L+1 by omega,Nat.pow_add 2 (m+L) 2,Nat.pow_succ 2 (m+L)]
  omega

/-- A suffix with e falls produces a start with exactly e+1
falls at the target time. -/
theorem trajectory {L P m a z e : Nat} {w : List Bool} (p : 0 < P)
    (len : w.length=L) (count : rises w+e=L)
    (inv : (3^m*a)%2^(L+P)=1)
    (eq : z=a*root (lead P ++ w)%2^(L+P))
    (lo : 2*2^L<z) (hi : z<4*2^L) :
    let x := 2^m*z-1
    bits (m+L+2) x ∧ matchesWord (walk m x) (lead P ++ w) ∧
      falls (m+(L+P)) x = e+1 := by
  have full : (lead P ++ w).length=L+P := by
    rw [List.length_append,(leading p).1,len,Nat.add_comm]
  obtain ⟨ok,h⟩ := transfer full inv eq (by omega)
  rw [rises_append,(leading p).2.1] at h
  exact ⟨size lo hi,ok,by rw [falls,h]; omega⟩

/-!
## Why all the multipliers are different

The order of 3 modulo $2^H$ is $2^{H-2}$ once $H\ge3$.
The proof is another use of the single digit toggle from
`PowerLift.period`. This time we use the toggle to exclude
any shorter period, including one that might be odd.
-/

theorem returns (j : Nat) : 3^(2^(j+1)) % 2^(j+3) = 1 := by
  obtain ⟨u,_,h⟩ := PowerLift.period j
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

theorem order (j m : Nat) (eq : 3^m % 2^(j+3)=1) : 2^(j+1) ∣ m := by
  induction j with
  | zero =>
    by_cases e : 2 ∣ m
    · exact e
    have k : m=2*(m/2)+1 := by omega
    rw [k,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,show 3^2%2^(0+3)=1 by decide,
      Nat.one_pow] at eq
    contradiction
  | succ j ih =>
    have prev := congrArg (· % 2^(j+3)) eq
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)),
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at prev
    obtain ⟨n,rfl⟩ := ih prev
    by_cases h : 2 ∣ n
    · rw [Nat.pow_succ 2 (j+1)]
      exact Nat.mul_dvd_mul_left _ h
    have k : n=2*(n/2)+1 := by omega
    have form : 2^(j+1)*n=2^(j+1+1)*(n/2)+2^(j+1) := by
      rw [Nat.pow_succ 2 (j+1),Nat.mul_assoc,← Nat.mul_add_one,k.symm]
    rw [form,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,returns (j+1),
      Nat.one_pow,Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)),Nat.one_mul,Nat.mod_mod] at eq
    obtain ⟨u,odd,e⟩ := PowerLift.period j
    have t : u=2*(u/2)+1 := by omega
    let d := 2^(j+3)
    have val : 3^(2^(j+1)) = (1+d)+d*2*(u/2) := by
      rw [e]; change 1+d*u = _
      rw [Nat.mul_assoc d 2,show 2*(u/2)=u-1 by omega]
      have := Nat.mul_sub d u 1
      have := Nat.mul_le_mul_left d (show 1 ≤ u by omega)
      omega
    change 3^(2^(j+1))%2^(j+3+1)=1 at eq
    have low : 1 < d := Nat.one_lt_two_pow (by omega)
    rw [val,Nat.pow_succ 2 (j+3),Nat.add_mul_mod_self_left] at eq
    change (1+d)%(d*2)=1 at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega

/-- The inverse multiplier $3^{-m}$ modulo $2^H$ in the range where the stated period applies. -/
def slope (H m : Nat) :=
  let period := 2^(H-2)
  3^(period - m%period)%2^H

theorem slope_spec {H : Nat} (h : 3 ≤ H) (m : Nat) :
    slope H m < 2^H ∧ slope H m % 2 = 1 ∧ 3^m*slope H m % 2^H = 1 := by
  let p := 2^(H-2)
  have per : 3^p%2^H=1 := by
    have b := returns (H-3)
    rw [show H-3+1=H-2 by omega,Nat.sub_add_cancel h] at b
    exact b
  have rem := Nat.mod_lt m (show 0 < p from Nat.two_pow_pos _)
  have sum : m+(p-m%p)=p*(m/p+1) := by
    have := Nat.mod_add_div m p
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),?_,?_⟩
  · unfold slope
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2^H from Nat.pow_dvd_pow 2 (by omega : 1 ≤ H))]
    exact odd_three_pow _
  change 3^m*(3^(p-m%p)%2^H)%2^H=1
  rw [Nat.mul_mod_mod,← Nat.pow_add,sum,Nat.pow_mul,Nat.pow_mod,per,Nat.one_pow,
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

theorem slope_distinct {H C i j : Nat} (h : 3 ≤ H) (a : C ≤ i) (b : i < C+2^(H-2))
    (c : C ≤ j) (d : j < C+2^(H-2)) (eq : slope H i = slope H j) : i=j := by
  have lower {u v : Nat} (le : u ≤ v) (x : C ≤ u) (y : v < C+2^(H-2))
      (e : slope H u=slope H v) : u=v := by
    have z : 3^(v-u)%2^H=1 := by
      have f := (slope_spec h v).2.2
      have prod : 3^v*slope H v=3^(v-u)*(3^u*slope H u) := by
        rw [e,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]
      rwa [prod,Nat.mul_mod,(slope_spec h u).2.2,Nat.mul_one,Nat.mod_mod] at f
    have div := order (H-3) (v-u) (by rwa [Nat.sub_add_cancel h])
    rw [show H-3+1=H-2 by omega] at div
    by_cases t : u=v
    · exact t
    have := Nat.le_of_dvd (by omega : 0 < v-u) div
    omega
  rcases Nat.le_total i j with le|le
  · exact lower le a d eq
  exact (lower le c b eq.symm).symm

end Collatz.SharedPrefix

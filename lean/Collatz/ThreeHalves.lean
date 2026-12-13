import Collatz.ThreeSmall
import Collatz.Lift

/-!
# Necessary conditions after three initial halvings

Suppose the least member of $S$ that fails to reach 1 has the
form $8u$ with $u$ odd. This means that the trajectory starts with
exactly three halvings. Since $8u\equiv20\pmod{27}$, we have
$u\equiv16\pmod{27}$. The two necessary cases (`ThreeHalves.Rows`)
restrict the next odd run. One
requires $u\equiv63\pmod{64}$ and a run of length at least six. The
other requires $u\equiv169\pmod{512}$ and at least seven odd inputs
after a preliminary pair of steps.

**Open question** Can both cases be excluded for a least
nonconverging member of $S$?

**What Lean proves.** The two cases are necessary
(`ThreeHalves.least`). The odd run starts at $u$ itself or at
$(3u+1)/4$ after the prefix `10`. In either case a shorter adjacent
run already converges via the smaller section member $3u-1$. This fixes
the residue of the shifted value at the end of the run. The exact
landing and its lower bound then force the stated minimum lengths.
-/
namespace Collatz.ThreeHalves

private abbrev Good (x : Nat) := Reaches T x 1
private abbrev Prior (u : Nat) := ∀ y, 0 < y → y < 8*u → InS y → Good y

private theorem backward {x y : Nat} (e : T x = y) (h : Good y) : Good x :=
  Reaches.trans ⟨1,e⟩ h

private theorem forward {x y : Nat} (e : T x = y) (h : Good x) : Good y :=
  e ▸ (show Good (T x) from reaches_one_after h 1)

private theorem half (x : Nat) : T (2*x) = x := by simp [T]

private theorem minus {a : Nat} (ha : a%4 = 3) (h : Good (2*a-1)) :
    Good ((a-1)/2) := by
  have e : T (2*a-1) = 3*a-1 := by unfold T; split <;> omega
  have f : T (3*a-1) = (3*a-1)/2 := by unfold T; split <;> omega
  have g : T ((3*a-1)/2) = T ((a-1)/2) := by unfold T; split <;> split <;> omega
  exact backward rfl (forward g (forward f (forward e h)))

private theorem source {u : Nat} (hu : u%27 = 16) (prior : Prior u) : Good (3*u-1) :=
  prior _ (by omega) (by omega) (by unfold InS; omega)

private theorem lowerA {u : Nat} (hu : u%27 = 16) (ha : u%4 = 3) (prior : Prior u) :
    Good ((u-1)/2) := by
  have h := source hu prior
  have e : T (3*u-1) = (3*u-1)/2 := by unfold T; split <;> omega
  have f : T ((3*u-1)/2) = T ((u-1)/2) := by unfold T; split <;> split <;> omega
  exact backward rfl (forward f (forward e h))

private theorem lowerB {u a : Nat} (hu : u%27 = 16) (ea : 4*a = 3*u+1)
    (ha : a%4 = 3) (prior : Prior u) : Good ((a-1)/2) := by
  have h := source hu prior
  have e : T (3*u-1) = 2*a-1 := by clear hu ha; unfold T; split <;> omega
  exact minus ha (forward e h)

private theorem entryA {u : Nat} (hu : u%27 = 16) : landing (8*u) = entry u := by
  rw [← entry_T,show T (8*u) = 4*u by unfold T; split <;> omega]
  rw [entry_step (x := 4*u) (by omega) (by unfold InS; omega),
    show T (4*u) = 2*u by unfold T; split <;> omega,
    entry_step (x := 2*u) (by omega) (by unfold InS; omega),half]

private theorem entryB {u a : Nat} (hu : u%27 = 16) (ea : 4*a = 3*u+1) :
    landing (8*u) = entry a := by
  rw [entryA hu,entry_step (x := u) (by omega) (by unfold InS; omega),
    show T u = 2*a by unfold T; split <;> omega,
    entry_step (x := 2*a) (by omega) (by unfold InS; omega),half]

-- After the first two odd steps, entry_run covers the entire remaining
-- run and the final two steps. The last value belongs to the section.
private theorem entry_formula {a r w : Nat} (ha : a%27 = 16 ∨ a%27 = 19)
    (e : a+1 = 2^(r+2)*w) (hh : (3^(r+2)*w)%4 = 3) :
    InS (entry a) ∧ 4*entry a + 1 = 3^(r+2+1)*w := by
  have f : a+1 = 4*(2^r*w) := by rw [e,Nat.add_comm r,Nat.pow_add,Nat.mul_assoc]
  have b : T a = (3*a+1)/2 := by unfold T; split <;> omega
  have c : T (T a) = (3*(T a)+1)/2 := by rw [T]; split <;> omega
  have d : T (T a)+1 = 2^r*(9*w) := by rw [Nat.mul_left_comm]; omega
  have z := odd_run_shift d
  have eq : walk r (T (T a))+1 = 3^(r+2)*w := by
    rw [z,Nat.pow_add,Nat.mul_assoc]
  have res : T (T a)%9 = 8 := by omega
  rw [entry_step (x := a) (by omega) (by unfold InS; omega),
    entry_step (x := T a) (by omega) (by unfold InS; omega),
    entry_run res d,show walk (r+2) (T (T a)) = T (T (walk r (T (T a)))) from
      orbit_add T r 2 _]
  generalize walk r (T (T a)) = v at eq ⊢
  have endeq : 4*T (T v)+1 = 3^(r+2+1)*w := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    have first : T v = v/2 := by unfold T; split <;> omega
    rw [first]
    unfold T
    split <;> omega
  have endS : InS (T (T v)) := by
    rw [show r+2+1 = 3+r by omega,Nat.pow_add,Nat.mul_assoc] at endeq
    change 4*T (T v)+1 = 27*(3^r*w) at endeq
    unfold InS
    omega
  rw [entry_inS endS]
  exact ⟨endS,endeq⟩

/-- The run starts at a. Its endpoint is the first positive return from 8u.
The equation for 4L+1 and the unit condition on w also give its exact
3-adic valuation. -/
structure Run (u a r w : Nat) : Prop where
  factor : a+1 = 2^r*w
  odd : w%2 = 1
  unit : w%3 ≠ 0
  branch : (3^r*w)%4 = 3
  landing_eq : 4*landing (8*u)+1 = 3^(r+1)*w
  large : 8*u ≤ landing (8*u)

theorem Run.valuation {u a r w : Nat} (h : Run u a r w) :
    3^(r+1) ∣ 4*landing (8*u)+1 ∧ ¬ 3^(r+2) ∣ 4*landing (8*u)+1 := by
  rw [h.landing_eq, Nat.pow_succ 3 (r+1)]
  refine ⟨Nat.dvd_mul_right _ _,fun d => h.unit ?_⟩
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) d)

private theorem trial {u a : Nat} (ha : a%27 = 16 ∨ a%27 = 19) (odd : a%4 = 3)
    (out : landing (8*u) = entry a) (lower : Good ((a-1)/2))
    (fails : ¬ Good (8*u)) (prior : Prior u) : ∃ r w, Run u a r w := by
  have bad : ¬ Good a := fun h =>
    fails (Reaches.trans ⟨gap (8*u),out⟩ (reaches_one_after h (hitTime a)))
  obtain ⟨r,w,h,hw⟩ := split_twos_odd (x := (a+1)/4) (by omega)
  have f : a+1 = 2^(r+2)*w := by
    rw [Nat.add_comm r,Nat.pow_add,Nat.mul_assoc]
    change a+1 = 4*(2^r*w)
    omega
  have branch : (3^(r+2)*w)%4 = 3 := by
    rcases adjacent_merger f hw (by omega) with e | e
    · exact (bad (reaches_one_of_merger e lower)).elim
    · exact (adjacent_upper_iff f hw).mp e
  have unit : w%3 ≠ 0 := by
    intro he
    have m : (a+1)%3 = 0 := by rw [f,Nat.mul_mod,he,Nat.mul_zero]
    omega
  obtain ⟨mem,eq⟩ := entry_formula ha f branch
  rw [← out] at mem eq
  refine ⟨r+2,w,f,hw,unit,branch,eq,?_⟩
  exact Nat.le_of_not_lt fun lt =>
    fails (Reaches.trans ⟨gap (8*u),rfl⟩ (prior (landing (8*u)) (by unfold InS at mem; omega) lt mem))

private theorem boundA {u r w z : Nat} (hu : 43 ≤ u) (e : u+1 = 2^r*w)
    (eq : 4*z+1 = 3^(r+1)*w) (le : 8*u ≤ z) : 6 ≤ r ∧ u%64 = 63 := by
  have hr : 6 ≤ r := by
    by_cases hr : 6 ≤ r
    · exact hr
    have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases this with (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  have d := Nat.pow_dvd_pow 2 hr
  have div : 64 ∣ u+1 := e ▸ Nat.dvd_trans d (Nat.dvd_mul_right _ _)
  exact ⟨hr,by omega⟩

private theorem boundB {u a r w z : Nat} (hu : 43 ≤ u) (ea : 4*a = 3*u+1)
    (e : a+1 = 2^r*w) (eq : 4*z+1 = 3^(r+1)*w) (le : 8*u ≤ z) :
    7 ≤ r ∧ u%512 = 169 := by
  have hr : 7 ≤ r := by
    by_cases hr : 7 ≤ r
    · exact hr
    have cap : 20*(2^r*w) ≤ 16*u := by omega
    have base : 32*u+1 ≤ 3^(r+1)*w := by omega
    clear hu ea e eq le
    have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
    rcases this with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  have div : 128 ∣ a+1 := by rw [e]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hr) (Nat.dvd_mul_right _ _)
  obtain ⟨q,hq⟩ := div
  have form : u = 169 + 512*(171*q-u-2) := by
    have hq' : 3*u+5 = 512*q := by omega
    have h : u+1024 = 169 + 512*(171*q-u) := by omega
    omega
  refine ⟨hr,?_⟩
  rw [form,Nat.add_mul_mod_self_left]

/-- The two possible types of long first return. -/
def Rows (u : Nat) : Prop :=
  (∃ r w, Run u u r w ∧ 6 ≤ r ∧ u%64 = 63) ∨
  (∃ a r w, 4*a = 3*u+1 ∧ a%27 = 19 ∧ Run u a r w ∧ 7 ≤ r ∧ u%512 = 169)

private theorem rowA {u : Nat} (hu : u%27 = 16) (ha : u%4 = 3)
    (fails : ¬ Good (8*u)) (prior : Prior u) : Rows u := by
  obtain ⟨r,w,run⟩ := trial (.inl hu) ha (entryA hu) (lowerA hu ha prior) fails prior
  exact .inl ⟨r,w,run,boundA (by omega) run.factor run.landing_eq run.large⟩

private theorem rowB {u a : Nat} (hu : u%27 = 16) (ea : 4*a = 3*u+1) (ha : a%4 = 3)
    (fails : ¬ Good (8*u)) (prior : Prior u) : Rows u := by
  have ma : a%27 = 19 := by clear ha; omega
  have big : 43 ≤ u := by clear ha; omega
  obtain ⟨r,w,run⟩ := trial (.inr ma) ha (entryB hu ea) (lowerB hu ea ha prior) fails prior
  exact .inr ⟨a,r,w,ea,ma,run,boundB big ea run.factor run.landing_eq run.large⟩

theorem Rows.binary {u : Nat} (h : Rows u) : u%64 = 63 ∨ u%512 = 169 := by
  rcases h with ⟨_,_,_,_,h⟩ | ⟨_,_,_,_,_,_,_,h⟩
  · exact .inl h
  · exact .inr h

-- Agreement at two base points propagates along the full binary class
-- when the odd counts give the required ratio of increments.
private theorem replay (a b p q m n : Nat)
    (same : walk p a = walk q b)
    (slope : 3^(oddCount p a) = 3^(oddCount q b)*m) :
    walk p (a+2^p*n) = walk q (b+2^q*(m*n)) := by
  rw [(walk_lift p a n).1,(walk_lift q b (m*n)).1,same,slope,Nat.mul_assoc]

-- The remaining five classes of the 1010 case. Each smaller source
-- need only be checked for section membership and size.
private theorem overlap {u : Nat} (hu : u%27 = 16) (prior : Prior u)
    (h : (9*u+7)%64 = 0 ∨ (9*u+7)%128 = 80) : Good u := by
  have table : ∀ i : Fin 512, (9*i.val+7)%64 = 0 ∨ (9*i.val+7)%128 = 80 →
      i.val%128=113 ∨ i.val%128=49 ∨ i.val=321 ∨ i.val=65 ∨ i.val%256=193 := by
    decide +kernel
  have hh := table ⟨u%512,by omega⟩
  simp only [Nat.mod_mod_of_dvd _ (show 128 ∣ 512 by decide),
    Nat.mod_mod_of_dvd _ (show 256 ∣ 512 by decide)] at hh
  have test : (9*(u%512)+7)%64=0 ∨ (9*(u%512)+7)%128=80 := by omega
  specialize hh test
  clear test h
  rcases hh with e | e | e | e | e
  · have eq : u = 113+128*(u/128) := by omega
    have hit := replay 113 24 7 5 1 (u/128) (by decide) (by decide)
    change walk 7 (113+128*(u/128)) = walk 5 (24+32*(1*(u/128))) at hit
    rw [← eq] at hit
    exact reaches_one_of_merger hit (prior _ (by omega) (by omega) (by unfold InS; omega))
  · have eq : u = 49+128*(u/128) := by omega
    have hit := replay 49 38 7 5 3 (u/128) (by decide) (by decide)
    change walk 7 (49+128*(u/128)) = walk 5 (38+32*(3*(u/128))) at hit
    rw [← eq] at hit
    exact reaches_one_of_merger hit (prior _ (by omega) (by omega) (by unfold InS; omega))
  · have eq : u = 321+512*(u/512) := by omega
    have hit := replay 321 11 9 1 9 (u/512) (by decide) (by decide)
    change walk 9 (321+512*(u/512)) = walk 1 (11+2*(9*(u/512))) at hit
    rw [← eq] at hit
    exact reaches_one_of_merger hit (prior _ (by omega) (by omega) (by unfold InS; omega))
  · have eq : u = 65+512*(u/512) := by omega
    have hit := replay 65 50 9 7 3 (u/512) (by decide) (by decide)
    change walk 9 (65+512*(u/512)) = walk 7 (50+128*(3*(u/512))) at hit
    rw [← eq] at hit
    exact reaches_one_of_merger hit (prior _ (by omega) (by omega) (by unfold InS; omega))
  · have eq : u = 193+256*(u/256) := by omega
    have hit := replay 193 992 8 4 81 (u/256) (by decide) (by decide)
    change walk 8 (193+256*(u/256)) = walk 4 (992+16*(81*(u/256))) at hit
    rw [← eq] at hit
    exact reaches_one_of_merger hit (prior _ (by omega) (by omega) (by unfold InS; omega))

private theorem through10 {u v : Nat} (e : 4*v = 3*u+1) (h : Good v) : Good u :=
  backward (show T u = 2*v by unfold T; split <;> omega) (backward (half v) h)

private theorem evenRight {b : Nat} (e : b%4 = 2) (h : Good (2*b+1)) : Good b := by
  have start : b+1 = 2^0*(b+1) := by simp
  have m := (adjacent_upper_iff start (by omega)).mpr (by simp; omega)
  exact reaches_one_of_merger m h

private theorem oddRight {b : Nat} (e : b%8 = 1) (h : Good (2*b+1)) : Good b := by
  have start : b+1 = 2^1*((b+1)/2) := by omega
  have m := (adjacent_upper_iff start (by omega)).mpr (by simp; omega)
  exact reaches_one_of_merger m h

-- If the second trial starts at an even value, set b = (3u+1)/8.
-- Odd b has two covered neighbors. Multiples of four use ThreeSmall.
private theorem evenTrial {u b : Nat} (hu : u%27 = 16) (eb : 8*b = 3*u+1)
    (prior : Prior u) : Good b := by
  have right := prior (2*b+1) (by omega) (by omega) (by unfold InS; omega)
  by_cases odd : b%2 = 1
  · have uodd : u%2 = 1 := by clear hu odd; omega
    have y := prior ((u-3)/2) (by omega) (by omega) (by clear odd eb; unfold InS; omega)
    have e : T ((u-3)/2) = 2*(b-1) := by clear hu odd; unfold T; split <;> omega
    have f : T (b-1) = (b-1)/2 := by unfold T; rw [ite_eq_left (by omega)]
    have lower := forward f (forward (half (b-1)) (forward e y))
    exact adjacent_eventually (by omega) odd lower right
  by_cases two : b%4 = 2
  · exact evenRight two right
  have big := small hu (by clear hu; omega) prior
  have e : T b = 2*((3*u+1)/32) := by clear hu; unfold T; split <;> omega
  exact backward e (backward (half _) big)

-- If the second trial starts at 1 modulo 4, the next prefix is 1010.
-- Here b = (9u+7)/16, and the longer adjacent run is always covered.
private theorem oddTrial {u b : Nat} (hu : u%27 = 16) (eb : 16*b = 9*u+7)
    (prior : Prior u) : Good u := by
  have y := prior (4*(3*b+2)) (by omega) (by omega) (by unfold InS; omega)
  have right : Good (2*b+1) := by
    have e : T (2*b+1) = 3*b+2 := by unfold T; split <;> omega
    have j : T (4*(3*b+2)) = 2*(3*b+2) := by unfold T; split <;> omega
    exact backward e (forward (half _) (forward j y))
  have finish : Good b → Good u := fun g =>
    through10 (v := (3*u+1)/4) (by clear hu; omega)
      (through10 (by clear hu; omega) g)
  by_cases three : b%4 = 3
  · have p := source hu prior
    have lo : Good (2*b-1) := by
      clear hu three
      have m : T (3*u-1) = (3*u-1)/2 := by unfold T; split <;> omega
      have n : T ((3*u-1)/2) = (9*u-1)/4 := by unfold T; split <;> omega
      have k : T ((9*u-1)/4) = 2*b-1 := by unfold T; split <;> omega
      exact forward k (forward n (forward m p))
    clear hu eb
    exact finish (adjacent_eventually (by omega) (by omega) (minus three lo) right)
  by_cases two : b%4 = 2
  · exact finish (evenRight two right)
  by_cases one : b%8 = 1
  · exact finish (oddRight one right)
  exact overlap hu prior (by rw [← eb]; clear hu eb; omega)

/-- If 8u is the least nonconverging section member and u is odd, its
first landing must belong to one of the two rows. -/
theorem least {u : Nat} (hs : InS (8*u)) (odd : u%2 = 1)
    (fails : ¬ Reaches T (8*u) 1)
    (prior : ∀ y, 0 < y → y < 8*u → InS y → Reaches T y 1) : Rows u := by
  have hu : u%27 = 16 := by unfold InS at hs; omega
  by_cases three : u%4 = 3
  · exact rowA hu three fails prior
  let v := (3*u+1)/4
  have ev : 4*v = 3*u+1 := by unfold v; omega
  by_cases good : v%4 = 3
  · exact rowB hu ev good fails prior
  exfalso
  apply fails
  have gu : Good u := by
    by_cases even : v%2 = 0
    · have h := evenTrial (b := v/2) hu (by omega) prior
      exact through10 ev (backward (show T v = v/2 by rw [T,ite_eq_left even]) h)
    · have e : 4*((3*v+1)/4) = 3*v+1 := by clear hs hu odd three ev; omega
      exact oddTrial (b := (3*v+1)/4) hu (by clear hs hu odd three even good; omega) prior
  have e : T (8*u) = 2*(2*u) := by
    simpa only [← Nat.mul_assoc] using half (2*(2*u))
  exact backward e (backward (half _) (backward (half _) gu))

end Collatz.ThreeHalves

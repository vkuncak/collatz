import Collatz.TwoWait

/-!
# Which rows to inspect at the last three dates

Let $u=t-(k+4)$. A row with a single fall at any
of $t-2,t-1,t$ already has exactly one fall by
$t-2=k+2+u$. This is because there is no all-odd
path that long below $2^{k+1}$. For a fall after
$a$ rises, solve
$$
         3^a d+1\equiv0\pmod {2^{k+1-a+u+1}},
         \qquad v=2^a d-1.
$$
Use the least nonnegative residue for $d$
(`WordGrowth.candidate`). The one-fall theorem
(`WordGrowth.single_complete`) guarantees this
covers every required row. Discard $v\ge N$ and
test **all three entries** on each retained row
(`Multiplier.clearThree`).

Why require strict inequality even at $t$? A
two-fall miss has a unique visit. Moreover its
final two steps must rise (`Multiplier.record_last_pair`).
It cannot be one of the rows with only one fall
two dates earlier. For sufficiency, if another
row with two falls were higher at $t$, this
would be a new height. Restarting inside the table
would contradict that, so the sharper estimate of
[Chapter 43](Chapter43.html) rules it out.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y z L : Nat}

variable {k u : Nat}

def clearThree (N k u y : Nat) :=
  ∀ a≤k+1, let v := WordGrowth.candidate (k+1) u a
           v<N → ∀ j≤2, walk (k+2+u+j) v < y

instance (N k u y : Nat) : Decidable (clearThree N k u y) := by
  unfold clearThree
  infer_instance

theorem clear_one (h : N<2^(k+1)) (b : v<N) (q : clearThree N k u y)
    (l : k+2+u≤i) (r : i≤k+2+u+2) (c : falls i v=1) : walk i v < y := by
  have e : falls (k+1+1+u) v=1 := by
    have p := compulsory (Nat.lt_trans b h) (show k+1<k+1+1+u by omega)
    have g := falls_add (k+1+1+u) (i-(k+1+1+u)) v
    rw [Nat.add_sub_of_le (by omega)] at g
    omega
  obtain ⟨a,d,f⟩ := single_complete (Nat.lt_trans b h) e
  have z := q a d
  dsimp only at z
  rw [f] at z
  have w := z b (i-(k+2+u)) (by omega)
  rwa [Nat.add_sub_of_le l] at w

theorem two_previous (l : 2^k≤N) (h : N<2^(k+1)) (d : 8≤N)
    (r : t=k+2+u+2) (s : 3^k≤y) (g : 3^(t-2)*N<2^t*(y+1))
    (q : clearThree N k u y) (b : v<N) (e : i<t) : walk i v<y := by
  by_cases a : i≤k+1
  · have z := (first_incomplete l h).2 _ (all_seen.mpr ⟨v,i,b,a,rfl⟩)
    rw [(first_incomplete l h).1] at z
    have := Nat.pow_pos (n:=k) (by decide : 0<3)
    change walk i v≤3^k-1 at z
    omega
  have p := compulsory (Nat.lt_trans b h) (by omega : k+1<i)
  by_cases f : i+3≤t
  · exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_le_of_lt (early_one d b p f) g))
  by_cases c : 2≤falls i v
  · exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_le_of_lt (early_two d b c e) g))
  exact clear_one h b q (by omega) (by omega) (by omega)

theorem record_last_pair (b : x<N) (p : TableRecord N (i+2) (walk (i+2) x)) :
    falls (i+2) x=falls i x := by
  have d : walk i x < walk (i+2) x := p.2.2 i (by omega) _
    (all_seen.mpr ⟨x,i,b,Nat.le_refl _,rfl⟩)
  have z : walk (i+1) x < walk (i+2) x := p.2.2 (i+1) (by omega) _
    (all_seen.mpr ⟨x,_,b,Nat.le_refl _,rfl⟩)
  have l : walk (i+2) x=T (walk (i+1) x) := orbit_succ ..
  have g : walk (i+1) x=T (walk i x) := orbit_succ ..
  rw [l] at d z
  have o : walk (i+1) x%2=1 := by unfold T at z;split at z <;> omega
  have a : walk i x%2=1 := by
    rw [g] at d
    generalize walk i x=v at d ⊢
    unfold T at d
    split at d <;> split at d <;> omega
  rw [falls_add]
  have : T (walk i x)%2=1 := g ▸ o
  simp [falls,oddCount,a,this]

theorem two_record (l : 2^k≤N) (h : N<2^(k+1)) (d : 8≤N)
    (e : x+1=N) (r : t=k+2+u+2) (a : falls t x=2) :
    TableRecord N t (walk t x) ↔ 3^k≤walk t x ∧ clearThree N k u (walk t x) := by
  have b : x<N := by omega
  constructor
  · intro p
    have m := (short_record b p (by omega)).mpr ⟨e,by omega⟩
    have uniq := (few_unique b p.early (by omega) m).2.2.2
    refine ⟨(two_wait l h e a p).2,?_⟩
    intro i c
    intro v f j g
    have w := p.2.1 _ (all_seen.mpr ⟨v,k+2+u+j,f,by omega,rfl⟩)
    apply Nat.lt_of_le_of_ne w
    intro eq
    obtain ⟨k1,k2⟩ := uniq v f _ (by omega : k+2+u+j≤t) eq
    have z : falls (k+2+u) v=1 := candidate_one c u
    rw [k1] at z
    have p' : TableRecord N (k+2+u+2) (walk (k+2+u+2) x) := r ▸ p
    have j' := record_last_pair b p'
    rw [r,j',z] at a
    contradiction
  rintro ⟨s,q⟩
  have low := two_floor e a
  have pre := fun {w j : Nat} (m : w<N) (p : j<t) => two_previous l h d r s low q m p
  refine ⟨all_seen.mpr ⟨x,t,b,Nat.le_refl _,rfl⟩,?_,?_⟩
  · intro y hit
    obtain ⟨v,i,m,w,eq⟩ := all_seen.mp hit
    rw [← eq]
    rcases Nat.lt_or_eq_of_le w with f|rfl
    · exact Nat.le_of_lt (pre m f)
    change walk i v≤walk i x
    by_cases same : v=x
    · exact Nat.le_of_eq (by rw [same])
    have c := compulsory (Nat.lt_trans m h) (by omega : k+1<i)
    by_cases one : falls i v=1
    · exact Nat.le_of_lt (clear_one h m q (by omega) (by omega) one)
    by_cases many : 3≤falls i v
    · exact Nat.le_of_lt (three_below (by omega) m many (Nat.le_of_lt low))
    apply Nat.le_of_not_gt
    intro lose
    have ynew : UnseenBefore N i (walk i v) :=
      fun j z a k => Nat.ne_of_lt (Nat.lt_trans (pre k z) lose)
    have hcost := outside_credit ynew.stays (by omega)
    have cnt := split_count i v
    rw [show oddCount i v=i-2 by omega] at hcost
    have z := Nat.le_trans hcost (Nat.mul_le_mul_right _
      (show 2*(v+1)+falls i v≤2*N by omega))
    rw [Nat.mul_assoc 2 N,Nat.mul_comm N] at z
    have bad := Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left z (by decide : 0<2)) low
    have := Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left bad)
    omega
  intro j g y m
  obtain ⟨v,i,p,w,rfl⟩ := all_seen.mp m
  exact pre p (by omega)

end Collatz.Multiplier

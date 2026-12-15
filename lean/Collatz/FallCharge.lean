import Collatz.OddCylinder

/-!
# Chapter overview

Fix a height $y$ and a deadline $n$. The most economical
starting value is the smallest number that visits $y$
in at most $n$ shortcut steps (`Multiplier.leastInput`).
If we replace each path by its multiplier, the best
multiplier is $P_n(y)/2^n$ (`FirstRows.profile`).
Dividing the target by it and rounding down gives
$D_n(y)$ (`Multiplier.profileStart`). This may exceed
the true minimum. Write $E_n(y)$ for the difference
(`Multiplier.excess`), measured in starting rows.

For example, $27$ reaches $71$ after five steps.
The estimate gives $28$ since $2^5\cdot71/3^4$
lies between 28 and 29. At deadline 57 we have seen
[an error of five](results.html#r-repeat-five).

[Chapter 25](Chapter25.html) confines the worst case to
one period for each deadline. Can we bound the error
for all deadlines? We will give two upper bounds and
a way to turn patterns of rises and falls into lower
bounds. We will also return to [the running maximum](Chapter04.html).
It matters there which starting row produced a record,
even when the estimate misses by only one.
-/

/-!
# A second way to count the additions

Consider a visitor from $v$ taking $s$ steps with
$a$ rises and $f$ falls. A rise transforms $v+1$
into $3(v+1)/2$. A fall transforms it into
$((v+1)+1)/2$. In this coordinate the additions
happen on **falls**.

Suppose $C/2^n$ bounds the multiplier of every suffix
of the visit. In `Multiplier.Caps` we ask this for
all visits to the same target using at most $s$ steps
and $a$ rises. This is automatic with $C=P_n(y)$
when $s\le n$. With a winning path we will also use
it for visitors with the same odd-step budget and
arbitrary duration.

Write $q=3^a/2^s$ and choose a budget $b$. Pay for
the last $\min(f,b)$ falls one at a time. An addition
is multiplied by the entire remaining path including
the fall itself. Its contribution is at most $C/2^n$.
For the preceding steps, the [envelope of Chapter 3](Chapter03.html)
allows an initial shift $2^{\max(f-b,0)}$. Thus
$$
  y+1\le q(v+2^{\max(f-b,0)})+
               (C/2^n)\min(f,b).
$$
The proof removes the first step. When this step is
a fall, it either doubles the available initial shift
or uses one unit of the budget.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {x n y s v h a e f b C P Q : Nat}

theorem rise_shift (v r : Nat) (g : v%2=1) :
    2*(T v+2^r) ≤ 3*(v+2^r) := by
  have := Nat.two_pow_pos r
  unfold T
  split <;> omega

theorem charge_start (u : Q*3^(v%2)≤P) (f b : Nat) :
    Q*(2*(T v+2^(f-b))) + P*min f b ≤
      Q*3^(v%2)*(v+2^(f+(1-v%2)-b)) + P*min (f+(1-v%2)) b := by
  rcases Nat.mod_two_eq_zero_or_one v with g|g
  · rw [g,Nat.pow_zero,Nat.mul_one] at u ⊢
    have l : 2*T v=v := by rw [T];split <;> omega
    rw [Nat.mul_add 2,l]
    rcases Nat.lt_or_ge f b with k|k
    · rw [show f+(1-0)-b=0 by omega,show f-b=0 by omega,
        Nat.pow_zero,show min (f+(1-0)) b=f+1 by omega,Nat.min_eq_left (Nat.le_of_lt k),
        Nat.mul_add Q,Nat.mul_add Q v,Nat.mul_succ P]
      omega
    rw [show f+(1-0)-b=f-b+1 by omega,Nat.pow_succ',
      show min (f+(1-0)) b=min f b by omega]
    exact Nat.le_refl _
  rw [g,Nat.pow_one,Nat.sub_self,Nat.add_zero,Nat.mul_assoc Q 3]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (rise_shift _ _ g)) _

def Caps (n C s v : Nat) : Prop := ∀ w t, t≤s → oddCount t w≤oddCount s v →
  walk t w=walk s v → 2^n*3^oddCount t w ≤ C*2^t

theorem capped_charge (p : Caps n C s v) (b : Nat) :
    2^n*2^s*(walk s v+1) ≤
      2^n*3^oddCount s v*(v+2^(falls s v-b)) + C*2^s*min (falls s v) b := by
  induction s generalizing v with
  | zero => simp [walk,orbit,falls,oddCount]
  | succ s ih =>
    have k := p v _ (Nat.le_refl _) (Nat.le_refl _) rfl
    have z : 2^n*3^oddCount s (T v)*3^(v%2)≤C*2^(s+1) := by
      rwa [Nat.mul_assoc,← Nat.pow_add,Nat.add_comm (oddCount _ _),← oddCount]
    have u : Caps n C s (T v) := by
      intro w t l d g
      exact p w t (by omega) (by rw [oddCount];omega) g
    have q := Nat.mul_le_mul_left 2 (ih u)
    have r : falls (s+1) v=falls s (T v)+(1-v%2) := by
      have w := split_count (s+1) v
      rw [oddCount] at w
      have := split_count s (T v)
      omega
    rw [show walk (s+1) v=walk s (T v) from rfl,r,oddCount,Nat.add_comm (v%2),
      Nat.pow_add 3,← Nat.mul_assoc (2^n) (3^_)]
    have w := charge_start z (falls s (T v)) b
    rw [Nat.mul_add 2,Nat.mul_left_comm 2 (2^n*3^_),← Nat.mul_assoc 2 (C*_),
      Nat.mul_left_comm 2 C,← Nat.pow_succ'] at q
    refine Nat.le_trans ?_ (Nat.le_trans q w)
    apply Nat.le_of_eq
    rw [Nat.pow_succ']
    ac_rfl

/-!
# Whose fall count matters?

Suppose $h+b=n$ and $3^h\le C$. The visitor is allowed
either $s\le n$ or $a\le h$. If $f>b$ then $a\le h$
in either case and
$$
       q2^{f-b}=(3/2)^a2^{-b}
                 \le (3/2)^h2^{-b}\le C/2^n.
$$
When $f\le b$ use the bound on $q$ directly. The
**extra shift** therefore costs at most one unit
of $C/2^n$. This permits using the fall count from
a different path.
-/

theorem extra_falls (p : Caps n C s v) (r : h+b=n) (c : 3^h≤C)
    (q : s≤n ∨ oddCount s v≤h) :
    2^n*3^oddCount s v*2^(falls s v-b) ≤ C*2^s := by
  rcases Nat.le_total (falls s v) b with l|l
  · rw [Nat.sub_eq_zero_of_le l,Nat.pow_zero,Nat.mul_one]
    exact p v s (Nat.le_refl _) (Nat.le_refl _) rfl
  have := split_count s v
  have t : oddCount s v≤h := by omega
  calc
    _ = 3^oddCount s v*2^(n+(falls s v-b)) := by rw [Nat.pow_add];ac_rfl
    _ = (3^oddCount s v*2^(h-oddCount s v))*2^s := by
      rw [Nat.mul_assoc,← Nat.pow_add,show n+(falls s v-b)=h-oddCount s v+s by omega]
    _ ≤ (3^oddCount s v*3^(h-oddCount s v))*2^s := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ ≤ _ := by rw [← Nat.pow_add,Nat.add_sub_of_le t];exact Nat.mul_le_mul_right _ c

theorem shifted_charge (p : Caps n C s v) (r : h+b=n) (c : 3^h≤C)
    (q : s≤n ∨ oddCount s v≤h) :
    2^n*2^s*(walk s v+1) ≤ 2^n*3^oddCount s v*v+C*2^s*(1+min (falls s v) b) := by
  apply Nat.le_trans (capped_charge p b)
  rw [Nat.mul_add (2^n*3^_), Nat.add_assoc, Nat.mul_add (C*2^s),Nat.mul_one]
  exact Nat.add_le_add_left (Nat.add_le_add_right (extra_falls p r c q) _) _

theorem profile_cap (l : s≤n) :
    Caps n (profile n (walk s v)) s v := by
  intro w t u _ g
  rw [← g,Nat.mul_comm (2^n)]
  exact profile_dom (Nat.le_trans u l)

theorem winner_cap (p : ¬Loss x n) (m : walk s v=walk n x)
    (q : oddCount s v≤oddCount n x) : Caps n (3^oddCount n x) s v := by
  intro w t _ a g
  rw [Nat.mul_comm (2^n)]
  exact Nat.le_of_not_gt fun l =>
    p ((loss_iff_rises ..).mpr ⟨w,t,Nat.le_trans a q,g.trans m,Or.inl l⟩)

/-!
# Rounding to get a bound in rows

Put $C=P_n(y)$. Since $q\le C/2^n$, the estimate
on $y+1$ gives
$$
 \frac{2^n y}{C}< v+1+\min(f,b).
$$
The strict inequality saves the extra row on
rounding down. Take $v$ to be the true minimum.

* We can always use $f$, the minimum start's fall
  count on any visit by the deadline.
* Given **any** start $x$ with $T^n(x)=y$, we can
  also use its fall count $b$. Its rise count $h$
  gives $3^h\le P_n(y)$.

For a visit from the minimum with $a$ rises,
[Chapter 21](Chapter21.html) gives the complementary
bound $3E_n(y)\le a$. Adding $E_n(y)\le f$ now gives
$4E_n(y)\le a+f\le n$. At 71 we have $a=4$, $f=1$
and $E_5(71)=1$, so even the rounded bound can be sharp.
-/

theorem by_falls (l : s≤n) (r : h+b=n) (c : 3^h≤profile n (walk s v)) :
    profileStart n (walk s v)≤v+min (falls s v) b := by
  have p := profile_cap (v:=v) l
  have k := shifted_charge p r c (Or.inl l)
  have t := Nat.mul_le_mul_right v (p v _ (Nat.le_refl _) (Nat.le_refl _) rfl)
  apply Nat.le_of_lt_succ
  apply predicted_start.mp
  unfold Predicted
  apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
  calc
    _ < 2^n*2^s*(walk s v+1) := by
      rw [← Nat.mul_assoc,Nat.mul_comm (2^s) (2^n)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ ≤ _ := k
    _ ≤ _ := Nat.add_le_add_right t _
    _ = _ := by rw [← Nat.mul_add,Nat.succ_eq_add_one]; ac_rfl

theorem fall_estimate (l : s≤n) (m : walk s v=y) :
    profileStart n y≤v+falls s v := by
  subst y
  have a := by_falls l (show 0+n=n by omega)
    (Nat.le_trans (show 3^0≤2^n from Nat.two_pow_pos _) (profile_bounds n (walk s v)).1)
  omega

theorem excess_falls (x n : Nat) : excess n (walk n x) ≤ falls n x := by
  obtain ⟨s,l,m⟩ := (least_spec n (walk n x)).1
  have c := profile_ge x n
  have q := by_falls l (split_count n x) (by rw [m];exact c)
  rw [m] at q
  unfold excess
  omega

theorem excess_quarter (n y : Nat) : 4*excess n y≤n := by
  obtain ⟨s,l,m⟩ := (least_spec n y).1
  have r := fall_estimate l m
  have z : profileStart s (walk s (leastInput n y))<leastInput n y+oddCount s (leastInput n y)/3+1 := by
    apply predicted_start.mp
    apply predicted_of_cost
    omega
  have t := predicted_later (predicted_start.mpr z) l
  rw [m,predicted_start] at t
  have := split_count s (leastInput n y)
  unfold excess
  omega

end Collatz.Multiplier

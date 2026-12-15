import Collatz.DiscoveryErrors
import Collatz.OnlyVisit

/-!
# Chapter overview

Fix a cutoff $N$ and follow the starts $0\le x<N$.
A height is **seen** by a deadline if some such
start reaches it in time (`FirstRows.seen`).
It is **predicted** if dividing it by the best
multiplier available by then and rounding down
gives a value below $N$ (`Multiplier.Predicted`).

Every prediction is sound. A visit to 71 from 27
by step five nevertheless goes undetected at cutoff
28, as we saw in [Chapter 36](Chapter36.html).
[Chapter 37](Chapter37.html) counts errors at first
arrival. We now ask whether a miss can be repaired
at a **later** deadline. The answer will give the
eventual number of distinct heights that the prediction
still misses, counting old and new discoveries together.
-/

/-!
# When a row stops supplying predictions

For a single path from $v$ consider its height
divided by its own multiplier. At step $s$ this is
$$
                      \frac{2^s T^s(v)}{3^{h_s(v)}} .
$$
A fall leaves it unchanged and a rise increases it.
When it reaches $N$ (`Multiplier.Over`), the path
can never supply another prediction. Before that
date the path can predict each of its heights as
soon as it gets there. This is about what this
one row can do. Another row might still help later.

Call a row active if its ratio stays strictly below
$N$ forever (`Multiplier.ActiveRow`). There is a date
after which only active rows can supply predictions
from new visits. This uses finiteness of the table
and does not tell us how to compute the date.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x v N n t d i y : Nat}

def ActiveRow (N v : Nat) := v<N ∧ ∀ i, ¬Over N i v

def Visible (N x : Nat) := ∃ v, ActiveRow N v ∧ Meet T x v

theorem prediction_path : Predicted N t y ↔
    ∃ v i, v<N ∧ i≤t ∧ walk i v=y ∧ ¬Over N i v := by
  rw [prediction_iff]
  constructor
  · rintro ⟨v,s,l,u,e,w⟩
    subst y
    exact ⟨v,s,l,u,rfl,Nat.not_le_of_gt w⟩
  rintro ⟨v,s,l,u,e,w⟩
  subst y
  exact ⟨v,s,l,u,rfl,Nat.lt_of_not_ge w⟩

theorem retirements (N : Nat) :
    ∃ L, ∀ v, v<N → ∀ i, L≤i → ¬Over N i v → ActiveRow N v := by
  let P := fun (v : Fin N) i => ¬Over N i v.val → ActiveRow N v.val
  have h (v : Fin N) : ∃ L, ∀ i, L≤i → P v i := by
    by_cases g : ∃ s, Over N s v.val
    · obtain ⟨s,w⟩ := g
      exact ⟨s,fun i l e => (e (w.later l)).elim⟩
    exact ⟨0,fun _ _ _ => ⟨v.isLt,fun i w => g ⟨i,w⟩⟩⟩
  obtain ⟨L,g⟩ := common_date P h
  exact ⟨L,fun v b i h => g i h ⟨v,b⟩⟩

theorem earliest (p : Permanent T N x) (b : v<N) (e : walk i v=walk n x) : n≤i := by
  rcases Nat.le_total n i with l|l
  · exact l
  exact Nat.le_of_eq ((p n).2 i l v b e).1.symm

theorem active_prediction (N : Nat) :
    ∃ L, ∀ x, Permanent T N x → ∀ n, L≤n → ∀ t,
      Predicted N t (walk n x) ↔ ∃ v i, ActiveRow N v ∧ i≤t ∧ walk i v=walk n x := by
  obtain ⟨L,g⟩ := retirements N
  refine ⟨L,fun x p n h t => ?_⟩
  rw [prediction_path]
  constructor
  · rintro ⟨v,i,b,l,e,u⟩
    exact ⟨v,i,g v b i (Nat.le_trans h (earliest p b e)) u,l,e⟩
  rintro ⟨v,i,a,l,e⟩
  exact ⟨v,i,a.1,l,e,a.2 i⟩

/-!
# What determines the waiting time?

Fix a row $x$ which makes a discovery at every
date (`FirstRows.Permanent`). Every visitor from
the table to $T^n(x)$ needs at least $n$ steps.
If an active row arrives in $n+d$ steps, then it
can predict all later discoveries with this same
delay $d$. The smallest delay ever supplied by
an active row (`Multiplier.FirstDelay`) is therefore
the permanent delay once all retirements have
taken place and that active row has joined.

Two starts are in the same component if their
paths meet, at possibly different times. We call
the component visible at cutoff $N$ if it contains
an active row (`Multiplier.Visible`).
-/

def CanDelay (N x d : Nat) :=
  ∃ v i, ActiveRow N v ∧ walk (i+d) v=walk i x

def FirstDelay (N x d : Nat) :=
  CanDelay N x d ∧ ∀ k, CanDelay N x k → d≤k

theorem least_nat {P : Nat → Prop} (h : ∃ d, P d) :
    ∃ d, P d ∧ ∀ k, P k → d≤k := by
  obtain ⟨d,p⟩ := h
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases w : ∀ k, P k → d≤k
    · exact ⟨d,p,w⟩
    obtain ⟨k,g⟩ := Classical.not_forall.mp w
    have u : P k := Classical.byContradiction fun e => g (fun a => (e a).elim)
    exact ih k (Nat.lt_of_not_ge (fun b => g (fun _ => b))) u

theorem delay_exists (p : Permanent T N x) : Visible N x ↔ ∃ d, FirstDelay N x d := by
  constructor
  · rintro ⟨v,a,i,s,e⟩
    have l := earliest p a.1 (show walk s v=walk i x from e.symm)
    exact least_nat (P:=CanDelay N x)
      ⟨s-i,v,i,a,by rw [Nat.add_sub_of_le l];exact e.symm⟩
  rintro ⟨d,⟨v,i,a,e⟩,_⟩
  exact ⟨v,a,i,i+d,e.symm⟩

theorem CanDelay.after (h : CanDelay N x d) :
    ∃ L, ∀ n, L≤n → Predicted N (n+d) (walk n x) := by
  obtain ⟨v,i,a,e⟩ := h
  refine ⟨i,fun n l => prediction_path.mpr ⟨v,n+d,a.1,Nat.le_refl _,?_,a.2 _⟩⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_right_comm]
  exact extend_visit e s

theorem delay_law (p : Permanent T N x) (m : FirstDelay N x d) :
    ∃ L, ∀ n, L≤n → ∀ t, Predicted N t (walk n x) ↔ n+d≤t := by
  obtain ⟨i,h⟩ := active_prediction N
  obtain ⟨j,w⟩ := m.1.after
  refine ⟨i+j,fun n l t => ⟨?_,fun g => predicted_later (w n (by omega)) g⟩⟩
  intro a
  obtain ⟨v,s,b,c,e⟩ := (h x p n (by omega) t).mp a
  have u := earliest p b.1 e
  have r := m.2 (s-n) ⟨v,n,b,by rwa [Nat.add_sub_of_le u]⟩
  omega

theorem no_delay (p : Permanent T N x) (z : ¬Visible N x) :
    ∃ L, ∀ n, L≤n → ∀ t, ¬Predicted N t (walk n x) := by
  obtain ⟨i,h⟩ := active_prediction N
  refine ⟨i,fun n l t g => ?_⟩
  obtain ⟨v,s,b,_,e⟩ := (h x p n l t).mp g
  exact z ⟨v,b,n,s,e.symm⟩

theorem delay_first (p : Permanent T N x) (m : FirstDelay N x d) :
    ∃ L, ∀ n, L≤n → ∀ t, Due N t (walk n x) ↔ t=n+d := by
  obtain ⟨L,g⟩ := delay_law p m
  refine ⟨L,fun n l t => ?_⟩
  rw [due_first,g n l t]
  constructor
  · rintro ⟨a,w⟩
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun u => w _ u ((g n l _).mpr (Nat.le_refl _))) a
  intro e
  exact ⟨by omega,fun i b w => Nat.not_le_of_gt (by omega) ((g n l i).mp w)⟩

theorem late_prediction (p : Permanent T N x) :
    ∃ L, ∀ n, L≤n →
      ((∃ t, Predicted N t (walk n x)) ↔ Visible N x) ∧
      ∀ t, Predicted N (t+1) (walk (n+1) x) ↔ Predicted N t (walk n x) := by
  by_cases h : Visible N x
  · obtain ⟨d,u⟩ := (delay_exists p).mp h
    obtain ⟨L,w⟩ := delay_law p u
    refine ⟨L,fun n l => ⟨⟨fun _ => h,fun _ => ⟨n+d,(w n l _).mpr (Nat.le_refl _)⟩⟩,fun t => ?_⟩⟩
    rw [w (n+1) (by omega),w n l]
    omega
  obtain ⟨L,g⟩ := no_delay p h
  refine ⟨L,fun n l => ⟨iff_of_false (fun ⟨t,u⟩ => g n l t u) h,fun t => ?_⟩⟩
  exact iff_of_false (g _ (by omega) _) (g _ l _)

end Collatz.Multiplier

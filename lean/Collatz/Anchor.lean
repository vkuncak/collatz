import Collatz.WindowSchedule

/-!
# What can one section contribute to a cycle?

Take $t>0$ shortcut steps from $x>0$ to $y$, with $q$ rises.
The multiplier $3^q/2^t$ predicts the ratio $y/x$ exactly
when $q=0$. Each odd step adds something positive. Let $K$
be the actual ratio divided by the prediction, so
$$
 K=\frac{2^t y}{3^q x}.
$$
When we go once around a cycle these factors multiply to
$2^P/3^O$, where $P$ counts steps and $O$ counts odd inputs.

Suppose $x$ is not divisible by three and no **interior** point
is $20\bmod27$. We will find an input $w$ on this path, with
no step from 26 back to 26 yet taken (`Anchor.cut`), such that
$$
  2^t y(w-1)<3^q x(w+1).
$$
For $w>1$ this says $K<(w+1)/(w-1)$. The cut $w$ need not
be the minimum. Keeping its position is important, since any
long climb at residue 26 is still ahead of it.

The proof tracks two inequalities (`Anchor.Track`). Write $P'=2^j$, $Q'=3^s x$ after
$j$ steps with $s$ rises and current value $z$. The first inequality
(`Anchor.Credit`) uses a small allowance $D$ (`Anchor.allowance`)
that depends on the residue of $z$.
$$
 P'\cdot8z<8Q'+P'D(z\bmod27)
$$
We need this only until we enter 26 or 13. The second inequality
(`Anchor.Hold`) uses $e=1$ at residues 4, 13 and 22 and $e=2$
elsewhere (`Anchor.extra`).
$$
 P'\big(2z+e(z\bmod27)\big)(w-1)<2Q'(w+1)
$$
It can continue through the entire climb and exit. Most steps
preserve it with the same $w$. Whenever a step fails to do
this, the first inequality lets us replace $w$ by the very
next value. No case requires a guess about how long the path is.
-/

namespace Collatz.Anchor

open VisitPieces

/-- The first comparison is suspended at 26 and 13. Neither
can reach an ordinary residue again before visiting the section. -/
def protectedResidue (v : Nat) : Prop := v=26 ∨ v=13

instance (v : Nat) : Decidable (protectedResidue v) :=
  inferInstanceAs (Decidable (v=26 ∨ v=13))

def allowance (v : Nat) : Nat :=
  match v with
  | 2 | 5 | 11 | 14 | 20 | 23 => 16
  | 8 | 17 => 28
  | 4 | 22 => 14
  | _ => 8

/-- At the three possible predecessors of a visit give up
half of the extra unit. An even step into one of these residues
then fits, and a final odd step can spend the remaining half. -/
def extra (v : Nat) : Nat := if v=4 ∨ v=13 ∨ v=22 then 1 else 2

theorem cases27 (x : Nat) (unit : x%3≠0) (away : T x%27≠20) :
    let a := x%27
    let b := x%2
    let k := 1+2*b
    let v := T x%27
    (protectedResidue v ∨ (¬protectedResidue a ∧ k*allowance a+8*b≤2*allowance v)) ∧
    (2*(b+extra v)≤k*extra a ∨ (b=0 ∧ ¬protectedResidue a ∧ allowance a≤16)) := by
  have tab : ∀ d : Fin 27, ∀ j : Fin 2,
      let a := d.val
      let b := j.val
      let k := 1+2*b
      let v := Windows.residue a b
      a%3≠0 → v≠20 →
      (protectedResidue v ∨ (¬protectedResidue a ∧ k*allowance a+8*b≤2*allowance v)) ∧
      (2*(b+extra v)≤k*extra a ∨ (b=0 ∧ ¬protectedResidue a ∧ allowance a≤16)) := by
    decide +kernel
  rw [← Windows.residue_eq] at away ⊢
  exact tab ⟨x%27,by omega⟩ ⟨x%2,by omega⟩ (by change x%27%3≠0; omega) away

theorem step (z : Nat) : 2*T z=(1+2*(z%2))*z+z%2 := by
  unfold T
  split
  · rename_i e; rw [e]; omega
  · rw [show z%2=1 by omega]; omega

def Credit (P Q z D : Nat) := P*(8*z)<8*Q+P*D

def Hold (P Q z w e : Nat) := P*(2*z+e)*(w-1)<2*Q*(w+1)

/-!
## The three ways to move the inequalities

All comparisons keep their strictness by clearing denominators.
The first lemma (`Anchor.Credit.next`) updates the affine bound.
The second (`Anchor.Hold.next`) keeps the same cut. To start a
fresh cut after a fall we use `Anchor.Credit.reset` at a residue
where the allowance is at most 16.
-/

theorem Credit.next {P Q z y b k D F : Nat} (c : Credit P Q z D)
    (pos : 0<k) (e : 2*y=k*z+b) (pay : k*D+8*b≤2*F) :
    Credit (2*P) (k*Q) y F := by
  unfold Credit at *
  have a := Nat.mul_lt_mul_of_pos_left c pos
  have v := Nat.mul_le_mul_left P pay
  have h := congrArg (fun t => P*(8*t)) e
  grind

theorem Hold.next {P Q z y w b k E F : Nat} (c : Hold P Q z w E)
    (pos : 0<k) (e : 2*y=k*z+b) (pay : 2*(b+F)≤k*E) :
    Hold (2*P) (k*Q) y w F := by
  have u : 2*(2*y+F)≤k*(2*z+E) := by rw [e]; grind
  have a : 2*P*(2*y+F)≤k*(P*(2*z+E)) := by
    rw [Nat.mul_right_comm 2 P,Nat.mul_comm _ P,Nat.mul_left_comm k P]
    exact Nat.mul_le_mul_left P u
  unfold Hold at *
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (w-1) a) ?_
  rw [Nat.mul_assoc k,Nat.mul_left_comm 2 k,Nat.mul_assoc k]
  exact Nat.mul_lt_mul_of_pos_left c pos

theorem renew {P Q w E : Nat} (cap : P*(w-1)<Q) (size : E≤2) : Hold P Q w w E := by
  unfold Hold
  have t : 2*w+E≤2*(w+1) := by omega
  rw [Nat.mul_right_comm,Nat.mul_comm 2 Q, Nat.mul_assoc Q]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ t)
    (Nat.mul_lt_mul_of_pos_right cap (by omega))

theorem Credit.reset {P Q z y D E : Nat} (c : Credit P Q z D)
    (pq : 0<Q) (e : 2*y=z) (pay : D≤16) (size : E≤2) :
    Hold (2*P) Q y y E := by
  apply renew _ size
  unfold Credit at c
  rw [← e,Nat.mul_left_comm P 8,Nat.mul_left_comm P 2] at c
  have a := Nat.mul_le_mul_left P pay
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
  omega

theorem self_add (t u x : Nat) :
    selfSteps (t+u) x=selfSteps t x+selfSteps u (walk t x) := by
  induction t generalizing x with
  | zero => simp [walk,orbit,selfSteps]
  | succ t ih =>
    rw [Nat.succ_add,selfSteps,selfSteps,ih,Nat.add_assoc]
    rfl

theorem count_one (t x : Nat) :
    arrivals (t+1) x=arrivals t x+arriving (walk t x) := by
  rw [arrivals_add,arrivals,arrivals,Nat.add_zero]

theorem powers (t x : Nat) :
    walk (t+1) x=T (walk t x) ∧
      3^oddCount (t+1) x*x=(1+2*(walk t x%2))*(3^oddCount t x*x) := by
  refine ⟨orbit_succ T t x,?_⟩
  rw [oddCount_add,oddCount,oddCount,Nat.add_zero,Nat.pow_add,Nat.mul_comm,
    Nat.mul_comm x,Nat.mul_comm (3^oddCount t x),Nat.mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one (walk t x) with d|d <;> rw [d] <;> rfl

theorem extra_le (v : Nat) : extra v≤2 := by unfold extra; split <;> decide

theorem cut_base {x : Nat} (pos : 0<x) :
    Credit 1 x x (allowance (x%27)) ∧ Hold 1 x x x (extra (x%27)) := by
  refine ⟨?_,renew (by omega) (extra_le _)⟩
  have p : 0<allowance (x%27) := by unfold allowance; split <;> decide
  unfold Credit
  omega

/-- The first comparison can be dropped after a self-step.
The second then keeps the earlier cut for the rest of the path. -/
def Track (x t : Nat) : Prop :=
  let z := walk t x
  let P := 2^t
  let Q := 3^oddCount t x*x
  (protectedResidue (z%27) ∨
    (selfSteps t x=0 ∧ Credit P Q z (allowance (z%27)))) ∧
  ∃ i, i≤t ∧ selfSteps i x=0 ∧ Hold P Q z (walk i x) (extra (z%27))

theorem track {x t : Nat} (unit : x%3≠0) (clearPath : arrivals t x=0) :
    Track x t := by
  have pos : 0<x := by omega
  induction t with
  | zero =>
    have h := cut_base pos
    simpa [Track,walk,orbit,oddCount,selfSteps] using
      (show (protectedResidue (x%27) ∨ (0=0 ∧ Credit 1 x x (allowance (x%27)))) ∧
          ∃ i, i≤0 ∧ selfSteps i x=0 ∧ Hold 1 x x (walk i x) (extra (x%27)) from
        ⟨.inr ⟨rfl,h.1⟩,0,Nat.le_refl _,rfl,h.2⟩)
  | succ t ih =>
    rw [count_one] at clearPath
    obtain ⟨a,i,le,clean,c⟩ := ih (by omega)
    let z := walk t x
    have away : T z%27≠20 := by
      intro b
      have h : arriving (walk t x)=1 := ite_eq_left b
      omega
    have kp : 0<1+2*(z%2) := by omega
    obtain ⟨left,right⟩ := cases27 z (Windows.units_after unit _) away
    dsimp only [Track]
    rw [(powers t x).1,(powers t x).2,Nat.pow_succ']
    constructor
    · rcases left with done|⟨active,pay⟩
      · exact .inl done
      obtain ⟨no,h⟩ := a.resolve_left active
      have k : kind z≠3 := by
        have v : z%27≠26 := fun a => active (.inl a)
        rw [kind,code,ite_eq_right away,ite_eq_right v]; decide
      exact .inr ⟨by rw [self_add,no,selfSteps,ite_eq_right k,selfSteps],
        h.next kp (step z) pay⟩
    · rcases right with pay|⟨even,active,pay⟩
      · exact ⟨i,by omega,clean,c.next kp (step z) pay⟩
      obtain ⟨no,h⟩ := a.resolve_left active
      have k : kind z≠3 := by
        have v : z%27≠26 := fun a => active (.inl a)
        rw [kind,code,ite_eq_right away,ite_eq_right v]; decide
      have fall : 2*T z=z := by rw [step,even]; simp
      have fresh := h.reset (Nat.mul_pos (Nat.pow_pos (by decide)) pos) fall pay
        (extra_le (T z%27))
      refine ⟨t+1,Nat.le_refl _,by rw [self_add,no,selfSteps,ite_eq_right k,selfSteps],?_⟩
      rw [(powers t x).1,even]
      simpa only [Nat.mul_zero,Nat.add_zero,Nat.one_mul] using fresh

/-!
## The anchored inequality

At the final step the extra credit may be spent completely.
All we need is a path with no visit strictly inside it. It may
begin and end outside the section. In particular this works on
every first-return path with endpoints in the section.
With a lower bound $m$ on all inputs eligible to serve as $w$,
the fractional contribution of the added ones satisfies
$(m+1)(1-1/K)<2$ (`Anchor.fraction`).
-/

theorem cut {x t : Nat} (unit : x%3≠0) (pos : 0<t)
    (clearPath : arrivals (t-1) x=0) :
    ∃ i, i<t ∧ selfSteps i x=0 ∧
      2^t*walk t x*(walk i x-1)<3^oddCount t x*x*(walk i x+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
  rw [Nat.succ_sub_one] at clearPath
  obtain ⟨_,i,le,c,h⟩ := track unit clearPath
  let z := walk n x
  have pay : 2*(z%2+0)≤(1+2*(z%2))*extra (z%27) := by
    unfold extra
    split <;> omega
  have u := h.next (by omega : 0<1+2*(z%2)) (step z) pay
  unfold Hold at u
  rw [Nat.add_zero,← Nat.pow_succ',← (powers n x).2,← (powers n x).1,
    Nat.mul_left_comm _ 2, Nat.mul_assoc 2, Nat.mul_assoc 2] at u
  exact ⟨i,by omega,c,Nat.lt_of_mul_lt_mul_left u⟩

/-- A convenient form of the same conclusion. The unshifted
additive part of the endpoint occupies strictly less than
$2/(m+1)$ of the whole, for any natural lower bound $m$ on
the inputs up to the first loop. -/
theorem fraction {x t m : Nat} (unit : x%3≠0) (pos : 0<t)
    (clearPath : arrivals (t-1) x=0)
    (low : ∀ i, i<t → selfSteps i x=0 → m≤walk i x) :
    (m+1)*(2^t*walk t x-3^oddCount t x*x)<2*(2^t*walk t x) := by
  obtain ⟨i,lt,c,a⟩ := cut unit pos clearPath
  have b := low i lt c
  have p := Nat.mul_pos (Nat.pow_pos (n:=t) (by decide : 0<2))
    (walk_pos (show 0<x by omega) t)
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right b 1)) ?_
  rw [Nat.mul_comm, Nat.sub_mul]
  rw [Nat.mul_sub,Nat.mul_one] at a
  rw [Nat.mul_add _ (walk i x),Nat.mul_one]
  omega

/-!
## Using the estimate on a longer path

If the target is in the section, split at its first positive
visit (`Anchor.first_stop`). This is the step needed to add
logarithmic corrections over all returns in a lap. Changing the
start of a lap (`Anchor.rotate`) preserves the counts of rises,
visits and steps from 26 back to 26.
-/

theorem first_stop {x t : Nat} (pos : 0<t) (hit : InS (walk t x)) :
    ∃ u, 0<u ∧ u≤t ∧ InS (walk u x) ∧ arrivals (u-1) x=0 := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    by_cases h : InS (T x)
    · exact ⟨1,by decide,by omega,h,rfl⟩
    have pt : 0<t := Nat.pos_of_ne_zero (fun a => by subst t; exact h hit)
    obtain ⟨u,p,l,y,c⟩ := ih (x:=T x) pt hit
    refine ⟨u+1,by omega,by omega,y,?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt p)
    unfold InS at h
    rw [Nat.succ_sub_one,arrivals,arriving,ite_eq_right h,Nat.zero_add]
    exact c

theorem one_visit {x t : Nat} (pos : 0<t) (hit : InS (walk t x))
    (early : arrivals (t-1) x=0) : arrivals t x=1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
  rw [Nat.succ_sub_one] at early
  unfold InS at hit
  rw [(powers n x).1] at hit
  rw [count_one,early,arriving,ite_eq_left hit]

theorem rotate {x p : Nat} (loop : walk p x=x) (n : Nat) :
    walk p (walk n x)=walk n x ∧ oddCount p (walk n x)=oddCount p x ∧
    arrivals p (walk n x)=arrivals p x ∧ selfSteps p (walk n x)=selfSteps p x := by
  have e : walk p (walk n x)=walk n (walk p x) := orbit_comm T p n x
  have v := oddCount_add n p x
  have w := arrivals_add n p x
  have a := self_add n p x
  rw [Nat.add_comm n,oddCount_add,loop] at v
  rw [Nat.add_comm n,arrivals_add,loop] at w
  rw [Nat.add_comm n,self_add,loop] at a
  rw [loop] at e
  exact ⟨e,by omega,by omega,by omega⟩

end Collatz.Anchor

import Collatz.BestProfile
import Collatz.Lift
import Collatz.OneFall

/-!
# A test on the parity word alone

The profile test uses the whole endpoint. In $t$ steps
the parity word is specified by $x\bmod2^t$, but the
endpoint can still be very large. Does knowing the word
already decide the outcome?

First allow only rivals that use at most our number of
rises. Among equal multipliers reject a path if a rival
starts lower. Write `Multiplier.Loss` for a rejection.
The empty path is still a permitted rival. A globally
best source still passes. Consequently this test
preserves the criterion for existence of an escaping path.

The next lesson shows why the rise restriction is
harmless, even for the earlier profile test without
tie breaking.

Here is the key observation. Suppose the reference path has
$t$ steps and $h$ rises, its rival $s$ steps and $a\le h$
rises. Adding $2^t$ to the reference start adds $3^h$ to
the common endpoint. On the rival path we just add
$2^s3^{h-a}$ to the start. If the multipliers tie, both
increments are the same and the tie break is unchanged.
We have to show that the rival can be moved back too.
-/

namespace Collatz.Multiplier

open ResidueProduct Neighbors FirstRows

def Loss (x t : Nat) := ∃ v s, s≤t ∧ oddCount s v≤oddCount t x ∧
  walk s v=walk t x ∧ Wins v s x t

theorem block_ceiling {x t n : Nat} (p : x<2^t*n) :
    walk t x<3^oddCount t x*n := by
  obtain ⟨w,l,g⟩ := path_word x t
  subst t
  obtain ⟨j,m,e⟩ := g.slot p
  rw [walk,e, path_count g]
  exact Nat.lt_of_lt_of_le (endpoint_bounds w j).2 (Nat.mul_le_mul_left _ m)

theorem rival_lift {v s y h : Nat} (p : oddCount s v≤h) (e : walk s v=y) :
    walk s (v+2^s*3^(h-oddCount s v))=y+3^h ∧
    oddCount s (v+2^s*3^(h-oddCount s v))=oddCount s v := by
  have a := walk_lift s v (3^(h-oddCount s v))
  rw [e,← Nat.pow_add,Nat.add_sub_of_le p] at a
  exact a

theorem rival_down {v s y h : Nat} (p : oddCount s v≤h) (e : walk s v=y+3^h) :
    ∃ u, v=u+2^s*3^(h-oddCount s v) ∧ walk s u=y ∧ oddCount s u=oddCount s v := by
  have b : 2^s*3^(h-oddCount s v)≤v := by
    apply Nat.le_of_not_gt
    intro l
    have z := block_ceiling l
    rw [← Nat.pow_add,Nat.add_sub_of_le p,e] at z
    omega
  obtain ⟨u,r⟩ : ∃ u, v=u+2^s*3^(h-oddCount s v) := ⟨v-2^s*3^(h-oddCount s v),by omega⟩
  have a := walk_lift s u (3^(h-oddCount s v))
  rw [← r] at a
  have f := a.1
  rw [e,← a.2,← Nat.pow_add,Nat.add_sub_of_le p] at f
  exact ⟨u,r,Nat.add_right_cancel f.symm,a.2.symm⟩

theorem wins_lift {x t v s : Nat} (p : oddCount s v≤oddCount t x) :
    Wins (v+2^s*3^(oddCount t x-oddCount s v)) s (x+2^t) t ↔ Wins v s x t := by
  have b := (walk_lift t x 1).2
  rw [Nat.mul_one] at b
  rw [Wins,Wins,(walk_lift s v _).2,b,Prefer,Prefer]
  by_cases eq : 3^oddCount t x*2^s=3^oddCount s v*2^t
  · have r : 2^s*3^(oddCount t x-oddCount s v)=2^t := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=oddCount s v) (by decide : 0<3))
      rw [Nat.mul_comm (2^s),← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le p]
      exact eq
    rw [r];omega
  omega

theorem loss_step (x t : Nat) : Loss (x+2^t) t ↔ Loss x t := by
  have z := walk_lift t x 1
  simp only [Nat.mul_one] at z
  constructor
  · rintro ⟨v,s,l,p,e,g⟩
    rw [z.1] at e
    rw [z.2] at p
    obtain ⟨u,a,b,c⟩ := rival_down p e
    have f : oddCount s u≤oddCount t x := by omega
    have d : v=u+2^s*3^(oddCount t x-oddCount s u) := by rw [c];exact a
    rw [d,wins_lift f] at g
    exact ⟨u,s,l,f,b,g⟩
  rintro ⟨v,s,l,p,e,g⟩
  obtain ⟨a,b⟩ := rival_lift p e
  exact ⟨_,s,l,by rw [b,z.2];exact p,a.trans z.1.symm,(wins_lift p).mpr g⟩

theorem loss_shift (x t m : Nat) : Loss (x+2^t*m) t ↔ Loss x t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,loss_step,ih]

theorem loss_word (x t : Nat) : Loss x t ↔ Loss (x%2^t) t := by
  have p := loss_shift (x%2^t) t (x/2^t)
  rw [Nat.mod_add_div] at p
  exact p

/-!
## A finite decision procedure

For a representative $u<2^t$ the endpoint is below
$3^h$. A winning path from $v$ has $q(v,s)\ge q(u,t)$
and $q(v,s)v\le T^t(u)$. Thus $v<2^t$ as well. We can
check a finite rectangle of starts and times.
This deliberately simple specification of the test
(`Multiplier.rejected`) suffices for decidability.
-/

theorem rival_small {x t v s : Nat} (p : x<2^t) (e : walk s v=walk t x)
    (w : Wins v s x t) : v<2^t := by
  have a : walk t x < 3^oddCount t x := by
    simpa only [Nat.mul_one] using block_ceiling (n:=1) (by simpa)
  apply Nat.lt_of_mul_lt_mul_left
  calc
    _ ≤ 2^s*walk s v := TwoSided.backward s v
    _ < 2^s*3^oddCount t x := Nat.mul_lt_mul_of_pos_left (e ▸ a) (Nat.two_pow_pos _)
    _ ≤ 3^oddCount s v*2^t := by rw [Nat.mul_comm];unfold Wins Prefer at w;omega

def rejected (x t : Nat) :=
  let u := x%2^t
  ∃ v : Fin (2^t), ∃ s : Fin (t+1),
    oddCount s.val v.val≤oddCount t u ∧ walk s.val v.val=walk t u ∧ Wins v.val s.val u t

instance (x t : Nat) : Decidable (rejected x t) := by
  unfold rejected Wins Prefer
  infer_instance

theorem rejected_iff_loss (x t : Nat) : rejected x t ↔ Loss x t := by
  rw [loss_word]
  constructor
  · rintro ⟨v,s,a,e,w⟩
    exact ⟨v.val,s.val,Nat.le_of_lt_succ s.isLt,a,e,w⟩
  rintro ⟨v,s,l,a,e,w⟩
  have g := rival_small (Nat.mod_lt x (Nat.two_pow_pos t)) e w
  exact ⟨⟨v,g⟩,⟨s,Nat.lt_succ_of_le l⟩,a,e,w⟩

theorem Loss.persist {x t : Nat} (p : Loss x t) (r : Nat) : Loss x (t+r) := by
  obtain ⟨v,s,l,a,e,w⟩ := p
  refine ⟨v,s+r,Nat.add_le_add_right l _,?_,?_,w.extend e r⟩
  · rw [oddCount_add,oddCount_add,e]
    exact Nat.add_le_add_right a _
  · unfold walk at *
    rw [orbit_add,orbit_add,e]

theorem rejected_later {x i t : Nat} (p : rejected x i) (l : i≤t) : rejected x t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (rejected_iff_loss ..).mpr (((rejected_iff_loss ..).mp p).persist r)

theorem Best.no_loss {x : Nat} (b : Best x) (t : Nat) : ¬Loss x t := by
  rintro ⟨v,s,_,_,e,w⟩
  exact b v ⟨s,t,e,w⟩

theorem test_bound {x t : Nat} (p : ¬Loss x t) : 2^t ≤ 3^oddCount t x := by
  apply Nat.le_of_not_gt
  intro h
  refine p ⟨walk t x,0,Nat.zero_le _,Nat.zero_le _,rfl,Or.inl ?_⟩
  simpa [oddCount]

theorem word_component (z : Nat) :
    Escapes T z ↔ ∃ x, Meet T z x ∧ 0<x ∧ ∀ t, ¬rejected x t := by
  constructor
  · intro h
    obtain ⟨x,e,b,_⟩ := best_source h
    exact ⟨x,e,b.positive,fun t p => b.no_loss t ((rejected_iff_loss ..).mp p)⟩
  rintro ⟨x,e,p,f⟩
  exact e.escapes (above_one_escape p
    (fun t => test_bound (fun w => f t ((rejected_iff_loss ..).mpr w))))

theorem word_criterion :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔ ∀ x, 0<x → ∃ t, rejected x t := by
  constructor
  · intro b x p
    obtain ⟨B,c⟩ := b x
    apply Classical.byContradiction
    intro h
    have a := (word_component x).mpr ⟨x,FirstRows.Meet.refl ..,p,fun t q => h ⟨t,q⟩⟩
    obtain ⟨n,e⟩ := a B
    exact Nat.not_lt_of_ge (c n) (e n (Nat.le_refl _))
  intro f x
  apply FallClock.repeat_bounded
  apply Classical.byContradiction
  intro n
  have a := (escapes_iff_no_repeat T x).mpr n
  obtain ⟨u,_,p,g⟩ := (word_component x).mp a
  obtain ⟨t,z⟩ := f u p
  exact g t z

/-!
## Finite survivors and the infinite problem

If all $t$ steps are rises, no shorter path can match
the multiplier $(3/2)^t$. Equality at time $t$ forces
another path with all rises and hence the identical
start. This realizes a passing word at every depth.

## Exercise 19.3

**Statement.** The surviving residue $2^t-1$ at time
$t$ extends the one at $t-1$. Why doesn't this exhibit
an escaping positive integer?

<details class="proof" markdown="1">
<summary>Solution</summary>

It would need $2^t\mid x+1$ for every $t$.
No positive integer has this property. In binary, every
positive integer has only finitely many nonzero bits.
These compatible residues describe the 2-adic integer
$-1$. An infinite path through the tree of surviving
words has to satisfy an **additional** restriction to
give an ordinary positive integer.

</details>

**Open question.** Does every positive integer eventually
have a rejected prefix? By `Multiplier.word_criterion`
that would settle boundedness. Excluding nontrivial
cycles would still be necessary for convergence to 1.
-/

theorem no_shorter {s t a : Nat} (p : s<t) (q : a≤s) :
    3^a*2^t<3^t*2^s := by
  have b : 2^(t-s)<3^(t-s) := Nat.pow_lt_pow_left (by decide) (by omega)
  calc
    _ ≤ 3^s*2^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) q)
    _ = 3^s*2^(t-s)*2^s := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (by omega : s≤t)]
    _ < 3^s*3^(t-s)*2^s := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (by decide))) (Nat.two_pow_pos _)
    _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : s≤t)]

theorem all_rises {x t : Nat} (a : oddCount t x=t) : ¬rejected x t := by
  rw [rejected_iff_loss]
  rintro ⟨v,s,l,b,e,w⟩
  rw [Wins,Prefer,a] at w
  have z := WordGrowth.split_count s v
  have r : s=t := by
    by_cases p : s<t
    · have := no_shorter p (show oddCount s v≤s by omega)
      omega
    omega
  subst s
  have m : oddCount t v=t := by
    by_cases p : oddCount t v<t
    · have := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<3) p)
        (Nat.two_pow_pos t)
      omega
    omega
  obtain ⟨u,g⟩ := (WordGrowth.no_falls t x).mp (by rw [WordGrowth.falls,a,Nat.sub_self])
  obtain ⟨r,f⟩ := (WordGrowth.no_falls t v).mp (by rw [WordGrowth.falls,m,Nat.sub_self])
  have c := odd_run_shift f
  rw [e,odd_run_shift g] at c
  have h := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) c
  rw [h] at g
  rw [m] at w
  omega

theorem all_ones (t : Nat) : ¬rejected (2^t-1) t := by
  apply all_rises
  apply Coordinated.initial_count (z:=1)
  rw [Nat.mul_one,Nat.sub_add_cancel (Nat.two_pow_pos _)]

end Collatz.Multiplier

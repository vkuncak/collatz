import Collatz.SyracuseMinimum

/-!
# One word, one class of odd numbers

Write down the number of divisions by two at each
of $h$ Syracuse jumps, in order. For instance 7 gives
$(1,1)$ at depth two and 29 gives $(3,1)$, both
reaching 17. The entries are called valuations.
The predicate `Multiplier.SameValuations` compares
the whole sequence, including its order.

For the word at $x$, let $n=A_h(x)$ be the total.
Its **cylinder** is the set of odd starts giving the
same word. The cylinder consists of one odd residue
class modulo $2^{n+1}$. The extra bit makes sure that
step $n$ ends at an odd number.

Here is a direct induction. Add $2^{n+1}j$ to $x$.
At the first jump with valuation $a$, the new odd
value is larger by $2^{n-a+1}(3j)$. The remaining word
is unchanged by induction. Conversely if two starts
give the same word, the difference of their first
odd images is a multiple of $2^{n-a+1}$. Thus three
times the original difference is divisible by $2^{n+1}$,
and so is the difference itself.

The least member (`Multiplier.OddFirst`) is the unique
representative strictly between zero and $2^{n+1}$.
This argument includes the empty word, shared by all
odd starts.
-/

namespace Collatz.Multiplier

open FirstRows InverseTime

variable {x z v h i j : Nat}

def SameValuations : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | h+1, x, z => divisions x=divisions z ∧ SameValuations h (S x) (S z)

theorem SameValuations.cost (p : SameValuations h x z) : totalCost h x=totalCost h z := by
  induction h generalizing x z with
  | zero => rfl
  | succ h ih =>
    rw [SameValuations] at p
    rw [totalCost,totalCost,p.1,ih p.2]

theorem SameValuations.prefix (p : SameValuations h x z) (l : i≤h) :
    SameValuations i x z := by
  induction i generalizing h x z with
  | zero => trivial
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [SameValuations] at p ⊢
      exact ⟨p.1,ih p.2 (by omega)⟩

theorem odd_translate (o : x%2=1) (n j : Nat) : (x+2^(n+1)*j)%2=1 := by
  rw [Nat.pow_succ',Nat.mul_assoc]
  omega

theorem valuations_lift (h x j : Nat) :
    SameValuations h x (x+2^(totalCost h x+1)*j) := by
  induction h generalizing x j with
  | zero => trivial
  | succ h ih =>
    have f : 3*(x+2^(totalCost (h+1) x+1)*j)+1=
        2^divisions x*(S x+2^(totalCost h (S x)+1)*(3*j)) := by
      rw [totalCost,Nat.add_assoc,Nat.pow_add,Nat.mul_add,Nat.mul_add (2^_),
        ← (odd_map x).1, Nat.add_right_comm (3*x)]
      congr 1
      ac_rfl
    obtain ⟨a,b⟩ := split_eq f (odd_translate (odd_map x).2 ..)
    rw [SameValuations,b]
    exact ⟨a.symm,ih _ _⟩

theorem valuations_class (o : x%2=1) (l : x≤z) (h : Nat) :
    z%2=1 ∧ SameValuations h x z ↔ ∃ j, z=x+2^(totalCost h x+1)*j := by
  refine ⟨fun p => ?_,?_⟩
  · induction h generalizing x z with
    | zero =>
      have := p.1
      exact ⟨z/2-x/2,by simp only [totalCost];omega⟩
    | succ h ih =>
      rw [SameValuations] at p
      have f := (odd_map z).1
      rw [← p.2.1] at f
      have a := (odd_map x).1
      have q : S x≤S z := Nat.le_of_mul_le_mul_left (by omega :
        2^divisions x*S x≤2^divisions x*S z) (Nat.two_pow_pos _)
      obtain ⟨j,b⟩ := ih (odd_map x).2 q ⟨(odd_map z).2,p.2.2⟩
      have u : 2^(totalCost (h+1) x+1)∣3*(z-x) := by
        refine ⟨j,?_⟩
        rw [b,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_add,← Nat.add_assoc] at f
        rw [totalCost,Nat.mul_sub]
        omega
      have c : Nat.Coprime (2^(totalCost (h+1) x+1)) 3 := Nat.Coprime.pow_left _ (by decide)
      obtain ⟨r,e⟩ := c.dvd_of_dvd_mul_left u
      exact ⟨r,by omega⟩
  rintro ⟨j,rfl⟩
  exact ⟨odd_translate o ..,valuations_lift ..⟩

theorem SameValuations.flip (p : SameValuations h x z) : SameValuations h z x := by
  induction h generalizing x z with
  | zero => trivial
  | succ h ih =>
    rw [SameValuations] at p ⊢
    exact ⟨p.1.symm,ih p.2⟩

def OddFirst (x h : Nat) := x%2=1 ∧ x<2^(totalCost h x+1)

theorem lower_word (o : x%2=1) (e : x=z+2^(totalCost h x+1)*j) :
    z%2=1 ∧ SameValuations h x z := by
  let k := totalCost h x
  have q : z%2=1 := by rw [Nat.pow_succ',Nat.mul_assoc] at e;omega
  obtain ⟨a,b,c⟩ := odd_clock o h
  have t := walk_lift k z (2*j)
  change x=z+2^(k+1)*j at e
  rw [Nat.pow_succ,Nat.mul_assoc] at e
  rw [← e,Nat.mul_comm _ (2*j),Nat.mul_assoc 2] at t
  have r : walk k x%2=1 := by unfold k;rw [a,c]
  have u : walk k z%2=1 := by rw [t.1] at r; omega
  have g : totalCost h z=k := (cost_iff q u).mp
    (show walk k z=walk k z ∧ oddCount k z=h from ⟨rfl,t.2.symm.trans b⟩) |>.2
  have s := valuations_lift h z j
  rw [g,Nat.pow_succ,Nat.mul_assoc,← e] at s
  exact ⟨q,s.flip⟩

theorem odd_first_iff (o : x%2=1) (h : Nat) :
    OddFirst x h ↔ ∀ z, z%2=1 → SameValuations h x z → x≤z := by
  constructor
  · intro a z q s
    rcases Nat.le_total x z with l|l
    · exact l
    obtain ⟨j,b⟩ := (valuations_class q l h).mp ⟨o,s.flip⟩
    rw [← s.cost] at b
    cases j with
    | zero => rw [Nat.mul_zero] at b;omega
    | succ j => rw [Nat.mul_succ] at b;have := a.2;omega
  intro p
  refine ⟨o,Nat.lt_of_not_ge (fun b => ?_)⟩
  let k := totalCost h x
  let z := x-2^(k+1)
  have l : x=z+2^(k+1)*1 := by unfold z k;rw [Nat.mul_one,Nat.sub_add_cancel b]
  have e := lower_word (h:=h) o l
  have := p z e.1 e.2
  have := Nat.two_pow_pos (k+1)
  rw [Nat.mul_one] at l
  omega

theorem odd_first_exists (o : x%2=1) (h : Nat) :
    ∃ z, OddFirst z h ∧ SameValuations h x z := by
  let d := 2^(totalCost h x+1)
  obtain ⟨q,r⟩ := lower_word (h:=h) o (Nat.mod_add_div x d).symm
  exact ⟨x%d,⟨q,by rw [← r.cost];exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩,r⟩

theorem OddFirst.unique (p : OddFirst x h) (q : OddFirst z h) (s : SameValuations h x z) :
    x=z := Nat.le_antisymm ((odd_first_iff p.1 _).mp p z q.1 s)
      ((odd_first_iff q.1 _).mp q x p.1 s.flip)

/-!
# Two families of valuation words

We can now state the comparison in terms of the odd map
throughout. Both families require the ballot inequalities.

* `Multiplier.EventualOdd` requires the off-trunk test on
  every sufficiently large start in the class.
* `Multiplier.StrictOdd` requires it on **every** start.

The first is exactly the winning-word condition.
For the second we need only add the minimum test on
the least start. This also gives an algorithm. Use the
[word test](results.html#r-small-loss) there, then
`Multiplier.shortOddTest` if necessary.

**Example.** The class $(1,1)$ has least start 7,
with $n=2$. The two checks succeed. The class
$(3,1)$ has least start 29, but the first ballot
inequality already fails since $8>3$.
-/

def EventualOdd (x h : Nat) := OddBallot x h ∧ ∃ B, ∀ z≥B,
  z%2=1 → SameValuations h x z → OffTrunk z h

def StrictOdd (x h : Nat) := OddBallot x h ∧ ∀ z,
  z%2=1 → SameValuations h x z → OffTrunk z h

theorem OddBallot.transfer (p : OddBallot x h) (s : SameValuations h x z) : OddBallot z h :=
  fun i l b => by rw [← (s.prefix l).cost];exact p i l b

theorem odd_safe (o : x%2=1) (p : ¬Loss x (totalCost h x))
    (q : z%2=1) (s : SameValuations h x z) (b : 2^totalCost h x≤z) : OffTrunk z h := by
  apply (off_trunk_iff q ((odd_ballot o p).transfer s)).mpr
  rw [syracuse_iff q,← s.cost]
  apply odd_prefix_large b
  rcases Nat.le_total x z with l|l
  · obtain ⟨j,e⟩ := (valuations_class o l h).mp ⟨q,s⟩
    rw [e,Nat.pow_succ,Nat.mul_assoc,loss_shift]
    exact p
  obtain ⟨j,e⟩ := (valuations_class q l h).mp ⟨o,s.flip⟩
  rw [← s.cost,Nat.pow_succ,Nat.mul_assoc] at e
  intro f
  have := (loss_shift (t:=totalCost h x) z (2*j)).mpr f
  rw [← e] at this
  exact p this

theorem eventual_odd_iff (o : x%2=1) (h : Nat) :
    EventualOdd x h ↔ ¬Loss x (totalCost h x) := by
  refine ⟨?_,fun p => ⟨odd_ballot o p,_,fun z b q s => odd_safe o p q s b⟩⟩
  rintro ⟨p,B,k⟩
  apply (odd_eventual_iff ..).mp
  intro m
  let j := B+m
  let z := x+2^(totalCost h x+1)*j
  have s : SameValuations h x z := valuations_lift ..
  have q : z%2=1 := odd_translate o ..
  have l : B≤z := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans
      (Nat.le_mul_of_pos_left j (Nat.two_pow_pos _)) (Nat.le_add_left ..))
  have f := (off_trunk_iff q (p.transfer s)).mp (k _ l q s)
  rw [syracuse_iff q,← s.cost] at f
  exact ⟨2*j,by unfold j;omega,by rw [show x+2^totalCost h x*(2*j)=z by
    unfold z;rw [Nat.pow_succ,Nat.mul_assoc]];exact f⟩

theorem strict_odd_iff (f : OddFirst x h) :
    StrictOdd x h ↔ EventualOdd x h ∧ SyracuseMinimum x h := by
  constructor
  · rintro ⟨p,k⟩
    have s := valuations_lift h x 0
    rw [Nat.mul_zero,Nat.add_zero] at s
    exact ⟨⟨p,0,fun _ _ => k _⟩,(off_trunk_iff f.1 p).mp (k x f.1 s)⟩
  rintro ⟨p,b⟩
  refine ⟨p.1,fun z q s => ?_⟩
  obtain ⟨j,r⟩ := (valuations_class f.1 ((odd_first_iff f.1 _).mp f z q s) h).mp ⟨q,s⟩
  cases j with
  | zero => rw [r,Nat.mul_zero,Nat.add_zero];exact b.off f.1
  | succ j =>
    refine odd_safe f.1 ((eventual_odd_iff f.1 _).mp p) q s ?_
    rw [r,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left ..)

/-!
# Counting a cylinder once

`Multiplier.OddException` singles out the least member
of each class in the first family but outside the second.
Split by the total $n=h+e$. The corresponding shortcut
exceptions are exactly those with odd start and odd
target (`Multiplier.exception_iff`). For $h>0$ only
$0\le e<h$ can occur.
-/

def OddException (h x : Nat) := OddFirst x h ∧ EventualOdd x h ∧ ¬StrictOdd x h

theorem exception_iff (h e x : Nat) :
    OddException h x ∧ totalCost h x=h+e ↔
      LiftException h e x ∧ x%2=1 ∧ walk (h+e) x%2=1 := by
  constructor
  · rintro ⟨⟨f,p,q⟩,b⟩
    have o := f.1
    obtain ⟨z,b',w⟩ := odd_clock o h
    rw [b] at z b'
    have a := (eventual_odd_iff o h).mp p
    rw [b] at a
    refine ⟨⟨by omega,b',a,fun s => q ((strict_odd_iff f).mpr ⟨p,?_⟩)⟩,o,by rw [z,w]⟩
    rwa [syracuse_iff o,b]
  rintro ⟨p,o,w⟩
  have t := ((cost_iff o w).mp ⟨rfl,p.2.1⟩).2
  have f : OddFirst x h := ⟨o,by rw [t,Nat.pow_succ];have := p.range;omega⟩
  have a := (eventual_odd_iff o h).mpr (by rw [t];exact p.2.2.1)
  exact ⟨⟨f,a,fun q => p.2.2.2 (by rw [← t,← syracuse_iff o];exact
    ((strict_odd_iff f).mp q).2)⟩,t⟩

theorem OddException.falls (p : OddException h x) (t : 0<h) :
    ∃ e<h, totalCost h x=h+e := by
  have a := WordGrowth.split_count (totalCost h x) x
  rw [(odd_clock p.1.1 h).2.1] at a
  exact ⟨_,((exception_iff ..).mp ⟨p,a.symm⟩).1.duration t,a.symm⟩

/-!
# Two words ending at 17

Here are the two sample verdicts. The first one concerns
infinitely many odd starts $7+8j$. Only 7 needs an
individual check. The second word fails on the first
jump for every start $29+32j$.
-/

theorem odd_class_examples :
    OddFirst 7 2 ∧ divisions 7=1 ∧ divisions (S 7)=1 ∧ shortOddTest 7 2 ∧
    OddFirst 29 2 ∧ divisions 29=3 ∧ divisions (S 29)=1 ∧
    3^1<2^totalCost 1 29 ∧ orbit S 2 7=17 ∧ orbit S 2 29=17 := by
  unfold OddFirst
  decide +kernel

theorem strict_seven : StrictOdd 7 2 := by
  have p : ¬Loss 7 2 := fun a =>
    (all_rises (x:=7) (t:=2) (by decide)) ((rejected_iff_loss ..).mpr a)
  have z : totalCost 2 7=2 := by decide +kernel
  have a := odd_class_examples.1
  rw [strict_odd_iff a,eventual_odd_iff a.1,syracuse_iff a.1,z]
  exact ⟨p,(short_odd_exact p (by decide)).mp odd_class_examples.2.2.2.1⟩

theorem fails_twenty_nine : ¬EventualOdd 29 2 := fun q =>
  Nat.not_lt_of_ge (Nat.le_of_lt (q.1 1 (by decide) (by decide))) (by decide +kernel)

/-!
# How much weight could be lost?

At fixed depth $h$, let $E_h$ be the fraction of odd
starts in exceptional cylinders. Weight each class by
its proportion among odd numbers. Modulo $2^{h+e+1}$
there are $2^{h+e}$ odd residues. Our class contributes
$2^{-(h+e)}$.

**Theorem (Mathlib).** For $h\ge2$ we have
$$
        E_h\le 160\cdot2^{-h},\qquad
        \lim_{h\to\infty} 2^h E_h=0.
$$
See the [finite sum and limit](results.html#r-odd-mass)
and [comparison with manuscript 167](related-work.html#lit-inverse).

To prove this, multiply by $2^h$. The count from
`Multiplier.small_list` leaves at most
$4/2^{\lfloor e/20\rfloor}$ at each $e$. Group the
terms in blocks of twenty. The resulting geometric
series sums to 160. The first $j$ blocks contribute
nothing once $h\ge8\cdot2^{40j}$ by the fall deadline.
The remaining sum is then at most $160/2^j$.

This answers a question about proportions among
classes, weighted by their size. For comparison,
the class with all $h$ valuations equal to one has
weight $2^{-h}$ on its own. A class with many falls
has much smaller weight.

## Exercise 26.2

**Statement.** Does the limit rule out an exceptional
word at every sufficiently large depth? What if we fix
the number of falls in advance?

<details class="proof" markdown="1">
<summary>Solution</summary>

A single exception with $e$ falls contributes $2^{-e}$
to $2^h E_h$. This rules out exceptions with bounded
$e$ for large enough $h$. The contribution could tend
to zero if $e$ grows with $h$. The limit permits that.

</details>

[Chapter 32](Chapter32.html) proves that the rescaled
fractions are summable. [Chapter 33](Chapter33.html)
excludes all exceptions through 646 odd steps using
one native check, whatever the valuations.

**Open question** Is $E_h$ ever positive? This asks
whether comparing all sufficiently large starts in an
odd cylinder can miss a failure at its least member.
Even equality of the two families at every depth
would leave the question of a fixed start winning
indefinitely.
-/

end Collatz.Multiplier

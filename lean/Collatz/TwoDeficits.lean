import Collatz.RivalStates

/-!
# Two missing rises

Suppose the reference word has two rises before every fall (`Spread.Spaced`).
Which rivals reach the same endpoint at the same time using $r$ fewer rises
(`Spread.Missing`)? With one fewer rise the rival can start only at $3x+1$ or
$3x+2$. With two fewer rises the complete set of possible formulas is
$$
9x+5,\quad 9x+6,\quad 9x+7,\quad 9x+9,\quad 9x+10.
$$
In particular $9x+8$ is missing. We will describe exactly when each of the
others occurs. The calculation allows arbitrarily many changes to the rest of
the path.

## Fifty-seven impossible states

For a deficit of one, the candidate indices $a$ from the last
section start at 0 and end at 12. For two they run from 0 to
38. Try rejecting 2 through 12 at the first level and 3 or
6 through 38 at the second. To close the list we also need
a few states at deficits three and four. The whole closure
check below uses kernel reduction.
-/

namespace Collatz.Spread

open State

/-- A finite list of rival states ruled out at every path length by checking both
possible next blocks. -/
def excluded : List State :=
  (List.range 11).map (fun i => ⟨1,i+2⟩) ++ [⟨2,3⟩] ++
  (List.range 33).map (fun i => ⟨2,i+6⟩) ++
  [0,18,27,41,48,54,68,72,81,95,102].map (fun d => ⟨3,d+7⟩) ++ [⟨4,204⟩]

theorem excludes : closed excluded=true := by decide +kernel

theorem first_states {t x y : Nat} (p : Spaced t x)
    (ep : walk t y=walk t x) (cnt : oddCount t x=oddCount t y+1) :
    y=3*x+1 ∨ y=3*x+2 := by
  obtain ⟨a,m⟩ := encode p ep cnt
  have b : a+1<4*3^1+2^1 := (valid p m).1
  have c : y+2^1=3^1*(x+1)+a := m.2.2
  by_cases l : a<2
  · omega
  have mem : (⟨1,a⟩ : State) ∈ (List.range 11).map (fun i => ⟨1,i+2⟩) :=
    List.mem_map.mpr ⟨a-2,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel (by omega : 2≤a)]⟩
  exact False.elim (reject excludes (by simp only [excluded,List.mem_append]; exact .inl (.inl (.inl (.inl mem)))) p m)

theorem second_states {t x y : Nat} (p : Spaced t x)
    (ep : walk t y=walk t x) (cnt : oddCount t x=oddCount t y+2) :
    y=9*x+5 ∨ y=9*x+6 ∨ y=9*x+7 ∨ y=9*x+9 ∨ y=9*x+10 := by
  obtain ⟨a,m⟩ := encode p ep cnt
  have b : a+1<4*3^2+2^2 := (valid p m).1
  have c : y+2^2=3^2*(x+1)+a := m.2.2
  by_cases bad : a=3 ∨ 6≤a
  · have mem : (⟨2,a⟩ : State) ∈ excluded := by
      rcases bad with rfl|le
      · simp [excluded]
      have h : (⟨2,a⟩ : State) ∈ (List.range 33).map (fun i => ⟨2,i+6⟩) :=
        List.mem_map.mpr ⟨a-6,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel le]⟩
      simp only [excluded,List.mem_append]
      exact .inl (.inl (.inr h))
    exact False.elim (reject excludes mem p m)
  omega

/-!
## Reading the surviving states

Use two kinds of block. Call the single rise $A$ and the
three-letter block $110$ by $B$. State $(0,0)$ means the
paths have met. The only way to finish from $(1,1)$ is to
read a $B$ and then at least one more block. All preceding
$A$ blocks preserve the state. This says exactly that the
word contains a fall before its last letter.
-/

/-- Starting from the proposed rival actually realizes this state for the
specified time and reference start. -/
def Possible (s : State) (t x : Nat) := s.Fits t x (s.start x)

theorem take_iff {t x : Nat} (p : Spaced t x) (pos : 0<t) {s q : State}
    (tr : s.take (block t x)=some q) :
    Possible s t x ↔ Possible q (t-block t x) (walk (block t x) x) := by
  obtain ⟨k,hk⟩ := block_lift p pos
  have form := (transfer hk (s.start_eq x) tr).2
  have eq := q.start_eq (walk (block t x) x)
  have val := Nat.add_right_cancel (form.trans eq.symm)
  unfold Possible
  have iff := fits_iff p pos (s.start_eq x)
  dsimp only at iff
  rw [iff]
  simp [tr,val]

theorem zero_ok (t x : Nat) : Possible ⟨0,0⟩ t x := by
  have h : State.start ⟨0,0⟩ x=x := by simp [start]
  rw [Possible,h,Fits]
  exact ⟨rfl,rfl,by simp⟩

theorem enough_steps {s : State} {t x : Nat} (h : Possible s t x) : s.r≤t := by
  have := WordGrowth.split_count t x
  have c := h.2.1
  omega

theorem block_cases (t x : Nat) : block t x=1 ∨ block t x=3 := by
  unfold block
  split <;> simp

theorem one_zero {t x : Nat} (p : Spaced t x) : Possible ⟨1,0⟩ t x ↔ 0<t := by
  refine ⟨fun h => enough_steps h,?_⟩
  intro pos
  have cases := block_cases t x
  have h : State.take ⟨1,0⟩ (block t x)=some ⟨0,0⟩ := by
    rcases cases with e|e <;> rw [e] <;> decide
  exact (take_iff p pos h).mpr (zero_ok _ _)

/-- A fall occurs strictly before the last step of the reference path. -/
def early (t x : Nat) := 0 < WordGrowth.falls (t-1) x

theorem block_one {t x : Nat} (p : Spaced t x) :
    early t x ↔ early (t-1) (walk 1 x) := by
  unfold early
  by_cases short : t≤1
  · rw [show t-1=0 by omega]
    simp [WordGrowth.falls]
  rw [show t-1=1+(t-1-1) by omega,WordGrowth.falls_add,
    show WordGrowth.falls 1 x=0 by simp [WordGrowth.falls,oddCount,p.head.1 (by omega)],
    Nat.zero_add]
  rw [show 1+(t-1-1)-1=t-1-1 by omega]

theorem block_three {t x : Nat} (p : Spaced t x) (three : block t x=3) :
    early t x ↔ 0<t-3 := by
  unfold block at three
  split at three
  · next h =>
      unfold early
      by_cases long : 0<t-3
      · have := Spacing.monotone (show 2+1≤t-1 by omega) x
        rw [WordGrowth.falls_add,show WordGrowth.falls 1 (walk 2 x)=1 by
          simp [WordGrowth.falls,oddCount,h.2]] at this
        omega
      have c := p.count (show t-1≤t by omega)
      omega
  omega

theorem one_one {t x : Nat} (p : Spaced t x) :
    Possible ⟨1,1⟩ t x ↔ early t x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases pos : 0<t
    · have tail := (p.next pos).2.2.2.1
      by_cases e : block t x=1
      · have tr : State.take ⟨1,1⟩ (block t x)=some ⟨1,1⟩ := by rw [e]; decide
        rw [take_iff p pos tr,ih _ (by omega) tail,e,← block_one p]
      have e3 : block t x=3 := (block_cases t x).resolve_left e
      have tr : State.take ⟨1,1⟩ (block t x)=some ⟨1,0⟩ := by rw [e3]; decide
      rw [take_iff p pos tr,one_zero tail,e3,block_three p e3]
    rw [show t=0 by omega]
    exact ⟨fun h => False.elim (Nat.not_succ_le_zero _ (enough_steps h)),by
      simp [early,WordGrowth.falls]⟩

theorem two_zero {t x : Nat} (p : Spaced t x) :
    Possible ⟨2,0⟩ t x ↔ 2≤t := by
  refine ⟨fun h => enough_steps h,?_⟩
  intro long
  have pos : 0<t := by omega
  have tail := (p.next pos).2.2.2.1
  have cases := block_cases t x
  rcases cases with e|e
  · have tr : State.take ⟨2,0⟩ (block t x)=some ⟨1,0⟩ := by rw [e]; decide
    rw [take_iff p pos tr,one_zero tail]
    omega
  have tr : State.take ⟨2,0⟩ (block t x)=some ⟨0,0⟩ := by rw [e]; decide
  exact (take_iff p pos tr).mpr (zero_ok _ _)

theorem two_one {t x : Nat} (p : Spaced t x) :
    Possible ⟨2,1⟩ t x ↔ 3≤t ∧ block t x=1 := by
  by_cases pos : 0<t
  · have tail := (p.next pos).2.2.2.1
    have cases := block_cases t x
    rcases cases with e|e
    · have tr : State.take ⟨2,1⟩ (block t x)=some ⟨2,0⟩ := by rw [e]; decide
      rw [take_iff p pos tr,two_zero tail]
      omega
    have tr : State.take ⟨2,1⟩ (block t x)=none := by rw [e]; decide
    refine ⟨?_,by omega⟩
    intro h
    obtain ⟨q,s,_⟩ := progress p pos h
    rw [tr] at s
    contradiction
  exact ⟨fun h => by have a : 2≤t := enough_steps h; omega,by omega⟩

theorem two_two {t x : Nat} (p : Spaced t x) :
    Possible ⟨2,2⟩ t x ↔ early t x := by
  by_cases pos : 0<t
  · have tail := (p.next pos).2.2.2.1
    have cases := block_cases t x
    rcases cases with e|e
    · have tr : State.take ⟨2,2⟩ (block t x)=some ⟨1,1⟩ := by rw [e]; decide
      rw [take_iff p pos tr,one_one tail,e,← block_one p]
    have tr : State.take ⟨2,2⟩ (block t x)=some ⟨1,0⟩ := by rw [e]; decide
    rw [take_iff p pos tr,one_zero tail,e,block_three p e]
  rw [show t=0 by omega]
  exact ⟨fun h => False.elim (Nat.not_succ_le_zero _ (enough_steps h)),by
    simp [early,WordGrowth.falls]⟩

theorem two_last {t x a : Nat} (p : Spaced t x) (choice : a=4 ∨ a=5) :
    Possible ⟨2,a⟩ t x ↔ block t x=3 ∧ early (t-3) (walk 3 x) := by
  by_cases pos : 0<t
  · have tail := (p.next pos).2.2.2.1
    rcases block_cases t x with e|e
    · refine ⟨?_,by omega⟩
      intro h
      obtain ⟨q,tr,m⟩ := progress p pos h
      refine False.elim (reject excludes ?_ tail m)
      rw [e] at tr
      rcases choice with rfl|rfl
      · have f : State.take ⟨2,4⟩ 1=some ⟨1,2⟩ := by decide
        rw [f] at tr
        rw [← Option.some.inj tr]
        decide
      have f : State.take ⟨2,5⟩ 1=some ⟨2,6⟩ := by decide
      rw [f] at tr
      rw [← Option.some.inj tr]
      decide
    have tr : State.take ⟨2,a⟩ (block t x)=some ⟨1,1⟩ := by
      rw [e]
      rcases choice with rfl|rfl <;> decide
    rw [take_iff p pos tr,one_one tail,e]
    simp
  have e : block t x=1 := by rw [block,ite_eq_right (by omega)]
  exact ⟨fun h => by have a : 2≤t := enough_steps h; omega,by omega⟩

/-- Arrival in the same time using exactly r fewer rises. -/
def Missing (t x y r : Nat) : Prop :=
  walk t y=walk t x ∧ oddCount t x=oddCount t y+r

theorem test {t x y : Nat} {s : State} (eq : y+2^s.r=3^s.r*(x+1)+s.a) :
    Missing t x y s.r ↔ Possible s t x := by
  have e := Nat.add_right_cancel (eq.trans (s.start_eq x).symm)
  rw [Possible,← e,Fits,Missing]
  simp [eq]

theorem one_missing {t x y : Nat} (p : Spaced t x) :
    Missing t x y 1 ↔
      (y=3*x+1 ∧ 0<t) ∨ (y=3*x+2 ∧ early t x) := by
  by_cases e : y=3*x+1
  · have h := test (t:=t) (x:=x) (s:=⟨1,0⟩) (y:=y) (by dsimp; omega)
    rw [← one_zero p,← h]
    simp [e]
  by_cases g : y=3*x+2
  · have h := test (t:=t) (x:=x) (s:=⟨1,1⟩) (y:=y) (by dsimp; omega)
    rw [← one_one p,← h]
    simp [g]
  exact ⟨fun h => by have := first_states p h.1 h.2; omega,by omega⟩

theorem two_missing {t x y : Nat} (p : Spaced t x) :
    Missing t x y 2 ↔
      (y=9*x+5 ∧ 2≤t) ∨
      (y=9*x+6 ∧ 3≤t ∧ block t x=1) ∨
      (y=9*x+7 ∧ early t x) ∨
      ((y=9*x+9 ∨ y=9*x+10) ∧ block t x=3 ∧ early (t-3) (walk 3 x)) := by
  by_cases a : y=9*x+5
  · rw [show Missing t x y 2 ↔ Possible ⟨2,0⟩ t x from
      test (s:=⟨2,0⟩) (by dsimp; omega),two_zero p]
    omega
  by_cases b : y=9*x+6
  · rw [show Missing t x y 2 ↔ Possible ⟨2,1⟩ t x from
      test (s:=⟨2,1⟩) (by dsimp; omega),two_one p]
    omega
  by_cases c : y=9*x+7
  · rw [show Missing t x y 2 ↔ Possible ⟨2,2⟩ t x from
      test (s:=⟨2,2⟩) (by dsimp; omega),two_two p]
    simp [c,Nat.add_left_cancel_iff]
  by_cases d : y=9*x+9
  · rw [show Missing t x y 2 ↔ Possible ⟨2,4⟩ t x from
      test (s:=⟨2,4⟩) (by dsimp; omega),two_last p (.inl rfl)]
    simp [d,Nat.add_left_cancel_iff]
  by_cases e : y=9*x+10
  · rw [show Missing t x y 2 ↔ Possible ⟨2,5⟩ t x from
      test (s:=⟨2,5⟩) (by dsimp; omega),two_last p (.inr rfl)]
    simp [e,Nat.add_left_cancel_iff]
  exact ⟨fun h => by have := second_states p h.1 h.2; omega,by omega⟩

/-!
## Seeing both neighbors of the gap

Take the ten steps from 27 to 182. Their word is $1101111101$.
The starts using one fewer rise are 82 and 83. Those using two
fewer are 248, 250, 252 and 253. In particular 250 and 252
both work, while 251 cannot work. The other formula $9x+6$
does occur on words starting with three rises, for example
the five steps from 7 to 20.
-/

theorem twenty_seven :
    walk 10 27=182 ∧
    (∀ y, Missing 10 27 y 1 ↔ y=82 ∨ y=83) ∧
    (∀ y, Missing 10 27 y 2 ↔ y=248 ∨ y=250 ∨ y=252 ∨ y=253) ∧
    Missing 5 7 69 2 := by
  have ev : ∀ i : Fin 10, walk i.val 27%2=0 → i.val=2 ∨ i.val=8 := by decide
  have p : Spaced 10 27 := by
    intro i hi e
    have a : i=2 ∨ i=8 := ev ⟨i,hi⟩ e
    refine ⟨by omega,?_⟩
    intro j lt hj f
    have b : j=2 ∨ j=8 := ev ⟨j,hj⟩ f
    omega
  refine ⟨by decide,?_,?_,by unfold Missing; decide⟩
  · intro y
    rw [one_missing p]
    have : early 10 27 := by unfold early; decide
    simp [this]
  intro y
  rw [two_missing p]
  have a : early 10 27 := by unfold early; decide
  have b : early (10-3) (walk 3 27) := by unfold early; decide
  have c : block 10 27=3 := by decide
  simp [a,b,c]

end Collatz.Spread

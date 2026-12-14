import Collatz.Landing

/-!
# Chapter overview

Return to the table in Chapter 1. In each column we found
the **largest** entry (`WordGrowth.M`). Now circle a number
the first time it appears anywhere in the table, and ignore
all its later occurrences. How many circles lie above a given
height? When do they appear?

Use the shortcut (`T`) on every start $0\le x<N$. We include
the fixed point zero to make complete blocks of residues.
Keep the initial column. The number of circles through step
$t$ is $V(N,t)$ (`FirstRows.volume`). A number seen in several
rows contributes just one, even if each row reaches it at a
different time.

There are two ways into the chapter. Follow the rows to see
[what an escaping trajectory would force](results.html#r-volume-height).
Or fix a possible destination and [look backwards](results.html#r-inverse-profile)
to find the smallest starting interval that could reach it.
This second view gives a distribution of heights and a
[time scale for very high states](results.html#r-depth-rate).
We can even [keep almost every circle](results.html#r-half-height)
and lose half their sum by discarding just the largest numbers.
None of the calculations assumes that all rows reach 1.

For the second question we must specify which quantities grow.
First we keep the height a fixed multiple of $N$. Later we
ask how large this multiple can get as we give the paths
more steps. A claim about **how many** different high values
occur can leave room for a few exceptionally high records.
-/

/-!
# Who got to this value first?

Here we return to the maximum problem of Chapter 3. To study
the **first** time a height is reached by anyone, we may
compare histories even when their numbers of odd steps differ.
Start every row below a cutoff $N$ at time zero. For each
state, retain its first appearance in this table. Break ties
by the least start (`FirstRows.First`).

Here is the useful part. If one row loses a comparison, it
loses every later one. The rival can simply take the same
additional steps. Thus the rows which still win at time $t$
form decreasing sets, and each represented state occurs once.

None of that uses arithmetic. We begin with an arbitrary map
$f$ on the naturals, including zero. For $T$ and $N=2^k$, all
winners at a positive time will have exactly $k$ bits.
-/

namespace Collatz.FirstRows

/-- Earliest arrival at the endpoint, with ties awarded to the least start. -/
def First (f : Nat → Nat) (N t x : Nat) : Prop :=
  x < N ∧ ∀ i ≤ t, ∀ y < N, orbit f i y = orbit f t x → i=t ∧ x≤y

instance (f : Nat → Nat) (N t : Nat) : DecidablePred (First f N t) := fun x => by
  unfold First
  infer_instance

/-- Both paths have a common suffix, possibly at different times. -/
def Meet (f : Nat → Nat) (x y : Nat) : Prop :=
  ∃ i j, orbit f i x = orbit f j y

/-- A fixed source continues winning forever. -/
def Permanent (f : Nat → Nat) (N x : Nat) : Prop :=
  ∀ t, First f N t x

variable {f : Nat → Nat} {N x y t i : Nat}

theorem initial (hx : x < N) (f : Nat → Nat) : First f N 0 x := by
  refine ⟨hx,?_⟩
  intro i le y _ e
  have h : i=0 := by omega
  subst i
  change y=x at e
  omega

theorem First.prefix (h : First f N t x) (le : i ≤ t) : First f N i x := by
  refine ⟨h.1,?_⟩
  intro j s y hy e
  have a : orbit f (j+(t-i)) y = orbit f t x := by
    rw [orbit_add,e,← orbit_add,Nat.add_sub_of_le le]
  have b := h.2 _ (by omega) y hy a
  omega

theorem First.outside (h : First f N t x) (p : 0<t) : N ≤ orbit f t x := by
  apply Nat.le_of_not_gt
  intro l
  have := h.2 0 (Nat.zero_le _) _ l rfl
  omega

theorem First.unique (h : First f N t x) (g : First f N i y)
    (e : orbit f t x = orbit f i y) : t=i ∧ x=y := by
  have a := h.2 i
  have b := g.2 t
  rcases Nat.le_total i t with le|le
  · have c := a le y g.1 e.symm
    have := b (by omega) x h.1 e
    omega
  have c := b le x h.1 e
  have := a (by omega) y g.1 e.symm
  omega

private theorem least {P : Nat → Prop} {n : Nat} (w : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, P j → i ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ j, j < n ∧ P j
    · obtain ⟨j,h,e⟩ := a
      obtain ⟨i,l,u,v⟩ := ih j h e
      exact ⟨i,by omega,u,v⟩
    exact ⟨n,Nat.le_refl _,w,fun j h => Nat.le_of_not_gt fun l => a ⟨j,l,h⟩⟩

theorem first_of (hx : x < N) (f : Nat → Nat) (t : Nat) :
    ∃ i y, i ≤ t ∧ First f N i y ∧ orbit f i y = orbit f t x := by
  let P (i y : Nat) := y<N ∧ orbit f i y = orbit f t x
  obtain ⟨i,le,⟨y,hy⟩,l⟩ := least (P:=fun i => ∃ y, P i y) (n:=t) ⟨x,hx,rfl⟩
  obtain ⟨z,_,hz,u⟩ := least (P:=P i) hy
  refine ⟨i,z,le,⟨hz.1,?_⟩,hz.2⟩
  intro j s v hv e
  have w : P j v := ⟨hv,e.trans hz.2⟩
  have := l j ⟨v,w⟩
  have eq : j=i := by omega
  exact ⟨eq,u v (eq ▸ w)⟩

/-!
## What can last forever?

Two rows are in the same component here if their paths eventually
meet (`FirstRows.Meet`). The paths may reach the common value at
different times. For example, from 3 and 5 this happens at times
1 and 0. After a meeting both paths have the same suffix.

Once the finite list of winning starts has stopped shrinking,
there is **exactly one** permanent winner for each escaping
component that meets the starting set. It can take a long time
to see the last deletion. One equality of consecutive lists
does not certify that this time has arrived.
-/

theorem Meet.refl (f : Nat → Nat) (x : Nat) : Meet f x x := ⟨0,0,rfl⟩

theorem Meet.symm (a : Meet f x y) : Meet f y x := by
  obtain ⟨i,j,h⟩ := a
  exact ⟨j,i,h.symm⟩

theorem Meet.trans {z : Nat} (a : Meet f x y) (b : Meet f y z) : Meet f x z := by
  obtain ⟨i,j,h⟩ := a
  obtain ⟨u,v,g⟩ := b
  exact ⟨i+u,v+j,by rw [orbit_add,h,orbit_comm,g,orbit_add]⟩

theorem Permanent.escapes (p : Permanent f N x) : Escapes f x := by
  rw [escapes_iff_no_repeat]
  rintro ⟨i,j,l,e⟩
  have := (p i).unique (p j) e
  omega

theorem Permanent.unique (p : Permanent f N x) (q : Permanent f N y)
    (m : Meet f x y) : x=y := by
  obtain ⟨i,j,h⟩ := m
  exact ((p i).unique (q j) h).2

theorem stable (f : Nat → Nat) (N : Nat) :
    ∃ s, ∀ t, s ≤ t → ∀ x, First f N t x ↔ Permanent f N x := by
  suffices ∀ m, ∃ s, ∀ x, x<m → First f N s x → Permanent f N x by
    obtain ⟨s,h⟩ := this N
    exact ⟨s,fun t le x => ⟨fun g => h x g.1 (g.prefix le),fun p => p t⟩⟩
  intro m
  induction m with
  | zero => exact ⟨0,fun _ h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨s,h⟩ := ih
    by_cases a : Permanent f N m
    · refine ⟨s,fun x lt g => ?_⟩
      by_cases e : x=m
      · rwa [e]
      exact h _ (by omega) g
    obtain ⟨t,l⟩ := Classical.not_forall.mp a
    refine ⟨s+t,fun x lt g => ?_⟩
    have p : x ≠ m := fun e => l (e ▸ g.prefix (by omega : t ≤ s+t))
    exact h _ (by omega) (g.prefix (by omega))

theorem finite_bound (f : Nat → Nat) (N : Nat) :
    ∃ B, ∀ x, x<N → f x ≤ B := by
  induction N with
  | zero => exact ⟨0,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B+f n,fun x lt => ?_⟩
    by_cases e : x=n
    · rw [e]; omega
    have := h x (by omega)
    omega

theorem finite_table (f : Nat → Nat) (N s : Nat) :
    ∃ B, ∀ x, x<N → ∀ i, i<s → orbit f i x ≤ B := by
  induction s with
  | zero => exact ⟨0,fun _ _ _ h => False.elim (by omega)⟩
  | succ s ih =>
    obtain ⟨B,h⟩ := ih
    obtain ⟨U,u⟩ := finite_bound (orbit f s) N
    refine ⟨B+U,fun x hx i hi => ?_⟩
    by_cases e : i=s
    · rw [e]; have := u _ hx; omega
    have := h x hx i (by omega)
    omega

theorem representative (hx : x<N) (a : Escapes f x) :
    ∃ y, Permanent f N y ∧ Meet f x y ∧
      ∀ z, Permanent f N z → Meet f x z → z=y := by
  obtain ⟨s,p⟩ := stable f N
  obtain ⟨B,b⟩ := finite_table f N s
  obtain ⟨t,u⟩ := a B
  obtain ⟨i,y,_,g,e⟩ := first_of hx f t
  have le : s ≤ i := Nat.le_of_not_gt fun l =>
    Nat.not_le_of_gt (u t (Nat.le_refl _)) (e ▸ b y g.1 i l)
  have py := (p _ le _).mp g
  have m : Meet f x y := ⟨t,i,e.symm⟩
  exact ⟨y,py,m,fun z q n => q.unique py (n.symm.trans m)⟩

theorem Meet.escapes (m : Meet f x y) (a : Escapes f y) : Escapes f x := by
  obtain ⟨i,j,h⟩ := m
  intro B
  obtain ⟨t,v⟩ := a B
  refine ⟨i+t,fun s le => ?_⟩
  have e : orbit f s x = orbit f (j+(s-i)) y := by
    rw [orbit_add,← h,← orbit_add,Nat.add_sub_of_le (by omega)]
  rw [e]
  exact v _ (by omega)

theorem none_iff (f : Nat → Nat) (N : Nat) :
    (∃ s, ∀ x, ¬ First f N s x) ↔ (∀ x, x<N → ¬ Escapes f x) := by
  constructor
  · rintro ⟨s,no⟩ x hx a
    obtain ⟨y,p,_⟩ := representative hx a
    exact no y (p s)
  intro no
  obtain ⟨s,p⟩ := stable f N
  exact ⟨s,fun x g => no _ g.1 ((p s (Nat.le_refl _) x).mp g).escapes⟩

end Collatz.FirstRows

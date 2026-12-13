import Collatz.Compression
import Collatz.Landing
import Collatz.WordGrowth

/-!
# How many returns are needed for a large excursion?

Count visits to $S$ at times $1,\ldots,t$ (`VisitPieces.arrivals`). The
starting point is free, and we can stop between visits. At most $J$ visits let
us split the path into at most $4J+4$ pieces (`VisitPieces.bounded`). The
chain (`VisitPieces.Chain`) preserves the endpoint, duration and number of odd
inputs.

Consider two climbs with a complicated walk between them. The second climb
requires the right low binary digits. The intervening walk affects those
digits, but one integer of controlled bit length can represent its effect.
This lets us account for both climbs using the same initial supply of bits.

Here is the resulting implication in the Mathlib project
(`CollatzAnalysis.many_visits`). Assume the stated form of the Subspace
Theorem (`CollatzAnalysis.SubspaceAtTwo`). For fixed $J$ and $\epsilon>0$, all
sufficiently large $x$ satisfy

$$
T^t(x)>x^{\log_2 3+\epsilon}\quad\Longrightarrow\quad
\text{more than }J\text{ arrivals by time }t.
$$

The assumption concerns approximation by linear forms. The implication holds
uniformly over $t$.
-/

namespace Collatz.VisitPieces

/-- One if this step ends in the section and zero otherwise. -/
def arriving (x : Nat) := if (T x)%27 = 20 then 1 else 0

/-- Count outputs in the section during $t$ steps from $x$. The initial state is excluded. -/
def arrivals : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => arriving x + arrivals t (T x)

theorem arrivals_add (s t x : Nat) :
    arrivals (s+t) x = arrivals s x + arrivals t (walk s x) := by
  induction s generalizing x with
  | zero => simp [arrivals,walk,orbit]
  | succ s ih =>
    rw [Nat.succ_add,arrivals,arrivals,ih,Nat.add_assoc]
    rfl

theorem before_last {x t : Nat} (h : ∀ i, 0 < i → i < t → ¬ InS (walk i x)) :
    arrivals t x ≤ 1 := by
  induction t generalizing x with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [arrivals]
    cases t with
    | zero => unfold arriving; rw [arrivals]; split <;> omega
    | succ t =>
      have hn : (T x)%27 ≠ 20 := h 1 (by decide) (by omega)
      rw [arriving,ite_eq_right hn,Nat.zero_add]
      exact ih (fun i hi lt => h (i+1) (by omega) (by omega))

/-- Visits to the section can cease if the orbit reaches 1. -/
theorem landing_count {x : Nat} (hx : 0 < x) (j : Nat) :
    arrivals (landingTime x j) x ≤ j := by
  induction j generalizing x with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    rw [landingTime,arrivals_add]
    have bound : arrivals (gap x) x ≤ 1 :=
      before_last fun i hi lt hit => (gap_spec hx).2.2.2 i hi lt (.inr hit)
    have h : arrivals (landingTime (landing x) j) (walk (gap x) x) ≤ j := ih (landing_pos hx)
    omega

/-!
## Four kinds of step

* **1** enters the section.
* **2** leaves residue 26. The next step, if present, enters the section.
* **3** goes from 26 to 26. This step always rises.
* **4** covers the ordinary steps.

In the absence of arrivals the kinds can only go down or repeat.
Only kinds 3 and 4 can repeat. We track two small functions on
residues. A grade pays for extra rises. A second weight bounds the
additive term in the equation for a whole ordinary stretch.
-/

/-- Classify a step from its two residues as an arrival, departure from 26, move
within 26, or another step. -/
def code (a b : Nat) :=
  if b = 20 then 1 else if a = 26 then (if b = 26 then 3 else 2) else 4

/-- The type of the actual shortcut step out of $x$, read modulo 27. -/
def kind (x : Nat) := code (x%27) (T x%27)

/-- A small integer assigned to each residue to control excess rises away from 26. -/
def levelOf (r : Nat) : Nat :=
  match r with
  | 26 => 0
  | 4 | 8 | 13 | 17 | 22 => 1
  | 2 | 5 | 11 | 14 | 20 | 23 => 2
  | _ => 3

/-- The level of $x$ modulo 27. Differences of levels cancel between successive steps. -/
def grade (x : Nat) := levelOf (x%27)

/-- The weight associated to a level for bounding the additive term in a piece of the path. -/
def weightOf : Nat → Nat
  | 0 => 343
  | 1 => 196
  | 2 => 112
  | _ => 64

/-- The weight of the actual state. Its largest possible value is 343. -/
def pot (x : Nat) := weightOf (grade x)

theorem ranges (x : Nat) : 1 ≤ kind x ∧ kind x ≤ 4 ∧ grade x ≤ 3 ∧ pot x ≤ 343 := by
  have h : ∀ i : Fin 27, levelOf i.val ≤ 3 ∧ weightOf (levelOf i.val) ≤ 343 := by decide
  refine ⟨?_,?_,h ⟨x%27,by omega⟩⟩ <;> unfold kind code <;> repeat' first | split | decide

private theorem table : ∀ i : Fin 108,
    (kind i.val = 3 → i.val % 2 = 1) ∧
    (kind i.val = 4 →
      2*(i.val%2) + grade (T i.val) ≤ 1 + grade i.val ∧
      3^(i.val%2) * pot i.val + (1-i.val%2) ≤ 2 * pot (T i.val)) ∧
    ((kind i.val = kind (T i.val) ∧ 3 ≤ kind i.val) ∨
      kind (T i.val)+1 ≤ kind i.val + 4*arriving i.val) := by
  decide +kernel

theorem step (x : Nat) :
    (kind x = 3 → x%2 = 1) ∧
    (kind x = 4 →
      2*(x%2) + grade (T x) ≤ 1 + grade x ∧
      3^(x%2)*pot x + (1-x%2) ≤ 2*pot (T x)) ∧
    ((kind x = kind (T x) ∧ 3 ≤ kind x) ∨
      kind (T x)+1 ≤ kind x + 4*arriving x) := by
  have h := table ⟨x%108,by omega⟩
  have a : T x % 54 = T (x%108) % 54 := by unfold T; split <;> split <;> omega
  have b : T (T x) % 27 = T (T (x%108)) % 27 := by
    rw [step_mod (T x),step_mod (T (x%108)),a]
  unfold kind arriving pot grade
  rw [b,show T x%27 = T (x%108)%27 by omega,
      show x%27 = x%108%27 by omega,show x%2 = x%108%2 by omega]
  exact h

/-!
## An equation for a piece

A piece has length $p$, $h$ odd inputs and correction $C$. Shift the
endpoints up by one. We then have
$$
 2^p(y+1)=3^h(x+1)+C.
$$
For an odd step, $C=0$. For an even step, $C=1$. For an ordinary
stretch the *same expression* evaluated at the starting weight
instead of $x+1$ is at most $2^p$ times the ending weight. Thus
$C\le343\cdot 2^p$, even for arbitrarily many switches of parity.
The two singleton types satisfy this bound directly.
-/

/-- A segment summarized by its length, number of odd inputs, shifted correction and type. -/
structure Piece where
  len : Nat
  odds : Nat
  corr : Nat
  tag : Nat

/-- The equations and inequalities a piece must satisfy to certify a transition from $x$ to $y$. -/
structure Link (x y : Nat) (a : Piece) : Prop where
  positive : 0 < a.len
  count : a.odds ≤ a.len
  starts : a.tag = kind x
  eqn : 2^a.len * (y+1) = 3^a.odds * (x+1) + a.corr
  self : a.tag = 3 → a.odds = a.len ∧ a.corr = 0
  ordinary : a.tag = 4 →
    2*a.odds + grade y ≤ a.len + grade x ∧
    3^a.odds*pot x + a.corr ≤ 2^a.len*pot y
  single : a.tag ≤ 2 → a.len = 1 ∧ a.corr ≤ 1

theorem Link.self_dvd {x y : Nat} {a : Piece} (h : Link x y a) (s : a.tag = 3) :
    2^a.len ∣ x+1 := by
  have p : Nat.Coprime (2^a.len) (3^a.odds) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply p.dvd_of_dvd_mul_left
  have e := h.eqn
  rw [(h.self s).2,Nat.add_zero] at e
  exact ⟨y+1,e.symm⟩

theorem Link.normal_count {x y : Nat} {a : Piece} (h : Link x y a) (s : a.tag ≠ 3) :
    2*a.odds ≤ a.len+3 := by
  have := h.starts
  have := ranges x
  by_cases e : a.tag = 4
  · have := (h.ordinary e).1
    omega
  · have := h.single (by omega)
    have := h.count
    omega

theorem Link.correction {x y : Nat} {a : Piece} (h : Link x y a) :
    a.corr ≤ 343 * 2^a.len := by
  by_cases s : a.tag = 3
  · rw [(h.self s).2]
    exact Nat.zero_le _
  by_cases e : a.tag = 4
  · have f := (h.ordinary e).2
    have b := Nat.mul_le_mul_left (2^a.len) (ranges y).2.2.2
    rw [Nat.mul_comm 343]
    omega
  · have := h.starts
    have := ranges x
    obtain ⟨l,k⟩ := h.single (by omega)
    rw [l]
    exact Nat.le_trans k (by decide)

/-- Summarize the single shortcut step from $x$ as a piece. -/
def one (x : Nat) : Piece := ⟨1,x%2,1-x%2,kind x⟩

theorem one_link (x : Nat) : Link x (T x) (one x) := by
  have facts := step x
  unfold one
  constructor <;> dsimp only
  · decide
  · omega
  · rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with b|b <;>
      unfold T <;> rw [b] <;> simp <;> omega
  · intro e
    have := facts.1 e
    omega
  · exact facts.2.1
  · intro _
    omega

/-- Prepend the step from $x$ to an existing piece, updating its length, odd count
and correction. -/
def extend (x : Nat) (a : Piece) : Piece :=
  ⟨a.len+1,a.odds+x%2,3^a.odds*(1-x%2)+2*a.corr,kind x⟩

private theorem join_eq (p h c z u v b : Nat)
    (first : 2*u = 3^b*z + (1-b)) (rest : 2^p*v = 3^h*u+c) :
    2^(p+1)*v = 3^(h+b)*z + (3^h*(1-b)+2*c) := by
  rw [Nat.pow_succ',Nat.mul_assoc,rest,Nat.mul_add,Nat.mul_left_comm 2,first,
      Nat.mul_add,← Nat.mul_assoc,← Nat.pow_add,Nat.add_assoc]

private theorem join_le (p h c z u v b : Nat)
    (first : 3^b*z + (1-b) ≤ 2*u) (rest : 3^h*u+c ≤ 2^p*v) :
    3^(h+b)*z + (3^h*(1-b)+2*c) ≤ 2^(p+1)*v := by
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_add,Nat.mul_assoc,← Nat.add_assoc,
      ← Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ first) _)
  rw [Nat.mul_left_comm _ 2,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ rest

theorem Link.extend_first {x y : Nat} {a : Piece} (h : Link (T x) y a)
    (merge : kind x = kind (T x) ∧ 3 ≤ kind x) : Link x y (extend x a) := by
  have tag : a.tag = kind x := h.starts.trans merge.1.symm
  have first := one_link x
  unfold extend
  constructor <;> dsimp only
  · omega
  · have := h.count
    omega
  · exact join_eq _ _ _ _ _ _ _ first.eqn h.eqn
  · intro e
    obtain ⟨a1,a2⟩ := h.self (tag.trans e)
    rw [(step x).1 e,a1,a2]
    simp
  · intro e
    obtain ⟨m,n⟩ := (step x).2.1 e
    obtain ⟨r,s⟩ := h.ordinary (tag.trans e)
    exact ⟨by omega,join_le _ _ _ _ _ _ _ n s⟩
  · omega

/-!
## The number of equations

Keep a list of pieces in time order. We build it by prepending
one step. When that step continues the first stretch we combine
the equations. Otherwise the kind must have gone down by at least
one, unless the step marks a visit. Starting with at most four
units and adding four per visit therefore pays for every piece.

We keep both the true odd count and the duration of the stretches
$26\to26$. The latter distinguishes long runs of rises from other
ways of producing an odd input.
-/

/-- A sequence of certified links in which each endpoint is the start of the next link. -/
inductive Chain : Nat → Nat → List Piece → Prop
  | nil (x : Nat) : Chain x x []
  | cons {x y z : Nat} {a : Piece} {w : List Piece} :
      Link x y a → Chain y z w → Chain x z (a::w)

/-- Total shortcut time in a list of pieces. -/
def duration (w : List Piece) := (w.map Piece.len).sum

/-- Total number of odd inputs across the list of pieces. -/
def rises (w : List Piece) := (w.map Piece.odds).sum

/-- Count the length of this piece only if it stays in residue 26. -/
def charged (a : Piece) := if a.tag = 3 then a.len else 0

/-- Total time in pieces tagged as climbs within residue 26. -/
def climbs (w : List Piece) := (w.map charged).sum

/-- Count actual shortcut steps going from residue 26 back to 26. -/
def selfSteps : Nat → Nat → Nat
  | 0, _ => 0
  | t+1,x => (if kind x = 3 then 1 else 0) + selfSteps t (T x)

private theorem prepend_step {x z : Nat} {w : List Piece} (ch : Chain (T x) z w)
    {m : Nat} (len : w.length ≤ kind (T x)+4*m) :
    ∃ l, Chain x z l ∧ l.length ≤ kind x + 4*(arriving x + m) ∧
      duration l = duration w + 1 ∧ rises l = x%2 + rises w ∧
      climbs l = (if kind x = 3 then 1 else 0) + climbs w := by
  cases ch with
  | nil =>
    refine ⟨[one x],.cons (one_link x) (.nil _),?_,rfl,?_,?_⟩
    · have := (ranges x).1
      simp only [List.length_cons,List.length_nil]
      omega
    · rfl
    · simp [climbs,charged,one]
  | @cons _ y z a w h tail =>
    rcases (step x).2.2 with join | down
    · refine ⟨extend x a::w,.cons (h.extend_first join) tail,?_,?_,?_,?_⟩
      · simp only [List.length_cons] at len ⊢
        omega
      · simp only [duration,List.map_cons,List.sum_cons,extend]
        omega
      · simp only [rises,List.map_cons,List.sum_cons,extend]
        omega
      · simp only [climbs,List.map_cons,List.sum_cons,charged,extend,h.starts,← join.1]
        split <;> omega
    · refine ⟨one x::a::w,.cons (one_link x) (.cons h tail),?_,?_,rfl,rfl⟩
      · simp only [List.length_cons] at len ⊢
        omega
      · simp [duration,one,Nat.add_comm]

theorem pieces (t x : Nat) :
    ∃ w, Chain x (walk t x) w ∧ w.length ≤ kind x + 4*arrivals t x ∧
      duration w = t ∧ rises w = oddCount t x ∧ climbs w = selfSteps t x := by
  induction t generalizing x with
  | zero => exact ⟨[],.nil _,Nat.zero_le _,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨w,ch,len,d,r,c⟩ := ih (T x)
    obtain ⟨l,path,b,h1,h2,h3⟩ := prepend_step ch len
    exact ⟨l,path,b,by rw [h1,d],by rw [h2,r,oddCount],by rw [h3,c,selfSteps]⟩

theorem bounded {t x J : Nat} (vis : arrivals t x ≤ J) :
    ∃ w, Chain x (walk t x) w ∧ w.length ≤ 4*J+4 ∧
      duration w = t ∧ rises w = oddCount t x ∧ climbs w = selfSteps t x := by
  obtain ⟨w,ch,n,d,r,c⟩ := pieces t x
  have := (ranges x).2.1
  exact ⟨w,ch,by omega,d,r,c⟩

theorem Chain.counts {x z : Nat} {w : List Piece} (ch : Chain x z w) :
    climbs w ≤ duration w ∧ rises w ≤ duration w ∧
    2*rises w ≤ duration w + climbs w + 3*w.length := by
  induction ch with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | @cons x y z a w h tail ih =>
    have := h.count
    simp only [climbs,rises,duration,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    have top : charged a ≤ a.len ∧ 2*a.odds ≤ a.len+charged a+3 := by
      unfold charged
      split
      · omega
      · have := h.normal_count (by assumption)
        omega
    omega

/-!
## A second count, with no loss per piece

There is a shortcut to a sharper count. Keep the grade through every
step, and charge two extra units at each arrival. Only the three
residues $4,13,22$ can make an arrival in a single step. These have
grade one and cannot be reached by a rise. A single bit remembers
whether we are in one of them. Hence every arrival after the first
requires a fall.

For a target at time $k+3n$ from Chapter 3, even the most favorable
distribution of the $n$ falls needs at least $k-n-3$ steps from 26
to 26. If only $J$ arrivals occur, we need at least $k+n-2J-3$ such
steps. We will use the actual count in the divisibility argument.
-/

open WordGrowth (falls split_count score)

/-- Flag the three residues from which some choice of parity gives an arrival in one step. -/
def readyCode (r : Nat) : Nat :=
  match r with
  | 4 | 13 | 22 => 1
  | _ => 0

/-- The flag for the current state. It records an opportunity to enter the section. -/
def ready (x : Nat) := readyCode (x%27)

private theorem count_table : ∀ i : Fin 54,
    2*(i.val%2) + grade (T i.val) ≤
      1 + grade i.val + (if kind i.val = 3 then 1 else 0) + 2*arriving i.val ∧
    arriving i.val + ready (T i.val) + i.val%2 ≤ 1 + ready i.val ∧
    grade i.val + 2*ready i.val ≤ 3 := by
  decide +kernel

theorem charge (x : Nat) :
    2*(x%2) + grade (T x) ≤
      1 + grade x + (if kind x = 3 then 1 else 0) + 2*arriving x ∧
    arriving x + ready (T x) + x%2 ≤ 1 + ready x ∧
    grade x + 2*ready x ≤ 3 := by
  unfold grade kind arriving ready
  rw [step_mod x,show x%27 = x%54%27 by omega,show x%2 = x%54%2 by omega]
  exact count_table ⟨x%54,by omega⟩

theorem visit_balance (t x : Nat) :
    2*oddCount t x + grade (walk t x) ≤ t + grade x + selfSteps t x + 2*arrivals t x ∧
    arrivals t x + ready (walk t x) ≤ falls t x + ready x := by
  induction t generalizing x with
  | zero => simp [walk,orbit,oddCount,arrivals,selfSteps,falls]
  | succ t ih =>
    have := charge x
    have := ih (T x)
    have := split_count t (T x)
    have p := split_count (t+1) x
    rw [oddCount] at p
    rw [arrivals,oddCount,selfSteps,show walk (t+1) x = walk t (T x) from rfl]
    omega

theorem score_needs_climbs {k n x : Nat} (good : 0 ≤ score k (k+3*n) x) :
    k+n ≤ selfSteps (k+3*n) x + 2*arrivals (k+3*n) x + 3 ∧
    k ≤ selfSteps (k+3*n) x + n + 3 := by
  have := visit_balance (k+3*n) x
  have := split_count (k+3*n) x
  have := (WordGrowth.score_iff k n x).mp good
  have := (charge x).2.2
  omega

end Collatz.VisitPieces

import Collatz.FirstWinner

/-!
# Chapter overview

[Chapter 22](Chapter22.html) added up many first appearances.
A single escaping path could be invisible in those estimates.
Can we follow one integer $x$ as the number of steps grows?

Look at the starts $x+j2^n$ for $0\le j<M$ and $x<2^n$.
They all take the same parity steps as $x$ for $n$ iterations.
The $j$th copy has a different endpoint. It counts as first
(`FirstRows.First`) if nobody in $[0,M2^n)$ reaches that endpoint
sooner and no smaller start ties its time. The earlier test
in [Chapter 21](results.html#r-last-row) used $M=3^n$
(`Multiplier.topRow`).

Here is the surprise. For each fixed positive $x$, a single
rational cutoff eventually decides **all** the copies at once,
for **every** $M$. This lets us use a fixed period count
when we reformulate boundedness. The depth at which this
happens is part of the conclusion. We do not have a way to
recognize it as we iterate.
-/

/-!
# A finite set of earlier rivals

The idea works for any escaping trajectory (`Escapes`).
We say $v$ is ahead at time $n$ if it reaches $T^n(x)$
in fewer than $n$ steps (`Multiplier.Ahead`). Once ahead,
it stays ahead. For finitely many possible rivals we can
therefore choose a common time by which every rival that
ever gets ahead has done so. An escaping trajectory never
repeats, so the lead of any one rival must stay constant.

The first lemmas work for every deterministic map of
the natural numbers. Finiteness here is an existence
argument. Watching a finite number of paths still leaves
open whether two of them will meet.
-/

namespace Collatz.Multiplier

open FirstRows BandRecord

variable {x v m n : Nat}

/-- The rival has reached the same state strictly sooner. -/
def Ahead (f : Nat → Nat) (x v n : Nat) :=
  ∃ s, s<n ∧ orbit f s v=orbit f n x

theorem Ahead.later {f : Nat → Nat} (h : Ahead f x v m) (b : m≤n) :
    Ahead f x v n := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b
  exact ⟨s+d,by omega,by rw [orbit_add,orbit_add,e]⟩

theorem finite_arrivals (f : Nat → Nat) (x K : Nat) :
    ∃ m, ∀ v<K, ∀ n, Ahead f x v n → Ahead f x v m := by
  induction K with
  | zero => exact ⟨0,by intro v l;omega⟩
  | succ K ih =>
    obtain ⟨m,p⟩ := ih
    by_cases h : ∃ n, Ahead f x K n
    · obtain ⟨r,a⟩ := h
      refine ⟨m+r,fun v l n b => ?_⟩
      by_cases t : v=K
      · subst v
        exact a.later (by omega)
      exact (p v (by omega) n b).later (by omega)
    refine ⟨m,fun v l n b => ?_⟩
    by_cases t : v=K
    · subst v
      exact (h ⟨n,b⟩).elim
    exact p v (by omega) n b

theorem equal_dates {f : Nat → Nat} (h : Escapes f v)
    (a : orbit f m v=orbit f n v) : m=n := by
  rcases Nat.lt_trichotomy m n with l|l|l
  · exact ((escapes_iff_no_repeat ..).mp h ⟨m,n,l,a⟩).elim
  · exact l
  exact ((escapes_iff_no_repeat ..).mp h ⟨n,m,l,a.symm⟩).elim

theorem fixed_offset {f : Nat → Nat} {r s d : Nat} (h : Escapes f x)
    (a : orbit f r v=orbit f m x) (b : orbit f s v=orbit f (m+d) x) : s=r+d := by
  have e : Meet f v x := ⟨r,m,a⟩
  apply equal_dates (e.escapes h)
  rw [b,orbit_add,orbit_add,a]

/-!
## Why only finitely many rivals matter

Set $H_n=3^{h_n(x)}$, where $h_n(x)$ counts rises. Our
multiplier is $H_n/2^n$. Write $B_n$ for the best earlier
multiplier times $2^n$ (`Multiplier.previous` at the endpoint).
We compare multipliers before breaking ties.

Choose a time $i>0$ after which the escaping path always stays
above $2^{500}$. Put $z=T^i(x)$. At time $n=i+j$ the path of
length $j$ from $z$ is itself an earlier arrival. The best
earlier arrival (`Multiplier.Attains`) does at least as well.
The [bound on a simple high path](results.html#r-arc-charge)
then puts its start $v$ below or at $10z/9$. This comparison
uses $z$, even if the original $x$ comes from far below the
threshold.
-/

/-- The endpoint and multiplier test for a best strictly earlier path. -/
def Attains (x n v s : Nat) :=
  s<n ∧ walk s v=walk n x ∧ 2^n * 3^oddCount s v=2^s*previous n (walk n x)

theorem has_earlier (a : 0<n) (x : Nat) : ∃ v s, Attains x n v s :=
  before_witness a

theorem best_before {s j z : Nat} (a : Attains x n v s) (t : j<n)
    (e : walk j z=walk n x) : 3^oddCount j z * 2^s ≤ 3^oddCount s v * 2^j := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  calc
    _ = 2^s * (2^n * 3^oddCount j z) := by ac_rfl
    _ ≤ 2^s * (2^j * previous n (walk n x)) :=
      Nat.mul_le_mul_left _ (before_bound t e)
    _ = 2^j * (2^s * previous n (walk n x)) := by ac_rfl
    _ = _ := by rw [← a.2.2];ac_rfl

theorem high_after (esc : Escapes T x) :
    ∃ i, 0<i ∧ ∀ j, 9*(2^j*walk (i+j) x)≤10*(3^oddCount j (walk i x)*walk i x) := by
  obtain ⟨m,f⟩ := esc (2^500)
  let i := m+1
  have e : Meet T (walk i x) x := ⟨0,i,rfl⟩
  have p := e.escapes esc
  refine ⟨i,by omega,fun j => ?_⟩
  rw [show walk (i+j) x=walk j (walk i x) from orbit_add ..]
  apply arc_at_500
  · intro t _
    unfold walk
    rw [← orbit_add]
    exact Nat.le_of_lt (f (i+t) (by omega))
  intro a b l _ r
  exact (escapes_iff_no_repeat ..).mp p ⟨a,b,l,r⟩

theorem finite_earlier_sources (esc : Escapes T x) :
    ∃ i K, 0<i ∧ ∀ n, i≤n → ∀ v s, Attains x n v s → v<K := by
  obtain ⟨i,p,h⟩ := high_after esc
  refine ⟨i,10*walk i x+1,p,fun n l v s a => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : walk j (walk i x)=walk (i+j) x := (orbit_add ..).symm
  have w := best_before a (by omega : j<i+j) e
  have d := h j
  rw [← e] at d
  have := source_bound (a.2.1.trans e.symm) w d
  omega

theorem earlier_ready (esc : Escapes T x) :
    ∃ m, 0<m ∧ ∀ d v s, Attains x (m+d) v s →
      ∃ r, r<m ∧ walk r v=walk m x ∧ s=r+d := by
  obtain ⟨i,K,p,h⟩ := finite_earlier_sources esc
  obtain ⟨k,g⟩ := finite_arrivals T x K
  refine ⟨i+k,by omega,fun d v s a => ?_⟩
  have b := h _ (by omega : i≤i+k+d) v s a
  have u : Ahead T x v (i+k) := (g v b (i+k+d) ⟨s,a.1,a.2.1⟩).later (by omega)
  obtain ⟨r,l,w⟩ := u
  exact ⟨r,l,w,fixed_offset esc w a.2.1⟩

/-!
## One date after which the ratio is constant

Let $m$ be the common date for this finite set of rivals.
Any best earlier rival at $m+d$ was already ahead at $m$
with exactly the same time offset. The common last $d$
steps multiply both path multipliers by the same number.
Therefore its earlier comparison could already be made at
$m$. In the other direction, the best rival at $m$ can
follow the same $d$ steps.

In integer units both $B_m$ and $H_m$ acquire the same
factor $3^h$, where $h$ counts rises in the common suffix.
Hence $B_n/H_n$ is constant from $m$ on. We have made
no assumption that $x$ wins.
-/

theorem carry_equation {r d P : Nat} (e : walk r v=walk m x)
    (q : 2^(m+d)*3^oddCount (r+d) v=2^(r+d)*P) :
    2^m*3^oddCount r v*3^oddCount d (walk m x)=2^r*P := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
  rw [oddCount_add,e,Nat.pow_add, Nat.pow_add, Nat.pow_add] at q
  calc
    _ = 2^m*2^d*(3^oddCount r v*3^oddCount d (walk m x)) := by ac_rfl
    _ = _ := q
    _ = _ := by ac_rfl

theorem carry_previous (x m d : Nat) (p : 0<m) :
    previous m (walk m x)*3^oddCount d (walk m x) ≤
      previous (m+d) (walk (m+d) x) := by
  obtain ⟨v,r,h,e,a⟩ := before_witness (y:=walk m x) p
  have f : walk (r+d) v=walk (m+d) x := by
    unfold walk at *
    rw [orbit_add,orbit_add,e]
  have g := before_bound (by omega : r+d<m+d) f
  rw [oddCount_add,e,Nat.pow_add, Nat.pow_add, Nat.pow_add] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (r+d))
  rw [Nat.pow_add]
  calc
    _ = 2^d*((2^r*previous m (walk m x))*3^oddCount d (walk m x)) := by ac_rfl
    _ = 2^m*2^d*(3^oddCount r v*3^oddCount d (walk m x)) := by rw [← a];ac_rfl
    _ ≤ _ := g

theorem stable_previous (esc : Escapes T x) :
    ∃ m, 0<m ∧ ∀ d, previous (m+d) (walk (m+d) x) =
      previous m (walk m x)*3^oddCount d (walk m x) := by
  obtain ⟨m,p,h⟩ := earlier_ready esc
  refine ⟨m,p,fun d => Nat.le_antisymm ?_ (carry_previous x m d p)⟩
  obtain ⟨v,s,a⟩ := has_earlier (by omega : 0<m+d) x
  obtain ⟨r,l,e,rfl⟩ := h d v s a
  have b := carry_equation (d:=d) e a.2.2
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  rw [← b,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (before_bound l e)

theorem stable_ratio (esc : Escapes T x) :
    ∃ m, 0<m ∧ ∀ n, m≤n →
      3^oddCount m x * previous n (walk n x) = previous m (walk m x)*3^oddCount n x := by
  obtain ⟨m,p,e⟩ := stable_previous esc
  refine ⟨m,p,fun n l => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [e,oddCount_add,Nat.pow_add]
  ac_rfl

/-!
## The endpoint fraction goes to zero

The same high tail bounds the additive correction. There
is a constant $C$ depending on the path with
$2^n T^n(x)\le C H_n$ for all sufficiently large $n$.
In particular $T^n(x)/H_n$ becomes smaller than $1/D$
for any fixed positive integer $D$. Next take $D$ to be
the denominator in our constant ratio. This will let us
decide the copies by integer arithmetic.
-/

theorem bounded_correction (esc : Escapes T x) :
    ∃ i C, ∀ n, i≤n → 2^n*walk n x ≤ C*3^oddCount n x := by
  obtain ⟨i,_,h⟩ := high_after esc
  refine ⟨i,2^i*(10*walk i x),fun n l => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.pow_add,oddCount_add,Nat.pow_add]
  have a : 2^j*walk (i+j) x ≤ 10*(3^oddCount j (walk i x)*walk i x) := by
    have := h j
    omega
  calc
    _ = 2^i*(2^j*walk (i+j) x) := Nat.mul_assoc _ _ _
    _ ≤ 2^i*(10*(3^oddCount j (walk i x)*walk i x)) := Nat.mul_le_mul_left _ a
    _ = 2^i*(10*walk i x)*3^oddCount j (walk i x) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      simpa using Nat.mul_le_mul_right (3^oddCount j (walk i x))
        (Nat.pow_pos (n:=oddCount i x) (by decide : 0<3)))

theorem tiny_endpoint (esc : Escapes T x) (D : Nat) :
    ∃ m, ∀ n, m≤n → D*walk n x < 3^oddCount n x := by
  obtain ⟨i,C,h⟩ := bounded_correction esc
  refine ⟨i+D*C,fun n l => ?_⟩
  apply Nat.lt_of_mul_lt_mul_left
  calc
    2^n*(D*walk n x) = D*(2^n*walk n x) := by ac_rfl
    _ ≤ D*(C*3^oddCount n x) := Nat.mul_le_mul_left _ (h n (by omega))
    _ = D*C*3^oddCount n x := (Nat.mul_assoc ..).symm
    _ < 2^n*3^oddCount n x := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt (by omega : D*C≤n) Nat.lt_two_pow_self)
      (Nat.pow_pos (by decide : 0<3))

end Collatz.Multiplier

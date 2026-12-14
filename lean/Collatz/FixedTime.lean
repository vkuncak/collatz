import Collatz.Basic

/-!
# How high can we be at a fixed time?

Write down all the positive integers with $k$ binary digits. Advance each one
by the shortcut rule $T$, one step at a time. After step $t$, which value is
largest? For $k\ge1$ the **fixed-time maximum** (`WordGrowth.M`) is

$$
\boxed{M(k,t)=\max_{2^{k-1}\le x<2^k} T^t(x).}
$$

We read the largest value after **exactly** $t$ steps.
We keep applying $T$ even after a visit to 1. For example, with three
binary digits the possible starts are 4, 5, 6 and 7. Read each row
across for a single orbit and each column down for a single time.

$$
\begin{array}{c|rrrrr}
 & t=0 & 1 & 2 & 3 & 4\\ \hline
 x=4 &4&2&1&2&1\\
 x=5 &5&8&4&2&1\\
 x=6 &6&3&5&8&4\\
 x=7 &7&11&17&26&13\\ \hline
 M(3,t)&7&11&17&26&13
\end{array}
$$

The last two columns show why the time convention matters.
By time 4 somebody has already reached 26. **At** time 4 the
largest value is 13. A different start can take the lead, too.
With five bits, 31 reaches 242 at step 5. At step 8 it has fallen
to 91, while 27 has just reached 242.

## Defining a maximum in Lean

The starting interval is the set of $k$-bit numbers (`WordGrowth.bits`). The
function `WordGrowth.bandMax` makes a score comparable on that band. Its
helper `scan f a r` compares the values of $f$ from $a$ through $a+r$,
including both ends. Here $f(x)=T^t(x)$ and we scan $2^{k-1}$ starts. The
proof has two jobs. Some start must attain the answer and every start must be
bounded by it (`WordGrowth.maximum`). This specification leaves room for ties
and for faster searches later.
-/

namespace Collatz.WordGrowth

/-- The positive integer $x$ has exactly $k$ binary digits. For $k=3$ the
possibilities are 4 through 7. -/
def bits (k x : Nat) : Prop := 2^(k-1) ≤ x ∧ x < 2^k

private def scan (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => f a
  | r+1 => max (scan f a r) (f (a+r+1))

private theorem scan_spec (f : Nat → Nat) (a r : Nat) :
    (∃ x, a ≤ x ∧ x ≤ a+r ∧ scan f a r = f x) ∧
    ∀ x, a ≤ x → x ≤ a+r → f x ≤ scan f a r := by
  induction r with
  | zero =>
    refine ⟨⟨a,by omega,by omega,rfl⟩,?_⟩
    intro x lo hi
    rw [show x = a by omega, scan]
    exact Nat.le_refl _
  | succ r ih =>
    rw [scan]
    constructor
    · obtain ⟨x,lo,hi,e⟩ := ih.1
      by_cases h : f (a+r+1) ≤ scan f a r
      · exact ⟨x,lo,by omega,by omega⟩
      · exact ⟨a+r+1,by omega,by omega,by omega⟩
    · intro x lo hi
      by_cases h : x ≤ a+r
      · have := ih.2 x lo h
        omega
      · rw [show x = a+r+1 by omega]
        omega

/-- The same starting band for any numerical score, including the two clocks in Chapter 3. -/
def bandMax (k : Nat) (f : Nat → Nat) := scan f (2^(k-1)) (2^(k-1)-1)

theorem band_spec {k : Nat} (hk : 0 < k) (f : Nat → Nat) :
    (∃ x, bits k x ∧ bandMax k f = f x) ∧
    ∀ x, bits k x → f x ≤ bandMax k f := by
  have p := Nat.two_pow_pos (k-1)
  have q : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  obtain ⟨⟨x,a,b,h⟩,all⟩ := scan_spec f (2^(k-1)) (2^(k-1)-1)
  refine ⟨⟨x,⟨a,by omega⟩,h⟩,?_⟩
  rintro y ⟨lo,hi⟩
  exact all y lo (by omega)

/-- Maximum at time $t$ among $k$-bit positive starts. We use $k>0$. -/
def M (k t : Nat) := bandMax k (walk t)

theorem maximum {k : Nat} (hk : 0 < k) (t : Nat) :
    (∃ x, bits k x ∧ M k t = walk t x) ∧
    ∀ x, bits k x → walk t x ≤ M k t := band_spec hk _

theorem five_bits :
    M 5 5 = 242 ∧ walk 5 31 = 242 ∧ M 5 8 = 242 ∧
      walk 8 27 = 242 ∧ walk 8 31 = 91 := by
  decide +kernel

/-!
## What does the literature maximize?

Kontorovich and Lagarias call the largest value **along a row** the
maximum excursion. Write it here as $H(x)=\sup_{t\ge0}T^t(x)$,
allowing infinity. They use the same shortcut $T$. Their
[Definitions 2.6–2.7 and Table 2](https://arxiv.org/abs/0910.1944)
include the record $H(27)=4616$. We saw only its first eight steps
above. Taking the largest entry in the entire board in either order
gives

$$
\sup_{t\ge0} M(k,t) = \max_{2^{k-1}\le x<2^k} H(x).
$$

Lean expresses this equality one integer threshold $B$ at a time.
It holds even if a row is unbounded. A column reaches $B$ if and
only if some row reaches $B$.
-/

theorem excursion_iff {k : Nat} (hk : 0 < k) (B : Nat) :
    (∃ t, B ≤ M k t) ↔ ∃ x, bits k x ∧ ∃ t, B ≤ walk t x := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨x,size,eq⟩ := (maximum hk t).1
    exact ⟨x,size,t,eq ▸ h⟩
  · rintro ⟨x,size,t,h⟩
    exact ⟨t,Nat.le_trans h ((maximum hk t).2 x size)⟩

/-!
## Models and the actual integers

**Open question** Is $\limsup_{x\to\infty}\log H(x)/\log x=2$?
The limit superior asks how large the exponent can be along
arbitrarily large starting values.

Kontorovich and Lagarias report a limiting upper exponent of 2
for a **random walk model** (Theorem 4.3, after Lagarias and Weiss).
For the actual integers that value is their Conjecture 4.2. A
theorem about typical starts, such as [Inselmann's Theorem 1.1](https://arxiv.org/abs/2402.03276),
allows rare starts to grow much higher.

**A familiar starting point.** The run from $2^k-1$ is elementary.
Every odd input multiplies the shifted value $x+1$ by $3/2$.
No step can do better. This gives $M(k,t)=3^t2^{k-t}-1$ for
$t\le k$. Compare [Helmdach, §3](https://doi.org/10.5281/zenodo.20006877)
for the odd-to-odd version. Our clock counts one more rise, the
arrow into the even number $3^k-1$.

**What we develop here.** Chapter 3 asks what happens after the first
$k$ steps. We prove an exact test. For $n+2\le k$,

$$
M(k,k+3n)\ge \tfrac12 3^k(9/8)^n
$$

holds precisely when some start in the interval encounters at most
$n$ even inputs in those $k+3n$ steps. We construct examples for
every $n$, with $k$ potentially very large compared with $n$.
The fixed-time test and
construction are our contributions here. We make no claim of
priority for the definition of $M$ or the elementary run formula.

**Open question** Can we attain this threshold for arbitrarily
large $k$ with $n$ at least a fixed positive fraction of $k$?
That would improve the exponent $\log_2 3$ by a fixed amount.

**A preview of the counting result.** How much can the best
column beat $3^k$ by, at a typical length? Write
$n=\lfloor(\log_2 k)/20\rfloor$. Except on a set of lengths of
natural density zero, our construction gives
$
          2M(k,k+5n)>3^k k^{1/15}.
$
The witnessing walks have $n$ falls. All their peaks are records.
Removing the spacing requirement gives exponent $1/13$ at a
different time. Chapter 11 explains the count. The proofs in
the companion Mathlib project are available in Results by question.
This concerns which **lengths** have a high winner. Even one
extra power of $k$ would still be only a logarithmic factor in $x$.

## Four readings of the same table

* **At one time**, look down a column for $M(k,t)$.
* **By a deadline**, look through all columns up to $t$.
  This gives the running maximum (`WordComparison.runningMax`).
  [Chapter 4](results.html#r-maximum-64) computes both maxima
  for 64-bit starts at step 73.
* **With a fixed number of falls**, stop each row just before
  its next fall (`FallClock.lastTime`). Different rows can stop
  in different columns. The [two-time rule](results.html#r-two-times)
  limits where a winner can occur.
* **Across all rows**, circle each number the first time anyone
  reaches it. [Chapter 13](Chapter13.html) includes all starts
  below $2^k$ and counts those circles (`FirstRows.volume`).
  A column can add new values even as its maximum drops.

These are questions about finite tables. We can study how the
answers change as the table grows even without knowing whether
every trajectory eventually reaches 1.
-/

end Collatz.WordGrowth

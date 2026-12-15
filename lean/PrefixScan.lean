/-!
# What does the fast program check?

Read the input (`DropScan.Target`) as a proposed answer.
Supply a drop deadline, a peak height, its earliest date
and a short list of possible pairs (start, time) for visits
to that height **before a drop**. The checker can reject
a correct proposal if the search budget is too small.
A successful check has a precise meaning below.

Instead of trusting a file of numbers produced elsewhere,
we write the computation in Lean. Lake compiles this small
module when it builds a client. The arithmetic uses
arbitrary-precision natural numbers throughout.
-/

namespace Collatz.DropScan

structure Target where
  limit : Nat
  high : Nat
  first : Nat
  visits : List (Nat × Nat)

@[inline] def step (y : Nat) : Nat := y / 2 + y%2*(y+1)

@[inline] def slope (y s : Nat) : Nat := (1+2*(y%2))*s

/-!
## One table for all rows

For each $r<2^w$ store the endpoint $z=T^w(r)$ and the
multiplier numerator $a=3^h$, where $h$ counts odd steps.
The table (`DropScan.make`) has only $2^w$ entries. For
$y=r+2^wq$ the next $w$ steps end at $z+aq$ (`DropScan.jump`).

For example, with $w=3$ the entry for 3 is $(4,9)$,
from $3\to5\to8\to4$. Jumping from $11=3+8$
now gives $4+9=13$. A jump can miss a high point
in the middle. In this example the middle reaches 26.
-/

def cell : Nat → Nat → Nat × Nat
  | 0, y => (y,1)
  | w+1, y =>
    let (z,a) := cell w (step y)
    (z,slope y a)

structure Table where
  size : Nat
  cut : Nat
  cells : Array (Nat × Nat)

def make (w H : Nat) : Table :=
  ⟨2^w, 2^w*H/3^w, Array.ofFn (fun i : Fin (2^w) => cell w i.val)⟩

@[inline] def jump (tab : Table) (y : Nat) : Nat :=
  let (z,a) := tab.cells[y%tab.size]?.getD (0,0)
  z+a*(y/tab.size)

/-!
## When is a jump safe?

The [sharp growth bound](results.html#r-sharp) gives the test
$$
         y<\left\lfloor 2^w H / 3^w\right\rfloor .
$$
If it succeeds, every intermediate height is strictly below $H$.
We can still miss an early drop. It suffices to observe **some**
drop by the deadline. If the test fails or if the samples do
not show any drop in time, the detailed check (`DropScan.detailed`)
starts again from the original input. It tests every step.
This also checks dates and sources for ties at $H$.
-/

def hops (tab : Table) (x : Nat) : Nat → Nat → Bool
  | 0, y => Nat.blt y x
  | b+1, y => Nat.blt y x || (Nat.blt y tab.cut && hops tab x b (jump tab y))

def detailed (p : Target) (x : Nat) : Nat → Nat → Nat → Bool
  | 0, _, y => Nat.blt y x
  | f+1, i, y =>
    Nat.blt y x ||
    ((Nat.blt y p.high || (y == p.high && Nat.ble p.first i && p.visits.contains (x,i))) &&
      detailed p x f (i+1) (step y))

/-!
## A whole family at once

First use the [binary splitting rule](Chapter04.html)
(`Prefix.tree`). An input $x+dm$ is currently at $y+sm$.
If $y<x$ and $s\le d$, all these rows have dropped.
Otherwise split $m$ by parity and take one step on each
half. After $k$ splits we have batches of at most $2^\ell$
starts left (`DropScan.batch`). This is where we use the
table of jumps.

The root covers $2$ through $2^{k+\ell}+1$. We claim the
result only through $2^{k+\ell}$. A single growth estimate
will cover the first $k$ steps for the entire claimed range.
-/

def batch (p : Target) (tab : Table) (b x d y s : Nat) : Nat → Bool
  | 0 => true
  | m+1 =>
    let z := x+d*m
    (hops tab z b (y+s*m) || detailed p z p.limit 0 z) &&
    batch p tab b x d y s m

def splitRows (p : Target) (tab : Table) (b count : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, x, d, y, s => batch p tab b x d y s count
  | k+1, x, d, y, s =>
    (Nat.blt y x && Nat.ble s d) ||
    (splitRows p tab b count k x (2*d) (step y) (slope y s) &&
     splitRows p tab b count k (x+d) (2*d) (step (y+s)) (slope (y+s) s))

def check (p : Target) (k l w b : Nat) : Bool :=
  splitRows p (make w p.high) b (2^l) k 2 1 2 1

end Collatz.DropScan

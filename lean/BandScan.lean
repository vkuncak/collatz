/-!
# Two small searches for a very large interval

Let $H=2^{61}$ and $L=2^{63}$. Starting in
$[H,L)$ we will prove **two sharp deadlines** for the
unsigned 64-bit loop. Within 87 steps it visits a number
smaller than the starting value. Within 95 steps it is
below $H$. The second target is harder when we start
high in the interval. Reaching either target alone does
not guarantee that the program will stop.

A direct check would start from almost seven quintillion
integers. Only one start attains each record. A missed record or a missed deadline would
force the first 87 states, including the start, to stay
in the interval. Two successive even steps divide by
four and leave it. That gives us an odd state by step 1,
then another after at most two more steps, and so on.
Take the **26th odd state**, say $z$. An odd start
gets there by time 50. An even start drops immediately,
so only the longer exit test could fail. It gets there
by time 51. In either case at least 36 more steps
stay high.

We now have two ways to find $z$.

* On the way in, 25 transitions from odd to odd
  determine $z$ modulo $P=3^{25}$. Keep a list
  of possible residues in each of $3^{13}$ buckets
  (`Band.build`).
* On the way out, follow 33 program steps together
  for whole progressions of inputs. The survivors
  come in groups with spacing $D=2^{33}$ (`Band.trace`).

To combine the two lists, first multiply all the
residues by $D^{-1}\bmod P$ (`Band.unit`). A group
with spacing $D$ becomes **consecutive** keys, so
we need to read only the buckets it crosses
(`Band.join`). For each match try three further
steps. If it is still high, reconstruct the 25
preceding odd states (`Band.back`) and test the
deadlines on the possible starts (`Band.both`).

The constants in the code implement this single
experiment. The next sections justify every omission.
-/

namespace Collatz.Band

abbrev H : Nat := 2305843009213693952
abbrev L : Nat := 9223372036854775808
abbrev Q : Nat := 1099511627776
abbrev P : Nat := 847288609443
abbrev D : Nat := 8589934592
abbrev G : Nat := 531441
abbrev bins : Nat := 1594323
abbrev unit : Nat := 751766645600
abbrev moved : Nat := 749619161952

abbrev Table := Array (List Nat)

def half (v : Nat) : Nat := (v+v%2*P)/2

def build : Nat → Nat → Nat → Nat → Table → Table
  | 0, a, b, r, A =>
    if b≤a then A else A.modify (r/G) (r :: ·)
  | i+1, a, b, r, A =>
    if b≤a then A else
    let u := half ((3*r+unit)%P)
    let v := half ((3*r+moved)%P)
    let A := build i (3*a/2) (min Q ((3*b+1)/2)) u A
    let A := build i (max (Q/4) (3*a/4)) (min (Q/2) ((3*b+3)/4)) (half u) A
    build i (max (Q/4) (3*a/2-Q)) ((3*b+1)/2-Q) v A

def advance (x : Nat) : Nat :=
  if x%2=0 then x/2 else
  if x<6148914691236517205 then x+x/2+1 else 3*((x-6148914691236517205)/2)

def below (h x : Nat) : Nat → Bool
  | 0 => decide (x<h)
  | i+1 => if x<h then true else below h (advance x) i

abbrev lateDrop : Nat := 2307338723196512327
abbrev lateExit : Nat := 5140273982168969631

def both (x : Nat) : Bool :=
  (x == lateDrop || below x x 86) && (x == lateExit || below H x 94)

def back : Nat → Nat → Bool
  | 0, x => both x && (decide (L/2≤x) || both (2*x))
  | i+1, x =>
    let w := x%3
    if w ≠ 2 ∧ L/2 ≤ x then true else
    let y := if w = 2 then 2*(x/3)+1 else
             if w = 1 then 4*(x/3)+1 else 6148914691236517205+2*(x/3)
    if y<H ∨ L≤y then true else back i y

def checkKey (x y p n s r : Nat) : Bool :=
  let k := (r+P-s)%P
  if k<n then below H (y+p*k) 3 || back 25 (x+D*k) else true

def range (A : Table) (x y p n s lo : Nat) : Nat → Bool
  | 0 => true
  | i+1 =>
    (A.getD ((lo+i)%bins) []).all (checkKey x y p n s) && range A x y p n s lo i

def join (A : Table) (x y p n : Nat) : Bool :=
  let s := (x*unit)%P
  range A x y p n s (s/G) ((s+n)/G+1-s/G)

def cut (v z p : Nat) : Nat := if z<v then 1+(v-1-z)/p else 0

abbrev Test := Nat → Nat → Nat → Nat → Nat → Bool

def branch (rest : Test) (x y d p n : Nat) : Bool :=
  let f := if y%2=0 then y/2 else (3*y+1)/2
  let q := if y%2=0 then p else 3*p
  let a := cut H f q
  let b := min n (cut L f q)
  (if a<b then rest (x+d*a) (f+q*a) d q (b-a) else true) &&
  (if b<n then
    let c := cut (L+H) f q
    if c<n then rest (x+d*c) (f+q*c-L) d q (n-c) else true
   else true)

def trace (A : Table) : Nat → Test
  | 0, x, y, _, p, n => join A x y p n
  | i+1, x, y, d, p, n =>
    branch (trace A i) x y (2*d) p ((n+1)/2) &&
    branch (trace A i) (x+d) (y+p) (2*d) p (n/2)

def run (m : Nat) : Bool :=
  let A := build m (Q/4) Q 0 (Array.replicate bins [])
  branch (trace A 32) (H+1) (H+1) 2 1 ((L-H)/2)

end Collatz.Band

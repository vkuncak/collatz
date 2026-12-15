import BandScan

/-!
# What if we keep the whole number?

Take the **same** interval $[2^{61},2^{63})$ as in
[Chapter 1A](Chapter01A.html) but continue with the full
shortcut `T`. A value that crosses the upper endpoint now
leaves immediately. The other way out, falling below
$2^{61}$, has not changed. We seek the longest possible
stay, including the starting value.

For a group of starts $x+d j$ with current values $y+p j$,
split $j$ into even and odd indices. In each part the
current parity is constant. The next values are $f+q k$,
with $q=p$ or $3p$. Keep precisely the indices satisfying
$2^{61}\le f+q k<2^{63}$ (`Band.restrict`). Each part
leaves a single interval of indices, possibly empty.

One source left? Follow it directly (`Band.leaves`).
The whole search (`Band.exactScan`) records no list
of visited integers. We allow one possible exception at
time 81 and check it separately in the kernel.
-/

namespace Collatz.Band

abbrev lateExact : Nat := 7770996043100124786

def leaves (y : Nat) : Nat → Bool
  | 0 => false
  | i+1 =>
    let z := if y%2=0 then y/2 else (3*y+1)/2
    if z<H ∨ L≤z then true else leaves z i

def restrict (rest : Test) (x y d p n : Nat) : Bool :=
  let f := if y%2=0 then y/2 else (3*y+1)/2
  let q := if y%2=0 then p else 3*p
  let a := cut H f q
  let b := min n (cut L f q)
  if a<b then rest (x+d*a) (f+q*a) d q (b-a) else true

def exactScan : Nat → Test
  | 0, x, _, _, _, n => n == 1 && x == lateExact
  | i+1, x, y, d, p, n =>
    if n=1 then x == lateExact || leaves y (i+1)
    else
      restrict (exactScan i) x y (2*d) p ((n+1)/2) &&
      restrict (exactScan i) (x+d) (y+p) (2*d) p (n/2)

end Collatz.Band

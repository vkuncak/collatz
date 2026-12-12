# One pair that captures the whole conjecture

The branch left by [Theorem G](BRIDGE.md) has a global interpretation.
Write $a\sim b$ if the two positive shortcut orbits meet, possibly
at different times. This is an equivalence relation. In particular
if the two meetings on the middle orbit have different times, advance
the earlier one to the later time.

## Theorem I

The following statements are equivalent.

1. Every positive integer reaches 1.
2. For every positive integer $k$, $k\sim 9k+2$.
3. For every positive integer $v$, $v\sim3v+2$.

**Proof.** The first implies the second. Given the second, start the
third pair and remove its $n=v_2(v+1)$ common odd steps. This leaves
$w,3w+2$ with $w>0$ even. If $w=4j+2$ the pair coincides two steps
later. If $w=4k$ the pair becomes $k,9k+2$, with $k\ge1$. This
proves the third.

For the final implication assume there is a nonconvergent positive
integer. There is then a least nonconvergent integer $m$ coprime to
three, since every start eventually takes an odd step and its image
is 2 modulo 3. The number $m$ is odd, since halving an even unit
gives a smaller unit, and $m>1$.

* If $m\equiv2\pmod3$, then $m=3v+2$ with $0<v<m$. By the third
  statement $v$ is nonconvergent. If $3\mid v$, the odd predecessor
  $(2m-1)/3=2v+1$ of $m$ is itself a smaller positive unit. If
  $3\nmid v$, use $v$ directly. Either contradicts minimality.
* If $m\equiv1\pmod3$, take $v=(2m-2)/3>0$. Then $3v+2=2m\sim m$,
  so $v$ is nonconvergent. The integer $v$ is even. Halve it to
  its odd part $z\le v/2$. The positive unit $(3z+1)/2$ is at most
  $(3v/2+1)/2=m/2<m$, again a contradiction.

Thus all starts converge. $\square$

This proof uses no comparison-time bound. In the second implication
the intermediate $w$ can be much larger than $v$. In particular it
would be invalid to infer that verifying statement 2 up to a cutoff
automatically verifies statement 3 up to four times that cutoff.

## Exact state of the pointwise obligation

[Theorem A](COALESCENCE.md) proves statement 2 outside a set of
natural density zero, with uniform $O(M/\sqrt{\log M})$ exceptions in
**every** interval of length $M$. If Collatz fails, the set of failures
of statement 2 is nonempty by Theorem I. A failed pair must avoid all
synchronized identities at all depths. However an element avoiding
all synchronized identities need not fail statement 2.

For example, the two concrete stress starts at the end of
[BRIDGE.md](BRIDGE.md) reduce to this second branch. The two paths
stay out of phase after convergence. The issue is genuine even for
$k=2$, since $2$ and $20$ first reach 1 after one and six shortcut
steps respectively. They meet at unequal times.
Any pointwise proof using just synchronized coalescence as its final
condition on every pair would therefore have a false premise.

A fixed finite set of time pairs cannot settle statement 2 by exact
meetings alone. For any bound $D$, take $k$ a positive multiple of
$2^D$. The first $D$ steps from $k$ only halve it. From $9k+2$,
at every $0\le t\le D$ the trajectory follows the parities of 2
and has the form $T^t(2)+3^{o_t(2)}9k/2^t$. For each time pair
the nonzero constant term allows at most one $k$ giving equality.
Discard those finitely many possible exceptions. This supplies
arbitrarily large positive inputs avoiding all such meetings, with
no implication about later ones.

The unrestricted remaining target is a certificate for the actual
integer in every case, for example by covering the unsynchronized
paths with other valid smaller-source reductions. The sufficient-set
induction from the report remains available independently of this
equivalence.

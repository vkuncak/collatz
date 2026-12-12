# Two successive canonical records

For the [record clock](RECORD.md), the least predecessor formula
works **twice** on the entire two-step image. Every successful pair
of records has a common suffix of two canonical words, even if
neither record is canonical. This improves the sharp contraction
factor on the projected domain from $6/7$ to $23/27$. The analogous
three-word assertion is false.

## Definitions and one record

Work at $x=9n-1$ for $n>0$. Write 0 for $T(x)=x/2$ at even inputs
and 1 for $T(x)=(3x+1)/2$ at odd inputs. Balance counts ones minus
zeros. The first record stops at balance $+1$, giving $P(n)=m$
at $9m-1$. Reaching 1 gives output zero, with $P(0)=0$.
Before either event, odd steps multiply $x+1$ by $3/2$ and even
steps by at most $3/5$. Thus prefixes of nonpositive balance with
$e$ zeros contract by at least the factor $(9/10)^e$ in the sense
that the new shifted value is at most $(9/10)^e$ times the initial
one. This ensures finite stopping.

An input is canonical when $v_2(3n-1)=2s$. Its record word is
$(01)^s1$ and

$$
 2P(n)-1=3^s(3n-1)/4^s.
$$

Indeed each 01 multiplies $x-2$ by $3/4$. If the valuation is
$2s+1$, the first $s$ pairs are followed by 00. A successful
path must recover balance zero, first doing so with a final 11,
which lands in the section $8\bmod9$. Restart there. This gives
a balanced prefix followed by a canonical word. Its source
$c=C(n)=I(P(n))$ is recovered by the rule

$$
 2m-1=3^s u,\quad 3\nmid u,\qquad
 I(m)=
 \begin{cases}
 (4^s u+1)/3 & u\equiv2\pmod3,\\
 0 & u\equiv1\pmod3.
 \end{cases}
$$

Set $I(0)=0$. The positive values of $I$ give canonical inputs
with $P(I(m))=m$. The balanced prefix strictly contracts if
nonempty, so $I(m)$ is the least predecessor of every positive
output and $C(n)\le n$. We also have $2P(n)\le3n$.

## The missing section point

Suppose $P(n)>0$ and $c=C(n)<n$. Inside the prefix from $n$ to $c$
there is a visit to $9p-1$ at balance $-1$ from which $c$ is the
next record.

To see this, consider the last excursion from zero back to zero
in the prefix. Its starting value is $2\bmod3$, either by the
initial section or by an odd step. A lone 01 would end at
$2\bmod9$, so the excursion begins with 00. After these two
halvings the value is again $2\bmod3$. The first subsequent
return to $-1$ is an odd step from $-2$. If it immediately follows
00, its input is $2\bmod3$. Otherwise the preceding step into
$-2$ was itself odd, giving the same residue. Either way the step
to $-1$ lands at $8\bmod9$, as required. The balance stays
negative until $c$.

The one-record result applied at $p$ now puts $I(c)$ on the
trajectory at balance $-1$. In fact

$$
 0<I(c)\le p,\qquad 8p\le3n+1. \tag{1}
$$

For the bound, a segment from $n$ to $p$ has $j$ ones and $j+1$
zeros. A single halving cannot return to the section. For $j=1$
the largest output at these counts comes from putting both
halvings first, giving $8p\le3n+1$. For $j\ge2$, all even inputs
are at least 10. The orbit stays coprime to 3 and a halving of
2, 4 or 8 cannot lead back to the section. Thus each even step
multiplies the shifted value by at most $6/11$, giving

$$
 p/n\le(6/11)(9/11)^j<3/8.
$$

## The least two-step predecessor

Put $D(n)=I^2(P^2(n))$. If $P^2(n)>0$, write $a=P(n)$ and
$b=C(a)$. There are two cases.

* If $b=a$, then $D(n)=C(n)$. The two canonical words begin at
  this point in the first record.
* If $b<a$, apply (1) at $a$. Then $D(n)=I(b)$ occurs **after**
  the first record, at balance $-1$ relative to $a$ and hence
  zero relative to $n$. Its two canonical words lead to $b$
  and then $P^2(n)$. Also $8D(n)\le3a+1$, so $16D(n)\le9n+2$.

Consequently $D(n)\le n$ and $P^2(D(n))=P^2(n)$, including
terminal cases. For $m>0$,

$$
 m\in\operatorname{im}(P^2)\iff I^2(m)>0,\qquad
 \min\{n:P^2(n)=m\}=I^2(m)\quad\text{on that image}.
$$

Moreover $P(D(n))=C(P(n))$ and $D^2=D$. The positive fixed
points $K$ of $D$ are exactly the inputs $n$ with both $n$ and
$P(n)$ canonical. In the second case above one can also use
$a=P(C(n))\le3C(n)/2$, giving $D(n)\le C(n)$ in both cases.
For a proper projection $16D(n)\le9n+3$, using the
[one-record bound](CLOCKS.md) in the first case. Equality occurs
at $D(21)=12$.

## A projected dynamics with sharp constants

Use $V(n)=D(P(n))$. For each $i\ge1$,

$$
 V^i(n)=D(P^i(n))\le C(P^i(n))\le P^i(n),\qquad
 P^2(V^i(n))=P^{i+2}(n).
$$

Indeed $P^2D=P^2$ gives $VD=V$. Each positive $V$ step follows
the actual shortcut path to balance $+1$. On $K\cup\{0\}$,
$P^2$ conjugates $V$ to $P$ on its two-step image, with inverse
$I^2$. This preserves least periods. Every positive cycle of $P$
is already in that image. For $n>0$ with first hitting time
$\tau$ of zero under $P$, the corresponding time under $V$ is
$\max(1,\tau-2)$. Termination on $K$ suffices for Collatz.

For $n\in K$ there are only two possibilities.

1. **Skipping a reset.** If $V(n)<P(n)$, the second case above
   applies at $P(n)$ or the output is zero. Thus

   $$
    8V(n)\le3P^2(n)+1,\qquad 32V(n)\le27n+4,\qquad
    13V(n)\le11n.
   $$

   To prove the last inequality and its equality case, suppose
   $13V(n)\ge11n$. Both steps must attain $2P(x)=3x$, since
   losing even one unit in either inequality gives
   $32V(n)\le27n-2$. So $n=4t$ and $P^2(n)=9t$. Now
   $27t<8V(n)\le27t+1$, so $t\equiv5\pmod8$, and $t\le13$.
   At $t=5$ the third record terminates. At $t=13$ we have
   $52\to78\to117\to99$ under $P$, giving $V(52)=44$.
   Both bounds are sharp, with ratio equality only here.
2. **Keeping the original step.** If $V(n)=P(n)$ the only
   increases are $3n/2$ on even inputs and $(9n+1)/8$ at
   $7\bmod8$. For a decrease the canonical parameter satisfies
   $s\ge2$. At $s=2$ the formula gives $32P(n)=27n+7$
   with $n\equiv27\pmod{32}$. For $s\ge3$ the shifted
   multiplier is at most $(3/2)(9/11)^3<27/32$.

Combining these, every nonincrease on $K$ satisfies

$$
 32V(n)\le27n+7,\qquad 27V(n)\le23n.
$$

Ratio equality occurs only at $n=27$, where $P$ goes through
$23,26,39$ and $V(27)=23$.

## Exact densities and where iteration fails

For any fixed length $r$ and tuple $s_1,\ldots,s_r\ge0$, the
sources of that string of canonical records form a single class
modulo $2^{\sum_i(2s_i+1)}$. The targets form a single class
modulo $3^{\sum_i(s_i+1)}$. For one edge this follows from the
formulas above. Advancing a source by its modulus advances the
target by its odd modulus. The next binary restriction therefore
has exactly one solution class in the progression parameter.
The same argument backwards uses the invertibility of each binary
modulus modulo 3. All valid positive endpoints give positive
predecessors.

The classes for distinct tuples are disjoint at each end. Summing
the geometric series gives densities $(2/3)^r$ for the sources
and $2^{-r}$ for the targets. The omitted tails with at least
one $s_i\ge L$ have upper densities at most $r4^{-L}$ and
$r3^{-L}$ respectively. To see this, condition on the preceding
bounded tuple from the corresponding end and impose divisibility
by $4^L$ or $3^L$ at the first omitted entry. In particular
$K$ has density $4/9$ and the full positive image of $P^2$
has density $1/4$.

At length three there are targets which have no canonical string
of length three. For example

$$
 59\longrightarrow50\longrightarrow75\longrightarrow36,
 \qquad I(36)=24,\quad I(24)=16,\quad I(16)=0.
$$

The 15 shortcut digits have nine ones, so replacing 59 by
$59+2^{15}k$ replaces 36 by $36+3^9k$ for every $k\ge0$.
The same inverse obstruction persists by reduction modulo 27.
Thus the lower density of the full three-step image exceeds
$1/8$. The point at which the two-word suffix starts can lie
after a previous record and need not itself be in the image of
$P$. This prevents a direct induction to arbitrarily many words.

[The Lean proofs](../../lean/Collatz/Double.lean) cover the
path lemma, least predecessor, projection, equivalence, sharp
contraction and the explicit counterexample. The density and
progression arguments above are ordinary proofs. Run
`python3 check_double.py` for independent numerical checks.

## Relation to earlier work

This continues the least-predecessor calculation in [RECORD.md](RECORD.md)
and [the projection estimate](CLOCKS.md). The external comparison
is with the inverse words of [Monks et al.](https://arxiv.org/pdf/1204.3904v2)
and [Stérin](https://arxiv.org/pdf/1907.00775v4). Fixing the
first time that the balance reaches a record is an additional
prefix constraint. It is also different from returning to the
section at the first possible time, which can precede a record.
[The three-record calculation](TRIPLE.md) tracks the surviving
branches together after the least-predecessor formula breaks.

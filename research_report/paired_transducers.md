# Why verifying a pair can take more memory than computing the answer

[Chapter 67](../lean/book/Chapter67.html) · [Guide](../guide/binary_transducers.md) ·
[Streamed answers](binary_transducers.md) ·
[Reproduction](../research_directions/binary-transducers-2026-12-16/README.md)

Read pairs of binary digits from the low end, **one digit from each
tape per step**, with the same arbitrary width and padding at the high
end. Include zero and let the empty word stand for $(0,0)$. Accept
exactly $y=H^k(x)$, where $H=T$ is the shortcut or $H=C$ is the
ordinary map. Use a complete deterministic finite automaton (DFA).
This is the aligned relation behind the
[bounded-clause example](regular_invariants.md) and the type of
language used in [Presburger automata](https://arxiv.org/abs/cs/0506008).
We count states for **all widths in one DFA**, with $k$ fixed.

Continue to write $e=0$ for $T$, $e=1$ for $C$, and
$m=k,\lceil k/2\rceil$ respectively. For $0\le x<2^d$, let
$D_{d,h}$ count distinct heights $T^d(x)$ at **exactly** $h$ rises.
These are the same numbers in [both clocks](binary_transducers.md).
The counting formula holds at $k=0$ too, when it gives two states.

## The two counts

**Theorem 1.** The minimum complete DFA has
$$
 \boxed{P_e(k)=1+
 \sum_{d+eh<k} 2^{\max(0,d-e)} D_{d,h}
 + \sum_{h=0}^{m}(3^h+2^{k-eh}-1).}
$$
All indices are nonnegative. The three terms count a rejecting sink,
states before the clock expires, and states remembering an offset.
For $k=8$ the shortcut terms are 1, 12,205 and 12,136.

| Steps | Compute shortcut | Check shortcut | Compute ordinary | Check ordinary |
|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 1 | 2 |
| 1 | 5 | 8 | 5 | 7 |
| 2 | 16 | 28 | 6 | 11 |
| 3 | 47 | 90 | 17 | 30 |
| 4 | 135 | 274 | 20 | 52 |
| 8 | 9,995 | 24,342 | 158 | 1,028 |
| 12 | 798,934 | 3,141,258 | 1,261 | 21,942 |

The possibility of choosing **when** to emit a bit matters.
An aligned verifier sees output digits before it has enough
information to check them. The different padding conventions
alone cannot explain the effect. Even if we restrict the lower
bound to prefixes followed by arbitrarily large positive high
parts, the tests below still distinguish the same states.

### Equations for continuations

At any prefix ask which pairs of unread high parts $(u,v)$ will
complete it successfully. Every pair of naturals can be padded to
the same width. The number of distinct continuation tests equals
the minimum DFA size. Indeed each state supplies one such test
on padded suffixes. Conversely, in the machine of tests, a pair
of bits $a,b$ replaces $f$ by $(u,v)\mapsto f(a+2u,b+2v)$.
Start with the whole graph and accept at $f(0,0)$.

Read $d$ pairs with low input and output $x,y$. As long as the
clock still has $r=k-d-eh>0$ steps left, set
$h=h_d(x)$ and $c=T^d(x)<3^h$. The test is
$$
                 H^r(3^h u+c)=y+2^d v.                 \tag{1}
$$
This follows from lifting and charging $1+e$ steps for a rise.
Every displayed combination of $h,c$ from this layer and every
$0\le y<2^d$ occurs.

At the end of the clock we have for some $0\le h\le m$
$$
       3^h u+c=y+2^d v,\qquad d=k-eh,\quad
       0\le c<3^h,\qquad 0\le y<2^d.                   \tag{2}
$$
An ordinary computation ending just after an odd step has one extra
input bit. Its forced low output bit must be zero. Divide by two
and obtain (2) at the indicated $d$. Every $h$ can occur. Take
$h$ successive rises followed by the required falls, or stop
before the last halving when $2h=k+1$ for the ordinary clock.

More input bits now just multiply by $3^h$. After $j$ more pairs
the low $j$ bits of the unshifted answer must match. The remaining
test still has form (2), with carry $\lfloor(c+3^h z)/2^j\rfloor$
for the value $z$ of the extra input. By the carry lemma of
[Chapter 64](../lean/Collatz/StreamCarry.lean), taking $2^j\ge3^h$
realizes every carry. Choose the matched output bits and let the
last $d$ output bits be arbitrary. Thus every difference $c-y$
from $1-2^d$ through $3^h-1$ occurs. A mismatch gives the sink,
which is reachable even for $k=0$.

### An extra merge for the ordinary clock

For $C$ and $r>0$, suppose $y$ in (1) is odd. Then $d\ge1$, and
the last step can only be a halving. Thus the test is exactly
$$
                 C^{r-1}(3^h u+c)=2y+2^{d+1}v .
$$
This test already occurs in the next layer. An even start $2x$
has the same carry and rise count after $d+1$ shortcut steps as
$x$ after $d$ steps. If $r=1$, use (2). We may therefore retain
only even $y$ before expiry, giving $2^{\max(0,d-1)}$ choices.
For $T$ no such simplification is valid.

## Why the list is minimal

**Shortcut.** For any accepted $(u,v)$ the input $u+2^k$ has
answer $v+3^{h+j}$ where $j$ is the number of rises in the
remaining steps. Both $j=0$ and $j=r$ occur. Prescribe the
low $r$ bits of $3^hu+c$ as 0 or $2^r-1$, then vary $u$ by
multiples of $2^r$. The answer before removing $y$ moves by an
odd multiplier, hence can be made to agree with any $y$.
Consequently the minimum and maximum exponents recover $h$
and $r$, and $d=k-r$. At a minimum increase, (1) gives
$c-2^r y=2^k v-3^h u$. At a maximum increase use
$2^r(T^r(z)+1)=3^r(z+1)$ to recover $3^r c-2^r y$.
For $r>0$ subtraction determines $c$ and then $y$. For $r=0$
only the offset matters. This also proves that every live test
really accepts a continuation.

**Ordinary.** At any accepted pair the same probe $u+2^k$ now
gives $v+6^{h+j}$. In $r$ ordinary steps with $j$ odd inputs
there are $r-j$ halvings, and $k=h+r+d$. The all-even case
occurs by solving $3^h u+c\equiv 2^r y\bmod 2^{r+d}$.
This gives $h$ from the minimum gain and also covers (2).

To recover $r$ count the input residues $u\bmod 2^{k-h}$
admitting an answer. The odd affine input permutes the residues,
and the answer modulo $2^d$ is determined by them. For $d=0$
the count is $2^r$. For $d>0$, either $r=0$ and the count is 1,
or $y$ is even. For even $y$ the count is
$$
  A_0=1,\qquad A_1=3,\qquad A_r=A_{r-1}+2A_{r-2}
  =\frac{2^{r+2}-(-1)^r}{3}\quad(r\ge2).
$$
Indeed the even branch contributes $A_{r-1}$. At one step there
are two odd solutions to $3z+1\equiv y\bmod 2^d$ counted modulo
$2^{d+1}$, since $y$ is even. At two or more steps an odd
$z=2w+1$ goes to $3w+2$ after two steps. The free $w$ has one
more bit than needed, giving two copies of $A_{r-2}$. Thus the
count is always in $[2^r,2^{r+1})$ and fixes $r$. It also fixes
$d=k-h-r$.

Now compare equal tests with parameters $c,y$ and $c',y'$.
A minimum gain gives $c'-c=2^r(y'-y)$. For $r>0$, a branch with
$j>0$ also occurs. With $d=0$ take any odd input to the remaining
map. Otherwise $y$ is even. Take $r-1$ halvings then an odd step,
solving the last congruence as in the count of $A_1$.
Order the two tests so $y'\ge y$. At the same $u$, the input
difference $2^r(y'-y)$ preserves all remaining parities and
gives output difference $6^j(y'-y)$. Equality of tests requires
this difference to be $y'-y$. Hence $y'=y$ and $c'=c$.
For $r=0$ exactly the difference remains, as before.

**Proof status.** [Lean](../lean/Collatz/StreamPairSize.lean)
proves the exact minimum list of continuation tests for the shortcut,
including all offsets and the sink. The translation to DFAs and the
ordinary-clock proof above are written. The
[independent implementation](../research_directions/binary-transducers-2026-12-16/pairs.py)
retains odd outputs for the ordinary clock and discovers their
mergers by partition refinement.

## The exact exponential rates

**Theorem 2 [NoLean].** Let $p_*$ be the unique solution in
$(1/2,1)$ of $H_2(p_*)=p_*\log_2 3$, with $H_2$ the binary entropy
in bits. Put $\lambda=3^{p_*}$. Numerically $p_*\simeq0.609090$
and $\lambda\simeq1.952584$. Then
$$
 \lim_{k\to\infty} P_e(k)^{1/k}
     = (2\lambda)^{1/(1+e p_*)}.
$$
The rates are about 3.905168 for the shortcut and 2.331771 for the
ordinary clock. Both strictly exceed the rates 3 and $\sqrt3$ for
[computing](binary_transducers.md). The same argument without the
factor $2^d$ gives the **transient** rates for the computing machines,
$\lambda$ and $\lambda^{1/(1+p_*)}$ respectively. These refine the
error estimates on the total counts.

Use the project's earlier [fixed-count entropy result](../research_directions/inverse-competition-2026-12-13/ENTROPY.md),
a written argument adapting the entropy method of
[Leen](https://doi.org/10.5281/zenodo.23268832). At fixed $d,h$ the
numerator of a parity word is $2^d c-3^h x$. Its residue modulo
$3^h$ determines $c$ and conversely, since $0\le c<3^h$.
Thus their $U(h,d)$ equals $D_{d,h}$. For $h/d\to p$ and $d\to\infty$,
$$
    d^{-1}\log_2 D_{d,h}\ \longrightarrow\
    f(p)=\min(H_2(p),p\log_2 3).
$$
The middle sum in Theorem 1 has only polynomially many terms.
With $\eta=1$ for the verifier and 0 for the computer, its exponential
rate in bits is
$$
    \max_{0\le p\le1}\frac{\eta+f(p)}{1+ep}.
$$
For the upper bound take a subsequence of largest terms with $h/d$
convergent, treating bounded $d$ separately. For the lower bound use
$d=\lfloor(k-1)/(1+ep)\rfloor$, $h=\lfloor pd\rfloor$. The quotient
is strictly increasing up to $p_*$ because $\log_2 3>e\eta$, and
strictly decreasing afterwards. For $\eta=1$ the resulting rate beats
the final sum, whose base is 3 for $T$ and 2 for $C$.
For instance $2\sqrt3>3$ and $\log_2 3>1$.

Consequently for either checker almost all states, with exponentially
small exceptions at any fixed tolerance, have $h/d$ close to $p_*$
and $(d+eh)/k$ close to 1. The same concentration holds among
the transient states of either computer. In contrast, almost all
states of the full computers are in the carry components. These
statements use **uniform sampling of states**, not sampling of inputs
or random steps of an orbit. They give no convergence criterion.

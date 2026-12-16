# The minimum size of a reverse binary Collatz machine

[Worked example](../guide/binary_transducers.md) ·
[Reproduction and literature](../research_directions/binary-transducers-2026-12-16/README.md)

## Two clocks and one machine

Fix the number $k$ of steps. Write $H=T$ for the shortcut or $H=C$ for
the ordinary map with odd rule $3x+1$. Put $e=0$ for $T$ and $e=1$ for $C$.
The input and output are canonical binary representations of positive
integers, **least significant bit first**. A deterministic subsequential
machine reads one bit per transition, emits a finite string (possibly
empty), and can finish with a state-dependent string. Allow arbitrary
output delay in the lower bound. States need only work on valid inputs.
There is no domain-checking sink in the count. We continue through 1.

**Theorem 1.** For $0\le x<2^d$ let $h_d(x)$ count the odd inputs to
the first $d$ **shortcut** steps. Count distinct endpoints at each fixed
odd count, including the zero residue:
$$
 D_{d,h}=\#\{T^d(x):0\le x<2^d,\ h_d(x)=h\}.
$$
Set $m=k$ for $T$, $m=\lceil k/2\rceil$ for $C$. The minimum size is
$$
 \boxed{ S_e(k)=\sum_{d+eh<k}D_{d,h}+\frac{3^{m+1}-1}{2}. }
$$
The sum is over nonnegative $d,h$. The two summands count the transient
states and all the recurrent states respectively. In particular,
$$
 S_0(k)=\tfrac32\,3^k+O(2^k),\qquad
 S_1(k)=\tfrac32\,3^{\lceil k/2\rceil}+O(\varphi^k),
 \quad\varphi=(1+\sqrt5)/2.
$$

| Steps | Shortcut | Ordinary |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 5 | 5 |
| 2 | 16 | 6 |
| 3 | 47 | 17 |
| 4 | 135 | 20 |
| 5 | 390 | 51 |
| 8 | 9,995 | 158 |
| 12 | 798,934 | 1,261 |
| 16 | 64,591,915 | 10,620 |

### Construction

Use a triple $(r,h,c)$ whose remaining output on unread high part $u$
represents
$$
                 R(u)=H^r(3^h u+c),\qquad 0\le c<3^h.
$$
Start at $(k,0,0)$. Read bit $b$, write $u=b+2v$ and set
$q=3^h$, $z=c+qb$. The bit $b$ is consumed in every row.

| Condition | Emit | Next triple |
|---|---|---|
| $r=0$ | $z\bmod2$ | $(0,h,\lfloor z/2\rfloor)$ |
| $r>0$, $z$ even | empty | $(r-1,h,z/2)$ |
| $r>e$, $z$ odd | empty | $(r-1-e,h+1,(3z+1)/2)$ |
| $r=e=1$, $z$ odd | one zero | $(0,h+1,(3z+1)/2)$ |

Finish by writing $H^r(c)$ in reverse binary, using the empty string
for zero. Each row follows by substituting $z+2qv$. The last row ends
on an ordinary odd step, so the one zero accounts for the unperformed
halving. Since $z<2q$, a rise leaves its new carry below $3q$. All
other rows keep the carry below $q$. These rules produce canonical
output. After the last input bit 1, either the remaining value is
positive, or the last emitted bit is the leading 1 of the result
(the copy case $q=1,c=0$). The final string is a function of the
state alone, even for an input shorter than the specified clock.

### Reachability

Before the clock runs out, $d$ bits representing $x$ have consumed
$d$ shortcut steps, or $d+h$ ordinary ones. The remaining state is
$(k-d-eh,h,T^d(x))$ by the lift formula. Every such prefix has a
positive continuation. The triple recovers $d$, so the first sum
counts these states exactly. For computation, start with $(0,0)$ and
form the next set from $(h,c)$ by taking both
$(h+z\bmod2,T(z))$ with $z=c,c+3^h$ and discarding duplicates.
Here the first coordinate is $h+(z\bmod2)$. This also explains the
link with the equal-height calculation in [Chapter 16](../lean/book/Chapter16.html).

At each step either parity can be obtained by choosing the next bit
because $q$ is odd. Every final exponent from 0 through $m$ occurs.
Take $h$ rises and use falls for the rest of the budget, ending on a
partial rise at the largest exponent if the ordinary clock is odd.
No larger exponent is affordable. For a fixed exponent and starting
carry $c$, reading $j$ more bits with value $v$ gives carry
$$
                       \left\lfloor\frac{c+qv}{2^j}\right\rfloor .
$$
When $2^j\ge q$, taking $v=0,\ldots,2^j-1$ starts at 0, ends at $q-1$
and skips no integer. Hence all $q$ carries are reachable from each
other. This threshold is sharp for a single common length, by counting
input words. Summing the sizes of these closed components proves
the second summand. To bound the first sum, count parity words before
the budget expires. There are $2^d$ at depth $d$ on the shortcut
clock. On the ordinary clock the counts at each cost obey the
Fibonacci recurrence, with parts 1 and 2. This proves the error bounds.

### Minimality even with a different output schedule

For every reachable triple, positive continuations $u$ give both
parities of $R(u)$. Choose $u>0$ so that $qu+c$ is divisible by $2^r$,
possible since $q$ is odd. Adding $2^r$ to $u$ adds $q$ to the output
after the $r$ halvings. Thus the bits already emitted by our machine
are **exactly** the longest common prefix of the outputs on positive
continuations. If another machine uses the same state after two
prefixes, its output functions on positive continuations agree after
removing their respective longest common prefixes. Indeed each is a
fixed past output followed by the same future function. Hence two of
our triples could share a state only if their functions $R$ agree on
every $u>0$. This argument also covers initial words with high zeros.

Take $D$ at least both remaining clocks. Compare the values at $u$
and $u+2^D$. If $j$ of the next $r$ inputs to $H$ are odd, the difference is
$$
       R(u+2^D)-R(u)=2^{D-r}3^h(3\cdot 2^e)^j.
$$
Indeed the two paths follow the same parity choices. Every step eats
at most one factor two of the difference. The **minimum** difference
over positive $u$ is $2^{D-r}3^h$, attained exactly at all-even
continuations. Unique factorization determines $r$ and $h$. A single
common minimizer now determines $c=2^rR(u)-3^hu$. This proves the
state lower bound. Nothing here assumes a bound on the delay of a
competing transducer.

## What the exponential growth counts

For the shortcut at time $k$, even a single input prefix consisting
of $k$ ones leads to the largest component. Its tail is the full
multiplication machine for $3^k$, starting with carry $3^k-1$.
Minimization leaves all these states. Yet the state fits in $O(k)$ bits,
and its transitions require only addition, multiplication by a small
constant and shifts when $q$ is stored alongside $c$. No exponential
table is required. All input lengths, including those much larger than
the time horizon, are covered by the same description.

## Lean scope

[Chapter 64](../lean/book/Chapter64.html) proves both clocks in
the arithmetic model of finite strings, with low bits and a width.
`Stream.scan_value` verifies the computation at every input cut.
`Stream.canonical` rules out an extra high zero on positive canonical
inputs. `Stream.exact_list` characterizes reachable states and
`Stream.no_merge` handles arbitrary output delays.
[`Stream.exact_size`](../lean/Collatz/StreamMinimum.lean) gives a
matching upper and lower bound on the number of future functions
needed to serve every input cut. Each state supplies one such
function. The explicit transitions stay on the listed states.
The first sum in the theorem is implemented as a deduplicated list
of triples in [StreamSize](../lean/Collatz/StreamSize.lean).
The interpretation by fixed-height multiplicities and the asymptotic
error estimates above are written deductions.

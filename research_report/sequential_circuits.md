# A linear-size shared circuit for exponentially many states

[Chapter 68](../lean/book/Chapter68.html) · [Guide](../guide/binary_transducers.md) ·
[Generator and tests](../research_directions/binary-transducers-2026-12-16/hardware/README.md) ·
[State count](binary_transducers.md)

For each $k$ take the minimal reverse binary state machine of Chapter
64. Put $m=k$ on the shortcut clock and $m=\lceil k/2\rceil$ on the
ordinary clock. This report compares **state count, register bits,
Boolean gate count and combinational depth**. The input length can
be arbitrarily large. We specialize the circuit to the power and
the clock. We keep the iterations through 1.

## The cost of a fixed state encoding

**Theorem 1.** Any implementation assigning one distinct bit string
to each abstract state needs at least $\lceil m\log_2 3\rceil$
register bits and at least that many **distinct Boolean gate outputs**
driving registers. Wires, fan-out, constants and inversion are free.
Even the largest carry component by itself forces these two bounds.
The register bound can be sharpened by using all the states of
[Theorem 1 of Chapter 64](binary_transducers.md).

Here is why the gate bound requires a separate proof. A shift
register can have exponentially many states with almost no logic.
Restrict the circuit to a normal input cycle in the component with
$q=3^m=2p+1$. There every $c=0,\ldots,q-1$ occurs and the new
carry is $\lfloor(c+qb)/2\rfloor$ on input bit $b$.

* A register fed only by old state bits, independent of $b$, would
  have a value $f$ agreeing on each pair of successors. These pairs
  are $(i,i+p)$ for $0\le i\le p$ and $(i,i+p+1)$ for $0\le i<p$.
  They connect the whole interval. Thus $f$ is constant.
* A register fed only by the input bit must also be constant. The
  successor $p$ can arise on either input bit.
* Choose one incoming edge for each carry. The vector of the $g$
  shared gate outputs feeding the registers at these edges has to
  distinguish all $q$ destinations. Otherwise we would have the
  same destination code for two distinct carries. Hence $q\le2^g$.

[Lean](../lean/Collatz/StreamGates.lean) proves this for a semantic
relaxation of a Boolean DAG. It even permits each listed gate to be
an arbitrary function of the old carry and incoming bit. We assume
one code per logical state, so this gate lower bound does not apply
automatically to implementations with hidden history, multiple
codes per state or a different input/output schedule.

## An asymptotically storage-optimal circuit

**Theorem 2 [NoLean for the size analysis].** There are sequential
circuits with one fixed code per state, using
$$
 m\log_2 3+O(\sqrt m+\log(k+2))\quad\text{register bits},
 \qquad O(k+1)\quad\text{two-input AND gates}
$$
with free inversion and unrestricted fan-out. Combinational depth
is $O(\log(k+2))$. The gate count has optimal order by Theorem 1.
The register count divided by the information lower bound tends
to one. Neither result requires building the state graph first.

**Group the digits.** Store the remaining clock $r$ in binary.
Store the carry $c<3^h$ with exactly $h$ ternary digits, including
leading zeros. A group of $\ell$ trits with value $a$ stands for
$u\mapsto3^\ell u+a$. The groups in most-significant-first order
act successively on $u$ to produce $3^h u+c$. For one input bit
$b$, do the following in every group.

1. On entering bit $b_i$, retain $\lfloor(a_i+3^{\ell_i} b_i)/2\rfloor$
   and pass $(a_i+b_i)\bmod2$. Every entering bit is the XOR of
   $b$ and the low carry bits of all previous groups.
2. Let $p$ be the final passed bit and $w$ the concatenated new
   carry. Thus $3^h b+c=2w+p$. At zero clock emit $p$.
3. With time remaining, a fall just consumes a tick. A rise replaces
   $w$ by $3w+2$, so append a trit 2. Consume the rise and its
   halving, with the final partial case of the ordinary clock emitting
   one zero and leaving zero time.

[Lean proves the grouping identity](../lean/Collatz/StreamBlocks.lean)
for arbitrarily many groups and [the transition equation](../lean/Collatz/StreamClock.lean)
for both clocks. In particular the rule needs no register storing a
second, nearly equally long, integer $3^h$.

**Count shared logic.** For $m>0$ take $L=\lceil\sqrt m\rceil$,
$g=\lceil m/L\rceil$, $w_0=\lceil L\log_2 3\rceil$. We use $g$
groups of $w_0$ bits each. All groups preceding the cursor are
full, the current one has $0\le\ell<L$ digits, and later groups
are zero. A cursor past the last group represents all groups full.
Two one-hot registers of lengths $g+1$ and $L$ encode the cursor
and $\ell$. Hence the exact count in the generator is
$$
 g w_0+(g+1)+L+\max(1,\lceil\log_2(k+1)\rceil).
$$
For $k=0$ the generator uses the direct copy behavior with three
constant control bits.

The only variable group radix is $3^\ell$. Compute it **once**
by OR-ing subsets of the $L$ position wires for each of $w_0$
bits. This costs $O(L^2)$ gates. Each group selects between
$3^L$ and that one shared result, performs a conditional addition
and a shift, then selects the appended-trit option only at the
cursor on a rise. That option takes a shift and two additions
of width $w_0$, discarding high bits only where the selected result
is known to fit. Inactive groups are cleared. The group logic
costs $O(gL)$ in total. The two one-hot shifts, countdown, zero
test and reset multiplexers fit the same bound.

The XOR scan, the group adders, the cursor mask and the countdown
use trees of associative prefix operations following
[Brent and Kung](https://doi.org/10.1109/TC.1982.1675982).
Contract adjacent pairs, recurse on the contracted sequence and
fill the missing prefixes with one more layer. For addition the
elements are generate/propagate pairs. Linear size and logarithmic
depth follow by summing a geometric series of sizes. The circuit
has only a constant number of these stages in series. The low
output bit in the largest component depends on all $g$ independent
low group bits and the input bit. This gives a matching order of
depth **for this code** by the fan-in bound.

**Cost of finishing.** Read one real bit per cycle. After EOF, feed
zero bits internally until the remaining time and all carries are
zero. No more than $r+\lceil\log_2(3^m)\rceil$ such cycles are
needed, by `Hardware.drained`. The first $r$ suffice to reach a
bank. Then we only shift a carry. The stream equations of Chapter 64
justify the output, including the low zero for a final partial
rise. Earlier real input ended with a 1, so the remaining positive
value, or the last bit already emitted, provides a canonical answer.
The separate done signal is observed in the following cycle. The
bound concerns a serial interface with a drain, and does not assert
linear cost for a combinational operation returning the whole
terminal word in a single cycle.

## Measurements on the actual DAG

The [generator](../research_directions/binary-transducers-2026-12-16/hardware/power.py)
shares identical nodes and removes unused gates. Each count includes
synchronous reset, input and EOF selection, valid, data and done.
Depth is measured from any register or input through ANDs to a
register input or an external output. These are Boolean network
counts before technology mapping, not area, power or clock frequency.

| Shortcut power | Lower bound from $3^m$ | Registers | ANDs | Next-state depth | Output depth |
|---:|---:|---:|---:|---:|---:|
| 8 | 13 | 26 | 387 | 27 | 8 |
| 64 | 102 | 128 | 2,968 | 43 | 11 |
| 256 | 406 | 458 | 12,477 | 56 | 13 |
| 1,024 | 1,624 | 1,708 | 52,471 | 68 | 15 |
| 4,096 | 6,493 | 6,670 | 215,955 | 81 | 17 |

At ordinary power 1,024 the count is 909 registers and 27,162
ANDs, with depths 62 and 16. The
[checks](../research_directions/binary-transducers-2026-12-16/hardware/README.md)
exercise the generated logic independently of the Lean proofs.
The exports themselves have no end-to-end formal verification.

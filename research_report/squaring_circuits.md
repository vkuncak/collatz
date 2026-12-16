# Squaring the shortcut and choosing the circuit model

[Chapter 71](../lean/book/Chapter71.html) · [Guide](../guide/binary_transducers.md) ·
[Hardware and reproduction](../research_directions/binary-transducers-2026-12-16/hardware/README.md) ·
[Proof receipt](../lean/stream_composition_verification.txt)

**Parameters.** $k$ counts mathematical steps of the shortcut $T$.
An $n$-wire input represents $0\le x<2^n$. The serial input, when
used, is a positive integer of arbitrary length, low bit first.
All computations use exact arithmetic, even when intermediate
values require more bits than the input. We continue through 1.

| Question | Representation | Resource measured |
|---|---|---|
| How short a program describes $T^k$? | Repeated composition of modules | Joins in the definition list |
| How much hardware processes a bit per cycle? | Sequential circuit | Gates, registers, depth, delay and drain |
| How large is a circuit with all input bits present at once? | Combinational circuit | Gates and depth at fixed $n,k$ |
| Can we discard part of the calculation and still prove a property? | Summary for a specified observation | What is preserved for **every** continuation |

## Squaring with a fixed description of a state

**Theorem 1.** Cascade the reverse binary machines for powers $k,l$
of the same map, either the shortcut or ordinary map. At **every**
input prefix the emitted bits are the direct machine's bits for
power $k+l$, and the two states map to its exact state by
$$
    (r,h,c)\odot(s,j,e)=(r+s,h+j,3^j c+e).
$$
The right machine has read exactly the bits emitted by the left
so far, including all zero digits. Both clocks use the conventions
of [Chapter 64](binary_transducers.md).

If $r>0$, the right machine is still at its start. Otherwise the
left machine is just multiplying the unread part by $3^h$ and
adding $c$. Substitute this into the right machine's remaining
function. The composed state has the displayed form. Compare all
possible high continuations to recover both the exact emitted prefix
and the state by the uniqueness proof in Chapter 64. The operation
is associative and the carry is the concatenation of two fixed-width
ternary words. Composition of **arbitrary** states as functions would
require the clock condition just used.

[StreamFusion](../lean/Collatz/StreamFusion.lean) checks the claim
(`Fusion.composition` and `square`). In particular, an implementation
can compile two powers straight to one clock and one carry. No
Cartesian product construction or lookup of an exponential state
table is needed.

## The cost of describing a power

For $k>0$ read the binary expansion after its leading 1. Double a
module by referring to it twice and append a one-step module for
each 1 digit. There are $\lfloor\log_2 k\rfloor+\operatorname{popcount}(k)-1$
joins. Any list starting with one step and allowed to append a
composition of two previous entries needs at least
$\lceil\log_2 k\rceil$ joins, since the largest power can at most
double per join. At $k=2^m$ the two bounds agree.
[StreamSquaring](../lean/Collatz/StreamSquaring.lean) proves the
construction, a bound of two joins per digit and the doubling
lower bound even for the relaxation allowing independent plans.

[The Verilog generator](../research_directions/binary-transducers-2026-12-16/hardware/square.py)
can write a hierarchy with 64 joins for $T^{2^{64}}$ in 17,517
bytes. This number is the length of one source file. Module names
take space too. We never expand that example. In a flattened
circuit the two instances hold different states and have different
operands. In a Boolean DAG a **value** can be shared wherever it is
needed. Feeding a new operand to the same function requires another
evaluation. Time sharing can save physical gates by scheduling
the two evaluations and retaining an intermediate result.

## Latency on the serial interface

**Theorem 2.** On an unfinished input stream no bit of $T^k(x)$
is known before reading more than $k$ bits. The direct machine
writes exactly $\max(0,d-k)$ bits after $d$ real input bits.
For every prefix of length at most $k$, choose positive
continuations giving two inputs differing by $2^k$. The answers
differ by an odd power of three. Thus even their first bits
differ. See [StreamDelay](../lean/Collatz/StreamDelay.lean).

The [packed design](sequential_circuits.md) achieves this delay
with $k\log_2 3+o(k)$ registers, $O(k)$ ANDs and $O(\log(k+1))$
depth per clock. A different design uses $k$ copies of a one-step
machine. Each copy has a first-bit flag and two carry bits. The
four codes are copy, or a carry 0, 1, 2 for multiplication by 3.
The first bit selects copy or carry 2. At the end, flush nonzero
carries one bit at a time before passing on end-of-file.

After every $L$ stages except the last group, insert a two-bit
register for idle, end, digit zero or digit one. Thus there are
$g=\lfloor(k-1)/L\rfloor$ extra cycles. Each one-step machine turns
a gap-free positive word of length $a$ followed by end signals
into a gap-free positive word beginning one cycle later. For an
even input it copies the $a-1$ remaining bits. For an odd input
the final carry is positive (also for $a=1$), and is flushed
without gaps. By induction the first output digit is at cycle
$k+g$ when the first input bit is at cycle 0. The done signal
is at $k+g+\operatorname{bitlength}(T^k x)$. Delay here includes
any time spent flushing a short input. There are $3k+2g$
registers, $O(k)$ gates and $O(\min(k,L))$ depth.

| Design for $k=1024$ | Registers | ANDs | Depth per cycle | First digit cycle |
|---|---:|---:|---:|---:|
| Packed | 1,708 | 52,471 | 68 | 1,024 |
| $L=1$ | 5,118 | 35,844 | 9 | 2,047 |
| $L=4$ | 3,582 | 34,308 | 27 | 1,279 |
| $L=16$ | 3,198 | 33,924 | 99 | 1,087 |
| No intermediate registers | 3,072 | 33,798 | 6,147 | 1,024 |

These depths are counted in two-input AND gates with free
inversion. They do not measure wiring delays, fan-out or physical
clock frequency. The packed circuit uses one code per abstract
state. The pipeline retains additional history. The
[gate lower bound for fixed codes](sequential_circuits.md) should
only be used with its stated hypothesis.

## A single calculation on all input bits

**Theorem 3.** A power on a word of $k$ low bits can be built
recursively with two half-size calls and at most three multiplications
and two additions of $O(k)$-bit numbers. It returns the pair $(q,c)$
such that $T^k(x+2^k u)=qu+c$ for all high parts $u$.

Take $k=a+b$. Write $x=v+2^a y$ with $0\le v<2^a$, $0\le y<2^b$.

1. Evaluate the first $a$-step module on $v$, obtaining $(q,c)$.
2. Split $qy+c=w+2^b t$ at bit $b$, with $0\le w<2^b$.
3. Evaluate the $b$-step module on $w$, obtaining $(p,e)$.
4. Return $(pq,pt+e)$.

Indeed after $a$ steps on the whole input we have $w+2^b(t+qu)$.
The lift formula applied again gives the result. Since $c<q\le3^a$,
the intermediate $t<q$, and $e<p\le3^b$ ensures $pt+e<pq$.
The leaf on bit $x$ returns $(1+2x,2x)$. The two calls are on
different data, with the second dependent on the first.
[StreamBatch](../lean/Collatz/StreamBatch.lean) proves the arithmetic,
for **any** split tree, in `Fusion.correct` and `all_inputs`.

For $n>k$, apply one final multiplication and addition to the high
part. For $n<k$, zero-extend the input and take the constant high
part zero. The output fits in
$n+\lceil k\log_2 3\rceil-k$ bits for $k>0$, since
$T^k(x)+1\le(3/2)^k(x+1)$. The same bound at intermediate steps
suffices in the step-by-step baseline. Inside the divide-and-conquer
circuit use the larger intermediate widths proved above.

## Boolean costs and checks [NoLean]

Let $M(s)$ denote the gate count of a selected multiplier on
$s$-bit inputs here, unrelated to the project's height function.
With balanced splits the $s$-step pair costs
$$
 A(s)\le A(\lfloor s/2\rfloor)+A(\lceil s/2\rceil)+O(M(O(s))+s).
$$
The two calls may feed common gates when computing the three
products. We count even separate multipliers for the upper bound.

* With [Karatsuba and Ofman](https://www.mathnet.ru/eng/dan/v145/i2/p293)
  the total size including the final multiplication is
  $O((k+n)^{\log_2 3})$. Use the high and low half products and
  the product of the two absolute differences. Their signs choose
  subtraction or addition for the cross term. This needs three
  half products, plus linear-size selectors and parallel prefix
  addition or subtraction. The multiplier depth is $O(\log^2(s+1))$.
  The two dependent calls give $O(k+\log^2(n+k+1))$ depth by
  summing over all scales. The recursion has logarithmic **height**
  even though the two children have to execute in order.
* [Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4)
  explicitly cover the Boolean circuit model in §1. Using their
  size bound, one level costs $O(k\log(k+1))$ or less. The total
  is $O(k\log^2(k+1)+(n+k)\log(n+k+1))$ gates. This is an
  existence bound. We do not infer a depth estimate from it.

[The program](../research_directions/binary-transducers-2026-12-16/hardware/batch.py)
uses Karatsuba down to 20 bits and balanced school multiplication for
small cases. Both methods below use the same shared AND-inverter
builder and prune unused logic. The unrolled baseline takes one
step at a time with prefix adders and the direct width bound.
Only the output value is requested, so unused multiplier bits can
disappear. These are counts on generated graphs, without technology
mapping or an external optimizer.

| $n=k$ | Split ANDs | Split depth | Unrolled ANDs | Unrolled depth |
|---:|---:|---:|---:|---:|
| 4 | 204 | 32 | 211 | 46 |
| 8 | 1,163 | 87 | 1,130 | 110 |
| 16 | 5,695 | 195 | 5,150 | 240 |
| 32 | 26,311 | 425 | 22,020 | 517 |
| 64 | 106,723 | 909 | 91,299 | 1,091 |
| 128 | 393,585 | 1,857 | 372,425 | 2,278 |
| 256 | 1,358,824 | 3,691 | 1,505,651 | 4,733 |

The improvement at 256 bits does not locate a crossover for other
implementations or establish a wall-clock speedup. The generator is
[checked on finite inputs](../research_directions/binary-transducers-2026-12-16/hardware/square_check.py).
Lean checks the block arithmetic and interface identities, separately
from the generator.

## Every wire can change the decision

**Theorem 4.** For a $k$-bit variable $x$ and $1\le B\le k$, deciding
$T^k(2^k+x)\ge3^B$ depends on every input bit. In particular this
holds for deciding whether **any one specified input** with these
low bits and a nonzero high part drops at time $k$, by
[Chapter 70](height_automata.md) at $B=\lceil k\log_3 2\rceil$.

At position $i<k$ choose $i$ lower bits causing
$h=\min(i,B-1)$ rises. The next bit selects either parity. On
the rise branch it takes $B-h-1$ more bits to force yes. On
the fall branch no choice of that many bits forces yes. So
there is a common high part distinguishing the two branches.
[StreamSensitive](../lean/Collatz/StreamSensitive.lean) proves
the input-pair claim for every $i$.

**Circuit consequence [NoLean].** With all bits present at once
and gates of fan-in at most two, the output needs at least $k-1$
gates and depth at least $\lceil\log_2 k\rceil$. An ancestor graph
with $g$ gates and $k$ required inputs is connected, so it needs
at least $g+k-1$ edges and has at most $2g$. A depth-$d$ signal
can use at most $2^d$ inputs. These bounds allow arbitrary sharing.
For the 64-step no-drop test the generated all-at-once design has
77,147 ANDs and depth 910. The serial [height test](height_automata.md)
has 1,750 ANDs reused over 64 cycles. Both tests use the same 64
bits. Neither one alone certifies the outcome on a whole set of
starts.

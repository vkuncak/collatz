# Looking at a fixed bit of the exact orbit

[Chapter 53](../lean/book/Chapter53.html) ·
[Guide](../guide/bit_readings.md) ·
[Core proofs](../lean/readings_verification.txt) ·
[Mathlib discharge](../lean-mathlib/high_digit_verification.txt) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/README.md#30-reading-a-single-bit)

Throughout this note $T$ uses the **full numerator**.
Put $d_b(x)=\lfloor x/2^b\rfloor\bmod2$. Bit zero is the
parity. We can prescribe any finite string of readings
of $d_b$ and recover an exact class of starts. Nevertheless
one infinite string can rule out escape. We obtain an
unconditional threshold theorem for bit 63 by combining
this fact with a property of the unsigned machine.

## Binary readings

Fix a starting residue $r$ modulo $2^b$ and $t$ consecutive
readings of bit $b$, beginning at time zero. Exactly **one**
residue modulo $2^{b+t}$ fits. In particular a uniformly
chosen starting residue produces a uniform word, even
conditional on those $b$ low bits.

For induction, let $x$ be the representative so far, with
$h$ odd inputs in its first $t$ steps. The two possible next
lifts are $x$ and $x+2^{b+t}$. Their exact values at time
$t$ differ by $2^b3^h$. Earlier readings agree, and this
odd multiple of $2^b$ flips the new reading. The argument
also works at $b=0$, the classical parity correspondence.
See [DigitReading](../lean/Collatz/DigitReading.lean).

## Machine paths

Let $W_w$ be the [unsigned map](machine_words.md) and
$w=b+1$. For any $0\le r<2^w$ we have
$$
 T^i(x)\bmod 2^w=W_w^i(r)\quad(0\le i\le t)
 \quad\Longleftrightarrow\quad
 x\equiv s(b,r,t)\pmod{2^{w+t}}.
$$
Indeed, after specifying the first word, each step
already predicts the next $b$ low bits. We need only
prescribe $t$ further zeros in bit $b$. We continue
the map at both program exits. See
[DigitShadow](../lean/Collatz/DigitShadow.lean).

[DigitStream](../lean/Collatz/DigitStream.lean) computes
the least representative. The state after $i$ inputs is
$(x,T^i(x),3^h,2^{b+i})$. To change the next bit add
the last coordinate to the first, and $2^b$ times the
third to the second. Carry out a single exact step
on the corrected second coordinate, update $h$ and
double the place. Each register has $O(b+t+1)$ bits.
This counts stored numerical data in the recurrence.
It makes no claim of constant memory for growing precision.

For $w=9,r=47$ the least starts for 14 and 28 steps
are respectively 6,291,503 and 87,189,094,447. A
longer trace can require a different integer even when
the projected state has returned to the same word.
For $w=64,r=6\,148\,914\,691\,236\,517\,205$ the
first machine image is 0. A positive exact start can
follow this through step eight and leave the zero
residue at step nine. Both examples use kernel reduction
in [DigitExamples](../lean/Collatz/DigitExamples.lean).

## A period in one bit

Fix $x,b$. The sequence $d_b(T^i x)$ is eventually
periodic **if and only if** the exact orbit repeats a
state. If the readings have period $p>0$ from time
$n$, look at times $n+jp$ for $0\le j\le2^b$. Two
states agree in their low $b$ bits by pigeonhole.
All their future readings coincide. They agree modulo
arbitrarily high powers of two and hence are equal.
The reverse implication follows by applying the same
map to identical states. The proof is in
[DigitTrace](../lean/Collatz/DigitTrace.lean).

In particular a diverging orbit has no eventually
periodic column, even one consisting entirely of ones
or zeros. This result uses no interval calculation.

## A deadline from the machine

Assume every closed $W_{b+1}$ path with $3^h<2^p$,
where $h$ counts the odd inputs during $p>0$ steps,
is the exact orbit of its starting word
(`Digit.Faithful`). Then for every $2^b\le x<2^{b+1+k}$
there is $i\le k+2^{b+1}$ with $d_b(T^i x)=1$.

* As long as the bit is missing, the exact values
  stay at least $2^b$. A high value with the bit clear
  is at least $2^{b+1}$, and $T$ at worst halves it.
* Put $B=2^b$. If the bit is absent through the deadline,
  choose $i<j\le B$ with matching low $b$ bits. The next
  $k+B+1$ readings starting there are zeros on both paths.
  Thus the states agree modulo $2^{b+k+B+1}$, which exceeds
  both by the elementary bound $T(x)\le 2x$. This gives
  an exact return.
* The projected machine lap has the same parities as this
  exact lap, whose multiplier is strictly below one.
  The hypothesis makes the machine path exact as well.
  The two exact starts have the same parities forever,
  so are equal. But the projected start is below $B$.

See [DigitCycle](../lean/Collatz/DigitCycle.lean) and
[DigitSpan](../lean/Collatz/DigitSpan.lean). The coefficient
of $k$ cannot be reduced in a bound $ck+C_b$, since
$2^{b+k}$ first shows the bit after exactly $k$ halvings.

## The exact threshold at bit 63

The [sign test at all periods](wrap_multiplier.md)
discharges the hypothesis for $b=63$. Every exact
$x\ge2^{63}$ eventually shows bit 63. If $x<2^{64+k}$
it does so by $k+2^{64}$. The latter is a theoretical
deadline. On every tail of every exact trajectory
$$
 (\exists i\ge n,\ T^i(x)\ge2^{63})
 \ \Longleftrightarrow\
 (\exists i\ge n,\ d_{63}(T^i(x))=1).
$$
This asks about the maximum reached on the tail. It does
not prescribe a set bit at the moment of first crossing.
A cycle missing the bit is wholly below $2^{63}$.
[HighDigit](../lean-mathlib/CollatzAnalysis/HighDigit.lean)
uses the compiled exact interval and height check through
$2^{32}$. No period enumeration or all-input 64-bit
termination claim enters the proof.

## Conditional use of an interval

If every positive start below $2^{63}$ reaches 1, any
positive counterexample has bit 63 set arbitrarily late.
`Machine.with_interval` states this larger interval as
an explicit parameter. The [published verification](https://doi.org/10.1007/s11227-025-07337-0)
of Bařina extends beyond the required endpoint.
The largest such initial interval proved here in Lean is
still through $2^{32}$. For divergent paths the stronger
aperiodicity conclusion already holds without the parameter.

## Priority and scope

At $b=0$ compare [Bernstein and Lagarias](https://doi.org/10.4153/CJM-1996-060-x)
on coding by parities. The lifting of finite paths is
prior work. Compare [Laarhoven and de Weger](https://arxiv.org/abs/1209.3495)
on the graph and [Nashida, Lemma 2.4](https://doi.org/10.5281/zenodo.23081448)
on finite paths. The periodic lift need only be a rational
2-adic integer. For qualitative criteria via the fraction
of odd steps on cycles see [Monks et al., §6](https://arxiv.org/abs/1204.3904).
Our contributions here are an explicit streaming construction
and Lean characterization for arbitrary fixed columns, the
finite deadline, and the discharge at bit 63 using the
all-period multiplier estimate. We do not claim priority
for the elementary coding consequences. See also the
[comparison](../lean/book/related-work.html#lit-machine).

## A sharp fixed-window application

The [longest high run](high_band.md#an-exact-theorem-for-three-bits)
uses the lifting theorem to give a single residue class
modulo $2^{158}$. Here the observer sees three neighboring
bits at once. The finite machine resolves the
maximum length as well as the initial word.

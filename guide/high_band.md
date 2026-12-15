# One interval, three different records

[Exact readings](../lean/book/Chapter53.html) ·
[Machine program](../lean/book/Chapter01A.html) ·
[Research note](../research_report/high_band.md) ·
[Experiments](../research_directions/inverse-error-2026-12-15/README.md#35-the-upper-interval)

Look at a positive integer and follow the exact shortcut
$T$. At each step read just **three bits**, in positions
63, 62 and 61, counting from zero on the right.
How long can they keep showing 001, 010 or 011?
Each reading can be any of the three. The bits above
them can be anything.

**Exactly 95 consecutive readings are possible.** In
any 96 values there will be a 000 or a 1 in the first
position. Even more specifically, every start that
attains the maximum belongs to one progression
$$
 231353415273427061509801283936516643666511344031
                  + 2^{158}m,\qquad m\ge0.
$$
All members work. See [the formal statement](../lean/Collatz/BandClass.lean).

## A small program and a large integer

Put $H=2^{61}$ and $L=2^{63}$. A good reading says
that the low 64 bits, as an unsigned integer, lie
in $[H,L)$. As long as the run lasts, the low word
therefore follows the [unsigned program](machine_words.md).
The reason is that the previous low 64 bits determine
the next low 63, and we know the next top bit is zero.

| What is kept high? | Record | Start |
|---|---:|---|
| The unsigned state | 95 | 5140273982168969631 |
| The low 64 bits of an exact number | 95 | The progression above |
| The entire exact number | 82 | 7770996043100124786 |

The machine record holder, taken literally as the
exact starting number, leaves at step 2. Its second
exact output is 11565616459880181671. The machine
subtracts $L$ at that step. To reproduce the whole
machine path in the low words of an exact trajectory
we need to choose the higher digits as well. The
[one-column rule](bit_readings.md) fixes one more
bit for each of 94 transitions. That explains the
exponent $64+94$ and the much larger starting number.

## Why a memory-friendly test works here

There are $3\cdot2^{61}$ inputs in this interval.
Saving a single visited bit for each would already
take 768 PiB. Two observations let us search without
storing them.

* Two even inputs in succession force a departure.
  So does an overflow followed by an even input.
  From odd state to odd state there are only three
  transitions. Read the **output** modulo three.
  A remainder of 2 means a clear odd step, 1 means
  an extra halving, and 0 means overflow. Thus a
  previous odd state in the interval, if it exists,
  can be reconstructed without branching.
* In the opposite direction each step fixes another
  low bit of the source. Split a progression into
  alternate terms, then cut it at the points where
  its images leave the interval or wrap. A single
  arithmetic progression can represent billions of
  paths.

Meet at the 26th odd state. The first search gives
possible remainders modulo $3^{25}$ and the second
gives progressions of step $2^{33}$. Multiply the
remainders by the inverse of $2^{33}$ to make the
progressions consecutive in the table. The
[compiled Lean search](../lean/BandScan.lean) used
about 94 MiB in a standalone run. The
[forward-only C++ search](../research_directions/inverse-error-2026-12-15/band.cpp)
makes a different trade. It needs just a recursion
stack and a small histogram and takes longer for
the 95-step test.

## A drop can be much earlier than an exit

The unsigned 95-step witness drops below its starting
value on step 2. A different word, 2307338723196512327,
sets the first-drop record of 87 in this interval.
Doubling the 95-step witness gives a **96-step** wait
to visit $[0,H)$ if the initial word can have its top
bit set. All these records are sharp. Leaving this
interval does not imply reaching 0 or 1.

Suppose some unsigned word never stops. Its least
such start lies in $(2^{32},2^{61})$. The lower end
uses the [all-time height bound](drop_scan.md). The
upper end uses the 95-step result. The
[inverse comparison](inverse_sieve.md) and a
two-step drop test leave just 44 classes modulo 324
for this **least** failure. See [BandLeast](../lean/Collatz/BandLeast.lean).

**Open question.** Can a 64-bit path keep returning
to the lower interval while missing both exits?
The three odd transitions cease to cover all cases
once we allow more consecutive halvings.

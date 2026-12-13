# A uniform bound on how far a least predecessor can fall behind

Use the [record clock](RECORD.md) at $9n-1$. Write $P$ for one
record and $K_k$ for the least positive sources of positive outputs
of $P^k$. Equivalently $n\in K_k$ when $P^k(n)>0$ and no smaller
positive integer has that same $k$-th record. This is decidable
by a finite search. The sets decrease with $k$.

**Theorem.** For every $k\ge1$ the path from $n\in K_k$ to its
$k$-th record has at most **17 more even than odd inputs in every
prefix**, independently of $k$. Both $K_k$ and the positive image
of $P^k$ have computable natural densities. In particular

$$
 d(K_k)\le \min\left(\frac{18}{k+18},
                 e^{-k/10}+(27/32)^k\right).
$$

The number 17 is a convenient uniform bound. It is not asserted
optimal. The sharper [two](DOUBLE.md) and [three](TRIPLE.md)
record results use different arguments. The exponential estimate
is for **least sources**, not for outputs.

## 1. A bounded exit from the inverse search

One or two canonical records stay at or above balance $-1$.
For $k\ge3$ put $L=k-2$, fix a positive target $m$ and let
$z=I^2(m)$, using the canonical inverse. If $z=0$ the search
fails. Otherwise $z$ has two successive canonical records ending
at $m$, and $z\ge2$. The last two records of every successful
path have those words as a suffix by [the two-record theorem](DOUBLE.md).
The remaining prefix runs from a section point to $9z-1$ with
total balance $L$ and all balances at most $L+1$. Conversely
any such prefix followed by those two words first reaches $k$
at the endpoint. It cannot pass through 1, since 1 and 2 form
a closed cycle.

Start backwards at $x=9z-1$ and $b=0$, with $b$ the balance
of the reversed part of the prefix. Thus the forward balance is
$L-b$, and $b\ge-1$. At block boundaries $b\ge0$. Use
$Y=2^b x$. A block reverses $j$ halvings and one odd step,

$$
 c=b+1-j,\quad 0\le c\le b+1,\qquad
 x'=(2^{j+1}x-1)/3,\qquad
 V=2^c x'=(4Y-2^c)/3.
$$

Keep integral units modulo 3. Every allowed $V$ is divisible by
$2^c$ since $c\le b+1$. The odd predecessor is positive and
odd. At all boundaries $x\ge5$. Initially $x\ge17$. Later it
is odd, prime to 3 and cannot be 1. To finish at this boundary
one needs $b\ge L$ and $Y\equiv-2^L\bmod9$. Undo $b-L$
halvings to get $9n-1=Y/2^L$.

**Exit lemma.** On reaching $b=L+16$, one can finish with
at most one further inverse odd step. Indeed choose $0\le w<18$
with

$$
 2^{L+w}\equiv 4Y+3\cdot2^L\pmod{27}.
$$

Both sides are units and 2 generates the units. The choice
$c=L+w$ is legal and forces $V\equiv-2^L\bmod9$. Furthermore
each block has

$$
 (6/5)Y\le V<(4/3)Y
$$

because $2^c/Y\le2/x\le2/5$. Since $(6/5)^2>4/3$, a completion
with two or more further inverse odd steps gives a strictly larger
source than the displayed one. Thus a least source can never reach
$b>L+17$. Within a block $b$ first decreases, then increases
by one. This proves the lower bound $-17$ on forward balance,
including the final two canonical records.

The same inequalities give a stopping rule for positive instances.
If some completion occurs by depth $h$ in inverse odd steps then
no depth larger than $2h$ can improve it. Search this finite range
and minimize the final $Y$. This does not decide the empty case
in general.

## 2. Densities at both ends

**Targets.** First treat $z$ as a free integer at least two.
An inverse path through $h$ blocks is determined as far as its
residues modulo 9 are concerned by $z\bmod3^h$. On any such
cylinder, incrementing $z$ by $3^h$ shifts the current $Y$ by
$9\cdot4^h$. For a legal child, the three refinements therefore
give the three values of $V\bmod9$ with its fixed residue modulo
3, each once. This is a pathwise assertion. Choices on other
paths can be correlated.

At depth $h$ mark a cylinder accepted if any path can finish,
and rejected if none can continue or finish. Propagate earlier
decisions. One can use the unrestricted search here. On each
undecided cylinder choose one legal child. Its balance $b'$ and
unit residue modulo 3 are fixed before choosing the next ternary
digit. From this child one can take a block to $b'$ or $b'+1$,
choosing the parity of that exponent for integrality. Varying
the next digit fixes the new unit residue modulo 3 **as desired**,
because the child varies over three classes modulo 9. Continue
upwards by one at each of the next $L$ blocks, choosing each
output modulo 3 for the next required exponent. At the final
block prescribe $-2^L$ modulo 3 and use one last refinement to
match it modulo 9. The resulting balance is at least $L$, so
this accepts.

Consequently every undecided cylinder has at least one accepted
subcylinder within $J=L+2$ more digits. The first digit sets
the second child's residue modulo 3, and the last digit completes
the residue modulo 9 at depth $h+J$. The undecided proportion at
depth $h$ is at most $(1-3^{-J})^{\lfloor h/J\rfloor}$.
This gives effective lower and upper bounds tending to the same
natural density. Restricting back to $z=I^2(m)$ multiplies that
density by $1/4$ by [the ternary residue transfer](TRIPLE.md).
This proof allows possible infinite failed searches, all within
a set of density zero.

**Sources.** Cut off forward paths at $u$ shortcut steps. For
each path reaching $k$ by then, its input $n$ belongs to a
binary class (the factor 9 in $9n-1$ is odd). The cut before the
two canonical words can be found from the parity word and section
residues. Equivalently find the start of the final canonical suffix
of the last record, then test the preceding canonical word by
looking backwards. For precision one can enumerate **all** suffix
cuts into two canonical words, retaining those with section starts.
Such a pair must start at $z=I^2(m)$ by uniqueness. The prefix
depth is at most $u$. To test minimality it suffices to compare
inverse paths through depth $2u$, as proved above. On each
$z\bmod3^{2u}$ their existence is fixed, and all comparisons of
their affine outputs in $z$ are eventually fixed. As $z$ varies
affinely with the input progression, each truncated test therefore
has a computable density. Only finitely many inputs can reach 1
within $u$ steps, and they do not affect that density. The one- and two-record cases were
already calculated separately.

Any omitted least source remains in the strip $[-17,k-1]$ for
$u$ steps. No complete block of $k+17$ bits in that strip can
be constant. Binary parity coding gives an upper density at most
$(1-2^{1-(k+17)})^{\lfloor u/(k+17)\rfloor}$ for this tail.
This proves effective approximation of $d(K_k)$.

## 3. Two estimates with different uses

**Balance alone.** Under uniform binary digits, a fair walk from
zero hits $k$ before $-18$ with probability $18/(k+18)$.
The affine function $(j+18)/(k+18)$ solves the two-boundary
recurrence. The same constant-block tail justifies passage to
the infinite horizon from binary residue counts. The strip bound
therefore gives the first estimate.

**Injectivity plus contraction.** This second estimate does not
need the strip. If the first hit of balance $k$ has fewer than
$3k$ odd steps, it occurs by time $5k$. A fair walk $S_i$ satisfies

$$
 \Pr(\max_{i\le5k} S_i\ge k)
 \le e^{-ak}(\cosh a)^{5k}\le e^{-k/10},\qquad a=1/5.
$$

Indeed condition on the first hit and use the nonnegative
exponential moment of the remaining independent increments,
which is at least one. The series bound $\cosh a\le e^{a^2/2}$
gives the last inequality. Binary coding transfers this finite
estimate exactly to density.

For $h\ge3k$ odd steps and $h-k$ even steps the multiplier is
$3^h/2^{2h-k}\le(27/32)^k$. To control the additive term uniformly, fix
a cutoff $h_0$ and use the affine formula separately for
$3k\le h\le h_0$. For $h>h_0$, shifted contraction gives
$P^k(n)/n\le(3/2)^k(9/10)^{h_0-k}$. Take $h_0$ large enough that
this is below $(27/32)^k$. Thus all the long paths from $n\le X$
have outputs at most $(27/32)^k X+O_k(1)$. Those from $K_k$ have
distinct outputs by definition. Counting these integers proves
the second estimate.

## Formal scope and assessment

[Strip.lean](../../lean/Collatz/Strip.lean) verifies
`Record.strip_exit`, `strip_growth` and `strip_compare`,
the arithmetic behind completion and comparison.
[Double.lean](../../lean/Collatz/Double.lean) verifies the
two-record minimum and the balance-zero visit. The ordering of
the two suffix words within the original path is proved in DOUBLE.md. The all-depth path argument, densities
and tail estimates are written proofs. The [exact three-record
count](TRIPLE.md) retains the correlated branches rather than
approximating them. Compare the unrestricted inverse languages of
[Stérin](https://arxiv.org/pdf/1907.00775v4) and the progression
theorem of [Monks et al.](https://arxiv.org/pdf/1204.3904v2).
The prefix ceiling at a **first** balance record is the extra
condition that restricts the reversed paths.

Run `python3 -B check_strip.py` to compare the inverse search
with the actual least sources through 4,096 for depths 1 through
10, and to check all 324 exit congruences modulo 27.

Going from two to three records exposed an actual obstruction to
iteration. The bounded exit argument now treats every depth in one
proof. A least nonterminating source, if one exists, belongs to
**every** $K_k$. Exponential decay of population does not exclude
such a source. A next test should retain the same source under
all these inverse comparisons, including competitors of different
odd counts. A density of outputs by itself cannot do this.

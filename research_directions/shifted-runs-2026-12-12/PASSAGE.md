# Prescribe the path and the first arrival time

**Every finite word of the two expanding branches occurs on paths
that terminate under all five maps.** Choose the word first. One
can then fix the total number of odd shortcut steps and still choose
**every sufficiently large exact first arrival time at 1** for the
physical start $27k+20$. The index $k$ may be required to exceed
any specified bound. The time refers to $T$, with one halving
included in each odd step. The five index maps can have different
remaining times after the displayed word.

This strengthens [the replay theorem](REPLAY.md) at `26a4fe8`.
An example is a million consecutive factors strictly between seven
and eight. The theorem is uniform in the word length. It gives no
small witness bound. Nor does it give an infinite increasing path.

## A reusable lemma for exact times

Let $n,d,x,B\ge0$ and $y>0$ with $3\nmid y$. Write $o$ for the
number of odd inputs in the first $n$ steps from $x$. For every
sufficiently large $t$ there is $m>B$ such that starting at

$$ a=x+2^n3^d m $$

the first $n$ parities agree with those of $x$, exactly $o+1$ odd
steps occur up to time $n+t$, and

$$ T^{n+t}(a)=y,\qquad T^i(a)>y\quad(0\le i<n+t). $$

**Proof.** The first $n$ steps take $a$ to $z+3^D m$ where
$z=T^n(x)$ and $D=o+d$. Put $b=2\cdot3^D$. For large $t$ the
positive integer $2^t y-3z$ is a unit modulo 3. Choose $0\le w<b$
such that

$$ 2^w\equiv 2^t y-3z\pmod{3^{D+1}}. $$

Indeed $2^{2\cdot3^j}=1+3^{j+1}u_j$ with $u_j\equiv1\bmod3$
by cubing. Starting with the two units modulo 3, adding the old
period zero, one or two times lifts the exponent to the next digit.
Thus $3(z+3^D m)+2^w=2^t y$ for an integer $m$, which eventually
exceeds $B+y$. This equation forces $w$ even steps, one odd step
and $t-w-1$ even steps. Take $t\ge w+3$ so even the input to
that odd step is strictly above $y$. The earlier $n$ values exceed
$y$ by the same lifting formula. This proves strict first passage.

The useful choice is the location $w$ of the extra odd step. Moving
only the final halving block would generally leave a congruence on
the total time. For example, odd starts $1\bmod 6$ are subject to
a fixed time parity if only one odd step is allowed. Here the
prescribed initial word already includes its own odd steps.

## Application and formal scope

The replay argument now retains a whole progression of admissible
indices $k+2^{24(|w|+1)}9m$. In the physical coordinate it has
stride $2^{24(|w|+1)}3^5$. Apply the lemma with $y=1$ and use the
existing equivalences of termination. Every vertex through the
chosen prefix has the two valuations and membership in $H$
specified in [the original construction](REPLAY.md).

| Lean declaration in `Collatz` | Scope |
|---|---|
| [`Ternary.period` and `Ternary.log_exists`](../../lean/Collatz/Ternary.lean) | Cubing identity and bounded discrete logarithm for any two units |
| `Ternary.one_odd`, `Ternary.passage`, `Ternary.prescribed` | Exact one-odd tail, strict first passage, preservation of the prefix via [`walk_lift`](../../lean/Collatz/Lift.lean) |
| [`Replay.progression` and `Replay.terminating`](../../lean/Collatz/Replay.lean) | All five paths realize the word, all five reach zero, physical first passage at any sufficiently late time with a fixed odd count |
| [`subset_sum_growth` and `subset_sum_mod`](../../lean/Collatz/Subset.lean) | Any sequence of $s$ units modulo $q>0$ has at least $\min(q,s+1)$ subset sums, hence full coverage at $q-1$ |

From `lean/` run `lake build Collatz.Replay Collatz.Subset`.
With Lean 4.37.0-rc1 the incremental build took under five seconds
here. The three axioms reported for `Ternary.prescribed`,
`Replay.terminating` and `subset_sum_mod` were `propext`,
`Classical.choice` and `Quot.sound`. No native decision is used.

## Literature and assessment

[Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)
already gives a terminating start in every positive arithmetic progression.
Existence of terminating replays follows once the progression
is retained. [Monks et al., Theorem 4.1](https://arxiv.org/pdf/1204.3904v2#page=7)
bound the number of odd inverse moves to a progression for any unit
target. [Stérin, Theorems 1 and 8 and Appendix A](https://arxiv.org/pdf/1907.00775v4)
treat fixed odd counts, the affine family and periodic terminal
halvings. See also [Daudin and Pierre, Theorem 4](https://arxiv.org/pdf/1801.07678v3)
and [our earlier review of prescribed exponents](../related-work-notes-2026-12-12/06-chang.md).
The discrete logarithm and binary coding are classical. Our focus is
the joint specification of the progression, exact counts and strict
arrival time. We make no priority claim.

**After this checkpoint.** The gap between finite growth and
nontermination is real even for the very words that obstruct a
short decreasing rank. The start changes with the deadline. The
next test is whether *every* modulus and all large fixed odd counts
allow this freedom, and how many distinct integers realize it.

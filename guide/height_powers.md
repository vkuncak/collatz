# When do winning heights matter?

Take all $0\le x<2^n$ at **exactly** $n$ shortcut steps.
Compare each row against all paths to the same height by
the deadline. Larger multiplier wins, with ties going to
the smaller start. The surviving heights are distinct.
Sum their $s$-th powers and compare with the sum over the
full column, retaining repetitions in the denominator.

At four steps the winners from $7,11,15$ end at $13,20,80$.
They represent only three of sixteen rows. Their contribution
is $113/187$ of the total height and $6969/8097$ of the
sum of squares. See [the kernel computation](../lean/Collatz/PowerRows.lean).

## A threshold near a half

**Theorem (Lean).** Set $s_*=\log_3(1/(\log_2 3-1))\simeq0.488077$.
The full sum for a fixed power $s>0$ is asymptotic to
$(1+3^s)^n/(1+s)$. The winning share

* goes to zero exponentially when $s<s_*$,
* is asymptotic to $c/\sqrt n$ at $s=s_*$, with the
  same $c$ as in the [waiting-time law](critical_words.md),
* tends to a positive limit when $s>s_*$.

Thus even summing **square roots** puts us on the positive
side. See [the precise statement](../research_report/height_powers.md)
and [Lean proofs](../lean-mathlib/README.md#powers-of-winning-heights).

## Where the exponent comes from

If $Y$ is the endpoint after $h$ odd inputs, put $V=Y/3^h$.
Then $Y^s=3^{sh}V^s$. After dividing by $(1+3^s)^n$ the
first factor gives each odd letter odds $3^s$. The critical
odds for the log multiplier are $1/(\log_2 3-1)$.

The normalized endpoint is asymptotically uniform both in
the full population and among winners at or above the
threshold. To see why, free the last $k$ bits. Whatever
the initial word, the distribution is close to uniform
for sufficiently large fixed $k$. Imposing the last $k$
comparisons costs a vanishing fraction of the survivors.
At the threshold this uses the exact survival law.
The mean of $V^s$ approaches $1/(1+s)$ in both groups.

[Chapter 20](../lean/book/Chapter20.html) gives an exercise
on the change of weights. For the separate problem of adding
each different height once through **all** earlier columns
see [the discovery clock](fall_clock.md#which-columns-matter).

# A bounded set of rival starts for every deadline

[Guide](../guide/rival_ranges.md) ·
[Chapter 24](../lean/book/Chapter24.html) ·
[First arrivals](fixed_copies.md) ·
[Multiplier order](multiplier_order.md)

Take the shortcut map $T$ on the naturals. For a target $y$ and
deadline $n$ let
$$
 P_n(y)=\max_{s\le n,\ T^s(v)=y} 2^{n-s}3^{h_s(v)} .
$$
Here $h_s(v)$ counts the odd inputs. All starts are allowed.
Include the empty path so $P_n(y)\ge2^n$. A **maximizer**
attains this profile, including ties. We want to find
maximizers by following a bounded list of forward trajectories.

## The first arrival gives a uniform bound

**Theorem (Lean).** For every $x,n\ge0$ put
$Y=T^n(x)$, $P=P_n(Y)$ and $X=\max(x,3\cdot2^{499})$.
Then
$$
 9\cdot 2^nY\le 10PX.
$$
In particular every maximizing start is at most $\lfloor10X/9\rfloor$
at **every** deadline. This includes bounded, periodic and
escaping trajectories. The threshold is very large. We retain
it to make the bound independent of the deadline and of
any hypothesis on the future of $x$.

**Proof.** Use the earliest arrival at $Y$ from any start
in $[0,X]$, taking the least start on a tie. Write $z$ for
the start and $i\le n$ for its time. All its prefixes are
first. Hence no state repeats up to time $i$, and all the
outputs after time zero exceed $X$. Every input before time
$i$ is at least $2^{500}$. Indeed a smaller input has
successor at most $3\cdot2^{499}\le X$. This argument also
allows $i=0$.

Apply the [high path estimate](../lean/Collatz/ArcBudget.lean)
to this first arrival. Since its multiplier is at most $P/2^n$,
$$
 \frac{2^nY}{P}\le\frac{2^iY}{3^{h_i(z)}}\le\frac{10z}{9}
 \le\frac{10X}{9}.
$$
For a maximizer $(v,s)$, the nonnegative affine correction
gives $v\le 2^sY/3^{h_s(v)}=2^nY/P$. The original path
from $x$ need satisfy neither the height nor the simplicity
assumption. [RivalRange](../lean/Collatz/RivalRange.lean)
proves `simple_first`, `high_first`, `first_arc` and
`first_profile_cost` with a general cutoff, then `uniform_cost`.

## A small exact list at finite depth

**Theorem (Lean).** Every maximizer satisfies
$$
 v\le R(x,n):=\min\{Y,\ x+\lfloor h_n(x)/3\rfloor,\
                          \lfloor10X/9\rfloor\}.
$$
For the best **strictly earlier** arrivals at $Y$, use
$R(T(x),n-1)$ when $n>0$. The two additional bounds follow
from the empty path and the [per-rise cost](corner_records.md#correcting-the-last-few-rows).
For the earlier comparison we use $Y=T^{n-1}(T(x))$.
See `AtProfile.source`, `AtProfile.small` and `Attains.bound`.

A word loses at $n$ if some rival visits $Y$ by $n$ with
a better multiplier or an equal one and a smaller start.
The [finite test](../lean/Collatz/SmallRivals.lean) only
has to look for such a rival among $0\le v\le R(x,n)$.
Indeed a strict improvement allows us to take **any**
maximizer. In the tie case, a smaller winning rival must
itself attain the maximum. This proves `small_loss` and
`same_rejection`. We are bounding the sources needed for a
decision, without enumerating all the inferior arrivals.
The bound can first be applied to $x\bmod2^n$ by `small_bits`.

There is always a maximizer that wins the word test
at its own time (`profile_winner`). Take any maximizing
path and apply `choose_score` at its arrival time. The
new path arrives no later and its multiplier cannot drop.
It also cannot rise, by maximality at the original deadline.

## Deciding which copy arrives first

**Theorem (Lean).** Take $x<2^n$, $0\le j<M$ and
$y=Y+3^{h_n(x)}j$. To decide whether $x+2^n j$ is first
at time $n$ among $M2^n$ starts, check both conditions.

1. There is no loss for $x$ in the first list.
2. There is no $v\le R(T(x),n-1)$ visiting $Y$ at time
   $s<n$ with $2^s y<M2^n3^{h_s(v)}$.

The second condition is empty at time zero. By the
[grid test](first_winners.md#a-whole-interval-of-copies)
failure of the earlier comparison is witnessed by a best
strictly earlier path, so the list suffices. See
[TestCopies](../lean/Collatz/TestCopies.lean), `earlierTooLarge_iff`
and `testCopy_iff`.

These are at most $(n+1)(R(x,n)+1)+n(R(T(x),n-1)+1)$
start and time pairs, independent of $M,j$. This is a count
of pairs. It does not bound the size of each integer operation
or account for repeated path evaluations in a direct decision
procedure. For $x=27,n=58$ the count is 5086. The kernel
checks $M=8,9$ on their last copies and the subsequent loss
at $M=9$ without a proposed competitor.

## Relation to the component argument

[Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
compare the costs of starts on an escaping component.
The [earlier comparison](multiplier_order.md#relation-to-earlier-work)
discusses their product and the finite inverse tests in the
rStation manuscripts [152](https://rstation.ai/problems/collatz/papers/152/v1)
and [167](https://rstation.ai/problems/collatz/papers/167/v1).
In [Chapter 23](fixed_copies.md#exact-stabilization-along-escaping-trajectories)
one first waits for an escaping path to stay high forever.
Here the first arrival from a finite interval lets us
avoid that wait, bound the sources from the input alone,
and use the result to evaluate the original finite tests.
We make no priority claim. The theorem gives no time by
which all future meetings must have occurred.

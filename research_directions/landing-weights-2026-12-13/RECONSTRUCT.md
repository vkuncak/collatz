# Exact optimization over two landings in polynomial bit complexity

Let $S=27\mathbb N_0+20$. Use $L$ for first positive return to $S$
or termination at 1. For each $y\in S$ compute
$$
 M_2(y)=\min\{x\in S : L(x)=p\in S,\ L(p)=y\}.
$$
**Theorem.** [two.py](two.py) computes the exact minimum and
intermediate value using a number of bit operations polynomial in
the bit length of $y$. It uses $O(1+\log\log y)$ groups of possible
return times. Only $O((1+\log y)(1+\log\log y))$ candidates for
the intermediate value need to be considered.

This answers the problem exposed by the [polynomial separation](TWO.md).
A very large intermediate can be essential. The algorithm reconstructs
it from a high power of three dividing a small correction to a known
integer. For instance, in index coordinates the actual minimum for
the target $29\,787\,490\,175$ is $19\,884\,107$ through
$211\,822\,152\,360$. The greedy answer is $111\,577\,100\,831$.

## Bound a normalized parameter

For a section value $y$, write
$$
 4y+1=3^{d+3}w_y,\quad 3\nmid w_y,\qquad
 P_y=2^d w_y,\qquad A=3/2 .
$$
Thus $4y+1=27P_y A^d$. We have $P_y\ge2$ since $P_y=1$
would give $4y+1=27$. The [one-return formula](MINIMUM.md)
gives, for the least predecessor $M(y)$,
$$
                 6P_y-1\le M(y)<171P_y.
$$
The lower bound is checked on the 48 affine lines at $P=2$
and on their slopes in [check_minimum.py](check_minimum.py).
Initialize the best source height $b$ to $M(M(y))$. A competitive
intermediate $p$ satisfies $L(p)=y$ and $M(p)\le b$. Therefore
$$
 P_p\le R=\lfloor(b+1)/6\rfloor\le900P_y.
$$
Indeed $M(M(y))<171(4M(y)+1)/27$ and $M(y)<171P_y$.
We may decrease $b$ whenever we find a better pair.

## One integer encodes the unknown history

Let $t$ be the last return time from $p$ to $y$, with $h$
odd inputs. Write $D=v_3(4p+1)-3$ and put
$$
 2^t y=3^h p+B,\quad K=4B-3^h,\quad Z_t=4\cdot2^t y,
 \quad H_t=2^t A^d .
$$
The key facts are
$$
 |K|\le48H_t,\qquad K\text{ odd},\qquad
 Z_t-K=3^{h+D+3}w_p. \tag{1}
$$

To bound $B$, consider a suffix of length $i$ with $h_i$ odd
inputs. The [balance](README.md) and the terminal reserve one
give $2h_i-i\le d+2$, also true for the empty suffix.
Each odd input contributes $1/2$ followed by multiplication by
$3^{h_i}/2^i$ for the suffix after it. Hence
$$
 \frac B{2^t}\le\frac12\sum_{i\ge0}
 \frac{3^{\min(i,(i+d+2)/2)}}{2^i}
 <12 A^d.
$$
Split before $i=d+2$. The first part is below $A^{d+2}$ and
the rest is $A^{d+2}/(2-\sqrt3)$. The same bound on an individual
suffix gives $3^h\le 2^t A^{d+2}$. This proves (1).

Since $Z_t-K\ge(27P_y-49)H_t\ge 2P_y H_t$, using $w_p=P_p/2^D$
gives
$$
 3^{h+D+3}\ge\frac{2P_y H_t\,2^D}{R}
             \ge H_t\,2^D/450. \tag{2}
$$
Thus for each $t$ there are at most a constant number of possible
$K$ in the interval from (1). The next step groups many $t$ together.

## Why the possible times are sparse

We claim
$$
             D\ge |t-d|/3-25. \tag{3}
$$
For $t\ge d$ use $2h\le t+d+1$ from the full first-return
balance. Equation (2) implies
$$
 A^D\ge\frac{(2/\sqrt3)^{t-d}}{450\cdot3^{7/2}}
       > 2^{(t-d)/5-15}.
$$
Use $A<2^{3/5}$ to conclude. For $t<d$, use $h\le t$ instead
to get $A^D\ge A^{d-t}/(450\cdot27)$ and $A^{25}>450\cdot27$.
In particular all possibilities have
$t\le d+3\lfloor\log_2 R\rfloor+75$ since $2^D\le R$.

Cover this range by integer intervals $[u,v]$. Use singletons
when $|t-d|<252$. On either side of that window, start at
distance $m=252$ and take distances $m$ through
$m+\lfloor m/6\rfloor$, truncating at the limit. Continue at
the next unused distance. Thus $m=\min|t-d|$ on the interval
and $v-u\le m/6$. The distances grow geometrically, yielding
$O(1+\log\log y)$ intervals.

For each interval take $D_0=\max(0,\lceil m/3\rceil-25)$ and
the **smallest** nonnegative power of three $Q$ at least
$$
               (Z_u-48H_u)\,2^{D_0}/R .
$$
The unknown power $3^{h+D+3}$ is at least this threshold by
(1), (3) and $w_p\le R/2^{D_0}$. Thus $Q$ divides it. Enumerate
$$
  J\equiv Z_v\bmod Q,\qquad |J|\le48H_v.
$$
The true $J=2^{v-t}K$ is included. For singletons
$Q\ge H_v/450$, giving at most 43,201 values. On a distant interval,
$$
 Q\ge H_v\,2^{m/3-25-(v-u)}/450
   > H_v\,2^{m/6-34}\ge256H_v.
$$
There is at most one possible $J$ across **all** times in such
an interval. Since $K$ is odd, discard zero and recover
$t=v-v_2(|J|)$ uniquely. Discard $t<u$.

## Recover and verify the intermediate

Divide $Z_v-J$ by $2^{v-t}$ and strip all factors of three.
The remaining positive integer is $w_p$, and the ternary exponent
minus three is $h+D$. Try $D$ from $D_0$ through
$\lfloor\log_2(R/w_p)\rfloor$, enforcing $0\le h\le
\min(t,\lfloor(t+d+1)/2\rfloor)$ and $3^D w_p\equiv3\bmod4$.
Recover $p=(3^{D+3}w_p-1)/4$. Replay exactly $t$ steps, rejecting
any earlier stop or incorrect endpoint. Update with $M(p)$.
The implementation skips candidates once $6P_p-1\ge b$ in
increasing $D$. Even the same $t,K$ can admit several branches.
Both $1262$ and $11360$ first reach $533$ with $t=6,K=125$,
via `011100` and `000001` respectively.

All competitive intermediates survive the necessary tests until
an equally good or better witness is known. Every accepted path
is checked. The initial pair is feasible, proving correctness.
Every integer has $O(1+\log y)$ bits. There are $O(1+\log y)$
choices of $D$ per residue, and even a rejected path costs at
most $O(1+\log y)$ shortcut steps. The least-source subroutine
is also polynomial in the bit length. This proves the theorem.
For the index map $F$ use $(M_2(27f+20)-20)/27$ for $f>0$.
At $f=0$ the minimum index is zero because termination also
maps to zero.

## Verification and scope

From this directory run `python3 -B check_minimum.py` then
`python3 -B check_two.py`. For an individual target run
`python3 -B two.py 29787490175`. The [test](check_two.py)
agrees with the first occurrences in an independent forward
scan from 14,000 section sources for all 512 initial section
targets. For the [difficult family](TWO.md) with $t=3001$ the
target has 59,462 bits. The program considered 294 time intervals,
5,875 residue candidates and 832 choices in the inner loop,
recovering the constructed 39,018-bit source as the exact optimum.
These examples test an algorithm justified by the inequalities,
independently of a search cutoff.

[ReturnSuffix](../../lean/Collatz/ReturnSuffix.lean) proves the
exact balance and odd-count bound for the suffixes.
[The Lean inventory](../../lean/README.md#two-first-returns)
distinguishes the other verified lemmas from the written proof
of the algorithm. The earlier [two-landing result](../index-restrictions-2026-12-12/MINIMUM.md#2-earlier-visits-can-exclude-additional-indices)
rules out any fixed modulus for testing smaller ancestors within
two landings. Here the modulus varies with the target and proposed
time. The [comparison to previous inverse methods](../optimal-prefixes-2026-12-13/RELATED.md)
gives context. No claim of priority is made.

For three returns the candidate budget is on $M_2(p)$.
The lower estimate $6P_p-1\le M(p)$ gives no such bound on
$M_2(p)$. This is precisely where the proof above stops. Seek
a simultaneous bound on the two affine corrections before
extending this algorithm to deeper paths.

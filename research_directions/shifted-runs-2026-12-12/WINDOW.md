# An explicit linear window for descent from local complexity

Use the **original shortcut map** $T$. For a signed rational $x$ with
odd reduced denominator, use parity of the numerator, with the usual
even and odd formulas. Write $w_x(N)$ for its first $N$ parity bits,
and $p_w(\ell)$ for the number of distinct contiguous length-$\ell$
words wholly in $w$, overlaps included. All logs in this note are
base two and $\kappa=\log 3$.

[Weaver's finite descent theorem as reconstructed in the report](../../research_report/sections/paper173_descent.tex)
supplies a window multiplier $K$ and a size threshold $X_0$ after
the complexity bound, descent exponent and denominator parameter
are fixed. We give an explicit sufficient multiplier for integers.
The proof uses the report's arithmetic inputs through the
[finite-dimensional estimate](DICTIONARY.md#the-finite-dimensional-estimate).
We make no priority claim outside the comparison with the report.

## The integer result

**Theorem.** Fix $A>0$, $0<\eta\le1$ and a real number
$$
 K>1+\kappa A.
$$
For every sufficiently large integer $x$ in absolute value, put
$L=\lfloor\log |x|\rfloor$ and $N=\lfloor KL\rfloor$. Then
$$
 p_{w_x(N)}(L)\le AL
 \quad\Longrightarrow\quad
 \exists\,0<t\le N,\quad |T^t x|<|x|^\eta .
$$
The same statement holds for signed rationals with odd reduced
denominator $d$ satisfying $\log d\le g(L)$ for any **fixed**
function $g(L)=o(L)$, with a threshold allowed to depend on $g$.
The threshold is ineffective. For example, for integers and $A=1$
one may use $K=3$. This gives a precise hypothesis on a finite
word, without a test of whether an individual small input exceeds
the threshold.

Here is the more general estimate behind the theorem. Consider a
sequence with $L\to\infty$, $\log d=o(L)$,
$1\le\ell\le N$, $\ell\gg L$, $N=O(L)$, and suppose
$$
 |x_i|\ge |x|^\eta\quad(0\le i\le N),\qquad x_i=T^i x.
$$
Put $a=dx$ and $p=p_{w_x(N)}(\ell)$. Then either all factors
are distinct, or
$$
 N \le \log\!\left(|a|/3^{v_3(a)}\right)+\kappa p+o(L). \tag{1}
$$
Uniformity here means that a violation by any fixed positive
fraction of $L$ on a subsequence is impossible. With $\ell=L$ the
all-distinct count is $N-L+1$. On the other alternative divide (1)
by $L$ and use $\log|a|\le L+1+o(L)$. This proves the theorem.

## 1. Parse up to the last repeated factor

Call a start fresh if its length-$\ell$ word has not occurred at
an earlier start. There are exactly $p$ fresh starts. Suppose there
is a repeat, and let $j$ be the **last** start matching some earlier
one. Put
$$
 H=j+\ell,\qquad r=N-H.
$$
All $r$ starts after $j$ are fresh. Scan from position zero up to
but excluding $j$. At a fresh start take one literal symbol.
Otherwise copy $\ell$ symbols from an earlier start, truncating
only if the copy would pass $j$. Then append the full copy at $j$.
This parses $H$ symbols. There are at most $p-r$ literals and
$O(1+N/\ell)$ copies, including the possible truncated copy.
The distinct starts count is essential. A copy may overlap its
source. We only assert a word identity at this point.

### Converting the parse into boundedly many powers

Pass to a subsequence fixing the number of copies, their order
and the limits of their backward distances divided by $L$.
Treat a maximal stretch of literals as a single ordinary piece.
For a copy of length $u$ and backward distance $b$, proceed
according to the following two cases.

* If $b=o(L)$, the target is a power of a word of length $b$
  followed by a fringe of length $<b$, or just a short word
  when $u<b$. Both the new base and the fringe have length $o(L)$.
* If $b\gg L$, split the copy into at most $\lceil u/b\rceil$
  consecutive copies of length at most $b$. Each such source lies
  entirely inside the prefix already parsed, possibly including an
  earlier part of this very copy. The number of subcopies is bounded
  along the subsequence.

Maintain a list of ordinary labelled pieces and powers of short
bases. A subcopy from the previous prefix can be cut out of that
list. If a cut hits an ordinary label, split **all occurrences**
of the label at the same offset. The total length of the distinct
ordinary labels does not increase under such a split. Use separate
labels for pieces if needed, even when their strings happen to
coincide. For a cut inside a short power, take its whole intervening
copies of the base and at most two partial end pieces, each of length
$o(L)$. Keep the base available for reuse. After the cuts, append
the requested pieces using the existing labels or short bases.
For each subcopy only two boundary cuts are needed. The number of
pieces may increase by a bounded factor per operation, so finite
induction gives a bounded total number. The bound can depend on the
extracted sequence. This is sufficient in a contradiction by a fixed
positive fraction.

Consequently the parsed prefix is a concatenation of boundedly many
pieces. Ordinary labels are used singly, possibly many times, and
short bases may be used to arbitrary powers. The sum of lengths of
all distinct labels and bases is at most
$$
 p-r+o(L). \tag{2}
$$
Extract once more to fix the list of labels, their reuse pattern
and every short-base designation. No actual word is required to
be constant along this sequence.

[LastCopy.lean](../../lean/Collatz/LastCopy.lean) formalizes the
combinatorial parse. The factor at each start is supplied as a
label. Theorems `last_copy` and `window` verify the fresh count,
the two parse certificates and the transfer of a rational inequality
from the truncated word to the full window. The asymptotic splitting
into powers and the Diophantine arguments remain written proofs.

## 2. Use the whole orbit to separate one term in real size

Put $b_i=x_i\bmod 2$, $h_i=\sum_{j<i}b_j$ and $M_i=2^i/3^{h_i}$.
For a word $W$ of length $t$ with $h$ ones write
$2^t y'=3^h y+C_W$, $D_W=C_W/3^h$. The input parity here is the
actual shortcut parity. The two exact identities
$$
 M_i x_i=x+\frac13\sum_{j<i} b_jM_j
     =x\prod_{j<i}\left(1+\frac{b_j}{3x_j}\right)
$$
follow by telescoping and multiplication respectively. Since the
trajectory stays above the given absolute threshold,
$$
 M_i\le |x|^{1-\eta}\exp\left(\frac{N}{3|x|^\eta}\right)
 \le 2|x|^{1-\eta},\qquad 0\le i\le N . \tag{3}
$$
Here $\exp$ is the natural exponential. The bound also holds for
negative states by the absolute triangle inequality.

A piece $W$ starting at $i$ contributes $M_iD_W$ to the additive
sum. Even when the piece itself contracts very strongly, we have
$$
 M_iD_W=\frac13\sum_{i\le j<i+t}b_j M_j
       =O(L|x|^{1-\eta}).
$$
For a powered short base $W^q$ use instead
$$
 M_iD_{W^q} = E_W (M_i-M_{i+qt}),\qquad
 E_W=\frac{C_W}{3^h-2^t}.
$$
The denominator is odd and nonzero. Its absolute value and the
height of $E_W$ are $2^{o(L)}$ since $t=o(L)$ and
$0\le C_W\le3^t-2^t$ by induction. Both terms after splitting the
difference have size at most $2^{o(L)}|x|^{1-\eta}$ by (3).
Thus each separate term is exponentially small compared with $|x|$
at scale $H\asymp L$. The argument does not presume expansion of
the individual pieces.

## 3. Apply the arithmetic estimate

Clear the short denominators by a common positive odd integer
$Q=2^{o(L)}$, using their product in absolute value. Multiply the
identity for $M_H x_H$ by $Qd$. The resulting rational number $Z$
has $v_2(Z)\ge H$, because every $dx_i$ is integral. Use the
following fixed number of coordinates for the finite-dimensional
estimate in [DICTIONARY.md](DICTIONARY.md).

* The leading coordinate is $Y_0=Qa$.
* For each ordinary label with nonzero offset use just one
  $QdD_W$, regardless of its number of occurrences.
* For each short power with nonzero offset use $QdE_W$. Repeated
  occurrences can share this coordinate too.

All coordinates are nonzero rational $S$-integers for
$S=\{\infty,2,3\}$ after deleting zero terms. Their heights and
those of the multiplying units $M_i$ are $2^{O(H)}$. Equation (3)
and the two piece identities give the required real gap relative
to $Y_0$. The coefficients are fixed signs, and the number of terms
is fixed after extraction, taking each label's offset to vanish
identically or stay nonzero on the chosen subsequence. Thus (3) of that estimate applies at
integer scale $H$.

The leading coordinate contributes $v_2(Y_0)$ plus the log of its
$S$-norm product, in total
$\log(|a|/3^{v_3(a)})+o(L)$. Each short coordinate costs $o(L)$.
For an ordinary label the powers of 3 in the denominator cancel out
of the norm product. Its cost is at most
$\log C_W+o(L)\le\kappa |W|+o(L)$. The factors $Qd$ cost only
$o(L)$ across the bounded list. By (2) we obtain
$$
 N-r=H \le \log(|a|/3^{v_3(a)})+\kappa(p-r)+o(L).
$$
Since $\kappa>1$, this proves (1) and even retains a saving
$(\kappa-1)r$ when the last repeated start is early. This argument
is sequential and the box is fixed before the final limit. It gives
no effective estimate for the starting height.

## 4. The actual residual family

Keep the original target from [the report's application](../../research_report/sections/paper173_application.tex).
In this subsection $L=2\cdot3^r+1$, $N_r=2^L-1$ and
$H_r=(3^{L+2}+c_r)/64$ with $c_r=29$ for odd $r$ and 13 otherwise.
The checkpoint $H_r$ occurs after $L+6$ shortcut steps. Suppose
that the next $N=O(L)$ steps stay at least $N_r$, and $\ell\gg L$.
For the actual word $w=w_{H_r}(N)$, either every length-$\ell$
factor is distinct or
$$
 N\le\kappa p_w(\ell)+o(L). \tag{4}
$$
Indeed multiply the orbit identity by $64Q$ and use leading
coordinate $Q3^{L+2}$, which has zero binary valuation and
log norm product $o(L)$. The extra coordinate $Qc_r$ costs $o(L)$
and has the required real gap. Each other term has the gap too,
since the prefix multipliers are $O(H_r/N_r)$. All other steps
are unchanged. The large power of three now contributes no leading
cost. This is why retaining the specific checkpoint matters.

For the $4L$-bit tail and $\ell=L$, non-descent therefore requires
$$
 p_w(L)\ge (4/\kappa-o(1))L,\qquad 4/\kappa=2.523719\ldots .
$$
For example, at most $5L/2$ such factors forces a value below
**the original $N_r$** by original time $5L+6$ for all sufficiently
large $r$. At $\ell=\lfloor\log H_r\rfloor=(\kappa+o(1))L$,
all factors must be distinct for large $r$, since
$\kappa(4-\kappa)<4$. This latter distinctness also follows from
[Theorem J](../../research_report/sections/december_individual.tex).
Estimate (4) controls total reuse even when one repeated factor
would not violate that theorem.

## 5. What the argument says about pure record growth

For $D>1$ fixed, consider the first $N=\lfloor D\ell\rfloor$
**letters** of any infinite A/B path from a fixed input. The two
letters are the actual record growth choices in [RECORD.md](RECORD.md).
For large $\ell$, the number $p$ of different length-$\ell$ factors
satisfies
$$
 p\ge \min\{N-\ell+1,\ N/\kappa-o(\ell)\}.
$$
To see this, perform the same parse in letters. The copied prefix
of $N-r$ letters has shortcut length $N-r+2b$ for $b$ letters B.
The ordinary labels from literal pieces contain at most $p-r$
letters plus $o(\ell)$ and at most $b+o(\ell)$ occurrences of B.
The refinement in step 1 partitions the original literals, and
copies do not create new labels except for short fringes. Thus
the distinct-word cost in the [growth theorem](DICTIONARY.md)
is at most $\kappa(p-r+b)+o(\ell)$, by the odd counts. Since
$\kappa<2$ this proves the assertion. Superlinear complexity of
the infinite word alone already follows from the report by coding
A as 1 and B as 011. The finite-window proportion is the point here.

## Direct checks and limitations

[The checker](check_window.py) verifies the parse and exact factor
counts on 18,434 finite word and length pairs, including 3,450
parses with overlap. It tests the affine identities on 24 signed
rational starts. It also generates the actual tail, with no random
model, by taking $L$ odd steps from $N_r$ to $3^L-1$, checking the
six parity bits up to $H_r$, then taking exactly $4L$ more steps.

| $r$ | $L$ | $p_w(L)$ | Possible starts | First drop below $N_r$ in steps from $H_r$ |
|---:|---:|---:|---:|---:|
| 1 | 7 | 18 | 22 | 2 |
| 2 | 19 | 58 | 58 | 31 |
| 3 | 55 | 166 | 166 | 74 |
| 4 | 163 | 490 | 490 | 435 |
| 5 | 487 | 1462 | 1462 | 1330 |
| 6 | 1459 | 4378 | 4378 | 4405 |
| 7 | 4375 | 13126 | 13126 | 12694 |
| 8 | 13123 | 39370 | 39370 | 36956 |
| 9 | 39367 | 118102 | 118102 | 112069 |

Every sample descends. **None** meets the sufficient $5L/2$
factor-count test. For $r=2,\ldots,9$ every length-$L$ factor
is distinct. These are exact finite observations and give no
threshold for the asymptotic theorem. Do not extrapolate the
small sample to all $r$.

For a separate elementary inequality in the presence of a plateau
in the factor counts, see [PLATEAU.md](PLATEAU.md). That proof
gives an explicit alternative involving a short cycle.

[RATIONAL.md](RATIONAL.md) gives an explicit multiplier when the
reduced odd denominator may grow as a fixed power of the input size.

## Assessment

This argument uses the original integer, the exact stopping target
and all intermediate parities, without any cap on branch changes.
The unresolved direction is an **upper** bound on actual repetition
complexity, or another certificate for high-complexity paths.
High odd counts do not imply a useful upper bound on factor count.
The report gives explicit counterexamples to that inference.

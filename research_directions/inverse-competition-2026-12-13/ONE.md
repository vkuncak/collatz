# A sharp lower bound on every prefix

Let $P$ be the [record map](../shifted-runs-2026-12-12/RECORD.md)
at $9n-1$. Write $K_k$ for the least sources of the positive
outputs of $P^k$. Put $x_t=T^t(9n-1)$, where the shortcut $T$
halves an even input and sends an odd input $x$ to $(3x+1)/2$.
Let $B_t$ count odd minus even inputs in the first $t$ steps,
starting at zero. If $P^k(n)>0$, the clock $t_k$ is the first
time $B_t=k$ and $x_{t_k}=9P^k(n)-1$.

**Theorem.** For every $k\ge1$ and $n\in K_k$,

$$
 B_t\ge-1 \qquad(0\le t\le t_k).
$$

This improves the [earlier uniform bound](../shifted-runs-2026-12-12/STRIP.md)
of $-17$. The example $n=7$ at depth one starts with 011 and
attains $-1$.

## Delete a balanced prefix

Whenever $0<t\le t_k$, $B_t=0$ and $x_t=9m-1$, we have

$$
 P^k(m)=P^k(n),\qquad m<n.
$$

The first identity follows because the suffix starts again at
balance zero and first hits $k$ at the original endpoint. It is
irrelevant how many lower records were already set in the omitted
prefix. For the inequality, every odd input multiplies the shifted
value $x+1$ by $3/2$, while every even input on a successful path
multiplies it by at most $6/11$. Indeed all inputs are units
modulo 3 and halving 2, 4 or 8 precludes returning to the section.
Thus a nonempty balanced prefix contracts the shifted value by a
factor at most $9/11$.

If any prefix reaches $-2$, wait for its first subsequent return
to zero. This occurs before the positive final record and ends
with two odd steps. These land at $8\bmod9$, since for two odd
inputs the result is $(9x+5)/4$. Deleting the balanced prefix
now contradicts $n\in K_k$. This proves the theorem.

Consequently a fixed $n$ belonging to every $K_k$ stays at or
above $-1$ for its entire shortcut orbit. This follows by using
$k\ge t$ at any given time $t$. The fair-walk bound from the
earlier argument improves to $d(K_k)\le2/(k+2)$ by stopping
at $-2$ and $k$.

## Restrictions on every later state

Suppose $n$ belongs to every $K_k$. Fix a time $t$, write $b=B_t$
and let $e$ count the even inputs through this prefix. Any path
from $9m-1$ to $x_t$ of balance $b$ forces $m\ge n$. Choose a
record depth larger than every balance attained in either prefix
and append the common continuation. Both paths first reach the
chosen depth at the same state. This permits replacement paths
which overshoot $b$ before meeting.

Set $h=v_3(x_t+1)$ and $u=(x_t+1)/3^h$. The following tests apply
at every time, including visits outside the section.

* Once $e\ge1$, one has $h\le b+1$.
* Once $e\ge2$, one also has
  $$
    2^{h+1}u\not\equiv1\pmod{3^{b+3-h}}.
  $$

For the first test, if $b\ge0$ and $h\ge b+2$, a prefix of $b$
odd steps reaches $x_t$ from the section with index
$m=2^b(x_t+1)/3^{b+2}$. All these odd inputs are forced by
divisibility of $9m$ by $2^b$. Its shifted multiplier
$(3/2)^b$ strictly exceeds that of the original prefix, which
is at most $(3/2)^b(9/11)^e$. Thus $m<n$. At $b=-1$ the next
input must be odd by the theorem. If $h\ge1$, this gives a
balanced section visit, which is impossible.

For the second test take $s=b+1-h\ge0$. Consider a path of
$s$ odd inputs, one even input and $h$ odd inputs. Its balance
is $b$. The index of its source would have to satisfy

$$
 2^{b+2}(x_t+1)=3^{b+3}m+2^s3^h.
$$

The excluded congruence makes $m$ integral. It is positive since
$0<2^s3^h\le3^{b+1}<3^{b+3}$. To verify the word, divide the
equation by $3^h$ and rearrange it as

$$
 9m\,3^s=2^s(2^{h+1}u-1).
$$

Thus $9m$ has exactly $s$ factors of two. After those $s$ odd
inputs the shifted value is $2^{h+1}u-1$. The next input is
even, putting the shifted value at $2^hu$. The remaining $h$
odd inputs land at $x_t$. The shifted multiplier of this
alternative is at least $(3/2)^b(3/4)$ because a halving
multiplies the shifted value by more than $1/2$. This exceeds
the actual multiplier, at most $(3/2)^b(9/11)^2$. Again $m<n$,
a contradiction.

Both restrictions are preserved by any further odd step. It
increases $b$ and $h$ by one while dividing $u$ by two. Thus
the new tests need evaluation only just after even inputs. At
balance $-1$, for instance, after two or more even inputs the
only possible residues of $x_t$ modulo 9 are 1 and 7. The first
test forces a unit with $3\nmid x_t+1$, and the second removes
residue 4.

The tests discard two families of possible competing paths.
They give necessary conditions for a fixed indefinitely least
source and do not establish the existence or absence of one.

## Formal scope

[StripOne.lean](../../lean/Collatz/StripOne.lean) proves the
finite clock characterization and the balanced-prefix meeting
identity for arbitrary positive sources with positive $k$-th
output. Minimality enters in `K.no_balanced`, `K.strip_one`
and `survives_strip_one`. [ValuationGate.lean](../../lean/Collatz/ValuationGate.lean)
proves the first residue test at every finite depth in
`K.valuation_gate`, using the more general matching lemma
`prefix_meeting`. The second residue test and the density
consequence above are ordinary mathematical arguments.

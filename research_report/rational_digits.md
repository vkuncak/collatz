# A finite-state rule for a shortcut in base 3/2

Supplement to §64. See the [guide’s worked example](../guide/formalizations.md),
the [reading note](../research_directions/related-work-notes-2026-12-12/10-formalizations.md) and the
[Lean source](../lean/Collatz/RationalDigits.lean).
The task comes from [Eliahou and Verger-Gaugry, Question 20](https://doi.org/10.5802/crmath.662)
([arXiv Question 4.4](https://arxiv.org/abs/2504.13716v1)).
We address the computational part and its use for a fixed parity word.

## Theorem 1. Three states are necessary and sufficient

Use digits $a(n)=2n\bmod3$ and parents $p(n)=\lfloor 2n/3\rfloor$,
the modified division algorithm of [Akiyama, Frougny and Sakarovitch](https://doi.org/10.1007/s11856-008-1056-4)
for this base. Write $D_k(n)$ for the last $k$ digits with zero
padding. Lists in Lean start at the units end. In the printed examples
the least significant digit is on the right.

For even inputs a deterministic machine that reads right to left and
writes one digit immediately at each position can halve using exactly
three states. Leading zeros in the result are allowed. The parity
branch is supplied. An odd step merely appends 1.

**Proof.** Use [Marsault and Sakarovitch, §5, Definition 16](https://arxiv.org/abs/1208.5412v2)
with $p=3,q=2$ and doubled digits. To invert this converter suppose the
unread numbers satisfy $n=2m+c$, with $0\le c<3$. Substituting
$2n=3p(n)+a$ and $2m=3p(m)+b$ gives

$$
  2(c+b)=a+3c',\qquad p(n)=2p(m)+c'.
$$

Here $b=(2a-c)\bmod3$ is unique and $c'$ again lies in
$\{0,1,2\}$. The [nine transitions](../guide/formalizations.md#a-three-state-division-rule)
exhaust the cases. Start at carry zero. Induction proves correctness for
every width. Once the input ends the invariant forces both remaining
quantities to vanish. If $n$ is odd, $2T(n)=3n+1$ proves the append rule.

For necessity, the inputs $16,14,22$ end in $022,001,012$.
Their halves end in $011,122,221$. The third input is always zero
and its required output takes all three values. Thus the states after
reading two digits are pairwise distinct. This argument does not
assume any specific form of carry.

## Theorem 2. The exact number of matching digits

Let $x'=x+2^t m$ with $m\ge0$. Put $h$ equal to the number of odd
inputs among the first $t$ steps from $x$. For each $k\ge0$,

$$
 D_{h+k}(T^t x')=D_{h+k}(T^t x)
 \quad\Longleftrightarrow\quad D_k(x')=D_k(x).
$$

**Proof.** A difference $d$ preserves the first digit iff $3\mid d$.
When $d=3s$ the parents differ by $2s$. Induction gives
$D_k(u)=D_k(v)$ iff $u\equiv v\bmod 3^k$. The prescribed displacement
preserves all $t$ parities and becomes $3^h m$ by
[`walk_lift`](../lean/Collatz/Lift.lean). Both tests are therefore
equivalent to $3^k\mid m$.

In particular $D_3(20)=121$ characterizes the return class. Three
rises suffice to determine the final test from the parity word.
The statement concerns an endpoint. A landing further requires
absence of earlier hits to the section or to 1. No fixed suffix
decides even the first parity, since $3^k$ is odd.

## Lean scope

[`RationalDigits`](../lean/Collatz/RationalDigits.lean) proves
`odd_step`, `column`, `halve_spec`, `even_step` and the lower bound
`three_states`. The latter asks for any summary of two digits and a
function of this summary and the third digit. The second theorem is
`extra_digits`, with `digits_iff`, `section_iff`, `enters`, `opposite`
and `three_rises`. The statements use padded digits at arbitrary finite
widths. From `lean/` run

```sh
lake build Collatz.RationalDigits
lake env lean CheckRationalDigits.lean
lake env leanchecker -v Collatz.RationalDigits
```

The [15 axiom checks](../lean/rational_digits_verification.txt) use at
most the standard axioms. No external formalization enters these proofs.

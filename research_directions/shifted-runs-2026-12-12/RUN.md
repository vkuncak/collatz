# Increasing stretches with a decreasing exponent sum

This is the argument first proposed in conversation after PR #58.
Keep $T$, $S=20+27\mathbb N_0$, $L$ and $F(k)=\lfloor L(27k+20)/27\rfloor$
as in [S40–S42](../odd-landing-2026-12-12/README.md). In this note $R$
can be either `SingleClass.R` or `Selected.direct.retainedStep`.
Both are [implemented here](../../lean/Collatz/SingleClass.lean). They
apply $F$, skip omitted inputs while $F$ decreases, then replace any
remaining omitted positive input by the unique source of its image
in $83\bmod128$. They keep zero.

## The local theorem

For positive integers $q$ put $A(q)=8q-1$ and $B(q)=1536q-45$. Then

$$
 F(A(q))=F(B(q))=9q-1,\qquad B(q)\in H,\qquad
 R(B(8q))=B(9q).
$$

Indeed the shortcut path from $27A(q)+20$ is
$216q-7,324q-10,162q-5,243q-7$. The two interior points have
residues 17 and 22. This is the expanding branch 101 of the
[original map](../landing-dynamics-2026-12-12/README.md).
The [inverse formula](../odd-landing-2026-12-12/TIGHTER.md) at
$f=9q-1$ starts with $4f+3=36q-1\equiv2\bmod3$. Hence its
representative is $128(12q-1)+83=B(q)$. Since $f$ has the strictly
smaller source $A(q)$, $B(q)$ is in $H$. Now
$F(B(8q))=72q-1=A(9q)$. Both rules omit $A(9q)$ because its
residue is 7 modulo 8, while the retained class is 3 modulo 8.
The next step from it grows, so normalization gives exactly $B(9q)$.

Write $j+45=2^a3^b w$ with $\gcd(w,6)=1$. On this transition
$8(R(j)+45)=9(j+45)$. Thus $(a,b,w)$ goes to $(a-3,b+2,w)$.
The sum drops by one, even though the value grows. This is a
[Williams-style coordinate change](../related-work-notes-2026-12-12/04-williams.md)
on the compressed index. The shift and the exponents differ from the
ordinary odd run. The [branch defect](../../lean/Collatz/Repetitions.lean)
already computes repeated branches for $F$.

For $j=B(8^r u)$, $8\nmid u$, the exact number of consecutive steps
with guard $j=B(8q)$ is $r$. At every $0\le i\le r$,

$$
 R^i(j)=B(9^i 8^{r-i}u).
$$

This follows by induction, and $8\nmid9^r u$ ends the guard.
There can be further increasing steps. No uniform deadline can force
numerical descent from all retained starts. In particular this
obstruction persists on the 111 progressions.

## What happens to the original threshold?

If $B(q)$ is the **least numerical failure in $H$**, $A(q)$ is
the least numerical failure among **all** indices. It fails since
it has the same successor. For $k<A(q)$ use induction. Zero
converges and a decrease is settled by induction. In the other
case S42 supplies a representative in $H$ of size at most
$192k+147 <192A(q)+147=B(q)$, hence a convergent one. This
transfer uses the sharp intercept. For example, $9\mid q$ is
impossible for such a least failure, since then $A(q)=9s-1$
has the smaller source $8s-1$.

## Checkpoint assessment

The unbounded guarded run can be skipped exactly, but the exponent
sum is local. Both maps send $339$ to $1107$ via
$F(339)=6$, $F(6)=5$, $F(5)=9$, and the representative of 9.
The sum increases from 8 at $384=339+45$ to 9 at $1152=1107+45$.
The next test is whether transitions between expanding stretches
admit a decreasing measure. Refining a residue list alone gives
no such argument.

Run `python3 -B check_run.py` for independent numerical checks.

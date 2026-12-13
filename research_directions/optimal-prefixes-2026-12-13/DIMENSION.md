# Dependence on the escape of one trajectory

Use the [fixed-charge notation and proof](ENTRIES.md). Put
$$
 \delta_x=\limsup_{V\to\infty}
 \frac{\log\#\{j:x_j\le V\}}{\log V}\le p,
 \qquad
 C_x=\left\{\sum_{j\ge k}c(x_j): k\ge0\right\}.
$$

**Proposition.** The upper box dimension of $C_x$ is exactly
$\delta_x$. The number of distinct first-entry dates with
$\Xi(z)=Y$ on the whole ray is at most
$$
 Y^{p^2/(2p-\delta_x)+o(1)}
 \qquad (Y\to\infty,\ x\text{ fixed}).
$$
Thus any improvement of orbit sparsity for the specified ray
also improves this exponent. For example if $x_j$ tends to
infinity faster than every power of $j$, the exponent is $p/2$.
At $\delta_x=p$ this gives the original exponent $p$.

For the dimension statement, cover $C_x$ by intervals of length
$1/H$. The tails decrease. Cut them at every step with $x_j\le H$,
giving at most $1+H^{\delta_x+o(1)}$ pieces. Their total variation
is at most $H^{\delta_x-1+o(1)}$ by dyadic summation over the
remaining inputs. Hence $H^{\delta_x+o(1)}$ intervals suffice.
Conversely every odd $x_j\le H$ yields a gap of at least
$1/(4H)$ between successive tails. The upper ends of these gaps
are $1/(4H)$-separated. Counting only odd inputs does not change
the exponent, since each even $x_j\le H$ leads by consecutive
halvings to an odd input at most $H$, with at most $\log_2 H$
even inputs assigned to each such occurrence. This proves equality.

For the counting statement, the proof of the fixed-charge estimate
discards $O(H^p\log H)$ arms **in total**. Each remaining start
lies within $Y/H$ of $Y e^{-v}$ for some $v\in C_x$. Each interval
of the cover thus requires an interval of width at most $3Y/H$
for the starts. Applying the uniform bound for the union of the arms
gives, for $2\le H\le Y$,
$$
 \ll H^p\log H+H^{\delta_x+o(1)}(Y/H)^p\log(2Y).
$$
Taking $H=Y^{p/(2p-\delta_x)}$ proves the proposition.

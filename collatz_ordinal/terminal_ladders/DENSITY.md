# Natural density of arbitrary terminal ladders with exact cutoffs

## 1. Result and scope

Allow an arbitrary finite prefix of expanding one-even phases, a terminal odd run of at least three, and any compatible terminal tail of at least four `10` pairs. Accept precisely those guarded inputs for which the complete word descends below the original input. This removes both the earlier restriction \(q=2h\) and its conservative amplitude condition.

The natural density of this exact-cutoff grammar has a rigorously bounded value near

\[
0.000451345303436560532800231045895506049037188141150285264571824.
\]

Its accepted portion outside the frozen level-three selector has density near

\[
9.069968726582340572048175360819510280113433326447156787423
\times10^{-7}.
\]

The resulting public selector, which retains level three on grammar gaps, gains density near

\[
8.723272568591132771702658275228169328711830343593127614976
\times10^{-7}
\]

over the preceding cycle's public selector. These are exact rational enclosures evaluated from parameter counts and proved infinite tails. No integer inputs or trajectories are sampled to estimate them.

Two possible pitfalls are resolved explicitly below. First, larger tail lengths within the same phase group are nested cylinders and must not be counted separately. Second, each group's exact affine cutoff removes finitely many points, but the union of those exceptions over infinitely many groups is not automatically negligible. A uniform no-`00` prefix estimate proves that the entire exception set has natural density zero.

The result concerns this specified partial grammar. Neither its density nor the density-zero cutoff exceptions establish universal Collatz coverage or termination.

## 2. Canonical group and its first contracting tail

A group is a finite list of preliminary odd-run lengths

\[
\mathbf a=(a_1,\ldots,a_t),\qquad a_i\ge2,
\]

and a terminal odd-run length \(h\ge3\). Let

\[
m=t+1,\qquad s=\sum_i a_i+h,\qquad \ell=s+m.
\]

There are \(m\) expanding phases, and their combined prefix is

\[
P=(1^{a_1}0)\cdots(1^{a_t}0)1^h0.
\]

The constraints imply \(s\ge2m+1\). Write its affine action as

\[
F_P(n)=\frac{3^sn+b}{2^{s+m}}.
\]

For \(q\ge4\), the full word \(P(10)^q\) has multiplier and denominator

\[
A_q=3^{s+q},\qquad d_q=2^{s+m+2q}.
\]

Its offset is positive. Therefore a strict descent at a positive input is possible only when \(A_q<d_q\). Define

\[
q_0(s,m)=\min\{q\ge4:3^{s+q}<2^{s+m+2q}\}.
\tag{1}
\]

This definition is independently computable: the slope is multiplied by \(3/4\) whenever \(q\) increases by one, and \(q=2s\) always contracts because

\[
\frac{3^{3s}}{2^{5s+m}}=2^{-m}(27/32)^s<1.
\]

The implementation finds (1) by exact binary search between four and \(2s\), without testing an orbit.

The canonical cylinder \(C_g\) of the group is the parity cylinder for \(P(10)^{q_0}\). Its depth is

\[
k_g=s+m+2q_0(s,m),
\tag{2}
\]

and its natural density is \(2^{-k_g}\).

## 3. Nesting, finite cutoffs, and the global exception set

Let \(y=F_P(n)\). On compatible positive inputs the phase prefix expands, so \(y>1\). Repeating `10` gives

\[
F_q(n)=1+(3/4)^q(y-1).
\tag{3}
\]

Thus the endpoint decreases as the number of compatible pairs increases. Every cylinder for \(q>q_0\) is a subset of \(C_g\), because its parity word extends the canonical word. Values of \(q<q_0\) have slope at least one and a positive offset, so they cannot contribute a strict descent.

At \(q=q_0\), the exact integer cutoff is

\[
N_g=\max\left(2,
\left\lfloor\frac{b_{q_0}}{d_{q_0}-A_{q_0}}\right\rfloor+1\right).
\tag{4}
\]

Every point of \(C_g\) at least \(N_g\) is accepted. Larger compatible tails can affect only points of \(C_g\) below \(N_g\). Consequently the group's accepted set \(U_g\), taking the union over every \(q\ge4\), satisfies

\[
C_g\cap[N_g,\infty)\subseteq U_g\subseteq C_g.
\tag{5}
\]

The difference \(E_g=C_g\setminus U_g\) is finite. This is a per-group conclusion; it does not assert that the union of all \(E_g\) is finite, empty, or negligible without further proof.

### Distinct groups have disjoint canonical cylinders

Every preliminary run is at least two. The first odd-run-one delimiter occurs immediately after the terminal \(h\) phase. Thus a parity prefix identifies the entire preliminary list and terminal \(h\) before it enters the alternating tail. Distinct groups cannot have canonical words comparable by prefix, so their cylinders are disjoint. This remains true when their respective \(q_0\) values differ.

Every canonical word avoids `00`. For a cutoff \(K\), there are only finitely many canonical words of length at most \(K\). Every longer canonical cylinder lies in the finite union \(V_K\) of \(K\)-bit cylinders whose words avoid `00`. Its density is at most

\[
d(V_K)\le(3/4)^{\lfloor K/2\rfloor},
\tag{6}
\]

because each disjoint bit pair has only three allowed values.

For the union of canonical cylinders, (6) bounds the omitted upper natural density after any finite word-length truncation. Therefore its natural density exists and equals the sum of cylinder densities.

For the exception set \(E=\bigcup_g E_g\), the short groups contribute only a finite set, hence density zero, while every remaining exception is contained in \(V_K\). Its upper natural density is consequently at most the right side of (6), for every \(K\). Letting \(K\) increase proves

\[
\overline d(E)=0.
\tag{7}
\]

It follows from (5)–(7) that the actual accepted grammar has the same natural density as the union of canonical cylinders. This argument permits arbitrarily large individual cutoffs and arbitrarily many cutoff exceptions across different groups.

## 4. Exact composition count and density formula

For fixed \(s\) and \(m\), subtract two from each preliminary run and three from the terminal run. The remaining \(m\) nonnegative integers sum to \(s-2m-1\). The number of groups is therefore

\[
N(s,m)=\binom{s-m-2}{m-1},\qquad s\ge2m+1.
\tag{8}
\]

Although offsets and cutoffs can differ between these groups, their first contracting tail and canonical cylinder depth depend only on \((s,m)\). By (7), those offset-dependent finite exclusions do not change the density. The total grammar density is

\[
D_0=
\sum_{s\ge3}\ \sum_{m=1}^{\lfloor(s-1)/2\rfloor}
\binom{s-m-2}{m-1}\,
2^{-s-m-2q_0(s,m)}.
\tag{9}
\]

More generally, restricting to at least \(r\) preliminary phases gives

\[
D_r=
\sum_{s\ge3}\ \sum_{m=r+1}^{\lfloor(s-1)/2\rfloor}
\binom{s-m-2}{m-1}\,
2^{-s-m-2q_0(s,m)}.
\tag{10}
\]

An empty inner range contributes zero. The exact-tier theorem for the frozen hierarchy assigns minimum tier \(m\) to every accepted input in such a group. It follows that the accepted grammar's portion outside the frozen level-three set has density \(D_3\). The cutoff exceptions are not being declared accepted; they disappear only from the density calculation by (7).

As a check, at \(s=3\) there is one group, \(m=1\), \(q_0=4\), with density \(2^{-12}\). At \(s=5\), the single-phase group has \(q_0=5\), while the two-phase group has \(q_0=4\); their densities are \(2^{-16}\) and \(2^{-15}\). The finite coefficient table in `density_results.json` records these and further controls.

## 5. A rigorous and rapidly decreasing infinite-tail bound

### Generating function for phase-prefix weights

Mark each odd step by \(z\), keeping the binary-cylinder weight of the phase prefix. One preliminary phase and the terminal phase have generating functions

\[
P(z)=\sum_{a\ge2}\frac{z^a}{2^{a+1}}
=\frac{z^2}{8(1-z/2)},
\]

\[
H(z)=\sum_{h\ge3}\frac{z^h}{2^{h+1}}
=\frac{z^3}{16(1-z/2)}.
\]

An arbitrary finite preliminary list gives

\[
F(z)=\frac{H(z)}{1-P(z)}
=\frac{z^3}{16(1-z/2-z^2/8)}.
\tag{11}
\]

At the positive value \(z=4/3\), the series converge and

\[
P(4/3)=2/3,\qquad F(4/3)=4/3.
\tag{12}
\]

Requiring at least \(r\) preliminary phases multiplies \(F\) by \(P^r\). Hence the total omitted phase-prefix weight with \(s>S\), before the alternating-tail factor, is at most

\[
(4/3)^{-S-1}P(4/3)^rF(4/3)
=(2/3)^r(3/4)^S.
\tag{13}
\]

### Stronger lower bound on the required tail

Every contracting tail satisfies

\[
q_0(s,m)>s/5.
\tag{14}
\]

To prove this, suppose \(q\le s/5\). Since \(m\le(s-1)/2\), the slope's tenth power is at least

\[
\left(\frac{3^{s+q}}{2^{s+m+2q}}\right)^{10}
\ge32\left(\frac{3^{12}}{2^{19}}\right)^s>1,
\]

where \(3^{12}=531441>524288=2^{19}\). This contradicts contraction. The use of \(q\le s/5\) is valid because the slope decreases as \(q\) increases.

For all omitted \(s>S\), define

\[
Q_S=\max\left(4,\left\lfloor\frac{S+1}{5}\right\rfloor+1\right).
\]

Equations (13)–(14) give the exact rational bound

\[
0\le D_r-D_r^{\le S}
\le
T_{S,r}:=
\frac{(2/3)^r(3/4)^S}{4^{Q_S}}.
\tag{15}
\]

Here \(D_r^{\le S}\) is the finite sum (10) restricted to \(s\le S\). The simpler bound using only \(q\ge4\) replaces \(4^{Q_S}\) by 256. Equation (15) is much tighter at large \(S\), while retaining rational arithmetic throughout.

The implementation uses a common dyadic denominator for the finite sum and stores (15) exactly as a rational number. It rounds the lower decimal down and upper decimal up when displaying an interval.

## 6. Computed enclosures and the precise gain over cycle six

With \(S=256\), the total density lies between the following outward-rounded bounds:

\[
\begin{aligned}
D_0&\ge0.000451345303436560532800231045895506049037188141150285264571824,\\
D_0&\le0.000451345303436560532800231045895506049037188141150285264571825.
\end{aligned}
\]

The increment outside the frozen level-three acceptance set satisfies

\[
\begin{aligned}
D_3&\ge9.06996872658234057204817536081951028011343332644715678742288\times10^{-7},\\
D_3&\le9.06996872658234057204817536081951028011343332644715678742441\times10^{-7}.
\end{aligned}
\]

Every cycle-six grammar class is included in the present grammar by taking \(q=2h\). Its earlier amplitude bound already proved strict original descent, so all its points satisfy the new exact cutoff. Both public selectors preserve the same frozen \(S_3\). Therefore their difference in acceptance has density

\[
\Delta_6=D_3-D^{\mathrm{cycle6}}_3.
\tag{16}
\]

The natural density of the level-three acceptance set itself is not needed. We subtract densities of two explicitly nested increment sets, each of which has a natural density.

Combining (15) at \(S=256\) with the previous cycle's rigorous increment interval at \(h\le58\) gives

\[
\begin{aligned}
\Delta_6&\ge8.72327256859113277170265827522816932871183034359312761497482\times10^{-7},\\
\Delta_6&\le8.72327256859113277170265827522816932871183034359312761497634\times10^{-7}.
\end{aligned}
\]

The displayed interval is for the public-selector gain, not merely the difference between raw grammar sizes. Exact numerators, denominators, widths, and outward decimal bounds for all three quantities are saved in `density_results.json`.

## 7. Smaller tails add no new level-three coverage in this language

The restriction \(q\ge4\) is useful for the frozen-bank exclusion, but it does not omit an additional public-selector gain within the present phase language. Suppose \(h\ge3\), every preliminary run is at least two, and \(q\le3\). Contraction requires the full phase multiplier to be below \((4/3)^q\).

For \(q=3\), this forces \(h=3\), because \(\lambda_4=81/32>64/27\). No preliminary run can exceed two, since \(\lambda_3^2>64/27\). At most two preliminary runs remain possible: with three, the full three-pair slope is

\[
\lambda_3\lambda_2^3(3/4)^3=3^{12}/2^{19}>1.
\]

For \(q=2\), only \(h=3\) with no preliminary phase can contract. For \(q=1\), no permitted terminal phase contracts. Thus the only parameter cases are \((h,q,t)=(3,2,0)\) and \((3,3,t)\) for \(t=0,1,2\).

Any accepted input of a descending one-even-phase prefix followed by a `10` tail is certified by tier at most \(t+1\), even without a base-exclusion theorem. The final phase is handled by level one unless the base already succeeds; induction passes a strict endpoint descent through each expanding predecessor. If a lower-level source ends before the known original-target crossing, it must already lie within the alternating tail, where the base handles the next `10` pair or an intermediate even step. If it spans that crossing, clipping closes the original target. Therefore all four small-tail cases above are already in \(S_3\).

Allowing these smaller tails could change the raw grammar density, but it would not change the S3-preserving public acceptance set. This conclusion is restricted to \(h\ge3\) and the stated one-even preliminary phases; it does not exclude gains from other terminal structures.

## 8. Verification and remaining limits

Six test groups check minimal-tail comparisons and the independent bounds \(s/5<q_0\le2s\); the composition formula against explicit parameter-group enumeration; canonical prefix-freeness and nesting of larger tails; the generating-function coefficient recurrence and exact moment values; rational tail bounds and directed decimal rounding; previous-grammar containment; small-tail level-three coverage; and interval subtraction for the public-selector gain. An independent arithmetic reviewer checked the actual code, the canonical grouping and global cutoff-exception proof, the rational tail, and the public-selector subtraction, and found no substantive defect.

The density code and its experiment driver are independent of the root-owned parser and program constructors except for these checks. `density_experiments.py` evaluates exact finite sums through \(s=256\), followed by the proved infinite tail. Its conclusion is a reliable natural-density calculation for a guarded partial proof method. It does not prove that the remaining inputs terminate, that all cutoff exceptions are individually settled, or that density-zero unresolved sets are empty.

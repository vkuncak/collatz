# 5. The Mersenne, endpoint, and arithmetic program

## 5.1. What this program tries to prove

The older research program follows explicit integers through a long initial ascent and asks why their actual continuation must eventually compensate for that ascent. Its principal family is

$$
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,\qquad r\ge1.
$$

The all-one binary expansion of $N_r$ forces $L_r$ initial odd shortcut steps. The resulting growth is known exactly. The difficult question concerns the later steps of the **same integer**, with descent always measured against $N_r$.

Several successful results concern this family: exact parameter cylinders; infinitely many valid reduction certificates in related exponent classes; exclusions of specified structured words; growing families of forbidden endpoint profiles; actual restrictions on residence near the original target; and exact arithmetic interfaces for possible contradictions. None establishes descent of every $N_r$. Even that statement would need a separate coverage or closure argument before proving Collatz for all positive integers.

The chapter develops the program in the order needed to resume it:

1. Establish when coefficient contraction really implies descent.
2. Normalize the Mersenne ascent while retaining its original growth.
3. Separate exact source selection from estimates over formal words.
4. Translate a retained endpoint failure into occupation and carry.
5. State the successive upper-bound criteria, preserving their different ledgers.
6. Explain what source arithmetic and Diophantine approximation currently add.
7. Identify the missing implication in each proposed contradiction.
8. Compare smaller exponents, then test what can still fail at one exceptional input.

The current primary project is smaller-source mergers in the sufficient set described in the preceding chapters. This older program remains useful as an actual-integer test and as a source of precise arithmetic subproblems. Its most flexible continuation target is first coefficient crossing within a generous proved budget, not necessarily the original linear deadline.

Throughout this chapter, $\log$ denotes the natural logarithm unless a base is displayed. Rational height means $H(a/b)=\max(|a|,b)$ for a reduced fraction with $b>0$; bit height means the corresponding integer binary length, with the explicitly stated lower cutoff when one is used.

The principal overview sources are [actual parity](../research_report/sections/actual_parity.tex), [critical reassessment](../research_report/sections/critical_reassessment.tex), and the [endpoint continuation](../research_directions/endpoint-height-selection-2026-12-08/README.md). Statements below marked “inherited” summarize established repository proofs with their original hypotheses; they do not claim a new formal verification.

## 5.2. Coefficient crossing and actual descent

For an actual shortcut word of length $t$ with $s$ odd inputs, write

$$
T^t(N)=\frac{3^sN+\beta}{2^t},\qquad \beta\ge0.
$$

The multiplicative coefficient is $3^s/2^t$. Its crossing below one is not automatically actual descent: the positive ordered offset $\beta/2^t$ remains. The first crossing has additional structure that controls this offset. An initial even step already descends and requires no offset estimate.

**Theorem E1 (proved, with an imported logarithmic estimate; first-crossing transfer).** Suppose a word has coefficient at least one at every proper prefix and coefficient below one at its endpoint. If it has $s\ge1$ odd inputs, then

$$
t=t_s:=\lceil s\log_2 3\rceil,\qquad
\beta\le s3^{s-1}.
$$

Define

$$
\tau(s)=\frac{s3^{s-1}}{2^{t_s}-3^s}.
$$

For an actual word starting at $N>\tau(s)$, its coefficient crossing is also its first actual descent. The repository's stated Rhin estimate gives

$$
\tau(s)<\frac{s\,t_s^{13.3}}3
\le\frac{s(2s)^{13.3}}3
<\frac{2^{14}s^{15}}3.
$$

Consequently, every actual first crossing with at most $K$ odd inputs gives descent if

$$
2^{133}K^{143}\le(3N)^{10}.
$$

**Proof.** The last letter is even; otherwise the coefficient would increase at the crossing. Therefore $2^{t-1}\le3^s<2^t$. If the $j$th odd input is at zero-based position $i_j$, the preceding multiplier condition gives $2^{i_j}\le3^{j-1}$. Its contribution to the final numerator is $2^{i_j}3^{s-j}\le3^{s-1}$. Summing proves the offset bound. Thus $N>\tau(s)$ makes $\beta<(2^t-3^s)N$. Earlier coefficients are at least one and earlier offsets are nonnegative.

For the quantitative estimate, apply the imported lower bound to the nonzero positive form $t_s\log2-s\log3$. Since $e^x-1>x$, this gives the displayed bound on $\tau(s)$. Raising the sharper sufficient comparison $3N\ge2^{13.3}K^{14.3}$ to the tenth power gives the exact integer budget.

**Meaning.** The offset problem has an effective solution in a large range. Existence of the crossing remains unproved. The source proof is [arithmetic approximation](../research_report/sections/arithmetic_approximation.tex), label *approx:crossing*. The imported universal estimate is attributed to [Rhin](https://doi.org/10.1007/978-1-4757-4267-1_11); its precise statement was checked through [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf). The repository records that the original Rhin chapter's full proof was not inspected. Do not replace this provenance with a claim of an independently proved logarithmic theorem.

For $N=2^L-1$, a conservative convenient budget is

$$
K_{\rm safe}(L)=2^{\lfloor(10L-133)/143\rfloor},\qquad L\ge14.
$$

Indeed $2^{133}K_{\rm safe}^{143}\le2^{10L}\le(3N)^{10}$. Every fixed polynomial in $L$ eventually fits this exponential budget. A polynomial crossing-time bound would therefore be sufficient, even though no such bound is presently proved. The smaller indices and any finite exceptions introduced by a future theorem require actual certificates.

There is also a useful elementary criterion when the contraction margin is substantial.

**Theorem E2 (proved; robust multiplier criterion).** If the first $t$ actual shortcut steps from $N>0$ contain $s$ odd inputs and

$$
\frac{3^s}{2^t}\left(1+\frac1{3N}\right)^s<1,
$$

then the trajectory descends below $N$ by time $t$.

**Proof.** Under the contrary assumption, each odd input $x_i$ is at least $N$. Multiplication of the actual step ratios gives

$$
\frac{T^t(N)}N
=\frac{3^s}{2^t}
\prod_{\substack{i<t\\x_i\ {\rm odd}}}
\left(1+\frac1{3x_i}\right)
\le\frac{3^s}{2^t}\left(1+\frac1{3N}\right)^s<1.
$$

The proof illustrates a recurring technique: use hypothetical non-descent to bound every additive correction, then contradict the endpoint. It does not assume random parities.

## 5.3. The canonical residual source and its exact parameterization

Put

$$
c_r=
\begin{cases}
29,&r\text{ odd},\\
13,&r\text{ even},
\end{cases}
\qquad
H_r=\frac{3^{L_r+2}+c_r}{64}.
$$

The actual words from $N_r$ to $H_r$ are

$$
1^{L_r}010001\quad(r\text{ odd}),\qquad
1^{L_r}010010\quad(r\text{ even}).
$$

Each has length $L_r+6$ and odd count $L_r+2$. No coefficient crossing occurs before this checkpoint. If $A_r(q)$ counts the odd inputs in the first $q$ shortcut steps from $H_r$, then the original coefficient is below one exactly when

$$
2^{L_r+6+q}>3^{L_r+2+A_r(q)}.
$$

The word “original” matters: a tail may contract relative to $H_r$ while remaining far above $N_r$.

**Theorem E3 (proved conditional implication; linear tail balance).** If

$$
A_r(4L_r)\le\left\lfloor\frac{17L_r}{8}\right\rfloor,
$$

then $N_r$ descends below its own start by shortcut time $5L_r+6$.

**Proof.** At that time the total odd count is at most $25L_r/8+2$. Since $3^{25}<2^{40}$, the coefficient is below $9/64$. Also the odd count is at most $3N_r$, so the correction factor in E2 is less than $3$. Their product is below $27/64$.

**Meaning.** The implication is uniform; the odd-count premise is not proved uniformly. Exact records for $r=1,\ldots,12$ satisfy it, but those twelve cases do not establish a distribution theorem or closure of the family. The stronger-looking half-odd condition in a $3L_r$ tail already fails at several small parameters. See [checkpoint and balance proofs](../research_report/sections/actual_parity.tex), labels *parity:checkpoint* and *parity:balance*, and [finite trajectory records](../collatz_ordinal/actual_parity/computation/RESULTS.md).

The parameter itself has exact dyadic structure. Write $r=2u+\epsilon$. Then

$$
\mathcal H_0(u)=\frac{3\,9^{9^u+1}+13}{64},\qquad
\mathcal H_1(u)=\frac{3\,9^{3\cdot9^u+1}+29}{64}.
$$

**Theorem E4 (proved; parameter-to-word isometry).** For distinct nonnegative integers $u,v$,

$$
v_2(\mathcal H_\epsilon(u)-\mathcal H_\epsilon(v))=v_2(u-v).
$$

Each branch extends to a bijective isometry of $\mathbb Z_2$. Every binary word of length $q$ is the actual initial tail word on exactly one class $u\bmod2^q$, equivalently one class $r\bmod2^{q+1}$ within the selected parity branch.

**Proof.** Apply $v_2(9^a-9^b)=3+v_2(a-b)$ twice. The numerator difference has valuation $6+v_2(u-v)$; division by $64$ gives the identity. It induces permutations of every finite dyadic residue ring. Composing with the parity-code isometry proves the word statement.

This yields exact modular digit lifting without constructing the enormous integer $N_r$. It also establishes a limitation: every fixed finite all-odd tail occurs at positive parameters, while the compatible infinite all-odd code corresponds to a nonordinary dyadic parameter. Changing a parameter to realize a longer word also changes $L_r$ and the ascent that must be paid. Fixed-depth uniformity is not a bound at the moving depth $4L_r$.

The parameter identity is proved in [STRUCTURE.md](../collatz_ordinal/actual_parity/structure/STRUCTURE.md). The general conjugacy background is [Bernstein–Lagarias](https://doi.org/10.4153/CJM-1996-060-x).

### Complementary inverse certificates

Inverse arithmetic can bypass a difficult forward segment by finding a smaller integer with the same future. One substantial family already proved is

$$
L\equiv19\pmod{2\cdot3^{13}},\qquad
m_L=\frac{2^{22}(2^L-1)-6016777}{3^{14}}.
$$

For every positive $L$ in this class, $m_L$ is a positive integer below $2^L-1$ and the two sources meet by explicit two-phase and six-phase paths. The exact size margin is

$$
3^{14}\bigl((2^L-1)-m_L\bigr)
=588665(2^L-1)+6016777>0.
$$

The congruence and size argument are different parts of the proof. This infinite exponent family meets the special exponents $L_r=2\cdot3^r+1$ only at $r=2$; it must not be described as an infinite residual-family solution.

A useful short-word theorem says that, for $Y=3^k2^L-1$ and an inverse word of length $1\le t\le L$ and odd count $s$, an integral inverse is positive, actual, and below $2^L-1$ exactly when $3^k2^t<3^s$. Its converse uses the imported separation between powers of two and three.

The adaptive residual testbed therefore asks for growing ordered words satisfying both

$$
3^s\mid2^t(3\cdot2^{L_r}-1)-\beta,\qquad
3^s>3\cdot2^t.
$$

The first condition is divisibility; the second is the size gate. Arbitrarily long integral inverse prefixes are not enough. A useful next result would supply a computable word rule on an explicit unbounded progression of $r$, with both gates proved. Sources: [uniform merger](../collatz_ordinal/arithmetic_reductions/UNIFORM_MERGER.md), [complete two-phase inversion and checkpoint restrictions](../research_report/sections/arithmetic_reductions.tex), [short cofactor theorem](../research_report/sections/arithmetic_approximation.tex), label *approx:cofactor*, and [adaptive inverse targets](../historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md).

## 5.4. Exact source selection and the unpaid original-target debt

An odd-checkpoint valuation word has cumulative sums $S_i$ and ordered numerator

$$
B_0=0,\qquad B_{i+1}=3B_i+2^{S_i}.
$$

Starting at a prescribed odd integer $z$, its formal endpoint is

$$
x_n=\frac{3^nz+B_n}{2^{S_n}}.
$$

For a complete word, actualness is equivalent to

$$
3^nz+B_n\equiv2^{S_n}\pmod{2^{S_n+1}}.
$$

The extra bit enforces terminal oddness, not merely integrality. Backwards induction then recovers every exact preceding valuation. This is the arithmetic information lost when a proof optimizes over real endpoints or unrestricted positive compositions.

### Height selects a single source, not a typical source

For a positive composition of $s$ into $n$ valuations, let $R$ be its least positive odd source representative modulo $2^{s+1}$. Suppose only the first $h$ source bits are retained, where $h=\operatorname{bitlength}(z)\le s$.

**Theorem E5 (proved; height selector).** On the cylinder $R\equiv z\pmod{2^h}$,

$$
R<2^h\quad\Longleftrightarrow\quad R\le z
\quad\Longleftrightarrow\quad R=z.
$$

If the remaining cylinder corresponds to $m$ positive parts with total $u$, its size is $\binom{u-1}{m-1}$. The proportion selected by the height condition is exactly zero or

$$
\binom{u-1}{m-1}^{-1},
$$

according as the prescribed actual word has the requested total.

**Proof.** The representatives in the cylinder are $z+j2^h$ with $j\ge0$. Only $j=0$ lies below $2^h$. The complete source congruence selects exactly the actual word if its total agrees.

A polynomially small exceptional proportion in an exponentially large cylinder need not eliminate this single word. Even a sharp ensemble law leaves a pointwise selection problem. The density chapter explains the conditioned laws; the present use is the exact selector in [source height and target debt](../research_report/sections/height_selection_and_debt.tex), label *height:selection*.

### A restart does not erase previous growth

After partially exposing a source cylinder, the adjusted suffix can start at a positive rational $\zeta$ of denominator at most three. If its positive valuations have total $u$ and length $m$, write

$$
y_m=\Lambda\zeta+F_m,\qquad
\Lambda=\frac{3^m}{2^u},\qquad F_m>0.
$$

The actual original target remains $N$, even if $\zeta$ is much larger.

**Theorem E6 (proved; remaining height debt).** Let $m\ge1$ be an integer. Suppose the suffix checkpoints $y_1,\ldots,y_m$ all remain at least $N\ge1$. Then

$$
\zeta\ge\frac{2N-1}{3},
$$

and, with

$$
E_N(m)=\left(1+\frac1{2N-1}\right)
       \left(1+\frac1{3N}\right)^{m-1},
$$

one has

$$
N\le y_m\le\Lambda\zeta E_N(m),\qquad
0<F_m\le\Lambda\zeta(E_N(m)-1).
$$

Consequently

$$
u-m\log_2 3\le\log_2(\zeta/N)+\log_2 E_N(m).
$$

**Proof.** The first positive valuation gives $3\zeta+1\ge2N$. Multiply the exact step ratios. The first correction is at most $1+1/(2N-1)$, and every later correction is at most $1+1/(3N)$. Subtract $\Lambda\zeta$ for the offset bound.

The exact endpoint test is $F_m<N-\Lambda\zeta$. If the right side is nonpositive, even a contracting suffix cannot descend below $N$. For example, at residual parameter $r=2$, the odd source is $163443019$, while $N=524287$. Its first three valuations $(1,2,5)$ end at $17238131$: a large contraction relative to the checkpoint, still above the original source.

The theorem is *height:debt* in [the source-height section](../research_report/sections/height_selection_and_debt.tex). Any proposed restart argument must either retain this debt or produce an independently justified smaller-source merger.

## 5.5. The restricted endpoint contract

The detailed carry program fixes the much narrower progression

$$
r=4+2^{54}j,\quad j\ge0,\qquad
L=2\cdot3^r+1,\qquad N=2^L-1,
$$

$$
H_r=\frac{3^{L+2}+13}{64},\qquad
z=\frac{H_r}{2}=\frac{3^{L+2}+13}{128}.
$$

The clock from $N$ reaches $z$ at original time $L+7$. The residual shortcut clock begins at $H_r=2z$, so odd checkpoint $y_i$ occurs at residual time $1+S_i$. The common actual valuation prefix is

$$
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),
\qquad p=16,\quad S_p=51.
$$

Its endpoint is denoted $x=y_p$. These restrictions must be stated when using the later constants. They are not established for every residual parameter.

Define

$$
\kappa=\log_2 3,\quad
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}},\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
$$

$$
\delta_i=U_i-S_i,\qquad
\theta_i=\{(L+i+2)\kappa\},\qquad
f_i=2^{-\theta_i}.
$$

Thus $\Gamma_i=2^{\delta_i}/f_i$. The coefficient $\Gamma_i$ includes the complete ascent from $N$.

**Theorem E7 (proved in the stated range; exact survival barriers).** For an actual word with $r\ge4$ and $1\le n\le3L-2$, survival above $N$ through its endpoint is equivalent to

$$
\Gamma_0>1,\qquad S_i\le U_i\quad(1\le i\le n).
$$

**Proof.** Any first crossing before this endpoint has at most $L+n+2\le4L$ odd inputs. E1, with the explicit finite-budget comparison for $L\ge163$, makes that crossing an actual descent. Conversely, the displayed barriers keep all endpoint coefficients above one; inside each odd block the coefficient first rises and then decreases to its endpoint value. All affine offsets are nonnegative.

The same argument gives a useful real height interpretation for guarded formal endpoints:

$$
2^{\delta_i}N<x_i<2^{\delta_i+1}N.
$$

For the upper bound, append $\delta_i+1$ formal even letters and apply the affine first-crossing offset estimate. Actualness is needed to turn this formal estimate into a statement about the prescribed orbit. Sources: [guarded residual pruning](../research_report/sections/residual_carry_pruning.tex), labels *carryprune:budget* and *carryprune:barrier*, and [trajectory height bands](../research_report/sections/trajectory_bridges.tex), label *trajectory:height-band*.

### The one endpoint case being attacked

The retained horizon and old exposed cut are

$$
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
s=U_n,\quad u=s-51,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
$$

The terminal total is **critical**, $S_n=U_n$, so $\Gamma=\Gamma_n\in(1,2)$. Put $\Lambda=3^m/2^u$ and

$$
H=\sum_{i=p+1}^{n-1}f_i,\qquad
A=\frac{\Lambda}{3}+\frac{\Gamma}{3}H.
$$

The unrestricted formal maximum after $P$ is $\Lambda x+A$. For the retained depth-nine band define

$$
a_0=1+\Lambda,\quad c_0=\frac{62\Gamma}{3},\quad
W=A-c_0-a_0,
$$

$$
B_-=a_0+\frac W3,\qquad B_+=a_0+\frac{2W}{3}.
$$

The complete endpoint contract requires actualness, all preceding barriers, the critical total, feasibility

$$
\Gamma_0>1,\quad m\ge64,\quad u-m\ge36,\quad W>0,
$$

and an endpoint $Y$ satisfying

$$
Y\text{ odd},\quad 3\nmid Y,\quad Y\ge N,\quad
B_-\le Y-\Lambda x\le B_+.
$$

No suffix is fixed in this band. Guarding through $q$ alone does not assert any of these future endpoint conditions. A theorem excluding this contract excludes one well-defined residual case; it does not cover all totals or all endpoint bands.

This band constrains possible survivors. The purpose is to show that an actual orbit **cannot continue surviving** in the case. It is not a region designed to prevent descent. The complete specification is [growing-switch exclusion](../research_report/sections/growing_switch_exclusion.tex), label *grow:contract*.

## 5.6. Growing and interrupted families: what is excluded

The ordered endpoint numerator is increasing in each free cumulative sum $S_i$. This allows simultaneous coordinatewise optimization. The important advance was to optimize entire growing families and every remaining completion, instead of checking one proposed word.

Choose disjoint even-length index intervals

$$
I_j=(a_j,b_j],\qquad b_j-a_j=2q_j>0,
$$

inside $p+1,\ldots,n-1$. Let $K$ be their total length, $J$ their number, and $G$ the number of nonempty complementary intervals. Impose the all-prefix cap

$$
S_{a_j+h}\le U_{a_j}-1+\lceil3h/2\rceil
\qquad(1\le h\le2q_j).
$$

**Theorem E8 (proved; exact interrupted maximum and exclusion).** The formal family is nonempty. Its maximum endpoint is $\Lambda x+C_I$, where

$$
C_I=A-\frac{\Gamma}{3}(H_I-R_I),
$$

$$
H_I=\sum_{i\in I}f_i,\qquad
R_I=10\sum_{j=1}^Jf_{a_j}\bigl(1-(8/9)^{q_j}\bigr)<10J.
$$

Under the complete endpoint contract, the integer inequality

$$
108477K\ge
72682(m-1)+1530000J+60000G+2950000
$$

implies $C_I<B_-$ and excludes every completion in that family.

**Proof of the exact maximum.** The cap stays below the original barrier because $\kappa>3/2$. Its increments are positive and join the surrounding maximal barriers positively. Set every capped coordinate to its cap and every other free coordinate to its barrier. This simultaneously maximizes the ordered numerator. On one interval, its normalized contribution is

$$
f_a\sum_{h=1}^{2q}\frac{2^{\lceil3h/2\rceil-1}}{3^h}
=10f_a(1-(8/9)^q).
$$

Subtracting from the unrestricted maximum gives the formula.

**Inherited proof outline for the threshold.** Uniform rotation-sum estimates use the rational constants $\alpha=7159/10000$ and $\beta=36341/50000$, with bounded endpoint errors. Applying them separately to the capped and complementary intervals, while charging $R_I<10J$, yields the displayed integer inequality. The complete calculation is [interrupted envelopes](../research_report/sections/interrupted_envelopes.tex), labels *envnew:interrupted-maximum* and *envnew:interrupted-exclusion*.

A particularly usable corollary has $K=2\lfloor3m/8\rfloor$ and at most $\lfloor m/200\rfloor$ consecutive capped blocks, for $m\ge3049$. Thus linearly many restarts are allowed. With any specified sublinear restart bound, the asymptotic formal threshold is $K=2m/3$. Below it by a fixed proportional margin, formal near-completions persist along the stated schedules. This is a limitation of that relaxation, not evidence that those words are actual.

The source-cover component makes the finite membership question exact. Pair eligibility forms a path matching problem; maximal coverage is $2\nu$, where $\nu$ is its matching number. A separate dynamic program maximizes the restart-and-gap-adjusted score. If its optimum satisfies

$$
\mathcal M\ge72682(m-1)+2950000,
$$

the interrupted exclusion applies. Maximum capped length alone does not pay the restart cost. One bad aligned pair can defeat every full-prefix partition.

These are useful certificate algorithms, but no theorem forces the prescribed actual word to pass their score. Read [source-cover geometry](../research_report/sections/source_cover_geometry.tex), labels *covnew:capacity* and *covnew:score*, and the [growing-family component](../research_directions/switch-defect-continuation-2026-12-08/README.md).

### Why interval and bounded-suffix searches stalled

Earlier carry pruning reduced the possible integer endpoint window to order $L$ near coefficient crossing. Exact prefix-and-suffix recursions characterize the remaining ordered middle numerator, but full recursion eventually replays the actual trajectory. Interval hulls can contain an admissible integer unattained by any word. Short suffix constraints retain a large middle, and small coprime moduli can be satisfied inside the prescribed interior cells.

The concrete $r=4$ near-completion illustrates the issue. It shares the sixteen-valuation prefix but chooses valuation one where the actual next valuation is two. Its alleged odd endpoint is first even, then nonintegral. All subsequent extensions retain the failed source bit, even while the formal real endpoint stays close to a retained integer carry. Short source-conditioned certificates reject this example; it is not an actual survivor.

The accessible continuation chain is [residual carry reconciliation](../research_directions/residual-carry-reconciliation/README.md), [residual prefix and suffix](../research_directions/residual-prefix-suffix/README.md), [separated-block arithmetic](../research_directions/separated-block-arithmetic/README.md), [interior block phase defects](../research_directions/interior-block-phase-defects/README.md), and the [comparative actual/formal trace](../research_directions/trajectory-bridges/COMPARATIVE_TRACE.md).

## 5.7. Carry turns endpoint failure into an occupation problem

For the restricted source define the original integral cofactor and normalized carry by

$$
C_0=13,\qquad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^LC_i}{3^{L+i+2}}.
$$

Direct substitution gives

$$
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}}
=\Gamma_i(2^L+e_i),\qquad
e_{i+1}-e_i=\frac1{3\Gamma_i}
=\frac{f_i2^{-\delta_i}}3.
$$

Every $C_i$ is a positive odd integer, and $3\nmid C_i$ for $i\ge1$. Nevertheless these facts alone do not make the states integral. Actual terminal oddness is exactly

$$
v_2(3^{L+i+2}+C_i)=S_i+7.
$$

Its final occurrence implies the preceding exact valuations by backwards subtraction. This is why the initial cofactor and complete ordered word must be retained at every later anchor.

The carry grows most rapidly when slack is small: those are visits close to the original target. For example,

$$
f_i(16\cdot2^{-\delta_i}-1)_+
=\bigl(48(e_{i+1}-e_i)-f_i\bigr)_+.
$$

Occupation and carry are two coordinates for the same quantity, not independent estimates that can be multiplied.

**Theorem E9 (proved necessary condition and conditional contradiction).** A feasible failure of the retained strict aggregate-loss test satisfies

$$
\Delta e:=e_{q+1}-e_{p+1}>
\frac{34703m-12194703}{1800000}.
$$

Every full actual survivor in the declared central band has such a failure. An independently established bound $\Delta e\le m/60$ therefore excludes the contract for $m\ge2593$.

**Proof outline.** Write the loss failure in reciprocal coefficients, separate the exposed and remaining rotation sums, and apply their rational lower and upper bounds. The resulting reciprocal-coefficient lower bound is three times the displayed carry bound. Its difference from $m/60$ is

$$
\frac{4703m-12194703}{1800000},
$$

positive at $m=2593$. See [source occupation carry](../research_report/sections/source_occupation_carry.tex), label *carrynew:growth*.

Actual guarded checkpoints are pairwise distinct in this horizon. More generally, if $h$ odd steps stay above $N$, have total valuation at most $T$, and

$$
(3N)^{10}\ge h^{10}T^{133},
$$

then their pairwise order agrees with the sign of the corresponding coefficient logarithm. The positive correction is less than $h/(3N)$, smaller than the nonzero logarithmic-form lower bound. The restricted horizon satisfies this budget with $T=4L$. Distinctness is crucial for later counting; it is not a global no-cycle theorem. See [actual order](../research_report/sections/source_cover_dynamics.tex), labels *ordnew:order* and *ordnew:contract-order*.

Loss failure also forces linearly many selected shallow visits, actual extrema in that subsequence, and escape from small finite prime or multiplicative-rank dictionaries. These are **necessary complexities of a hypothetical survivor**. No opposite source-dependent upper bound is known. The prime-counting applications retain zero-defect exceptions and the rank cost of fixed coefficients; they do not assume that the additive cofactor recurrence produces smooth numbers. Sources: [source-cover continuation](../research_directions/source-cover-continuation-2026-12-08/README.md) and [source occupation](../research_directions/source-occupation-2026-12-08/README.md).

## 5.8. What the successive upper bounds accomplish

### The initial source window

An effective $2$-adic logarithmic estimate imported from [Yu](https://www.numdam.org/article/CM_1994__91_3_241_0.pdf) bounds actual constant parity runs. With $V_i=S_i+3$ and $C=2\cdot10^{16}$, the source satisfies

$$
V_{i+1}+4<C V_i(r+1+\log V_i),\qquad V_p=54.
$$

Define

$$
A_r=3^r+21,\quad D_r=C(r+1+\log A_r),\quad
H_r^{\rm early}=
\left\lfloor\frac{\log(A_r/54)}{\log D_r}\right\rfloor.
$$

**Theorem E10 (proved; actual shallow-free prefix).** For $1\le h\le H_r^{\rm early}$, the actual continuation satisfies $S_{p+h}\le U_{p+h}-4$. This requires no assumption about later guards. Moreover

$$
H_r^{\rm early}\sim\frac{(\log3)r}{\log r},
\qquad \frac{H_r^{\rm early}}m\longrightarrow0.
$$

**Proof.** While $V_i\le A_r$, the scalar recurrence is bounded by multiplication by $D_r$. Hence $V_{p+h}+4<54D_r^h\le A_r<U_{p+h}$ throughout the displayed window. Integer rounding gives the slack margin. The asymptotics follow from $m=(17/4)3^r+O(1)$.

The entire accumulated carry over this window has an exponentially small bound in $L$, not merely a small number of shallow visits. Nevertheless its length is negligible relative to the exposed horizon. At elapsed valuation of order $L$, the scalar run inequality becomes weaker than the retained guards, so restarting it does not control later occupation. Sources: [source-sensitive initial window](../research_report/sections/source_occupation_arithmetic.tex) and [source carry upper bound](../research_directions/source-carry-upper-bound-2026-12-08/README.md).

### The adaptive first stop

Let $\tau=\min\{i>p:S_i>U_p\}$ and $\ell=\tau-p-1$. The visits before $\tau$ remain under a fixed static barrier.

**Theorem E11 (proved; stopped carry).** Without assuming a guard at $\tau$,

$$
0\le e_\tau-e_{p+1}
\le \frac{f_p2^{1-\ell}}3\left(1-(2/3)^\ell\right)
<\frac19.
$$

Also $\tau<q$, $\ell\ge H_r^{\rm early}$, and

$$
e_\tau-e_{p+1}<2^{-H_r^{\rm early}}.
$$

**Proof.** If $\ell$ positive valuations have total at most $B$, positivity forces the partial total at position $h$ to be at most $B-\ell+h$. Insert these simultaneous maxima into the exact carry sum. A geometric series gives

$$
e_{p+\ell+1}-e_{p+1}
\le\frac{2^{B-\ell+1}}{3\Gamma_p}
(1-(2/3)^\ell).
$$

Use $B=U_p-S_p$ and $\Gamma_p=2^{U_p-S_p}/f_p$. The source-window estimate supplies $\ell\ge H_r^{\rm early}$.

The quantity $e_\tau$ depends on the contribution at checkpoint $\tau-1$, so its appearance does not assert that $\tau$ is guarded. This indexing distinction persists in every ledger below. Exact modular refinement can extend the stopped certificate, but the number of successful advances required to reach the old cut has not been bounded. See [source precision](../research_report/sections/source_upper_precision.tex), *precisionnew:stopped*, and [post-stopping precision](../research_report/sections/post_stopping_precision.tex).

### Actual residence is constrained, but switching remains

A constant slack level gives a mechanical valuation word: its successive letters are differences of floors of an irrational rotation. There are at most $k+1$ length-$k$ factors. Equal past words of length $k$ force the difference between odd endpoints to be divisible by $2\cdot3^k$. Inside a strip narrower than that modulus, actual distinctness makes those words injective.

**Theorem E12 (proved; constant and mechanical residence).** Under the restricted actual guarded contract:

- An interval of constant slack $\sigma$ has at most
  $2\lceil12(L+\sigma)/19\rceil+1$ visits.
- An interval whose valuations are mechanical with arbitrary intercept, and whose slack lies in the resulting adjacent levels $\{\sigma,\sigma+1\}$, has at most
  $2\lceil12(L+\sigma+1)/19\rceil+1$ visits.

**Proof outline.** Choose $k$ so $2\cdot3^k$ exceeds the relevant height-strip diameter; $3^{12}>2^{19}$ supplies the explicit choice. Of $v$ visits, $v-k$ have their full preceding word inside the interval. Injectivity and the $k+1$ factor bound give $v-k\le k+1$.

Shared dictionaries also bound several disjoint intervals, but still depend on how many intervals occur. These theorems exclude the full delayed slack-one ramp and a particular complete changing-slack mechanical tail previously available in the real relaxation. They do not exclude arbitrary short episodes or arbitrary two-level sequences. Sources: [constant residence](../research_report/sections/post_stopping_arithmetic.tex), *resnew:residence*, and [changing-slack residence](../research_report/sections/changing_slack_renewal.tex), *switchtail:mechanical*.

### The renewal partition and its exact elementary price

Partition visits $p,\ldots,q$ by the original static-barrier rule. At anchor $a$, let

$$
b=\min\bigl(\{i:a<i\le q,\ S_i>U_a\}\cup\{q+1\}\bigr),
$$

and put $c=b-1$, $\ell=c-a$, $u=U_a-S_c\ge0$. A block contains $\ell+1$ visits. The final block may be truncated. Its carry is $e_b-e_a$; no guard at $b$ is required to price those visits.

**Theorem E13 (proved; original-scale block budget).** With entry slack $\delta_a$,

$$
e_b-e_a\le
\frac{f_a}{3}
\left[
2^{-\delta_a}
+2^{1-u-\ell}(1-(2/3)^\ell)
\right]
\le f_a2^{-u}\phi_\ell,
$$

where

$$
\phi_\ell=2^{-\ell}-\frac2{3^{\ell+1}}.
$$

Consequently

$$
\Delta e\le\sum_{\text{blocks}} f_a2^{-u}\phi_\ell
-\frac1{3\Gamma_p}.
$$

**Proof.** Positivity bounds each internal cumulative increment by $\delta_a-u-\ell+h$. Substitute into the carry sum and sum a geometric series. Equality in the first bound is attained by the formal word whose first internal valuation spends all available excess and whose later internal valuations equal one. Telescope the blocks and subtract the initial visit once.

This is an attained formal bound, not a claim that the prescribed source follows an extremizer. Blocks with at least five visits, or with sufficiently large undershoot, are cheap. In particular, if $B_4$ counts blocks of at most four visits and $40B_4\le m$, then $\Delta e<m/60$ for $m\ge24$. The same suffices with the smaller count of blocks satisfying $\ell\le3$ and $u+\ell\le4$. See [original-scale renewal budgets](../research_report/sections/post_stopping_renewal.tex), *renewalnew:block*, *renewalnew:ledger*, and *renewalnew:short*.

### Terminal charges and bounded entry: different sufficient ledgers

For the old partition define the charged class by

$$
\ell\le3,\qquad u+\ell\le4,\qquad 0\le\sigma:=\delta_c\le5.
$$

Its six weights are

$$
(w_0,\ldots,w_5)
=(100304,79648,58048,44592,20652,12821).
$$

Let $\mathcal W$ be the sum over all charged blocks, and $B_*$ the count of blocks with $\ell\le3,\ u+\ell\le4$, including any terminal level. A local terminal-phase calculation gives

$$
\Delta e\le
\frac{3376(d+1)+\mathcal W}{311040}
-\frac1{3\Gamma_p}.
$$

The weights are the exact excesses over the baseline rate $\lambda=211/19440$. Terminal levels at least six need no excess charge. The phase calculation uses the same irrational rotation as the coefficient; treating its several appearances as independent loses useful information.

For entry cutoff $D$, let $\mathcal W_{\le D}$ and $B_{\le D}$ count only the original charged blocks whose **anchor** slack is at most $D$. Deep-entry blocks spend disjoint downward slack variation. The first large block has already spent part of this variation, giving a further credit. These arguments improve the sufficient source target but do not prove its source-dependent premise.

**Theorem E14 (proved conditional criteria; old-cut ledger family).** Under the complete actual retained strict-loss/critical-central-endpoint contract, each row separately gives a contradiction at the stated threshold.

| Additional source premise | Sufficient threshold | Original theorem |
|---|---:|---|
| $\mathcal W\le3400m$ | $m\ge32633$ | *depthnew:weighted-direct* |
| $29B_*\le m$ | $m\ge356538$ | *depthnew:m29* |
| $\mathcal W_{\le7}\le512m$, or $196B_{\le7}\le m$ | $m\ge2048785$ | *boundedcarry:target* |
| $\mathcal W_{\le7}\le1500m$, or $67B_{\le7}\le m$ | $m\ge147377$ | *firstcredit:target* |
| $\mathcal W_{\le9}\le2100m$, or $48B_{\le9}\le m$ | $m\ge658614$ | *cutoff:nine-target* |

**Inherited proof outline.** Sum local block prices, pay deep-entry blocks from disjoint slack variation, retain the first-block credit, and compare with E9's strict lower bound. Every row is an exact rational comparison. The improved depth-seven condition supersedes its earlier numerical target for that same charged class. Depth nine counts a larger class, so its larger constant is not a pointwise weakening of depth seven. Some rows contradict E9 directly without establishing the stronger $m/60$ upper bound.

All nonbase parameters $j\ge1$ exceed these thresholds by enormous margins. This handles only numerical applicability; it does not establish any weight premise. The base retains its separately known descent. Full proofs are [terminal depth](../research_report/sections/renewal_depth_budget.tex), [bounded entry](../research_report/sections/bounded_entry_arithmetic.tex), [first-block credit](../research_report/sections/first_block_credit.tex), and [general cutoff](../research_report/sections/cutoff_envelope.tex).

A finite local vocabulary also exists: after the first guarded short block, entries have slack at most six, and the free-phase envelope has 297 complete words of lengths one through four. At cutoff nine there are at most 130 internal words and 910 guarded complete words. These finite alphabets do not imply a small long-word dictionary or low complexity of their concatenations. Full-strip CRT capacity still requires windows of length proportional to $L$ to compete with a linear occupation target. The [bounded-entry component](../research_directions/bounded-entry-carry-2026-12-08/README.md) includes a marked formal family showing that the stated real-band, residence and word-injectivity relaxations alone do not close the count.

### Full exposure creates a new ledger

The endpoint continuation exposes every visit $p,\ldots,n-1$, using $Q=n-1$, and reruns the static-barrier partition on that interval. Denote its all-charge weight and count by $\mathcal W_{\rm all}^{\star}$ and $B_{\rm all}^{\star}$.

**Theorem E15 (proved conditional criteria; full exposure).** Under the complete actual survivor and retained endpoint contract,

$$
\frac{7159m-603159}{90000}
<e_n-e_p
\le\frac{211m}{19440}
+\frac{\mathcal W_{\rm all}^{\star}}{311040}.
$$

Either condition excludes that contract:

$$
\mathcal W_{\rm all}^{\star}\le21000m\quad(m\ge5704),
$$

$$
5B_{\rm all}^{\star}\le m\quad(m\ge1598).
$$

For the separately defined cutoff-nine full-exposure ledger, either

$$
\mathcal W_{\le9}^{\star}\le19500m\quad(m\ge42047),
\qquad
6B_{\le9}^{\star}\le m\quad(m\ge747)
$$

also suffices.

**Proof outline.** The local terminal price sums over exactly $m$ visits, with no subtraction of the initial visit in $e_n-e_p$. Dividing the lower endpoint band by $\Gamma_n$ supplies the strict lower bound. Exact rational subtraction gives the thresholds. The cutoff-nine version uses its own first-block envelope and initial-visit accounting.

Extending the old final block can change its charge. Thus the new weight is **not** the old weight plus an appended tail. The old $2100m$, new $19500m$, and new all-charge $21000m$ conditions concern different objects. None is a proved source bound. An incoming-state correction derived from $v_2(y_q+1)$ improves a future minimum, but one correction is bounded and does not supply a linear occupation estimate. Source: [full exposure](../research_report/sections/endpoint_exposure.tex), *fullexposure:budget* and *fullexposure:cutoff*.

For perspective, the older propagated upper estimate has leading coefficient $0.181705m$, and the full central-endpoint upper estimate gives about $0.161516m$. The necessary loss-failure coefficient is about $0.019279m$, and the convenient sufficient target is $m/60\approx0.016667m$. The actual-source upper-bound gap remains substantial.

## 5.9. What exact source arithmetic supplies

### Zero high parameter bits

For the restricted progression,

$$
v_2(z_j-z_k)=52+v_2(j-k).
$$

A complete word extending $P$ with total $S$ therefore specifies exactly one parameter class modulo $2^{S-51}$. At a shallow actual anchor, this precision exceeds $\operatorname{bitlength}(j)$. Its least inverse residue is the ordinary integer $j$, and all its higher bits are zero.

This suggests a concrete contradiction target: prove that sufficiently large charge forces a nonzero inverse bit above the ordinary parameter's bit length. Such a theorem must use the whole incoming word and the relevant endpoint filter. Merely computing the unique inverse residue does not prove it. Requiring a forbidden bit at every earlier first-overweight prefix is stronger than necessary, since some such prefixes later leave the retained endpoint case.

Exact curvature makes the inverse computation more efficient. Put

$$
F(j)=\frac{z_j-z_0}{2^{52}},\quad
H_{J,K}(v)=\frac{F(J+2^Kv)-F(J)}{2^K},\quad
D_{J,K}=H_{J,K}(1).
$$

**Theorem E16 (proved; source curvature).** For ordinary integers $J,K\ge0$ and $v\ge2$,

$$
v_2(H_{J,K}(v)-vD_{J,K})
=K+56+v_2\binom v2.
$$

The remainder is zero at $v=0,1$. Thus the affine approximation is valid uniformly modulo $2^{K+56}$, with optimal precision. All slopes agree modulo $2^{55}$. Inverting $F$ modulo $2^B$ takes at most the least number $t$ with $B\le56(2^t-1)$ lifting stages.

**Proof outline.** Expand both nested powers by finite binomial identities. The quadratic terms have explicitly different valuations, so the least one cannot cancel. In a lift, use at most $K+56$ new bits, invert the odd slope, and obtain the recurrence $K\mapsto2K+56$.

The stage count is logarithmic in the desired output precision, not a small bit-complexity bound in $r$: a shallow inverse address already has order $3^r$ bits. Zero refinement is still exactly the original terminal-odd congruence. Sources: [source bits](../research_directions/source-bit-forcing-2026-12-08/README.md) and [curvature proof](../research_report/sections/source_curvature.tex), *sourcecurvature:exact*, *sourcecurvature:slope*, and *sourcecurvature:algorithm*.

### Adjacent cofactors and multiplicative coverage

The additive recurrence does not imply that $C_i$ belongs to a group generated by $2,3,13$. It does, however, provide a sharp conditional counting interface.

**Theorem E17 (proved conditional criterion; adjacent-cofactor coverage).** Suppose the actual trajectory is guarded through $q$. Let $G$ be a multiplicative subgroup of the positive rationals of rank at most $\rho$, and let $\mathcal M$ be the union of $K\ge1$ cosets of $G$. Define the selected edges by

$$
\mathcal I_3=\{i:p<i\le q,\ \delta_i\le3\}.
$$

An edge is covered when both $C_i$ and $C_{i+1}$ belong to $\mathcal M$. Let $U_3$ count uncovered edges in $\mathcal I_3$, and put

$$
M=K^2\,2^{16\rho+24}.
$$

Then

$$
\Delta e\le\frac{\beta d}{48}+\frac1{80}
+\frac5{16}(U_3+M),\qquad \beta=\frac{36341}{50000}.
$$

Hence

$$
U_3+M\le\frac{50977}{3000000}m-\frac1{25}
$$

implies $\Delta e\le m/60$. If at least a fraction $\vartheta$, with $0<\vartheta\le1$, of all edges in $\mathcal I_3$ have both adjacent cofactors covered, then $|\mathcal I_3|\le M/\vartheta$ and $M/\vartheta$ can replace $U_3+M$ in this criterion. In particular, this suffices asymptotically if

$$
K^2\,2^{16\rho}/\vartheta=o(m).
$$

**Proof outline.** Each covered edge gives

$$
\frac{3C_i}{C_{i+1}}+\frac{2^{S_i+7}}{C_{i+1}}=1.
$$

Different edges give different solutions because the second summand has distinct valuation $S_i+7$. The group rank is at most $2\rho+2$, including the variable power of two and fixed coefficient pair. [Beukers–Schlickewei](https://doi.org/10.4064/aa-78-2-189-199) bounds the number of solutions by the displayed $M$. Outside shallow slack, the carry has an extra factor at most $1/16$; summing gives the inequality.

No prescribed-source coverage premise is proved. The theorem is [source upper arithmetic](../research_report/sections/source_upper_arithmetic.tex), *cofnew:edge-count*, *cofnew:upper*, and *cofnew:sixty*.

### Why simple cofactor normalization does not settle the matter

Set

$$
M_i=C_i-2^{S_i+7},\qquad X_i=e_i-\Gamma_i^{-1}.
$$

For a complete block $G$ of length $k$, total $V$ and numerator $B_G$, define $T_G=3^k+B_G-2^V$. Then

$$
M_b=3^kM_a+2^{S_a+7}T_G,\qquad
X_b-X_a=\frac{T_G}{3^k\Gamma_a}.
$$

A one-step valuation one gives positive $X$ drift, two gives zero, and at least three gives negative drift. The natural logarithmic potential therefore has no universal favorable sign. In the heavy-carry range, a nonneutral short block's normalized ratio retains a reduced denominator exponential in the elapsed valuation sum. An all-two run entering at slack at most nine and staying guarded through its end has at most 24 valuations; immediately after a completed charged block the bound is 16. These individual bounds do not bound the number of neutral runs.

The project supplies actual substitute-source controls with arbitrarily large initial carry and positive charge but zero or opposite potential drift. Their initial cofactor differs from $13$. They refute source-blind local inequalities, not a theorem using the prescribed initial state and future endpoint. See [normalized cofactor potential](../research_report/sections/cofactor_potential.tex).

An additional fixed odd divisor satisfies $z_j\equiv z_0\pmod{\mathfrak D}$, where

$$
\mathfrak D=\frac{z_1-z_0}{2^{52}},\qquad v_3(\mathfrak D)=165.
$$

It transports through a full word, but its residue depends on that word. For $j\ge2$, every full strip of width at least $2^{L_j}$ contains more than $L_j^2$ representatives in each such residue class. Consequently this fixed-modulus full-strip capacity cannot provide the desired linear occupation bound. Narrow endpoint intervals and growing or combined moduli remain open possibilities; common factors must be combined by least common multiples. See [fixed odd divisor](../research_directions/precision-constrained-lattice-2026-12-08/strategy/FIXED_ODD_SOURCE_DIVISOR.md).

## 5.10. The lattice theorem and the tiny-height gap

Combining endpoints must preserve the source term. Exact transport has the form $M_{b_i}=3^{b_i-a}M_a+Q T_i$, where $Q=2^{S_a+7}$. An integer combination therefore has $D=A M_a+Q\sum_i\lambda_iT_i$, with $A=\sum_i\lambda_i3^{b_i-a}$. Setting $A=0$ identically removes the incoming source power along with its cofactor. A useful source-preserving combination keeps $A\ne0$ and proves its height bound after all common factors are removed. Large individual cofactors do not rule out useful cancellation, but elimination by itself does not supply a height saving.

At anchor $a$, write $E_a=3^{L+a+2}$ and use shifted cofactor rows

$$
v_i=(3^i,M_{a+i}),\qquad P_i=S_{a+i}+8.
$$

At target precision $B$, multiply row $i$ by $2^{\max(0,B-P_i)}$. This preserves at least $B$ binary digits coefficient by coefficient.

**Theorem E18 (proved; exact precision-constrained lattice).** Assume the rows with local indices $0,\ldots,K$ come from actual odd checkpoints $y_a,\ldots,y_{a+K}$. Let $K\ge1$ and $0\le\ell<K$ be integers. Suppose the valuation of the transition from $y_{a+\ell}$ to $y_{a+\ell+1}$ equals one, and the integer precision $B$ satisfies $P_\ell\le B\le P_K$. Then the weighted rows generate exactly

$$
\mathcal L_B=\{(u,v)\in\mathbb Z^2:v+E_au\equiv0\pmod{2^B}\}.
$$

The four rows with local indices $0,\ell,\ell+1,K$ suffice; repeated indices are removed.

**Proof.** The valuation-one recurrence gives

$$
v_{\ell+1}-3v_\ell=(0,2^{P_\ell}).
$$

After weighting, it supplies $(0,2^B)$. The first coordinates of the initial and final weighted rows are coprime: a power of two and $3^K$. Bézout therefore supplies $(1,d)$, whose congruence permits shifting it to $(1,-E_a)$ using the vertical generator. These two vectors generate the whole displayed lattice.

This is an exact generation statement, not a coefficient-size bound. Adding rows at the same anchor and precision cannot shrink the lattice. Odd common-factor reduction preserves its congruence; removing powers of two can lose precision.

**Theorem E19 (proved arithmetic bound; the sufficient contradiction threshold).** Assume the full actual retained endpoint contract, choose $p\le a\le n$ and $1\le B\le P_n=U_n+8<4L$, and let $u,v$ be odd. Put $g=\gcd(|u|,|v|)$ and $H=\max(2,\operatorname{bitlength}(|u|/g),\operatorname{bitlength}(|v|/g))$. If

$$
v+3^{L+a+2}u\equiv0\pmod{2^B}.
$$

then

$$
B<1672036692832000\,H(r+2).
$$

The earlier cut version uses $p\le a\le q$ and $1\le B\le S_q+8$ under its own guarded contract.

**Inherited proof outline.** For a nonzero linear form, use the audited specialization of Yu's logarithmic bound with every height and exponent charged. An exact-zero pair reduces to $(1,-3^{L+a+2})$ and has $H>L$; the cap $B<4L$ handles it separately. Exact-zero combinations occur and cannot simply be omitted. See [cofactor certificate](../research_report/sections/cofactor_certificate.tex), [precision lattice](../research_report/sections/precision_lattice.tex), and [endpoint precision](../research_report/sections/endpoint_height.tex).

A contradiction from excessive charge would therefore follow if it forced coprime odd $u,v$ at some eligible anchor with

$$
|u|,|v|<2^{h_B},\qquad
h_B=\left\lfloor
\frac{B}{1672036692832000(r+2)}
\right\rfloor\ge2.
$$

This **charge-to-small-pair implication is unproved**. Ordinary residue pigeonhole gives height of order $B/2$, vastly above the required scale. Many anchors are dependent powers of the same source, not independent random trials.

The full-exposure ledger guarantees shallow terminal anchors when its weight is excessive. Every charged terminal has $\delta_a\le5$. If $a\le n-15$, its next fifteen valuations total at most $24+5=29$, so one must equal one. Thus $\mathcal W_{\rm all}^{\star}>21000m$ supplies at least $\max(0,\lfloor21000m/100304\rfloor+1-14)$ eligible terminals; the late-anchor count is at least $\lfloor21000m/100304\rfloor+3-\lceil L/3\rceil>0$ for $L\ge163$. The older cutoff-nine version uses a 25-step window with total at most 49. At a late anchor $a\ge\lceil L/3\rceil$, $E_a>2^{2L}$ while a generic pigeonhole residual has magnitude below $2^{2L}$, removing the exact-zero ambiguity for that vector. None of these facts shrinks its height to the required scale. The direct terminal row has reduced height greater than $L/2$ and precision-to-height ratio below eight; accurate endpoint recentering either remains large or produces the exact-zero pair.

Generic lattice optimization is therefore paused for a mathematical reason. Reopening requires either a source-dependent tiny-pair theorem, a direct occupation/weight bound, or another sufficient estimate using information discarded by the generic congruence lattice. The exact remaining targets are in [precision next step](../research_directions/precision-constrained-lattice-2026-12-08/NEXT_SOURCE_STEP.md) and [endpoint next step](../research_directions/endpoint-height-selection-2026-12-08/NEXT_SOURCE_STEP.md).

## 5.11. Chronological approximants connect the same orbit to arithmetic

For any actual odd trajectory $y_0=z,y_1,\ldots$, use the local one-based transition convention

$$
a_i=v_2(3y_{i-1}+1)\quad(i\ge1),\qquad
S_0=0,\qquad S_i=\sum_{j=1}^{i}a_j.
$$

Thus the transition from $y_i$ to $y_{i+1}$ uses $a_{i+1}$. Define

$$
t_n=\frac{2^{S_n}}{3^n},\qquad Q_n=\frac{B_n}{3^n}
=\frac13\sum_{i=0}^{n-1}t_i.
$$

Then

$$
t_ny_n=z+Q_n,\qquad
I_n(\xi)=t_n\xi-Q_n,\qquad
R_n(c)=Q_n+ct_n.
$$

The inverse completion at $\xi$ is $I_n(\xi)=-R_n(-\xi)$. In the endpoint normalization,

$$
\frac{Q_n}{\Gamma_0}
=\frac13\sum_{i=0}^{n-1}\Gamma_i^{-1}.
$$

Thus chronological approximation and slack occupation use the same ordered sum. Changing notation does not produce an additional inequality.

For a nonrepeating positive odd orbit, the repository's orbit-sparsity theorem gives a finite correction product. Consequently $Q_n$ converges in the reals to some $\alpha>0$, but converges dyadically to $-z$, with exact error $|Q_n+z|_2=2^{-S_n}$. Also $t_n\to0$. Different limits in different completions are consistent; their coexistence is not a contradiction.

The real-convergence result uses distinct orbit values, not a density statement about randomly chosen starts. Positive cycles require separate treatment: repeated traversals repeat states and make the chronological real sum diverge. See [forward two completions](../research_report/sections/forward_two_completions.tex), *forward:real-limit* and *forward:converse*, and the [orbit-code component](../research_directions/orbit-code-separation/README.md).

### Raw approximants cannot give the hoped-for small product

Let

$$
T_n=\frac{\alpha-Q_n}{t_n}>1.
$$

The natural real, dyadic and ternary form pairs on $(B_n,3^n)$ have product exactly $T_n$. More generally, every fixed independent pair of linear forms at each of $\infty,2,3$ has product bounded below by a positive constant eventually. At each place at most one independent form can vanish on the limiting direction; multiplying the three unavoidable scales gives a constant times $T_n$.

This elementary barrier does not assume algebraicity of $\alpha$. It blocks the fixed two-coordinate construction on the raw sums, not moving forms, additional coordinates, new divisibility, or different approximants. An actual Subspace-Theorem application would also need algebraic coefficients.

### Periodic completion keeps cancellation visible

For a fixed nonempty valuation block $V=(b_1,\ldots,b_\ell)$, put

$$
s=\sum_{j=1}^{\ell}b_j,\qquad
C_V=\sum_{j=1}^{\ell}3^{\ell-j}2^{b_1+\cdots+b_{j-1}},\qquad
c=\frac{C_V}{3^\ell-2^s}=\frac ud,
$$

where $u/d$ is reduced and $d>0$. Both $u$ and $d$ are odd and coprime to $3$. The periodic seed is $-c$. The completed approximant is

$$
R_n(c)=\frac{dB_n+u2^{S_n}}{d3^n},
$$

$$
\alpha-R_n(c)=t_n(T_n-c),\qquad
R_n(c)+z=t_n(y_n+c).
$$

For all sufficiently large $n$, the shifted state is nonzero. If $e_n=v_2(dy_n+u)$ and $v_n=v_3(dy_n+u)<n$, its reduced denominator is $d3^{n-v_n}$ and its dyadic precision is $S_n+e_n$. Use the natural form pairs on the primitive reduced vector at $\{\infty,2,3\}$ and coordinate pairs at the primes dividing the fixed denominator $d$. Their product is

$$
\mathcal P_n(c)
=d\,3^{-v_n}2^{-e_n}|T_n-c|.
$$

At only the three places $\{\infty,2,3\}$, the product is instead $d^2 3^{-v_n}2^{-e_n}|T_n-c|$. The extra fixed primes contribute the factor $1/d$. If the periodic block moves, its denominator cannot be discarded by silently enlarging the place set: at the fixed three places the full squared-denominator cost remains. The case $v_n\ge n$ has an additional ternary factor and requires separate treatment. These are the exact place-set conventions of [chronological approximants](../research_report/sections/chronological_approximants.tex), label *chrono:product*.

These formulas expose both the potential gain and its cost. Repeating the block with periodic center $-c$ leaves $R_n(c)$ unchanged while consuming the finite source precision $e_n$. Many agreement positions can represent one unchanged approximant.

For changing centers, the reduced determinant is explicit. If adjacent centers are $u_i/d_i$ and $u_{i+1}/d_{i+1}$, set

$$
\Delta_i=d_id_{i+1}-3u_id_{i+1}
+2^{a_{i+1}}u_{i+1}d_i.
$$

For reduced approximants $P_i/D_i$, with
$\tau_i=\min(i,v_3(d_iy_i+u_i))$,

$$
P_{i+1}D_i-P_iD_{i+1}
=2^{S_i}3^{i-\tau_i-\tau_{i+1}}\Delta_i.
$$

If $\Delta_i\ne0$, then

$$
2^{S_i+v_2(\Delta_i)}
\le2H(R_i)H(R_{i+1}).
$$

This is a cancellation budget, not a best-approximation theorem or a guarantee that outgoing cofactors grow. Explicit positive sources can keep two completed rationals and their determinant fixed while resetting precision and cofactor size; their growing ordinary source height pays the cost.

A useful control family is $2^{3k+1}-5$, whose actual valuations begin with $k$ copies of $(1,2)$. Its phase centers $5,7$ keep one completed rational fixed and consume exactly $3k$ source bits. Such arbitrarily long finite shadows must remain compatible with any proposed uniform argument.

Sources: [chronological approximants](../research_report/sections/chronological_approximants.tex), *chrono:all-fixed-forms*, *chrono:center-height* and *chrono:product*; [trajectory bridges](../research_report/sections/trajectory_bridges.tex); [approximation changes](../research_directions/approximation-height-diagnostics/APPROXIMATION_CHANGES.md).

### Finite phase dictionaries yield escape, not descent

Fix a finite dictionary $\mathcal C$ of positive rational centers at least one, with odd numerators and denominators, and a finite prime set $\mathcal S$ containing two. A state is covered if some shifted numerator $dy+u$ is $\mathcal S$-smooth. A transition with chosen centers has phase defect

$$
\delta(c,a,c')=1-3c+2^ac'.
$$

**Theorem E20 (proved using a published unit-equation theorem; finite-dictionary restriction).** If $m=|\mathcal C|$ and $s=|\mathcal S|$, there are at most

$$
m^2\exp\!\bigl(18^9(2s+2)\bigr)
$$

distinct covered-to-covered labeled transitions with nonzero phase defect. A consecutive zero-defect path beginning with precision $e=v_2(dy+u)$ has total valuation at most $e-1$. Hence every nonrepeating positive orbit has infinitely many states uncovered by every center in the dictionary.

**Proof outline.** The exact shifted transition is a three-term equation in a multiplicative group of rank $2s+1$. Its only possible pairwise degeneracy is precisely zero phase defect. Apply [Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04) to the nondegenerate solutions. At a zero defect, the shifted-state precision decreases by $a$ and must remain at least one.

There is an additional source-height bound. If a finite labeled path has $q$ nonzero defects and

$$
H=\log_2(U(y_0+1)),\qquad
U=\max_{u/d\in\mathcal C}u,
$$

then

$$
n+1\le H\frac{\kappa^{q+1}-1}{\kappa-1}.
$$

Each zero-defect run consumes precision bounded by ordinary source height at its entry; iterating the possible entry times gives this formula. These theorems control a prescribed arithmetic model. Escape from that model is not descent, and a count of distinct exceptional transitions is not an effective bound on their last occurrence. Full sources: [finite-phase units](../research_report/sections/finite_phase_units.tex), *phaseunits:finite*, *phaseunits:zero-budget*, and *phaseunits:height-budget*, and [finite-center escape](../research_directions/phase-dictionary-units/FINITE_CENTER_ESCAPE.md).

## 5.12. Structured words, rational height, and the finite-coordinate route

### Explicit irrationality can exclude a whole proposed word

Define the Thue–Morse control sequence by $t_0=0$, $t_{2j}=t_j$, and $t_{2j+1}=1-t_j$. Coding it by $0\mapsto110$, $1\mapsto1110$ produces a word whose every nonempty prefix expands and whose limiting odd density is $5/7$. It avoids fourth powers, so strong local repetition restrictions do not force favorable odd balance.

Its unique dyadic seed is

$$
\xi=-\frac{269}{115}
-\frac2{27}P(128/243),\qquad
P(z)=\prod_{j\ge0}(1-z^{2^j}).
$$

The project constructs rational Padé approximants whose dyadic error is too small relative to their ordinary height for this seed to be rational. More generally, for nonempty binary words $U,V$, their Thue–Morse coding has a rational seed exactly when $UV=VU$, equivalently when the words are powers of one common word and the coding is periodic.

**Theorem E21 (proved, with exact finite polynomial certificates; finite disagreement).** The actual canonical tail at $H_r$ disagrees with the displayed expanding Thue–Morse code among its first $4L_r$ bits, for every $r\ge1$. If an arbitrary prefix of length $d$ is substituted into that comparison word, disagreement occurs within $4(L_r+d)$ bits.

**Proof outline.** A finite catalogue of Padé approximants of degrees $40$ through $80$ has exact noncancelling dyadic errors and explicit coefficient-height bounds. Lift them through the product functional equation. If the integer checkpoint agreed too long, clearing denominators would produce a nonzero integer divisible by a power of two larger than its absolute value. Equality with the approximant is handled by its exact error. A finite interval-covering argument chooses an approximant for every sufficiently large $L$; recorded exact controls cover the remaining indices.

These are exclusions of specified codes, not a crossing theorem for every actual tail. A mismatch can preserve a very high odd density. The source proofs and exact catalogue are [rational tails](../research_report/sections/rational_tails.tex), *tails:classification*, *tails:four-length*, and *tails:replacements*, [Padé results](../collatz_ordinal/rational_tail_progress/pade/RESULTS.md), and [structured-word obstruction](../research_report/sections/structured_word_obstruction.tex).

### Finite complexity can imply actual descent

The report reconstructs the following theorem attributed to the rStation manuscript *Finite Descent and Superlinear Factor Complexity in Rational Collatz Dynamics*, paper 173, version 1. Its role must be described accurately: it is a qualitative theorem supported by an ordinary proof reconstruction using stated classical inputs, not a newly formalized theorem or a numerical algorithm with known constants.

**Theorem E22 (inherited reconstructed theorem; finite local complexity).** Fix $A>0$, $0<\eta\le1$, and $b\ge0$. There exist integers $K\ge2$ and $X_0\ge4$, depending only on these parameters, such that the following holds. Let $x$ be a signed rational with reduced odd denominator $d$, with $|x|\ge X_0$ and $d\le|x|^b$. Set $n=\lfloor\log_2|x|\rfloor$. If the first $Kn$ actual shortcut parity bits contain at most $An$ distinct length-$n$ factors, then

$$
|T^t(x)|<|x|^\eta
$$

for some $0<t\le Kn$.

**Inherited proof outline.** Low factor complexity yields finitely many phase types and a fixed list of affine coordinates. Unit equations and a first Subspace-Theorem application prevent unexplained vanishing or exponential cancellation among their slope expressions. An adapted basis preserves a greatest supported monomial. A second Subspace-Theorem application uses actual terminal dyadic divisibility to force a rational relation contradicting the basis independence.

The constants $K,X_0$ are qualitative. The theorem's local-complexity premise has not been proved for the actual residual tails. Moreover, descent below $H_r^\eta$ gives original-target descent only after comparing that threshold with $N_r$; choosing any fixed $\eta<\log_3 2$ eventually makes the comparison favorable.

Sources: [paper 173/v1](https://rstation.ai/problems/collatz/papers/173/v1), [finite-descent reconstruction](../research_report/sections/paper173_descent.tex), *p173:finite*, and [full proof appendix](../research_report/sections/paper173_proof.tex). The rational $S$-integer formulations used by the audit are explained in [Bilu's Subspace-Theorem exposition](https://arxiv.org/abs/0907.2098v1).

### The exact finite-coordinate interface

The arithmetic mechanism can be stated without assuming low factor complexity directly.

**Theorem E23 (proved abstract conditional obstruction; fixed coordinates).** Let $k\to\infty$ along an infinite sequence. Suppose a fixed finite list

$$
Y_0(k),\ldots,Y_d(k)\in\mathbb Z[1/6]
$$

has height at most $2^{C_0k}$ for one fixed $C_0$. For each fixed $j$, let $M_j(k)$ be a positive rational $\{2,3\}$-unit of logarithmic height $O_j(k)$, with limiting normalized valuations. Suppose

$$
w_N=\lim_k v_2(M_N)/k\longrightarrow\infty
\quad\text{as }N\to\infty.
$$

Let $R_j,Q_j$ be fixed indices in the coordinate list. Assume a finite real number $\beta\in\mathbb R$ and $\delta>0$ satisfy

$$
\lim_k k^{-1}\log_2|Y_0|=\beta,
$$

$$
\limsup_k k^{-1}\log_2|M_jY_{R_j}|,
\quad
\limsup_k k^{-1}\log_2|M_{j+1}Y_{Q_j}|
\le\beta-\delta
$$

for each fixed $j$, interpreting the rate of zero as $-\infty$. Finally suppose, for every fixed cutoff $N$ and eventually in $k$,

$$
Y_0-\sum_{j<N}M_jY_{R_j}
+\sum_{j<N}M_{j+1}Y_{Q_j}=E_N,
\qquad v_2(E_N)\ge v_2(M_N).
$$

These data cannot coexist under the classical unit-equation and rational Subspace Theorems. The symbol $N$ in this abstract statement denotes a group cutoff, not the Mersenne starting integer.

**Inherited proof outline.** Stabilize the finite coordinates and their basis first. Their height and denominator-clearing cost is $C_1k$ with $C_1$ fixed before selecting $N$. Choose $N$ with normalized remainder precision large enough to exceed that cost. Then fix the Laurent box and all forms before letting $k$ tend to infinity. The surviving greatest monomial prevents the resulting rational relation.

For actual blocks, a possible realization is

$$
I_{W_j}(\xi)=R_{\lambda_j}
+\frac{M_{j+1}}{M_j}(\xi-Q_{\lambda_j}),
\qquad M_j=2^{t_j}3^{-e(t_j)},
$$

with $t_j=O_j(k)$ and $t_{j+1}-t_j\ge ak$ for one $a>0$. Actual endpoint integrality supplies the remainder divisibility after a common denominator is cleared. The finite dictionary, its height cost, and the strict weighted real-size gap are separate obligations.

Two automatic groupings fail for different reasons. One-step groups have a fixed dictionary but zero normalized precision at each fixed cutoff. Arbitrary length-$k$ groups have sufficient precision but potentially $2^k$ distinct inverse offsets. Uniform $O(k)$ logarithmic height of those moving offsets does not replace a fixed list. Enlarging the list after choosing the cutoff reverses the theorem's choice order.

The report supplies an artificial integer recurrence starting at the exact $H_r$: with $B=2^{L_r}$ and $C=3^{L_r}$, set $x_{j+1}=C\lceil x_j/B\rceil$. Its offsets are chosen from the residues $(-x_j)\bmod B$. It satisfies relaxed height, growth and divisibility properties but fails actual Collatz parity guards. This demonstrates why the interface must retain both actual blocks and the fixed coordinate list. Source: [finite-coordinate interface](../research_report/sections/paper173_interface.tex), *p173int:interface* and *p173int:countermodel*, with full handoff in [NEXT_INTERFACE.md](../research_directions/structured-parity-approximation/paper173/subspace/NEXT_INTERFACE.md).

### A sharp sparse-compression target

A related unproved lemma would say that, under actual non-descent below $N_r$ for $4L_r$ tail steps, some prefix of length between $L_r$ and $2L_r$ has a fixed-term inverse offset. Here the sign convention is $I_W(\xi)=M_W\xi+g(W)$, so the proposed statement is

$$
g(W)=\sum_{\nu=1}^{d}a_\nu U_\nu,
\qquad d\le D,\quad a_\nu\in\mathcal A,
$$

where $D$, the finite rational coefficient set $\mathcal A$, and a height constant are independent of $r$; every $U_\nu=2^{u_\nu}3^{v_\nu}>0$ has $|u_\nu|+|v_\nu|=O(L_r)$ and $U_\nu<2^{3L_r/4}$.

With $M_t=2^t3^{-e(t)}$, the exact formula $g(W)=\sum_{[a,b)}(M_b-M_a)$ over maximal odd runs already gives the required size and height bounds with coefficients $\pm1$, but its term count grows with the number of runs. The missing conclusion is fixed-term compression, not boundedly many odd runs. If proved, the inherited sparse-offset exclusion would give eventual descent in that specified window. Effective exceptional indices and their finite certificates would remain separate. See [compression target](../research_report/sections/paper173_compression_target.tex) and [structured approximation program](../research_directions/structured-parity-approximation/README.md).

## A smaller exponent can work before descent

A second orbit can give a reduction while the first orbit remains high. In Sections 5.13–5.16 the subscript is the **exponent itself**, so $N_L=2^L-1$. The earlier notation indexed the family by $r$. After $L$ odd steps its state is $3^L-1$. With a smaller exponent $L-g$, take only $L-g$ initial steps on that arm. This difference in clocks is essential.

**Theorem E24 (explicit aligned families).** Put $r=4+2^{54}j$, $L=2\cdot3^r+1$, $j\ge0$. On exactly 91,890 of the 262,144 classes of $j\bmod 2^{18}$ the specified two-gap identity test succeeds. For some $g\in\{9,7\}$ and $0\le t\le18$,

$$
T^{L+59+t}N_L=T^{L-g+59+t}N_{L-g}.
$$

The original path has stayed strictly above $N_L$ at every positive time through this meeting. A separate gap-one identity after 173 tail steps covers the disjoint class $j\equiv1\bmod2^{114}$.

**Worked example.** Let $Z=T^{59}(3^L-1)$. Tracking the signed numerator, starting at $-1$ and replacing $C$ by $3C+2^i$ on odd step $i$ counted from zero, gives

$$
Z=\frac{3^{L+19}+1017098322077811559}{2^{59}}.
$$

The two other states after 59 steps are $Z+2$ for gap nine and $3Z-5$ for gap seven. Successive squaring gives $v_2(3^e-1)=2+v_2(e)$ for positive even $e$. Applying this twice shows that $v_2(Z_j-Z_{j'})=v_2(j-j')$. Thus $Z$ permutes the classes at each binary precision. In fact $Z_j\equiv167758+99889j\bmod 2^{18}$. For $j\equiv10\bmod16$ we have $Z=16m+8$, and

$$
\begin{aligned}
16m+8&\to8m+4\to4m+2\to2m+1\to3m+2,\\
16m+10&\to8m+5\to12m+8\to6m+4\to3m+2.
\end{aligned}
$$

The [finite certificate](../research_directions/survivor-constraints-2026-12-12/GAPS.md) repeats the affine identity test on every lift through depth 18 and separately checks the 173-step identity. Even 77 halvings after the larger ascent leave the orbit above its source, since $L\ge163$. The no-descent conclusion here concerns the shorter test.

**Corollary E25 (a separate version inside the sufficient set).** For each $L\ge163$ let $x=2^L a-1$ with $a>0$, $3^La\equiv3^{163}\bmod2^{59}$ and $2^La\equiv21\bmod27$. The same fraction $45945/131072$ of the $2^{18}$ further binary lifts gives a smaller-$S$ meeting by $L+77$.

**Transfer.** In the definition of $Z$, replace $3^L$ by $3^La$. As $a$ varies by $27\cdot2^{59}$, the step of $Z$ is odd. This restores the same count. The comparison $y_g=2^{L-g}a-1$ must be lifted into $S$. At gap nine use $4y_9$. At gap seven, $y_7\equiv23\bmod27$ and the five inverse words in [report §57](../research_report/sections/december_align.tex) cover its nine lifts modulo 243. Their slopes are below 128 with nonpositive offsets. The lifted member is therefore smaller than $128y_7=x-127$. This extra argument is necessary because $N_L$ itself lies outside $S$.

## Transferring a binary estimate to the thin sequence

**Theorem E26 (a fixed gap in relative density one).** Fix $g\ge1$. For any $M\ge2$ consecutive admissible parameters in any of the following rows with $L>g$, all but $O_g(M/\sqrt{\log M})$ admit

$$
T^{L+t}N_L=T^{L-g+t}N_{L-g},\qquad 0\le t\le\lfloor\log_2 M\rfloor .
$$

| Parameter varied | Exponent | Coordinate used | Lost bits $m$ |
|---|---|---|---:|
| $L$ | $L$ | $L=2s+i$ | 3 |
| $r\ge0$ | $2\cdot3^r+1$ | $r=2s+i$ | 6 |
| $j\ge0$ | $2\cdot3^{4+2^{54}j}+1$ | $s=j$ | 59 |

**Proof.** Fix parity $i$ in the first two rows. The smaller state after its ascent is $X=3^{L-g}-1$, and the larger state is $3^gX+3^g-1$. Theorem D10 counts failed binary classes of $X$. Transferring that bound requires knowing how often each class occurs in the parameter interval. Successive squaring as above gives

$$
v_2(X_s-X_{s'})=m+v_2(s-s')
$$

with the values in the table. For $n=\lfloor\log_2 M\rfloor>m$ each class modulo $2^n$ fixes $s\bmod 2^{n-m}$, allowing at most $2^{m+1}+1$ occurrences on each row and parity. Multiply by the number of failed classes. Bounded $n\le m$ is absorbed in the constant. $\square$

In particular **gap one alone suffices in density one**, even within each of the 170,254 classes missed by the short two-gap test. Each such progression has a fixed positive proportion of all parameters. Any fixed finite list of gaps works simultaneously in density one by a union bound. For the first $M$ parameters, except for $O(\log M)$ initial terms, $(3/2)^L>2^{\lfloor\log_2 M\rfloor}$. Thus these mergers can occur before descent. The gap-one failure order at this deadline is sharp on the $r$ and $j$ rows, even allowing both tail clocks through the deadline. [Report §63](../research_report/sections/december_allgaps.tex) gives the matching lower bound.

## What one prescribed exceptional input must satisfy

Consider now the actual states $v_t=T^t(3^L-1)$ with no averaging. Let $j_t$ count odd inputs in the tail through $t$ steps. Put

$$
D_t=\kappa j_t-t,\qquad W_t=D_t-\min_{0\le s\le t}D_s .
$$

Here $W_t$ is the largest base-two logarithm of the multiplier over suffixes ending at $t$. If $D_t$ is a new minimum then $W_t=0$. This makes the next statement particularly restrictive.

**Theorem E27 (repeated factors and rational centers).** For fixed $C,\epsilon>0$ and all sufficiently large $L$, simultaneously for $0\le i<j\le CL$ with $v_i\ne v_j$,

$$
v_2(v_j-v_i)\le \max(W_i,W_j)+\epsilon L.
$$

For $1\le t\le CL$, odd $b>0$, $H=\max(|a|,b)\le2^{CL}$ and $bv_t\ne a$,

$$
v_2(bv_t-a)\le W_t+2\log_2 H+\epsilon L .
$$

By parity coding the first left side is the common prefix length of the two future words, even if they overlap. In an interval starting at zero and staying above or at $N_L$, a repeated state is impossible on this linear horizon for large $L$. If also $W_t\le\gamma L$, all factors of length $\lfloor(\gamma+\epsilon)L\rfloor+1$ starting there are distinct. Taking $a=0,-1$, $b=1$ gives runs of length $o(L)$ following positive-time minima. For periods of length $o(L)$ use their rational fixed point, excluding exact equality.

**Proof idea.** Expand $v_t=3^{L+j_t}/2^t+E_t$ with $|E_t|\le(t+1)2^{W_t}$. A long common prefix makes $Z=2^{i+j}(v_j-v_i)$ highly divisible by two, yet close in the real absolute value to $X-Y$, where $X=2^i3^{L+j_j}$ and $Y=2^j3^{L+j_i}$. With coordinate forms at 2 and 3, and $X,Y,X-Y-Z$ at infinity, a violation gives an exponentially small product. The Subspace Theorem forces a fixed relation on a subsequence. Valuations then fix $j-i$, hence after subdivision $X/Y$. A second two-dimensional argument rules out that remaining fixed ratio. [The full argument](../research_directions/affine-coalescence-2026-12-12/POINTWISE.md) treats the rational-center bound and short cycles as well. No bound on $W_t$ itself follows. A lower bound on factor complexity does not establish the upper bound required by the earlier descent criterion.

**Theorem E28 (unequal tail clocks require a low state).** For fixed $C,\eta>0$, all sufficiently large $L$ and any $1\le g<L$, suppose $T^i(3^L-1)=T^j(3^{L-g}-1)$ with $0\le i,j\le CL$. If both paths stay at least $2^{\eta L}$ after their ascents through the meeting, then $i=j$, the shorter ascent's tail has exactly $g$ more odd inputs, and the meeting is an identity on the full binary class modulo $2^i$.

**Reason.** The products correcting the two leading terms differ from one by $O_C((L+1)2^{-\eta L})$. Two products of powers of two and three of at most exponential height cannot have ratio this close to one infinitely often without equality, by the fixed two-dimensional Subspace Theorem argument in §62. Unique factorization matches both exponents. Slopes agree, and agreement at one input matches the intercepts. For fixed $g$ and $0<\eta<\kappa/2$, the height hypothesis is automatic through $\lfloor(\kappa-2\eta)L\rfloor$ tail steps. The **total** clocks still differ by $g$.

## Why trying every smaller exponent has no constant deadline

**Theorem E29 (simultaneous delay).** On the $j$ row of E26, for each $n\ge0$ a computable class of $j\bmod2^n$ excludes **every** $1\le g<L$ from

$$
T^{L+i}N_L=T^{L-g+u}N_{L-g},\quad 0\le i\le59+n,\quad 0\le u\le\lfloor L/2\rfloor .
$$

For fixed $0<\epsilon<1/\log_2(3/2)$ and all sufficiently large $L$ in these classes, the exclusion starts at time zero on both arms, with deadlines $L+59+n$ and $L-g+\lfloor(1/\log_2(3/2)-\epsilon)L\rfloor$. This latter threshold is ineffective and independent of $g,n$.

**Construction.** Choose the unique lift $Z_j\equiv-1\bmod2^n$. At depth 18 it is $j\equiv225921\bmod262144$. The next $n$ source inputs are odd. For an aligned identity, the comparison must have an excess $d=l-g-19\ge0$ after 59 steps, where $l$ is its odd count. Thus $g\le40$. The [finite calculation](../research_directions/affine-coalescence-2026-12-12/ALL_GAPS.md) leaves only gaps 1 through 10, with companion state $3^d(Z+1)-m$. Each has $m\le0$ or $m>2^d$. At the signed center $Z=-1$, agreement requires $T^t(-m)=-1$ with exactly $d$ even steps. In the first case the path is nonnegative. In the second, $d$ halvings cannot reduce the magnitude to one.

For the elementary window, clearing powers of two makes the difference of leading powers divisible by a higher power of three than the signed offsets can reach. Both differences must vanish, forcing aligned clocks. The longer window uses the high-state argument of E28 with the exact formulas during the ascents. [Report §63](../research_report/sections/december_allgaps.tex) gives both bounds. These are ordinary integers with arbitrarily long finite delays. Choosing compatible lifts forever does not produce a single nonnegative integer parameter. Other smaller positive comparison sources remain available.

## 5.17. Resume the program without changing its quantifiers

Theorems E24 and E26 supply explicit unbounded merger families. A pointwise theorem must still handle the exceptional parameters. Theorem E29 rules out a universal constant tail deadline even if one can choose any smaller exponent. For a forward argument, the broad safe crossing budget should be the default quantitative objective. A new polynomial-in-$L$ theorem would fit it eventually; extending old carry estimates beyond $n\le3L-2$ requires new proofs.

Within the restricted endpoint case, there are three concrete reopening conditions:

1. Prove an actual source occupation or weight bound sufficient for one of E14 or E15's specified ledgers.
2. Prove that excessive actual charge, the fixed initial cofactor and the full future endpoint force E19's forbidden tiny odd pair.
3. Derive a controlled arithmetic description of actual surviving blocks that meets E23, or a quantitatively justified growing-dimension replacement.

Every option must retain the same source, original target, ordered word and actualness constraints. The published necessary prime escape, selected extrema, or high complexity do not themselves give an incompatible upper bound. An exact decoder is not a count theorem. A formal near-completion is not an actual integer orbit. A local potential counterexample using a different initial cofactor is not a disproof of the prescribed-source task.

A specified-family exclusion becomes a global proof only after three additional obligations are discharged:

1. Prove that every actual survivor in the retained endpoint case belongs to the excluded families.
2. Handle the other totals and bands to obtain original-target reduction on the source family.
3. Supply the induction closure and global coverage that connect that source family to every possible counterexample.

These are additional proof obligations, not established implications whose premises have already been satisfied.

For navigation, the following component families retain detailed proofs and controls beyond this chapter:

| Strand | Where to resume |
|---|---|
| Early arithmetic anchors, two-phase classification, ternary depth, algebraic-target degree and inverse-language obstructions | [arithmetic approximation](../research_report/sections/arithmetic_approximation.tex), [arithmetic rounds](../collatz_ordinal/arithmetic_rounds/README.md), [inverse targets](../historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md) |
| First-passage offsets, exact source filters, source-conditioned laws and height selection | [first-passage offsets](../research_directions/first-passage-offsets/README.md), [source-conditioned offsets](../research_directions/source-conditioned-offsets/README.md), [source height gap](../research_directions/source-height-gap/README.md) |
| Carry lifting, original-target score, slack profiles, prefix/suffix and separated-block certificates | [residual carry lifting](../research_directions/residual-carry-lifting/README.md), [residual slack profiles](../research_directions/residual-slack-profiles/README.md), [residual prefix/suffix](../research_directions/residual-prefix-suffix/README.md), [separated blocks](../research_directions/separated-block-arithmetic/README.md) |
| Interior-cell saturation, growing and interrupted caps, exact source-cover score | [interior phase defects](../research_directions/interior-block-phase-defects/README.md), [switch continuation](../research_directions/switch-defect-continuation-2026-12-08/README.md), [source cover](../research_directions/source-cover-continuation-2026-12-08/README.md) |
| Initial occupation, stopped carry, mechanical residence and renewal charges | [source occupation](../research_directions/source-occupation-2026-12-08/README.md), [carry upper bound](../research_directions/source-carry-upper-bound-2026-12-08/README.md), [post-stopping](../research_directions/post-stopping-carry-2026-12-08/README.md), [changing slack](../research_directions/changing-slack-renewals-2026-12-08/README.md), [terminal depth](../research_directions/renewal-depth-budget-2026-12-08/README.md) |
| Bounded entry, source bits, general cutoffs, cofactors, precision and full exposure | [bounded entry](../research_directions/bounded-entry-carry-2026-12-08/README.md), [source bits](../research_directions/source-bit-forcing-2026-12-08/README.md), [cutoffs](../research_directions/entry-cutoff-envelope-2026-12-08/README.md), [cofactors](../research_directions/source-cofactor-relations-2026-12-08/README.md), [precision lattice](../research_directions/precision-constrained-lattice-2026-12-08/README.md), [endpoint selection](../research_directions/endpoint-height-selection-2026-12-08/README.md) |
| Chronological real/dyadic limits, changed approximants, source height and finite-phase units | [orbit codes](../research_directions/orbit-code-separation/README.md), [chronological approximants](../research_directions/chronological-approximants/README.md), [trajectory bridges](../research_directions/trajectory-bridges/README.md), [approximation diagnostics](../research_directions/approximation-height-diagnostics/README.md), [phase dictionaries](../research_directions/phase-dictionary-units/README.md) |
| Structured words, Padé exclusions, effective repetitions and Subspace-Theorem compression | [parity gap](../collatz_ordinal/parity_gap/README.md), [rational tails](../collatz_ordinal/rational_tail_progress/README.md), [structured approximation](../research_directions/structured-parity-approximation/README.md), [paper 173 audit](../research_directions/structured-parity-approximation/paper173/README.md) |

This organization preserves the useful results without treating their accumulation as a proof of the missing source theorem. A researcher resuming the work should choose one stated sufficient conclusion, retain its exact contract, and supply the quantitative implication that has so far remained open.

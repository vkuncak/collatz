# 4. Smaller-source mergers on a sufficient set

Our starting point for explicit certificates is the progression

$$
S=\{27k+20:k\ge0\}.
$$

Every divergent positive orbit and every nontrivial positive cycle must visit this set. Consequently it would suffice to prove that every member of $S$ converges. The proposed induction is particularly concrete: for each $x\in S$ other than the checked base $20$, find a smaller $y\in S$ whose actual orbit meets the orbit of $x$.

The common meeting point can be larger than both sources. A successful certificate therefore need not exhibit a forward descent from $x$. This freedom is essential: a long initial ascent can coexist with a short certificate from a smaller ancestor, and a genuine two-arm merger can succeed when the orbit of $x$ never returns to another member of $S$ before reaching $1$.

This chapter develops the entire sufficient-set program, including results incorporated into the report and later supplements. Its main distinction is between **constructing infinitely many valid families** and **covering every source in a family**. The project has substantial results of the first kind and an exact theorem describing the limitations of one recursive construction. It does not yet have a complete smaller-source cover.

We use the shortcut map $T$, not the odd-only accelerated map. A merger certificate is

$$
x,y\in S,\qquad 0<y<x,\qquad T^a(x)=T^b(y),\qquad a,b\ge0,
$$

with both arms actual integer trajectories. An inverse word is written in its application order from a known later point, using

$$
E(z)=2z,\qquad O(z)=\frac{2z-1}{3}.
$$

Reversing an integral inverse word and replacing $E,O$ by $0,1$ gives its forward parity word. These conventions fix the orientation of every certificate below.

## 4.1. The global bridge and the induction domain

**Theorem S1 (published theorem, with an elementary reconstruction; sufficiency of $20\bmod27$).** Every divergent positive shortcut-Collatz orbit and every nontrivial positive cycle contains a member of $S$.

**Source.** Keenan Monks, Kenneth G. Monks, Kenneth M. Monks, and Maria Monks, *Strongly sufficient sets and the distribution of arithmetic sequences in the $3x+1$ graph*, [Theorem 6.4, arXiv:1204.3904v2](https://arxiv.org/pdf/1204.3904v2), printed pages 22–23, with definitions on printed page 16. The theorem states forward sufficiency and cycle sufficiency. It does not assert that every convergent orbit visits $S$, or supply all three properties in the paper's definition of strong sufficiency. The cycle $1\to2\to1$ does not visit $S$.

**Proof by the repository's finite-potential reconstruction.** Suppose an infinite positive trajectory avoids $S$ and $\{1,2\}$. It eventually becomes coprime to $3$: from a multiple of $3$, successive even divisions eventually reach an odd number, and its next odd shortcut step is coprime to $3$. Coprimality then persists.

Consider the two branch maps modulo $27$. After residue $20$ is removed, residue $10$ has no incoming edge among the remaining units; $5$ can be entered only from $10$, and $16$ only from $5$. These residues can therefore be discarded from a sufficiently late tail. Both branches at $13$ lead to $20$. At $26$, the even branch leads to $13$ and the odd branch returns to $26$. A positive orbit avoiding $20$ cannot enter this loop and stay odd forever: $j$ consecutive odd steps require $2^j\mid n+1$, impossible for every $j$ at fixed positive $n$.

The eventual tail consequently lies in

$$
V=\{1,2,4,7,8,11,14,17,19,22,23,25\}.
$$

Assign $f=2$ on $\{1,7,19,25\}$, $f=1$ on $\{2,11,14,23\}$, and $f=0$ on $\{4,8,17,22\}$. The retained edges are explicit below; a dash means that the edge leaves $V$.

| Residue $r$ | $f(r)$ | Even successor | Odd successor |
|---:|---:|---:|---:|
| 1 | 2 | 14 | 2 |
| 2 | 1 | 1 | 17 |
| 4 | 0 | 2 | — |
| 7 | 2 | 17 | 11 |
| 8 | 0 | 4 | — |
| 11 | 1 | 19 | 17 |
| 14 | 1 | 7 | 8 |
| 17 | 0 | 22 | — |
| 19 | 2 | 23 | 2 |
| 22 | 0 | 11 | — |
| 23 | 1 | 25 | 8 |
| 25 | 2 | — | 11 |

Direct substitution verifies, on every one of these 19 colored edges $r\to r'$,

$$
2\epsilon-1\le f(r)-f(r'),
$$

where $\epsilon$ is the input parity. Telescoping over $t$ steps containing $o$ odd inputs gives $2o-t\le2$. Since the tail avoids $1$ and $2$, each odd input is at least $3$, so its multiplicative increase is at most $5/3$; an even step multiplies by $1/2$. Thus

$$
T^t(n)\le n\frac{(10/3)^o}{2^t}
\le\frac{10n}{3}(5/6)^{t/2}\longrightarrow0.
$$

This contradicts positive integrality. An orbit entering a nontrivial cycle or diverging would supply precisely such an infinite tail if it avoided $S$. $\square$

**Interpretation.** The graph argument supplies a global hitting theorem. It does not make the successive visits to $S$ decrease. The independent reconstruction, its exact edge checks, and the primary-source audit are in [the global bridge](../research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md) and [the source audit](../research_directions/sufficient-set-mergers-2026-12-08/global/PRIMARY_SOURCE_AUDIT.md).

For a constructive version, Theorem S30 gives an explicit rank, a terminating first-return algorithm and its Lean proof. A visit to $S$ need not itself be smaller than the starting point.

**Theorem S2 (proved implication; strong induction within $S$).** Suppose that for every integer $k\ge1$ there exist $0\le\ell<k$ and $a,b\ge0$ such that

$$
T^a(27k+20)=T^b(27\ell+20).
$$

Then every positive integer reaches $1$.

**Proof.** The base path is

$$
20\to10\to5\to8\to4\to2\to1.
$$

Strong induction on $k$ proves convergence of every member of $S$: the smaller member converges, and determinism transfers convergence through the common checkpoint. If any positive integer failed to converge, repetition of a state would produce a nontrivial cycle; without repetition, its orbit would eventually leave every finite set and diverge. Theorem S1 would place a convergent member of $S$ on that nonconvergent orbit, a contradiction. $\square$

**Interpretation.** The hypothesis is open. Conversely, Collatz would imply it, because every $x>20$ in $S$ would merge with $20$ at $1$. Its value is therefore a precise, arithmetic certificate contract, not a claim that the universal problem has become automatically easier.

The same argument can be phrased using a least nonconvergent member of $S$. Such an $x$ would exceed $20$ and could not merge with any smaller member of $S$. It need not be odd: halving can leave the induction domain.

**Theorem S3 (proved implication; general sufficient domains).** Let $R\subseteq\mathbb N_{>0}$ be a set such that convergence of every member of $R$ implies Collatz. Let $K$ be an independently proved convergent set, and let $\rho:R\to W$ take values in a well-ordered set. Suppose every $x\in R$ either merges with a member of $K$, or merges with a $y\in R$ satisfying $\rho(y)<\rho(x)$. Then Collatz holds.

**Proof.** Well-founded induction on $\rho(x)$ proves convergence of every $x\in R$. Use the assumed sufficiency of $R$. $\square$

The rank cannot be defined using an unproved total stopping time. An outside-$S$ target is permissible if it is already known to converge, or if another proved transfer brings it to an $S$-member below the original source. The size or rank comparison must survive that transfer.

There is freedom in choosing $R$. Kenneth M. Monks proves that every nonconstant positive arithmetic progression is merge-sufficient: see [*The sufficiency of arithmetic progressions for the $3x+1$ conjecture*, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf). Thus proving convergence of one entire such progression would suffice globally. Reducing its members to smaller targets elsewhere in $S$ still leaves those targets as obligations; one has not obtained a closed induction on the smaller progression. The distinction between reachability sufficiency and order-sensitive reductions also appears in [Ansari, Definition 1.3, Theorem 2.1, and Remark 2.1](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf).

The elementary negative control should remain in every search. For $x=27k+20$,

$$
u=(2x-1)/3=18k+13<x,\qquad T(u)=x.
$$

Its possible residues modulo $27$ are $13,4,22$, never $20$. Counting this automatic predecessor as an induction step would falsely declare success for every source.

## 4.2. Canonical dyadic normalization and survivor constraints

**Theorem S4 (proved; the least $S$-member on a dyadic ray).** For every positive $u$ coprime to $3$, there is a unique $j(u)\in\{0,\ldots,17\}$ with $2^{j(u)}u\equiv20\pmod{27}$. Write $u=2^v o$ with $o$ odd and define

$$
\pi(u)=2^{j(o)}o.
$$

Then $\pi(u)$ is the least positive $S$-member on $\{2^t o:t\ge0\}$, merges with $u$, and satisfies

$$
\pi(2^t u)=\pi(u),\qquad \pi(u)\le2^{17}o.
$$

For $x\in S$,

$$
\pi(x)=x/2^{18\lfloor v_2(x)/18\rfloor}.
$$

**Proof.** The powers of $2$ modulo $27$ are the 18 distinct units, with period $18$. The admissible exponents on the odd ray are consequently $j(o)+18t$, $t\ge0$, and the least is $j(o)$. Both $u$ and $\pi(u)$ reach $o$ by even divisions. For $x=2^v o\in S$, $v\equiv j(o)\pmod{18}$, which gives the formula. $\square$

**Interpretation.** An arbitrary merging source $u$ can be normalized to $\pi(u)$, but the useful comparison is $\pi(u)<x$, not merely $u<x$. If $3\mid u$, its dyadic ray never meets $S$. For the automatic odd predecessor above, the exponents are respectively $17,5,11$, so

$$
\pi(u)\ge32u>x,
$$

because $32u-x=549k+396>0$. Dyadic normalization does not repair that false induction step. Full proofs and the lift table are in [Dyadic lifts and the run family](../research_directions/sufficient-set-mergers-2026-12-08/arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md), Lemma 1 and Proposition 2.

**Theorem S5 (proved conditional constraints; a least-$S$ counterexample).** If $x$ is the least nonconvergent member of $S$, then $\pi(x)=x$ and $v_2(x)<18$. Every iterate $z=T^t(x)$ satisfies

$$
\pi(z)\ge x,\qquad \operatorname{oddpart}(z)\ge x/2^{17}.
$$

The same conclusions hold for any positive merging source $z$ coprime to $3$.

**Proof.** All iterates of $x$ remain coprime to $3$. If $\pi(z)<x$, minimality makes $\pi(z)$ converge, so its merger with $x$ makes $x$ converge. Combine $\pi(z)\ge x$ with Theorem S4. Applied to $x$, the explicit formula for $\pi(x)$ excludes $v_2(x)\ge18$. $\square$

These are valid guards for a search restricted to hypothetical least counterexamples. They are not monotonicity of $\pi$ along arbitrary trajectories. A useful consequence retains the affine additive correction. For a fixed hypothetical least counterexample $x\in S$, define $n_j=T^j(x)$ for $j\ge0$, use $O_t(x)$ from Chapter 2 for the number of odd inputs before shortcut time $t$, and put $\kappa=\log_2 3$. The exact product identity and $n_j\ge x/2^{17}$ give

$$
\log_2(n_t/x)
=\kappa O_t(x)-t+
\sum_{\substack{j<t\\n_j\text{ odd}}}
\log_2\left(1+\frac1{3n_j}\right)
\le\kappa O_t-t+\frac{2^{17}t}{3x\ln2}.
$$

Hence the inequality

$$
t-\kappa O_t(x)>17+\frac{2^{17}t}{3x\ln2}
$$

would contradict Theorem S5 by forcing $n_t<x/2^{17}$. What is missing is a theorem forcing such drift on every surviving source. The bounded residue correction in $\pi$ does not itself create that drift.

## 4.3. Exact arithmetic for complete fixed-word certificates

**Theorem S6 (proved; inverse endpoint integrality supplies every guard).** Let $d\ge0$ and let $J\in\{E,O\}^d$ be an inverse word containing exactly $k$ occurrences of $O$. Let $C_J\ge0$ be its affine intercept, so

$$
J(z)=\frac{2^d z-C_J}{3^k}.
$$

For every positive integer $z$, the terminal value $J(z)$ is integral if and only if every intermediate value in the prescribed inverse word is integral. In that case all intermediate states are positive and the reversed forward word is actual.

**Proof.** Appending $E$ doubles $C$; appending $O$ at current odd count $k$ replaces it by $2C+3^k$. At a first failed odd inversion the reduced denominator contains $3$. Thereafter a nonintegral value $u/3^j$, with $3\nmid u$, becomes either $2u/3^j$ or $(2u-3^j)/3^{j+1}$. Neither operation cancels the denominator. Thus terminal integrality prevents every earlier failure. An integral $O$ applied to a positive integer has input at least $2$, positive odd output, and reverses an odd shortcut step; $E$ creates an even positive predecessor. $\square$

A fixed forward word similarly is actual at an integer source exactly when its formal endpoint is integral. If a prefix of length $j$ has numerator $A_Px+B_P$, then the full numerator is

$$
A_Q(A_Px+B_P)+2^jB_Q,
$$

where $A_Q$ is odd. Divisibility by the full power of two forces divisibility of every prefix numerator by $2^j$. Integrality of the next branch enforces its stated parity. This result concerns the complete specified word; one sample or an equality of formal rational expressions is not a universal guard certificate.

**Theorem S7 (proved; complete compiler for a fixed pair of words).** Fix forward parity words $U,V$, with affine triples

$$
T_U(x)=\frac{Ax+B}{D},\qquad
T_V(y)=\frac{Cy+E}{F},
$$

where $A,C$ are powers of $3$ and $D,F$ powers of $2$. All pairs $x,y\in S$ satisfying $0<y<x$, both actual words, and $T_U(x)=T_V(y)$ form either the empty set or one arithmetic progression in the plane restricted to an integer interval or ray. The same conclusion is effectively computable after any additional source congruence.

**Proof.** Intersect the two parity cylinders with $S$ by CRT, obtaining unique positive representatives $0<a<27D$, $0<b<27F$ and

$$
x=a+27Di,\qquad y=b+27Fj,\qquad i,j\ge0.
$$

The merger equation becomes

$$
27DF(Ai-Cj)=D(Cb+E)-F(Aa+B).
$$

If the right side is not divisible by $27DF$, there is no solution. Otherwise denote the quotient by $Q$. Put $g=\gcd(A,C)$. If $g\nmid Q$, again there is none. In the remaining case write $A'=A/g$, $C'=C/g$, $Q'=Q/g$. Choose

$$
i_0\equiv Q'(A')^{-1}\pmod{C'},\qquad
j_0=(A'i_0-Q')/C',
$$

with $0\le i_0<C'$; when $C'=1$, use $i_0=0$. All integer solutions are

$$
i=i_0+C'v,\qquad j=j_0+A'v,\qquad v\in\mathbb Z.
$$

The inequalities $i,j\ge0$ give lower bounds on $v$. The condition $x-y\ge1$ is linear and contributes a lower bound, upper bound, no restriction, or an inconsistency. Their intersection is the asserted interval or ray. After shifting its first parameter to zero, write $x=x_0+d_xv$, $y=y_0+d_yv$. An additional source congruence $x\equiv r\pmod m$ is the linear congruence $d_xv\equiv r-x_0\pmod m$; its gcd test gives no solutions or one parameter class, which is intersected with the existing interval. Every step is reversible, proving completeness. $\square$

**Interpretation.** Completeness here quantifies over sources for the fixed words. Enumerating all word pairs is only a semidecision procedure for a particular source: a witness is found if one exists, while indefinite failure says nothing. The implementation and ordinary proof are [the generalized certificate compiler](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md) and [sequence_certificates.py](../research_directions/sequence-existence-literature-2026-12-08/sequence_certificates.py).

For a known actual source word followed by a formal inverse arm, a useful direct interface is $y=(Ax+B)/D$, $D>0$, with exact test

$$
Ax+B\equiv20D\pmod{27D},\qquad 0<Ax+B<Dx.
$$

The congruence simultaneously certifies integrality and target membership. It does not replace the source-word cylinder.

## 4.4. Infinite families that really satisfy the contract

**Theorem S8 (proved; the one-run ancestor family).** Let $v\ge3$ and $w>0$ be integers satisfying

$$
w\equiv(-1)^v\pmod4,
\qquad 2^{v-2}w\equiv7\pmod9.
$$

Then

$$
x=\frac{3^vw-1}{4},\qquad y=3\cdot2^{v-2}w-1
$$

belong to $S$, satisfy $0<y<x$, and have $T^v(y)=x$ with exact word $1^{v-2}01$. Their union over $v$ has relative natural density $1/6$ in $S$.

**Proof.** The first condition makes $x$ integral; $4x\equiv-1\pmod{27}$ gives $x\in S$. The second gives $y+1\equiv21\pmod{27}$. For $h=v-2$ and $0\le i\le h$,

$$
T^i(y)=3^{i+1}2^{h-i}w-1.
$$

The inputs for $i<h$ are odd. The last state is exactly $2\pmod4$, so an even step followed by an odd step gives $(3^vw-1)/4$. Finally,

$$
x-y=\frac{3(3^{v-1}-2^v)w+3}{4}>0.
$$

The two congruences select one class $w=w_v\pmod{36}$, with representatives $35,13,11,1,23,25$ as $v\equiv3,4,5,0,1,2\pmod6$. The source progression is

$$
x=x_v+3^{v+2}t,\quad
x_v=(3^vw_v-1)/4,
$$

and its relative density in $S$ is $3^{1-v}$. The classes are disjoint because their exact valuations $v_3(4x+1)=v$ differ. The finite sum through $V$ is $1/6-1/(2\cdot3^{V-1})$. All remaining classes lie in $3^{V+1}\mid4x+1$, a progression whose relative density in $S$ is $3^{2-V}\to0$. This bounds the infinite tail and proves the density claim. $\square$

For a given $x\in S$, this family has the exact test

$$
v=v_3(4x+1),\quad w=(4x+1)/3^v,
\qquad 2^{v-2}w\equiv7\pmod9.
$$

The first class is the peer's calibration:

$$
216t+209\to324t+314\to162t+157\to243t+236.
$$

It reduces the larger source $243t+236$ to the smaller merging source $216t+209$, and covers one ninth of $S$. The density $1/6$ is a density of valid reduction rules, not a density estimate for counterexamples.

A genuine two-arm family, already in the report, is

$$
x=128+1296t,\qquad y=20+216t,\qquad
T^4(x)=8+81t=T^3(y),\quad t\ge0.
$$

The words are $0000$ and $001$. The first source is divisible by $16$; the second follows even, even, odd inputs. Both sources lie in $S$ and $x-y=108+1080t>0$. At $t=0$, the orbit of $128$ runs through powers of two and never visits another $S$-member, yet it merges with $20$ at $8$. Literal smaller-$S$ forward returns would miss this valid certificate.

Another scope control works arbitrarily close to $20$ in the ternary metric. For every $N\ge3$ and $t\ge1$,

$$
x=20+256\,3^Nt,\qquad y=20+192\,3^Nt,
\qquad T^8(x)=T^6(y)=1+9\,3^Nt.
$$

The respective words are $00100010$ and $001000$, with affine maps $(9x+76)/256$ and $(3y+4)/64$. Their exact binary residues and strict size are immediate. These sources do not have the expanding prefix considered next.

## 4.5. Expanding returns, exact exits, and the original remainder

**Theorem S9 (proved; the complete repeated-return cylinders).** Put

$$
F(x)=\frac{81x+65}{64},\qquad W=111100.
$$

A positive integer has initial word $W$ exactly when $x\equiv15\pmod{64}$. For $x\in S$, this is a first return to $S$ and $F(x)>x$. More generally, for an integer $h\ge0$, $W^h$ is actual exactly when $64^h\mid17x+65$. If $t_h\in\{1,\ldots,16\}$ represents $15\,64^{-h}\pmod{17}$, every positive $S$-source with this prefix is

$$
x_h(u)=\frac{27\,64^h(t_h+17u)-65}{17},\qquad u\ge0,
$$

with endpoint

$$
F^h(x_h(u))=\frac{27\,81^h(t_h+17u)-65}{17}.
$$

**Proof.** Substituting $x=64v+15$ gives the intermediate values

$$
96v+23, 144v+35, 216v+53, 324v+80, 162v+40, 81v+20,
$$

so the word and endpoint are actual. Endpoint integrality forces the same source residue. Its residues modulo $27$, starting in $S$, are $20,17,26,26,26,13,20$, proving first return. The identity

$$
17F(x)+65=(81/64)(17x+65)
$$

gives the repeated-word criterion inductively. Since $x\in S$, write $17x+65=27\,64^ht$; integrality of $x$ gives $t\equiv t_h\pmod{17}$, yielding the parameterization. $\square$

The sequence $t_h$ has period four, with values $15,9,2,8$. The next repetition requires $t_h+17u\equiv0\pmod{64}$. Thus there is exactly one continuing residue of $u\pmod{64}$ and 63 exits. Classified by $v_2(t_h+17u)=0,1,2,3,4,5$, the exits number $32,16,8,4,2,1$. The continuing parameters are

$$
u=a_h+64v,\qquad
a_h=(64t_{h+1}-t_h)/17,
$$

with period-four values $33,7,30,56$. This is a complete congruence partition, without a mixing assumption.

For every fixed $h$, the one-run family of Theorem S8 occupies exactly relative density $1/6$ within this repeated-word cylinder: its ternary progression and the dyadic cylinder intersect by CRT, and the same disjoint-sum/tail argument applies. This concerns the initial source. Every integer endpoint $z=F(x)$ with $x\in S$ instead satisfies

$$
v_3(4z+1)=5,\qquad (4z+1)/3^5\equiv1\pmod9,
$$

and fails the one-run criterion. Indeed $3^7\mid17z+65$, while

$$
17(4z+1)=4(17z+65)-3^5.
$$

Division by $3^5$ gives the displayed unit; the criterion at $v=5$ requires unit $2$. Endpoint valuation alone therefore does not create a repeated opportunity to use this family.

**Theorem S10 (proved; five additional endpoint-merger classes).** Let $k=(x-20)/27$. Suppose $x\in S$ has the indicated initial $W^h$ and $k\equiv r\pmod{19683}$. The following five cases give

$$
y=(16384x-c)/19683\in S,\qquad 0<y<x,
$$

by the indicated inverse word from $F^h(x)$:

| $h$ | $r$ | $c$ | Inverse word |
|---:|---:|---:|---|
| 1 | 7594 | 38051 | `OEOOOEEEEOOEOEOOOOOO` |
| 1 | 7767 | 40211 | `OEOOOEEEEOOEOOOEOOOO` |
| 1 | 11669 | 39779 | `OEOOOEEOEEEOEOOOOOOO` |
| 1 | 18435 | 25955 | `OEOOEEEEOEOOEOOOOOOO` |
| 2 | 10285 | 22499 | `OEOOOEEEEOOEOEEOOEOOOOOOOO` |

**Proof.** Compose each displayed inverse word with $F^h$. Its exact affine expression is the stated one. Substituting $x=27k+20$ makes the listed congruence exactly the condition $y\equiv20\pmod{27}$, including integrality. Theorem S6 supplies the actual inverse arm from the actual endpoint. For $x\ge20$ the numerators are positive, and $16384<19683$, $c>0$ give strict size. $\square$

The first class has the complete parameterization

$$
\begin{aligned}
x&=15616847+34012224v,\\
F(x)&=19765073+43046721v,\\
y&=12999359+28311552v.
\end{aligned}
$$

These identities and coefficientwise guards are recorded in [Expanding return cylinders](../research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md), Theorem 2. The same note contains a bounded exhaustive inverse search whose extra ternary budget is $D$, odd budget $4h+D$, and even budget restricted by possible coefficient decrease. It checks whole-cylinder size, including the least source, and retains the unused source classes. The finite counts are:

| $D$ | Classes $3^D$ | Direct search $h=0$ | Expanded counts: $h=1,\ 2,\ 3\text{–}6$ |
|---:|---:|---:|---|
| 6 | 729 | 154 | 154, 154, 154 |
| 8 | 6561 | 1541 | 1541, 1541, 1541 |
| 10 | 59049 | 14425 | 14439, 14442, 14442 |
| 12 | 531441 | 134532 | 134954, 135052, 135054 |

The final entry in each row is the count separately at each of $h=3,4,5,6$. The plateau is a finite observation, not a theorem for larger $h$; excluded classes are not proved to lack other mergers.

An exact common remainder was retained:

$$
x\equiv20\pmod{3^{12}}.
$$

It misses the five displayed classes, the one-run family, and the displayed even two-arm family. Writing $x=20+3^{12}t$ gives

$$
4x+1=81(1+26244t),
$$

so its one-run valuation is $4$ and unit is $1\pmod9$, whereas the criterion requires $4$. Every repeated-word depth still intersects this remainder in an infinite progression by CRT.

## 4.6. Direct-ancestor barriers and a further residual family

**Theorem S11 (proved; odd-inversion barrier near the least member).** Let $N\ge3$, $x>0$, and $x\equiv20\pmod{3^N}$. A direct inverse word ending at a member $y\in S$ and using at most $N-3$ odd inversions satisfies $y\ge x$, irrespective of its number of even inversions.

**Proof.** Write $J(x)=\alpha x-\beta$, with $\alpha=2^d/3^k>0$, $\beta=C/3^k\ge0$. Since $k+3\le N$, $J(x)-J(20)$ is an integer multiple of $27$. Thus $J(20)$ is an integer in $S$, and Theorem S6 makes it positive. Hence $J(20)\ge20$ and $20\alpha-\beta\ge20$, so $\alpha\ge1$. As $x\ge20$,

$$
J(x)-x=(\alpha-1)(x-20)+J(20)-20\ge0.
$$

$\square$

Any finite list of direct inverse words therefore fails to supply a smaller-$S$ ancestor throughout some progression $20\pmod{3^N}$. CRT can also prescribe arbitrarily long expanding prefixes there. The theorem does not constrain two-arm words, as the examples in Section 4.4 demonstrate.

**Theorem S12 (proved; no finite-base proof using only direct ancestors).** Let $B\subset S$ be finite and individually convergent. It is impossible that every $x\in S\setminus B$ has a smaller $y\in S$ with $T^d(y)=x$ for some $d\ge0$.

**Proof.** Strong induction would put every member of $S$ on a forward orbit of some member of $B$. Each such orbit is finite because it reaches the cycle $\{1,2\}$. Their finite union cannot contain infinite $S$. $\square$

With base $20$, the issue already occurs at $47$: its only smaller $S$-member is $20$, whose orbit misses $47$. A complete finite-base strategy must use forward movement or genuine two-arm mergers somewhere. An infinite independently proved base family is outside the theorem's hypothesis.

On the first residual progression $20\bmod3^{12}$, Theorem S11 requires at least ten odd inversions for any direct smaller-$S$ ancestor. The following construction supplies an unbounded family on a proper subset.

**Theorem S13 (proved; a variable-length family in the first remainder).** Let

$$
P=\mathtt{OEOOOEEEOEOEOOEEEOE}.
$$

For integers $r\ge9$, $t\ge0$, $w>0$ satisfying

$$
17+2^{19}t=3^{r-2}w,\qquad2^rw\equiv7\pmod9,
$$

the source $x=20+3^{12}t$ has the smaller $S$-ancestor $y=3\,2^rw-1$, with $T^{19+r}(y)=x$.

**Proof.** Direct composition gives

$$
P(x)=\frac{2^{19}x-1470946}{3^9}
=27(17+2^{19}t)-1=3^{r+1}w-1.
$$

It is positive integral, so the whole prefix is actual. The next $j$ odd inversions give $2^j3^{r+1-j}w-1$, $0\le j\le r$. The terminal congruence supplies $S$ membership. Eliminating $w$ gives

$$
y=\frac{2^{19+r}x-(1451263\,2^r+3^{9+r})}{3^{9+r}}.
$$

At $r=9$ its slope is below one because $2^{28}<3^{18}$, and each increment of $r$ multiplies it by $2/3$. The offset is strictly negative. $\square$

For each $r$, the exact parameter class is

$$
t\equiv(7\,3^{r-2}2^{-r}-17)2^{-19}\pmod{3^r}.
$$

Different $r$ give disjoint valuations. The arbitrary-source test is $b=v_3(17+2^{19}t)\ge7$ and $2^{b+2}(17+2^{19}t)/3^b\equiv7\pmod9$. The entire deeper progression $x\equiv20\pmod{3^{13}}$ fails it because $b=0$. Dropping the size budget is invalid: $r=8,t=383$ gives $x=203541923<211544831=y$. See [Residual inverse family](../research_directions/sufficient-set-residuals-2026-12-08/arithmetic/RESIDUAL_INVERSE_FAMILY.md) for the base path and full progression coefficients.

## 4.7. Descending refinements of all 63 exits

**Theorem S14 (proved; one descending refinement in every exit).** Let $N\ge3$, $h\ge1$ be integers, and let $w\ne111100$ be any six-bit word. Let $r_w$ be its endpoint residue modulo $27$ from a starting residue $20$. Choose the unique $d_w\in\{4,\ldots,21\}$ with $20\,2^{d_w}\equiv r_w\pmod{27}$, and set

$$
j=\lceil h/52\rceil,\qquad k=18j+d_w.
$$

The conditions $x\equiv20\pmod{3^N}$ and actual word $W^h w0^k$ define one nonempty progression modulo $3^N2^{6h+6+k}$. Every source in it satisfies $T^{6h+6+k}(x)\in S$ and $0<T^{6h+6+k}(x)<x$.

**Proof.** All $r_w$ are units, because both shortcut branches preserve coprimality to $3$; order $18$ of $2$ gives $d_w$. Exact parity coding and CRT give the asserted actual source progression.

Put $a=81/64$. Retaining the additive term,

$$
F^h(x)/x=a^h+\frac{65}{17x}(a^h-1)
\le\frac{81}{68}a^h-\frac{13}{68},
$$

because $x\ge20$. The integer inequality $81^{53}<68\,2^{330}$ implies $a^{52}/2^{18}<68/81$, so $F^h(x)<2^{18j}x$. Also $T^6(z)\le(729/64)(z+1)-1<16z$ for $z\ge20$. The six-bit exit endpoint is therefore less than $2^{18j+4}x\le2^kx$. The final actual even run gives strict descent and residue $r_w2^{-k}=20\pmod{27}$. $\square$

**Interpretation.** Requiring the extra $k$ zeros selects exactly one of $2^k$ binary lifts of each exit class. The relative density of these selected refinements within the 63 exits is

$$
\frac1{63}\sum_{w\ne111100}2^{-18\lceil h/52\rceil-d_w},
$$

which tends to zero as $h$ grows. A nonempty refinement of every exit is not a cover of every exit. The simpler actual word $W^h0^{18\lceil h/52\rceil}$ also gives a smaller-$S$ return. Keeping the extra even run fixed at 18 does not: $81^{53}>2^{336}$ makes every actual $W^{53}0^{18}$ source finish above itself.

The common remaining cylinders became

$$
x\equiv20\pmod{3^{13}},\qquad
\text{initial word }W^h0000011.
$$

The immediate even run has exactly five steps, and the next bit after the six-bit exit is odd, so these sources miss the imposed long-even-run rules. For $h\ge15$ they stay strictly above their original start through time $6h+7$: $3^{60}>2^{95}$ gives $F^h(x)>32x$, so even the five following halvings remain above $x$. This finite-prefix statement does not imply nonconvergence or preclude an earlier smaller-source merger. The complete exit analysis is [Post-exit return cylinders](../research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md).

## 4.8. A recursive construction at every ternary depth

The next construction supplies valid families inside arbitrarily deep neighborhoods of $20$. Its exact coverage theorem then shows why this does not solve every source in those neighborhoods.

Start at depth $N=3$ with $P_3=EE$, $D_3=2$, and $P_3(20)=80=27U_3-1$, so $U_3=3$. At each step append $OE^v$, choosing $v=0,6,12$ according as $U_N\equiv0,2,1\pmod3$. The exact recursion is

$$
U_{N+1}=\begin{cases}
2U_N/3,&U_N\equiv0\pmod3,\\
(128U_N-7)/3,&U_N\equiv2\pmod3,\\
(8192U_N-455)/3,&U_N\equiv1\pmod3,
\end{cases}
$$

and $D_{N+1}-D_N=1,7,13$, respectively. The prefix has $k_N=N-3$ odd inversions. Put

$$
r_0(N)=\max(3,2D_N-3k_N).
$$

**Theorem S15 (proved; recursive selected families).** For every integer $N\ge3$ the recursion is defined, $D_N\le2+13(N-3)$, and on $x=20+3^Ns$, with integer $s\ge0$,

$$
P_N(x)=27(U_N+2^{D_N}s)-1
$$

is an actual positive inverse prefix. If integers $r\ge r_0(N)$ and $w>0$ satisfy

$$
U_N+2^{D_N}s=3^{r-2}w,\qquad w>0,\qquad2^rw\equiv7\pmod9,
$$

then $y=3\,2^rw-1$ belongs to $S$, $0<y<x$, and $T^{D_N+r}(y)=x$.

**Proof.** If a base value is $Z=27U-1$, its possible residues modulo $81$ are $80,53,26$. Applying $O$ gives residues $26,8,17$ modulo $27$, respectively. Multiplication by $2^0,2^6,2^{12}$ restores residue $26$. These are precisely the displayed updates, and every base inverse step is positive integral.

For the whole source progression, after $i$ recursive odd inversions the perturbation of the base is $2^{D_{3+i}}3^{N-i}s$. Before each next odd inversion it remains divisible by $3$, so the same guard holds; at $i=N-3$ the perturbation is $27\,2^{D_N}s$. This proves actualness and the prefix identity. Each stage adds at most 13 steps.

The prefix endpoint under the hypotheses is $3^{r+1}w-1$. Its next $j$ odd inverse values are $2^j3^{r+1-j}w-1$, $0\le j\le r$, proving positivity, actualness, and the target formula. Write $P_N(x)=(2^Dx-C)/3^k$, $C\ge0$. The complete expression is

$$
y=\frac{2^{D+r}x-\left(2^rC+3^k(3^r-2^r)\right)}{3^{k+r}}.
$$

The offset is strictly negative. From $r\ge2D-3k$ we obtain $2(D+r)\le3(k+r)$ and therefore

$$
2^{2(D+r)}\le8^{k+r}<9^{k+r}=3^{2(k+r)}.
$$

Its slope is below one, proving strict size. $\square$

For fixed $N,r$, the hypotheses select exactly

$$
s\equiv(7\,3^{r-2}2^{-r}-U_N)2^{-D_N}\pmod{3^r}.
$$

The source progression has step $3^{N+r}$ and the target step is $27\,2^{D_N+r}$. It is nonempty and infinite. The choice $r_*=4+23(N-3)$ always works as a sufficient budget and yields selected certificates of length at most $6+36(N-3)$, with $4+24(N-3)$ odd inversions. These bounds concern the selected class; they are not bounds for a certificate at every source.

For a fixed depth $N\ge3$ and a specified integer parameter $s\ge0$, define $H=U_N+2^{D_N}s$, $b=v_3(H)$, and $w=H/3^b$. The exact eligible-family test is

$$
b+2\ge r_0(N),\qquad2^{b+2}w\equiv7\pmod9.
$$

There are always fixed-$N$ leftovers with $b=0$. Different depths can describe the same certificate: $N=3,r=4$ and $N=4,r=3$ both give $EEOOOO$ and

$$
x=1154+2187v,\qquad y=911+1728v.
$$

The inadmissible choice $N=3,r=3$ instead includes $x=587$, $y=695>x$, so membership alone cannot replace the budget.

Every selected ternary progression intersects every finite binary word by CRT. For $N\ge13$, choosing the word $W^h0000011$, $h\ge15$, gives sources with a direct smaller ancestor while their own orbit stays above the source through $6h+7$. For fixed $N,r$, the direct certificate's length is independent of $h$. Moving its meeting point to the exit lengthens the smaller source's arm by the intervening forward steps. These statements and full source coefficients are in [Recursive prefix families](../research_directions/recursive-sufficient-set-2026-12-08/arithmetic/RECURSIVE_PREFIX_FAMILIES.md).

**Theorem S16 (proved; complete fixed-source coverage of the eligible recursive constructor).** Let $x\in S$, $x>20$, and $M=v_3(x-20)$. Among all depths and all eligible appended runs of Theorem S15, success occurs if and only if the single deepest test $N=M$ succeeds. Explicitly, set

$$
s=(x-20)/3^M,\quad H=U_M+2^{D_M}s,\quad b=v_3(H),\quad r=b+2.
$$

The test is $r\ge r_0(M)$ and $2^rH/3^b\equiv7\pmod9$. Every successful depth gives the same complete inverse word and the same target. If $3\mid U_M$, every eligible depth fails.

**Proof.** Put $e_N=v_3(U_N)$ and $M_N=N+e_N$. First,

$$
e_N\le r_0(N)-3.
$$

Indeed, the formal affine map $P_NO^{r_0(N)}$ has slope below one and negative offset, so its value at $20$ is below $20$. If $e_N\ge r_0(N)-2$, that same value is an actual positive integer $3\,2^{r_0(N)}w-1\ge23$, a contradiction.

At any successful depth, the valuation of $H_N=U_N+2^{D_N}s$ is $r-2>e_N$. Therefore $v_3(s)=e_N$ and

$$
v_3(x-20)=N+e_N=M_N.
$$

If $e_N>0$, the next update is $U_{N+1}=2U_N/3$, appending only $O$ and decreasing $e_N$ by one. If $e_N=0$, $M_N=N$ and the next $M$ is at least $N+1$. Thus $M_N$ is nondecreasing, and a nonempty interval on which $M_N=M$ ends at $N=M$.

Suppose depth $N$ succeeds and put $d=M-N=e_N$. Along those $d$ updates,

$$
P_M=P_NO^d,\quad D_M=D_N+d,\quad k_M=k_N+d,\quad
H_M=(2/3)^dH_N.
$$

The forced run at $M$ is $r'=r-d$, with unit $w'=2^dw$. The preceding bound gives $r'\ge3$; also $2D_M-3k_M=2D_N-3k_N-d$, so $r'\ge r_0(M)$. Its unit test is unchanged and $P_NO^r=P_MO^{r'}$. This proves the collapse. The converse is immediate. If $3\mid U_M$, the source parameter $s$ is a unit, so $H$ is a unit and its forced run is $2<r_0(M)$.

Finally, depths $N>M$ cannot rescue the source even if one attempts to use the prefix beyond its prescribed progression. The affine identity gives

$$
P_N(x)+1=
\frac{3^NU_N+2^{D_N}(x-20)}{3^{N-3}}.
$$

Its valuation, if the prefix is integral, is $M-N+3<3$. An appended run $O^r$, $r\ge3$, ending in $S$ would require that valuation to equal $r+1\ge4$, since $v_3(y+1)=1$. This is impossible. $\square$

**Interpretation.** “A family at every depth” does not give infinitely many independent attempts for one source. On a constant-$M$ interval, increasing depth merely moves odd inversions from the appended run into the prefix. The theorem quantifies over all eligible run lengths, not merely the convenient $r_*$.

The recurrence gives

$$
D_{17}=118,\qquad
U_{17}=50648833853554746743572187667\equiv3\pmod9.
$$

Consequently every source with

$$
v_3(x-20)=17
$$

fails the entire eligible EE-seeded constructor. This is an infinite exclusion theorem for that construction. It does not exclude other inverse words, shorter runs outside the stated sufficient budget, or forward/two-arm mergers.

The annulus consists of two classes $x\equiv20+u3^{17}\pmod{3^{18}}$, $u=1,2$. Either class intersects any prescribed finite binary word in one infinite progression. In particular the unresolved stress sources can have $W^h0000011$ for any $h\ge15$. Full details are in [Exact source coverage](../research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md), Theorem 2 and Corollaries 3.1–3.2.

## 4.9. Six calibrated returns on the excluded annulus

The later calibration chose the least positive source for each $h\in\{15,16,53\}$ and $u\in\{1,2\}$ satisfying the exact annulus unit condition and initial word $W^h0000011$. It followed at most 5,000 actual steps, stopping at the first smaller-$S$ return or an earlier meeting with the orbit of $20$.

All six first events were smaller-$S$ forward returns; none was an earlier meeting with the orbit of $20$. The target arm was therefore empty.

| $(h,u)$ | Return time $t$ | Odd inputs $o$ | Extra binary depth $t-(6h+7)$ |
|---|---:|---:|---:|
| $(15,1)$ | 120 | 75 | 23 |
| $(15,2)$ | 128 | 80 | 31 |
| $(16,1)$ | 117 | 72 | 14 |
| $(16,2)$ | 123 | 75 | 20 |
| $(53,1)$ | 397 | 249 | 72 |
| $(53,2)$ | 460 | 290 | 135 |

**Theorem S17 (proved extension of six finite certificates; complete progression for each recorded word).** Let $(x_0,y_0)$ be any of these recorded source/return pairs, and let its word have length $t$ and odd count $o$. For every integer $v\ge0$,

$$
X=x_0+3^{18}2^tv,\qquad
Y=y_0+3^{18+o}v
$$

satisfy the same actual word, the same source annulus unit, and $T^t(X)=Y\in S$, $0<Y<X$.

**Proof.** The source increment is divisible by the complete parity modulus and by $3^{18}$. Its endpoint increment is exactly $3^{18+o}$, preserving target membership. Every recorded base has $0<y_0<x_0$ and the exact integer inequality $3^o<2^t$. These two comparisons prove strict size for all $v\ge0$. $\square$

Each family covers one of $2^{t-(6h+7)}$ binary refinements of its original input class. “First return” applies only to the six least sources; the other lifts have a return by that time. No trajectory after the first certificate was needed, and convergence of the smaller target was not established by this calibration alone. Exact integers, words, and progression coefficients are in [the calibration note](../research_directions/annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md) and [calibration.json](../research_directions/annulus-forward-mergers-2026-12-08/calibration.json).

## 4.10. Coordinates that preserve the original source

**Theorem S18 (proved; normalized coordinates for any expanding block).** Let a nonempty word $V$ have affine map $(Az+B)/D$, where $A>D$, and put $g=A-D$. For $h\ge1$ and positive integer $x$, the word $V^h$ is actual exactly when $D^h\mid gx+B$. In that case

$$
q=(gx+B)/D^h>0,\qquad
x=\frac{D^hq-B}{g},\qquad
T^{h|V|}(x)=\frac{A^hq-B}{g}.
$$

**Proof.** Affine iteration gives

$$
T_{V^h}(x)=\frac{A^h(gx+B)-BD^h}{gD^h}.
$$

Both $A$ and $g$ are odd and hence invertible modulo $D^h$, a power of two. Terminal integrality is therefore equivalent to the displayed divisibility, and the forward integrality argument preceding Theorem S7 supplies every guard. $\square$

For fixed $x$, the number of repetitions is at most $\lfloor v_2(gx+B)/|V|\rfloor$. Infinite repetition by one ordinary integer would require $gx+B=0$, the negative rational fixed point. Arbitrarily long finite realizations obtained by varying $x$ do not produce one positive infinite realization.

**Theorem S19 (proved; exact coordinates for the annulus and the exit).** Fix an integer $h\ge1$ and $u\in\{1,2\}$. The positive sources in the exact annulus unit class with actual word $W^h0000011$ correspond exactly to positive integers $q$ satisfying

$$
\begin{aligned}
64^hq&\equiv65\pmod{17},\\
81^hq&\equiv33\pmod{128},\\
64^hq&\equiv405+17\,3^{17}u\pmod{3^{18}}.
\end{aligned}
$$

Their source and post-exit endpoint are

$$
x=\frac{64^hq-65}{17},\qquad
z_h=\frac{9\,81^hq+2135}{2176}.
$$

Moreover $v_3(q)=4$. Writing $q=81r$ gives

$$
x=\frac{81\,64^hr-65}{17},\qquad
z_h=\frac{3^{4h+6}r+2135}{2176},\qquad3\nmid r,
$$

with complete guards

$$
\begin{aligned}
r&\equiv5\,64^{-h}\pmod{17},\\
r&\equiv33\,81^{-(h+1)}\pmod{128},\\
r&\equiv(5+17\,3^{13}u)64^{-h}\pmod{3^{14}}.
\end{aligned}
$$

**Proof.** Apply Theorem S18 with $(A,B,D,g)=(81,65,64,17)$. The seven-step exit has affine map $G(z)=(9z+160)/128$ and cylinder $z\equiv96\pmod{128}$. Substituting the block endpoint gives the second congruence; source integrality gives the first and the exact annulus gives the third. CRT applies because the three moduli are coprime. The third condition has exact valuation four, since $405=5\cdot81$ and the additional term is divisible by $3^{17}$. Divide it by $81$ and substitute $q=81r$ to obtain the formulas and guards. $\square$

In particular,

$$
v_3(2176z_h-2135)=4h+6.
$$

The guard dependence on $h$ has period $8\cdot3^{12}=4251528$: the relevant orders are $4$ for $64\pmod{17}$, $8$ for $81\pmod{128}$, and $3^{12}$ for $64\pmod{3^{14}}$, the last following from $v_3(64^j-1)=2+v_3(j)$. The size factors $64^h$ and $81^h$ do not repeat. These coordinates simplify exact residue bookkeeping while retaining the original target $x$; descent below $z_h$ alone is insufficient. See [Generalized certificates, Sections 3–4](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).

## 4.11. Necessary budgets and the role of ancestor languages

**Theorem S20 (proved necessary conditions; post-prefix length and odd budgets).** Suppose the positive integer $x$ has actual prefix $W^h$, with integer $h\ge1$. If $0<y<x$ is an integer, $d,t\ge0$ are integers, and $T^d(y)=T^{6h+t}(x)$, then

$$
81^h<2^{6h+t+d},\qquad t+d\ge\lfloor h/3\rfloor+1.
$$

If the longer prefix $W^h0000011$ is actual, put $z_h=T^{6h+7}(x)$. If $T^d(y)=T^\sigma(z_h)$ for an integer $\sigma\ge0$ and the $y$-arm has $k$ odd inputs, then

$$
2^\sigma(3/2)^k>
A_h,\qquad A_h=\frac{3^{4h+2}}{2^{6h+7}}.
$$

**Proof.** Every positive step satisfies $n/2\le T(n)\le2n$, while $F^h(x)>(81/64)^hx$. Comparing the two arms gives the first strict inequality. Since $(81/64)^3>2$, the integer length bound follows.

For the second assertion, $z_h=A_hx+B_h$ with $B_h>0$. Odd steps satisfy $T(n)+1=\frac32(n+1)$ and even steps satisfy $T(n)+1\le n+1$. Hence

$$
T^d(y)+1\le(3/2)^k(y+1)\le(3/2)^kx.
$$

On the other arm, $T^\sigma(z_h)+1>z_h/2^\sigma>A_hx/2^\sigma$. Combine the bounds. $\square$

The immediate post-exit meeting requires at least three odd inputs when $h=15$ or $16$, and at least 25 when $h=53$. Fixed odd budget and fixed extra forward delay cannot cover unbounded $h$, even with unrestricted even runs. These conditions do not restrict an earlier meeting during the original expanding stretch.

Stérin's [*Binary expression of ancestors in the Collatz graph*, Theorem 1](https://arxiv.org/pdf/1907.00775v4) constructs a regular language for the ancestors of a fixed descendant $z$ with exactly $k$ odd operations and arbitrarily many even operations. Intersecting it with the regular conditions $y\equiv20\pmod{27}$ and $0<y<x$ gives an exact emptiness test for fixed $(x,z,k)$. A finite union handles a bounded odd budget. It neither chooses a successful meeting point nor proves a sufficient budget for every source.

The displayed construction has $2^k3^{k(k-1)/2}$ branches and alphabetic width $O(2^k3^{k(k+1)/2})$. At $k=25$, indiscriminate expansion is not a promising next experiment. This is a cost of the explicit construction, not a complexity lower bound on every implementation. Small complete pilots, lazy filtering, and reusable source families may be useful. The project has specified this language intersection, but has not implemented a uniform ancestor-language engine or proved its eventual success. See [Inverse and sufficient sets](../research_directions/sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md).

## 4.12. Rational centers, refined anchors, and the early search

The normalized endpoint has increasing ternary agreement with a fixed rational number. This is useful uniform guard information. It is not yet a mechanism forcing a smaller ancestor.

**Theorem S21 (proved assessment lemma; uniform inverse guards).** Let $z$ be a positive integer and let $a$ be rational with denominator coprime to $3$. Suppose $v_3(z-a)\ge m$ for an integer $m\ge0$. Let $J(z)=(2^dz-C)/3^k$ be an inverse word with $k+3\le m$. Then $J(z)\equiv20\pmod{27}$ if and only if $J(a)\equiv20\pmod{27}$. Here the rational congruence includes $3$-adic integrality. When it holds, $J(z)$ is an actual positive $S$-ancestor of $z$.

**Proof.** Their difference is $2^d3^{-k}(z-a)$, divisible by $27$ in the $3$-adic sense. For the integer input $z$, the only possible denominator of $J(z)$ is a power of $3$. Its $3$-adic integrality therefore makes it an ordinary integer. Apply Theorem S6. $\square$

For the common post-exit center $a=2135/2176$ and $k+3\le4h+6$, its uniform guard is the finite congruence

$$
H:=2135\,2^d-2176C
\equiv20\cdot2176\cdot3^k\pmod{3^{k+3}}.
$$

Set $\eta=H/3^k$. Exact subtraction from the original source gives

$$
2176(x-J(z_h))=
\left(81\,2^{6h+7}-2^d3^{4h+6-k}\right)r-8320-\eta.
$$

The intercept $\eta$ can be negative and must be retained. The ratio of leading coefficients is

$$
\rho=2^{d-6h-7}3^{4h+2-k}.
$$

For $\rho<1$, checking the exact size inequality at the least admissible $r$ in a class proves it throughout that class. The stronger condition $\rho\le1/2$, $h\ge1$ suffices for all $r\ge1$: the coefficient difference is at least $81\,2^{6h+6}$, whereas

$$
\eta\le2135\,2^d/3^k
\le\frac{2135}{3^{4h+2}}2^{6h+6}<3\,2^{6h+6}.
$$

Thus the difference exceeds $78\,2^{6h+6}-8320>0$. The candidate $k=4h+3$, $d\le6h+7$ with the guard would have $\rho\le1/3$. Its odd excess is just one, so Theorem S26 rules it out on the full stress classes for $h\ge15$.

**Theorem S22 (proved conditional criterion; an early-clock uniform reduction).** Fix an integer $c\ge1$. Let $a_c=F^c(20)$. Consider all positive integers $x$ with $v_3(x-20)=17$ and actual prefix $W^c$. Let an inverse word $J$ have $k\le4c+14$ odd inversions and total length $d$, and suppose $J(a_c)\equiv20\pmod{27}$. Put

$$
s=J(a_c),\qquad \rho=2^{d-6c}3^{4c-k}.
$$

If $\rho<1$ and

$$
\rho(x_{\min}-20)+s<x_{\min},\qquad x_{\min}=20+3^{17},
$$

then every such source has the actual smaller-$S$ ancestor $J(F^c(x))$ of $F^c(x)$. The same conclusion holds when $\rho=1$ and $s<20$. A sharper test can use the least admissible CRT source in each unit class instead of $x_{\min}$.

**Proof.** The full annulus gives

$$
v_3(F^c(x)-F^c(20))=4c+17.
$$

Theorem S21 supplies uniform integrality, positivity, and $S$ membership. Affine composition gives

$$
J(F^c(x))=\rho(x-20)+s.
$$

For $\rho<1$, the difference from $x$ decreases as $x$ increases, so its negative value at the lower bound proves strict size. The equality-slope case has constant displacement $s-20<0$. $\square$

**Interpretation.** One successful fixed $c$ and word would handle every stressed prefix with $h\ge\max(c,15)$, using an earlier meeting point. Theorem S26 below rules out such a word on the full stress classes. The center $F^c(20)$ need not be an actual iterate of $20$: it is an affine rational anchor. Actualness belongs to $x$ and its proved prefix.

The fixed center $a_*=-65/17$ gives only $v_3(F^c(x)-a_*)=4c+4$, hence the weaker guard range $k\le4c+1$. In particular a word with $k=4c+1$, $d\le6c$, and $J(a_*)\equiv20\pmod{27}$ would have $\rho\le1/3$ and be smaller, since

$$
J(F^c(x))=\rho(x+65/17)+J(a_*)
<\tfrac13(x+65/17)<x.
$$

The refined anchor retains thirteen extra ternary digits. Similarly the post-exit anchor $G(F^h(20))$ has precision $4h+19$, allowing uniform guards through $k\le4h+16$, compared with $k\le4h+3$ at $2135/2176$.

The December 9 pilot explored inverse words through length 30. At $-65/17$, it retained 8,912 states at depth 30 and found 1,999 terminal-$S$ records over all depths, none with a contracting coefficient at its smallest supported early clock. Equality was the original reverse cycle $(EEOOOO)^c$, returning $x$ unchanged.

The refined-center pilot used $c=1,\ldots,5$, full guard range $k\le4c+14$, and the same length bound. Terminal-$S$ counts were $1991,1983,2002,1998,1999$, respectively. None had $\rho<1$. All equality-slope records had $J(a_c)=20$, so none gave a decreasing displacement. Both exact-annulus CRT bases were prepared for the size check, but no strict-contraction candidate reached it.

These are exact nonfindings for the specified clocks, lengths, and uniform one-word scope. They do not exclude finer ternary partitions, larger clocks, longer words, nonperiodic word families, or later mergers. The checked driver and receipt are [bounded_center_probe.py](../research_directions/strategy-assessment-2026-12-09/bounded_center_probe.py) and [bounded_center_probe.json](../research_directions/strategy-assessment-2026-12-09/bounded_center_probe.json); proofs and exact search scope are in [POST_REPORT.md](../research_directions/strategy-assessment-2026-12-09/POST_REPORT.md) and [the review](../research_directions/strategy-assessment-2026-12-09/REVIEW.md).

The simplest repeating center macro supplies no additional gain: $OOEEEEE(EEOOOO)^h$ applied at the exit just reconstructs $x$. A small exact rational-center check found 16 admissible seven-letter inverse prefixes from $2135/2176$. Of their terminal centers, only $-65/17$, $1/17$, and $71/17$ are periodic under the natural shortcut map on rationals with odd denominator. Their cycles have length/odd-count pairs $(6,4)$, $(7,2)$, and $(31,18)$. The two positive cycles have expanding inverse multipliers; the negative cycle reproduces the original density. This limits the obvious closed-macro construction, not all source-dependent inverse arguments.

## 4.13. What a complete resolver must prove

The arithmetic above can close individual leaves of a search. A proof needs a precise statement that every initial source reaches a closed leaf, or that every infinite unresolved branch fails to represent a positive integer.

A source-preserving resolver should retain the original $x$ or its exact parameter domain, the actual accumulated forward word or block coordinate, ternary and binary guards, the entire remaining parameter range, and the original target inequality. A split into residue classes must retain every nonempty alternative. A leaf can close by an independently proved convergent base, an actual merger with such a base, or a smaller-$S$ certificate satisfying the exact compiler conditions.

**Theorem S23 (proved implication; complete resolver criterion).** Suppose every $x\in S$ belongs to an initial resolver domain. Suppose its transitions preserve the actual-source meaning of states, cover every source represented by each nonterminal state, and leave no unresolved terminal state. Suppose every terminal certificate proves convergence independently or supplies an actual merger with an $S$-member smaller than the original source $x$. Finally suppose no infinite resolver path represents one fixed positive source. Then Collatz holds.

**Proof.** Fix $x\in S$. Coverage and sound transitions preserve a resolver path for that source; termination and the no-dead-end condition produce a valid terminal certificate. Well-founded induction on the ordinary size of the source now proves convergence of every member of $S$, as in Theorem S2. Theorem S1 finishes the argument. $\square$

Termination is a premise, not a consequence of having finite local operations. A well-founded rank can establish it, but a system permitting weak transitions must also exclude an infinite path consisting only of weak transitions. Theorem R9 in Chapter 7 states and proves that general weak/strict transition criterion. Conversely, requiring a finite complete cover of every infinite-adic branch can be stronger than necessary: it is also legitimate to prove that all infinite unresolved branches are unrealizable by ordinary positive integers. The exact valuation countdown for repeated $111100$ is one example of such an exclusion. No forcing theorem presently reduces every unresolved Collatz branch to that one word or to an already controlled symbolic class.

The original objective of covering both annulus classes at a fixed early clock is impossible by Theorem S26 below. The global objective remains Theorem S2 or an appropriate closed-domain variant of S3. We now derive restrictions on a least counterexample and a smaller source that succeeds on an explicit family at every depth.

## Which prefixes can a least counterexample have?

An actual orbit supplies a different test at every time. Suppose $x$ is the least nonconvergent member of $S$. Write $U$ for the first $t$ parities, $k$ for its odd count and $z=T^t x$. A competing word $V$ of length $d$ with $l$ odd inputs has formal map $T_V(y)=(3^l y+B_V)/2^d$. Its **terminal address** is $T_V(20)$ modulo $3^{l+3}$, with powers of two inverted modulo this power of three. Matching the address of $z$ makes the inverse start an integer in $S$ by Theorem S6. Minimality then forces $y\ge x$.

**Theorem S24 (the correction product and a shortest word).** On a single positive shortcut orbit the product of $1+1/(3v)$ over any set of distinct odd states $v$ coprime to three and at least $3\cdot2^{69}$ is below $5/4$. Suppose the $t$ inputs in $U$ are distinct and its odd inputs satisfy this height hypothesis. If $T_V(20)\equiv z\bmod 3^{l+3}$, then

$$
\frac{3^l}{2^d}<\frac54\,\frac{3^k}{2^t}.
$$

Among all words with $k$ odd inputs and the address of $U$, the actual word is shortest. Among these shortest words it uniquely maximizes the numerator offset.

**Why the product matters.** Bounding every correction by a constant slightly larger than one would introduce an uncontrolled power of $t$. Instead, [report §52](../research_report/sections/december_least.tex) bounds the sum of their logarithms by $21/100$ over the whole set. In each interval of $3\cdot2^j$ consecutive integers, sort states by the odd count during the next $j$ steps. Each word allows at most two starting units. Each fixed count puts the endpoints in a shorter interval when the multiplier is small. Take the better of the word count and the recursive interval bound. At most $j$ states immediately preceding cycle entry need removal to make $T^j$ injective, charged once over all counts. The [exact recurrence and tail estimate](../research_directions/survivor-constraints-2026-12-12/SHORTEST.md) prove the uniform bound. The height hypothesis may be kept explicit, or deduced for a counterexample from the published verification below $2^{71}$ discussed in Chapter 3.

Now $x\le y\le 2^dz/3^l$, while the product gives $z<(5/4)x3^k/2^t$. These two inequalities prove the claim. With $l=k$, shortening the word by even one step gains a factor two. At tied length a larger offset lowers $y$. Equal offsets force $y=x$, whose actual word is unique. The test must hold at **all** eligible prefixes of the same source.

## Why an early meeting cannot cover the stress classes

Return to $W=111100$ and put $A=6h+7$. The exact annulus has two units, specified by

$$
X_u=20+u3^{17},\qquad x\equiv X_u\pmod{3^{18}},\qquad u=1,2.
$$

Assume $h\ge15$ and the actual prefix $W^h0000011$. A smaller-$S$ meeting means $T^a x=T^b y$ with $0<y<x$ and $y\in S$. A bound on $a$ leaves $b$ unrestricted.

**Theorem S25 (density with no bound on the incoming arm).** On any infinite positive progression with a fixed actual word of length $A$ and odd count $B$, the relative natural density admitting a smaller-$S$ meeting through time $A$ exists and is computable. Extend each meeting to time $A$ on the source. For each inverse word of length $d$ with $k$ odd inversions at the resulting endpoint, write $y=\rho x+\beta$, where $\rho=2^{d-A}3^{B-k}$. Retain $\rho<1$, or $\rho=1$ and $\beta<0$. The answer is the increasing limit of finite unions of the resulting integrality and membership congruences in the progression parameter.

**Why infinite incoming lengths are legitimate.** The fixed-pair compiler alone only proves the finite part. In a block $H\le x<2H$ with $H=2^m$, count distinct endpoints from $y\le2H$ after at least $\lfloor m/4\rfloor$ steps. Up to height $4H^{1+1/2000}$ there are $O(mH^{0.995})$ of them by the [late endpoint lemma](../research_directions/survivor-constraints-2026-12-12/LATE.md). The map from $x$ to its endpoint is injective. Shorter words cost at most $2^{m/4}$ in rounding errors. For positive excess $q=k-B$, the sum of the remaining congruence weights at $q$ is bounded by a progression-dependent constant times $((8/3)^{8/5}/5)^q$. The base is strictly below one. This controls the discarded tail while finite unions handle overlaps exactly.

**Theorem S26 (delay even after more odd steps).** Fix $h,u$ as above and prescribe $n\ge0$ more odd steps. One may further fix any finite binary continuation. For **every** meeting through $a\le A+n$,

$$
o_b(y)-o_a(x)\ge \max\{21,v_3(x-X_u)-2\}.
$$

The relative natural density of sources with any such meeting is strictly below $\delta_1=0.009$ for unit one and $\delta_2=0.024$ for unit two. With no further continuation the same upper bounds hold as upper limits in $[2^m,2^{m+1})$ for varying $h+n\le m/2000$ with $h\ge15$.

**How to use the bound.** For $n=0$, [§§53–55](../research_report/sections/december_density.tex) use the two small anchors $X_u$ to force excess and then count the permitted inverse congruences using S25. At the first $4h+2+15$ odd inversions from the padded exit the depth must already be at least $A+27$. [The extended calculation](../research_directions/affine-coalescence-2026-12-12/DELAYS.md) treats all $n$ by removing the odd run in the inverse calculation. The finite center, anchor and residue tables are proof inputs. They are documented in the [survivor](../research_directions/survivor-constraints-2026-12-12/CHECKS.md) and [delay](../research_directions/affine-coalescence-2026-12-12/CHECKS.md) checks.

Fix $h$ and any proposed deadline $f(h)$. Choose $n$ so that $A+n\ge f(h)$. S26 leaves infinitely many integers without a meeting by that deadline. Even at $h=15$ the moving bound gives infinitely many inputs needing more than $\lfloor\log_2(x)/2000\rfloor$ source steps, with infinite waiting allowed. Thus the premises of S22 cannot hold on the full family.

There is a useful check in the opposite direction. If $h\ge45$ and we count **all** $2^{6h}$ refinements after the exit, a fraction of at least $1-e^{-0.03h}$ have a smaller-$S$ meeting by $12h+7$. Indeed $x>64^h$, the exit value is below $(81/64)^h x$, and $R\le3.3h$ odd inputs in the next $6h$ steps suffice. Lift the endpoint into $S$ by at most 17 doublings. The ratio to $x$ is below $2^{18}3^{7.3h}2^{-12h}<1$. Hoeffding's inequality gives the stated fraction. An all-odd refinement can remain exceptional at each $h$. This explains how high coverage and unbounded delays coexist.

## Choose a smaller source before looking at the continuation

**Theorem S27 (a comparison for every repetition count).** For $h\ge1$ and any $x\in S$ with actual prefix $W^h0000011$, define

$$
p=(9x-103)/16,\qquad Z=T^A x,\qquad Y=T^{A-4}p.
$$

Then $0<p<x$, $p\in S$ and $Z=3Y+2$. There is no annulus restriction.

**Proof.** The companion $v=(x-14)/3$ has residue 43 modulo 64 when $x$ has residue 15. Its word $110101$ sends it to $(81v+101)/64=(F(x)-14)/3$. This preserves the relation across each expanding block. Four steps from the initial $v$ give $p$. Its formula proves positivity and strict size, and $9\cdot20-103\equiv16\cdot20\bmod27$ proves membership. At the exit the source and companion residues are 96 and 70 modulo 128. The words $0000011$ and $0110000$ send the states $r$ and $(r-14)/3$ to $(9r+160)/128$ and $(3r-32)/128$. Substitution gives $Z=3Y+2$. $\square$

Write $n=v_2(Z+1)=v_2(Y+1)$. Both paths take $n$ odd steps, preserving the relation. The new companion $Y_n$ is even. There are exactly two possibilities.

| $Y_n$ | Source continuation | Pair two steps later, source first |
|---|---|---|
| $4k+2$ | $1^n00$ | $3k+2,\ 3k+2$ |
| $4k$ | $1^n01$ | $9k+2,\ k$ |

For example, the first row follows by halving $12k+8$ twice and applying one even and one odd step to $4k+2$. The actual equality is $T^{A+n+2}x=T^{A+n-2}p$. The original clocks differ by four.

The merger in the first row is [Hercher's Lemma 9](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=5) applied to $u=2Y+1$ with $k=n+1$. Indeed $T(u)=Z$ and $u$ has $k$ odd steps followed by two halvings. His identity gives $T^{k+2}u=T^{k+1}Y$. The [comparison](../research_directions/related-work-notes-2026-12-12/03-hercher.md) separates this identity from S27's construction of a smaller $p$ in the same section. The second row has only one halving on the source arm, so that lemma gives no merger there.

**Theorem S28 (waiting after an exact run).** Fix $h,n$ and any ternary class refining $20\bmod27$. On the resulting progression with exactly $n$ additional odd steps, the fraction missing $T^{A+n+t}x=T^{A+n-4+t}p$ has relative natural density between $c/\sqrt t$ and $C/\sqrt t$ for $t\ge1$, with absolute positive constants. Exactly half succeed at $t=2$.

**Proof.** With ternary modulus $3^a$, the source step is $3^a2^{A+n+1}$, since the first even input is fixed. Thus $P=Y_n/2$ runs with odd step $3^{a+4h+1+n}$. Its parity gives the two rows equally often. After one step the pair is $3P+1,P$. Apply Theorem D10 in Chapter 6 to the remaining $t-1$ steps. On a failed binary class the nonzero affine difference vanishes at most once, contributing zero density at fixed $t$. The first-step pair is distinct. $\square$

On an interval of $M$ successive parameters the failure fraction is $O(t^{-1/2}+2^t/M)$. On the annulus with $h\ge15$, let $\mu$ be the earliest possible source clock over **all** smaller members of $S$. Subtracting S26 gives relative density at least $1-\delta_u-C/\sqrt t$ for $A+n<\mu\le A+n+t$, and at least $1/2-\delta_u$ for $t=2$. No independence is needed.

## Why the remaining pair is a global problem

Write $a\sim b$ if the two trajectories intersect at any two nonnegative times. For $k=2$, the remaining pair $2,20$ reaches one after one and six steps respectively. Both converge, yet the two-cycle keeps them out of phase forever. [Two actual annulus examples](../research_directions/affine-coalescence-2026-12-12/BRIDGE.md) show the same effect at $h=15$.

**Theorem S29 (unrestricted intersection).** Each of the following statements is equivalent to Collatz.

1. $k\sim9k+2$ for every positive $k$.
2. $v\sim3v+2$ for every positive $v$.

**Proof.** Convergence implies the first statement. Starting from $v,3v+2$, strip their common initial odd run. The two rows above prove that the first statement implies the second.

Assume the second and choose the least nonconvergent positive $m$ coprime to three. Such a unit would exist if Collatz failed, by taking one odd step. It must be odd and greater than one. If $m=3v+2$, then $v$ is smaller and nonconvergent. If $3\mid v$, use the smaller unit $2v+1$ mapping to $m$ instead. In the remaining case $m\equiv1\bmod3$, put $v=(2m-2)/3$. Now $3v+2=2m$, so $v$ is nonconvergent. Its odd part $z$ is at most $v/2$ because $v$ is even. The unit $(3z+1)/2\le m/2$ contradicts minimality again. $\square$

For any fixed clock bound $D$, take $k$ in the positive multiples of $2^D$. Through time $D$, one arm only halves, while the other has a positive constant term $T^t(2)$. Each time pair can give equality for at most one $k$. Thus a finite list of time pairs cannot suffice. The [global equivalence](../research_directions/affine-coalescence-2026-12-12/GLOBAL.md) concerns every positive $k$. The stress program can keep the exact restrictions on $k$ inherited from $x$, or switch to another smaller member of $S$. This is why the restriction to actual sources matters.

## A first-return map on the cycle visits

A visit to $S$ need not be a return. Take $x=20$. It goes to $10,5,8,4,2,1$ and never visits $S$ again. On the other hand,

$$
47\to71\to107\to161\to242\to121\to182
$$

goes from one member of $S$ to another in six steps. Neither example requires a nontrivial cycle. The issue is how to decide when to stop searching without a known period.

**Theorem S30 (Lean-verified first returns).** Every positive $x$ reaches $\{1\}\cup S$ in at most $R(x)$ shortcut steps for the rank below. From $x\in S$, take one step before running the search. This gives the first **positive** return or a proof that there is no return, within $1+R(Tx)$ steps. On visits belonging to nontrivial positive cycles the result is always a member of the same cycle in $S$. The resulting self-map preserves periodicity. Conversely any positive loop of the return evaluator gives a nontrivial shortcut cycle.

**Proof.** For residues with $f=2,1,0$ in the table in Section 4.1 use $R(x)=48x,28x,16x$ respectively. For residues $5,10,16$ use $64x$, and for multiples of three use $128x$. Use $1,0,2+v_2(x+1)$ at residues $13,20,26$ respectively. These last three ranks are bounded by $4x$ for positive $x$.

Outside the last three residues, let $w,w'$ be the current and following weights, using 4 as an upper weight for the last three. Checking residues modulo 54 gives $w'<2w$ on even steps and $5w'<3w$ on odd steps. For odd $x>1$ we have $T(x)\le5x/3$. Thus the rank strictly decreases. Residue 13 leads to 20. At 26 an even step leads to 13, and an odd step keeps the residue but removes one factor of two from $x+1$. The rank therefore decreases until a stop.

Reaching one precludes any later visit to $S$. A nontrivial cycle cannot reach one. Its next visit occurs at or before any given positive period. Subtracting this first gap from the period and repeating recovers all visits. Conversely the positive gaps along a return loop add to a shortcut period. The trivial cycle never visits $S$. $\square$

**Using the formalization.** The [Lean 4.37.0-rc1 project](../lean/README.md) proves the conclusion of S1 for both time conventions. The proof of `reaches_one_iff` justifies compressing the ordinary map. The type `CycleVisit` carries the hypotheses that a point lies on a nontrivial shortcut cycle and belongs to $S$. The function `enter` finds the first visit from any point of such a cycle. The function `cycleStep` maps `CycleVisit` to itself. Proofs are erased during execution.

For concrete inputs use `next?`, the evaluator that requires no period witness. It rejects inputs outside $S$. On $S$ it returns `none` exactly when there is no later visit. A positive loop of `jumps` exists exactly when a nontrivial shortcut cycle exists, by [the formal loop theorem](../lean/Collatz/Loops.lean). A single successful return says nothing about periodicity.

```lean
import Collatz
open Collatz
#eval next? 47    -- some 182
#eval gap 47      -- 6
#eval next? 20    -- none
#eval jumps 2 74  -- none, since 74 returns to 20
```

The rank may increase on leaving $S$. It bounds the time to **one** decision. It gives no bound on the number of successive visits before convergence. Finding an actual member of `CycleVisit` would itself settle the conjecture negatively. See [report §64](../research_report/sections/december_return.tex) and the [Lean checks](../lean/verification.txt).

## From a visit to an index

Theorem S30 lets us work entirely with natural numbers again. In the rest of this chapter, $F$ denotes the **landing index map**. This convention is local, since some earlier examples used $F$ for a particular affine branch. Write

$$
P(k)=27k+20,\qquad F(k)=\left\lfloor L(P(k))/27\right\rfloor,
$$

where $L$ stops at the next member of $S$ or at 1. We combine a landing at 20 with termination at 1. Both give the absorbing index 0. Keep `indexStep?` if the distinction matters.

| Start $k$ | $P(k)$ | Shortcut steps | $L(P(k))$ | $F(k)$ |
|---:|---:|---:|---:|---:|
| 7 | 209 | 3 | 236 | 8 |
| 8 | 236 | 6 | 101 | 3 |
| 3 | 101 | 12 | 20 | 0 |
| 0 | 20 | 6 | 1 | 0 |

**Proposition S31 (what survives compression).** Every positive start converges if and only if every index reaches zero. Any positive cycle of $F$ lifts to a nontrivial shortcut cycle, and conversely every nontrivial shortcut cycle gives such an index cycle. On a branch returning to $S$ in $g$ steps with $o$ odd inputs we have

$$
 F(2^g m+a)=3^o m+b,\qquad m\ge0,
$$

for the appropriate residue $a$ and output $b$.

**Reason.** First enter $S$ or finish at 1. A positive index loop concatenates actual words. Conversely, sampling at all visits around a cycle returns to the same index. For the formula, increase the original input by $27\cdot2^g$. After $i$ steps the difference is $27\cdot2^{g-i}3^{o_i}$. Every earlier parity and tested residue agrees. A path ending in $S$ cannot first hit 1. See [the index development](../lean/Collatz/Index.lean) and [report §65](../research_report/sections/landing_index.tex).

## A test on more and more ternary digits

Six indices modulo 27 correspond to six values modulo 729. For example $k=6$ represents $182$. Let $R$ be the union of the shortcut classes $182,263,425,506,668,722\bmod729$. Every trajectory avoiding 1 visits $R$ infinitely often by [the six-class rank](../lean/Collatz/Six.lean). What more can we demand of a visit?

**Theorem S32 (the nested theorem in Lean).** There are explicit lists $A_d$ of distinct residues modulo $3^d$, $d\ge3$, with

$$
 A_3=\{6,9,15,18,24,26\},\qquad A_{d+1}\bmod 3^d\subseteq A_d.
$$

For each fixed $d$, every $F$-orbit avoiding 0 visits $A_d$ infinitely often. On a positive cycle **one position passes every depth**. Moreover $|A_d|\le729(3^d)^{19/20}$.

| Depth $d$ | 3 | 4 | 6 | 8 | 10 | 13 |
|:---|---:|---:|---:|---:|---:|---:|
| Modulus | 27 | 81 | 729 | 6,561 | 59,049 | 1,594,323 |
| Survivors | 6 | 15 | 69 | 348 | 2,177 | 31,516 |

**How to run the test.** Start at $27k+20$ in $R$. To construct a possible history backwards, either double $v$ or, when $v\equiv2\bmod3$, replace it by $(2v-1)/3$. Both choices undo an actual step. After $j$ choices including $o$ odd inversions, keep the node only if it is coprime to 3 and

$$
 200j-317o\le P_{\rm tab}(v\bmod729).
$$

The [fixed table](../lean/Collatz/Sparse/Potential.lean) has maximum 502. The goal is $d-3$ odd inversions. Thus a finite search of depth $\lfloor(317(d-3)+502)/200\rfloor$ suffices. At depth three the search succeeds immediately. One more odd inversion costs one extra ternary digit. Dividing by three loses that digit, and the remaining six digits of the shortcut value suffice for the table. Truncating a successful history proves nesting.

**Why visits are guaranteed.** Score a forward segment by $317o-200j$. Above 16,384 this score dominates 200 times the base-two logarithm of the actual gain, with a strictly positive margin at every odd step. Lean checks convergence below this threshold directly. Thus the score eventually exceeds any fixed threshold along a trajectory avoiding 1. At a visit to $R$ with the largest score seen so far among such visits, the table bounds the negative score of every incoming suffix. That very trajectory supplies the inverse choices. Restart on each tail. For a finite cycle, if every position failed at some depth, the maximum of those depths would exclude them all. This proves the common-witness claim without any bound on cycle length.

The count uses the other end of a parity word. A word with $h=d-3$ odd inputs fixes one endpoint modulo $3^h$. It allows at most $3^6$ lifts to the full modulus. The length budget bounds the number of words by a binomial coefficient. [Report §66](../research_report/sections/landing_sparse.tex) explains the exact integer estimate and [§69](../research_report/sections/landing_ballot.tex) uses the restriction on every suffix for a sharper ordinary proof.

## One decidable set and its first return

Choosing a larger depth once and for all leaves a periodic set of positive density. To get density zero, choose the depth **at the current visit**. Define

$$
 D(k)=\max(3,\lfloor\log_3 k\rfloor),\qquad
 \mathcal A=\{k:k\bmod3^{D(k)}\in A_{D(k)}\},
$$

with $D(0)=3$.

**Theorem S33 (adaptive visits in Lean).** An index orbit avoiding zero visits $\mathcal A$ infinitely often, even if it must also pass any one prescribed depth at the same visit. In every interval of $H$ consecutive indices the number of candidates is at most $4374H^{19/20}$. The Collatz conjecture is equivalent to convergence just on $\mathcal A$.

**Reason.** After $o$ odd steps the value is at most $2^o x$ from start $x$. Since $\log_3 2<1$, late records have enough history to pay for their own depth. For the interval estimate take $d=\lfloor\log_3 H\rfloor$. Above $3^d$ a candidate projects into $A_d$, and each residue occurs at most three times. Below $3^d$ use successive ternary shells and sum the geometric bounds. Handle $H<27$ by counting everything.

The [Lean theorem](../lean/Collatz/Sparse.lean) gives a strictly positive time $O(d+\log(x+1))$ in shortcut steps to 1 or a simultaneous visit from **every** positive start. The bound excludes the work of evaluating the predicate. There is no bound here on how many returns a cycle may have. Let $G$ be the first positive $F$-return to $\mathcal A$ or zero.

```lean
import Collatz.Sparse
open Collatz Collatz.Sparse

#eval A 3                          -- [6, 9, 15, 18, 24, 26]
#eval decide (Ad 4 42)             -- true
#eval adaptive_hits.gap 20149203   -- 3 steps of F
#eval sparseStep 20149203          -- 168099
```

The table counts candidate indices. It gives no visit frequency and no reason to expect that every state on a hypothetical cycle passes the test.

## How a smaller adaptive partner works

For induction within $\mathcal A$, returning to a smaller member of $S$ is insufficient by itself. We need a smaller **adaptive** index or another proof of termination. Here is a family where the smaller partner can be chosen in advance.

**Theorem S34 (actual adaptive descents).** Let $d\ge3$ and restrict to

$$
 3^d\le k<3^{d+1},\qquad
 3^{\lceil349d/700\rceil+19}\mid 4k+3.
$$

Then $a=(k-6)/9$ and $k$ are both adaptive, with $0<a<k$. At least $\Omega(X^{351/700})$ indices below $X$ have a certified strict descent under $G$ in exactly two $F$ steps. Arbitrarily long runs of increasing $G$ steps also occur.

**Worked comparison.** Write $y=27a+20$, so $x=27k+20=9y+2$. The high ternary valuation supplies two inverse doublings and a long string of odd inversions. A [finite certificate](../research_directions/sparse-descent-2026-12-12/adaptive/inverse_budget.cpp) verifies how to finish both histories for every lift. If $y=46+64m$ then $x=416+576m$. The shortcut words `011100` from $y$ and `000001` from $x$ have the same first landing $20+27m$. Its index is $19\bmod27$, so both adaptive searches continue. If the next word is $1^r00$ with $6\le r\le10$, then the common endpoint $z$ satisfies

$$
 4z+1=(3/2)^r(21+27m),\qquad z<15(21+27m)<x .
$$

The score increase on the smaller arm is $117r-649>0$. Extending its successful history proves that $z$ is an adaptive visit. These are fixed binary conditions in a ternary progression and therefore account for a positive proportion there. The progression has order $3^{351d/700}$ members. See [report §70](../research_report/sections/landing_partners.tex) for the proof and the complementary increasing runs. The estimate for this progression alone leaves other adaptive classes open.

**A different adaptive partner.** Still in S34, suppose $x\equiv227\bmod4096$. Then $c=(9k-69)/128$ is a smaller adaptive index. For $w=27c+20=(9x+517)/128$ one has $T^{12}x=T^5w$ and $G(k)=G(c)$. There are inputs in this class for which the original partner $y$ takes time proportional to $\log x$ to meet $x$, even if the two step counts can differ. The [proof and examples](../research_directions/adjacent-runs-2026-12-12/PARTNERS.md) explain how to certify the new index and rule out an earlier adaptive visit on either path.

## What a least failure in the full progression must look like

**Theorem S35 (four initial halvings).** For every positive $u$ coprime to three, some $y\in S$ satisfies

$$
 T^t u=T^j y,\qquad t\le5,\quad j\le11,\quad y\le48u+26.
$$

The coefficient 48 and then the offset 26 are sharp over finite families of word pairs. Consequently the least nonconverging $x\in S$, if it exists, satisfies $v_2(x)\le4$.

**How to use the bound.** The odd part of every merging unit is also a failing input. Apply the table to that odd part and use minimality to get $x\le48\,\mathrm{oddpart}(u)+26$. For $v_2(x)=5$ the odd part is $4\bmod27$, where the table improves the slope below 32. At $v_2(x)=4$, write $x=16u$. Only eleven classes of $u\bmod2187$ survive and $u\equiv-1\bmod256$. This argument uses minimality in all of $S$.

The [proof and checker](../research_directions/sparse-descent-2026-12-12/inverse/README.md) explain a remaining difficulty. Prescribe $u\equiv224\bmod3^{39}$ and $u\equiv-1\bmod2^H$. For every $H\ge1$, less than $3.34\%$ in relative natural density admit a smaller $S$ merger by source time $4+H$, even allowing an arbitrarily long incoming arm. Later meetings remain possible. See [report §71](../research_report/sections/landing_unit.tex).

## How one landing eliminates the four-halving case

**Theorem S36 (descent or an earlier image).** For $x\in S$ divisible by 16, there exists $y\in S$, $0<y<x$, with $L(x)=y$ or $L(x)=L(y)$, where $L$ stops at the next visit to $S$ or to 1. Equivalently for induction, every $k\equiv4\bmod16$ satisfies

$$
 F(k)<k\quad\text{or}\quad
 F(k)=F(j)\ \text{for some }j<k,\quad j\not\equiv4\bmod16 .
$$

**Example.** $F(25940)=31164$ increases. Yet $F(2161)=31164$ too. The original starts $700400$ and $58367$ first land at $841448$ after 14 and 12 shortcut steps. Convergence of the smaller index settles the larger one.

**Why this works.** For exactly four halvings write $x=16u$ with $u$ odd and $u\equiv8\bmod27$. Write $u+1=2^r w$ with $w$ odd and put $A=3^r w$. The neighboring starts $(u-1)/2$ and $2u+1$ have initial odd runs of lengths $r-1$ and $r+1$. Extend each run by two steps. One of them must agree with the original.

$$
\begin{aligned}
 A\equiv1\bmod4 &\implies T^{r+2}u=T^{r+1}((u-1)/2)=(A-1)/4,\\
 A\equiv3\bmod4 &\implies T^{r+2}u=T^{r+3}(2u+1)=(3A-1)/4.
\end{aligned}
$$

These are two applications of [Hercher's Lemma 9](../research_directions/related-work-notes-2026-12-12/03-hercher.md). Each odd step multiplies the input plus one by $3/2$. The longer run ends with two halvings, the shorter with a halving and an odd step. During the odd steps the inputs stay at $8\bmod9$, then the first halving gives $4\bmod9$. Neither is a stop. On the original path the last three residues are $26,13,20\bmod27$, so the meeting point is the first landing.

The [inverse tables](../research_directions/adjacent-runs-2026-12-12/README.md) reach $u$ directly from a smaller member of $S$ or supply smaller starts for **both** neighbors, without intermediate stops. For exactly five halvings the next odd step already lands below $x$. For six or more, the second table reaches $x/64$ directly. Both tables check affine expressions on 27 progressions. The unbounded part is $r$. Waiting two steps past the actual run resolves the fixed-time obstruction of S35.

If $F(k)\ge k$, take the least index $j$ with the same image. Were $j$ in the deleted class, the result just proved would give a still smaller representative. Thus $j<k$ lies outside it. By [the Lean proof](../lean/Collatz/FourHalves.lean), convergence on the remaining 15 classes is equivalent to Collatz. A least failure in $S$ can have at most three initial halvings. A cycle might still visit the deleted class.

**Theorem S37 (three initial halvings).** Suppose the least failure in $S$ is $x=8u$ with $u$ odd. Put $a=u$ if $u\equiv63\bmod64$, or $a=(3u+1)/4$ if $u\equiv169\bmod512$. One of these two cases must occur. With $a+1=2^r w$ and $w$ odd, $r$ is at least 6 or 7 respectively, $3^r w\equiv3\bmod4$, and

$$
 L(x)=z_0,\qquad z_i=(3^{r+1-2i}w-1)/4,\qquad
 0\le i\le\lfloor(r+1)/2\rfloor .
$$

Every positive $z_i$ for $i\ge1$ converges by minimality. In the first case $9z_0+2$ converges too. The [ordinary proof](../research_directions/adjacent-runs-2026-12-12/THREE.md) applies the adjacent-run comparison at successive positions and supplies smaller sources for the companions. The two congruence classes account for $1/32+1/256$ of odd $u$. At each exact length the condition on $w$ halves that proportion. Thus the necessary conditions retain $9/512$ of the exact three-halving case. This is a density of candidates for a least failure.

The same method gives [a sharper bound for arbitrary units](../research_directions/adjacent-runs-2026-12-12/BOUND.md). In S35 one can replace $y\le48u+26$ with $3y\le128u+28$ by allowing up to $\max(5,v_2(u+1)+2)$ steps from $u$ and a variable incoming time. The note specifies the separate sharpness hypotheses.

## Omitting every positive multiple of four

The [Lean split](../lean/Collatz/ThreeHalves.lean) verifies the two cases of S37, including the exact valuation $v_3(4z_0+1)=r+1$. The [classification of first landings](../research_directions/three-halvings-2026-12-12/FIBERS.md) shows why S36 does not extend directly. Each candidate in these rows is already the **smallest** source in $S$ for its first landing. How can we still omit both rows?

Two sources with the same image have identical futures after one step. We can settle one of them by proving convergence of the other, even when the other is larger. We need an order in which the replacement comes first.

**Theorem S38 (bounded replacement).** Let $k>0$. Each row below gives a set of indices to omit. For any $k$ in that set, either $F(k)<k$ or there is an index $j$ outside it with $F(j)=F(k)$ and the indicated bound.

| Omitted indices | Bound on $j$ | Example attaining the bound |
|---|---|---|
| $k\equiv4\bmod8$ | $4k+3$ | $F(492)=F(1971)=789$ |
| $4\mid k$ | $24k+19$ | $F(2872)=F(68947)=6135$ |

For the first row, write $27k+20=8u$ with $u$ odd. An [adjacent-run comparison and nine inverse classes](../research_directions/three-halvings-2026-12-12/RANK.md) give a source $y$ in $S$ with the same landing and $8\nmid y$, $y\le4(8u)+21$. The [stronger form](../lean/Collatz/DeleteEight.lean) also guarantees that $4\mid y$ implies $y<8u$.

For the second row write $x=27k+20$. If $16\mid x$, use S36. If $8\mid x$ but $16\nmid x$, use the stronger form above. In either case we can apply strong induction to any smaller replacement still divisible by four. This avoids multiplying the bounds.

The new case is $x=4u$ with $u$ odd and $u\equiv5\bmod27$. Look at the parities starting at $u$. For example, $11$ leads to $(9u+5)/4$. Doubling six times and applying the odd inverse gives $y=96u+53=24x+53$. The paths from $x$ and $y$ meet before an earlier stop is possible. The prefixes $101$ and $1001$ give a descent and a replacement respectively. The last possibility, $1000$, leads to $v=(3u+1)/16\equiv1\bmod81$. Here the block $10$ can repeat. It sends $v-1$ to $3(v-1)/4$, so the block cannot repeat forever above 1. The [exit table](../research_directions/three-halvings-2026-12-12/TWO.md) and [Lean proof](../lean/Collatz/DeleteFour.lean) give descent or a source $y$ with $4\nmid y$ and $y\le24x+53$. On indices this is $24k+19$.

**Why the order matters.** In the second row give an omitted index rank $24k+20$ and every other index rank $k$. Both a descent from an omitted index and its replacement strictly decrease rank. This proves that convergence on the three nonzero classes modulo four suffices. It leaves open which index would be the least failure in numerical order. In fact [an exhaustive inverse calculation](../research_directions/three-halvings-2026-12-12/TWO_SHARP.md) shows that throughout $k=2872+27648m$, $m\ge0$, the image increases and the smallest allowed replacement equals $24k+19$.

**Theorem S39 (compressed landing).** Keep zero and the three nonzero classes modulo four. To compute $N(k)$, follow $F$ while the current index is omitted and its image is smaller. If an omitted index remains, replace it by the least retained source of its image. S38 makes this a bounded search. Put $R(k)=N(F(k))$. Then $R$ takes values in the retained set and

$$
 \exists t\ge0,\ R^t(k)=0
 \quad\Longleftrightarrow\quad
 \exists t\ge0,\ F^t(k)=0 .
$$

Reaching zero takes at most as many iterations of $R$. For example $29\to16\to4\to0$ becomes $29\to0$. The search within a step can cost more. The two maps also agree on the existence of positive cycles.

Here are the two directions of the [Lean argument](../lean/Collatz/Retained.lean). Each original step projects either to equality of the normalized indices or to a step of $R$. A positive period has at least one step that does not decrease, so it projects to a positive period of at most the original length. Conversely, a replacement can leave the original trajectory, but its $F$ successor is on it. Iteration gives $F(R^t(k))=F^j(k)$ for some $j>t$. Thus convergence under $R$ implies convergence under $F$, and the $F$ successor of an $R$-periodic point is $F$-periodic. There is no upper bound on possible cycle lengths from this argument.

### Returning to numerical order

For either row of S37 allow a smaller source to take arbitrarily many steps to reach $z_0$. Even this [larger search](../research_directions/three-halvings-2026-12-12/THREE_COVER.md) covers less than $36.1\%$ and $42.5\%$ of the respective rows for each fixed $r$. To go further, follow the original path beyond $z_0$. Combining an incoming search with a test at **every** shortcut step through 256 leaves less than one in 326,800 of the S37 candidates in relative natural density. The [count](../research_directions/three-halvings-2026-12-12/JOINT.md) uses the Chinese remainder theorem separately for each row. Both still admit arbitrarily long odd runs.

For verification through $K$, the same note gives a computable sublinear list of additional retained starts above $K$ and at most $24K+19$. For $0\le k<10^6$ the list is empty after testing through 155 steps. The remaining 750,000 retained positive inputs still need to be verified.

## From the remaining even indices to one binary class

We still stop at the first positive visit to $20\bmod27$ or to 1. The new congruence concerns the **source index** $k$ of $x=27k+20$. If $k\equiv2\bmod4$, then $x=2u$ with $u$ odd. This was the last even case after S38. Its solution gives a choice of source even for odd $k$.

**Theorem S40 (one class for every nondecreasing step).** For every $k>0$ with $F(k)\ge k$ there is a $j$ with

$$
 j\equiv83\pmod{128},\qquad F(j)=F(k),\qquad
 j\le\begin{cases}144k+115 & k\text{ even},\\
                   192k+147 & k\text{ odd}.\end{cases}
$$

For example, $F(30)=F(4435)=87$. For every $k=142+192m$, $m\ge0$, we have $F(k)=180+243m>k$ and the [least odd source of this image](../research_directions/odd-landing-2026-12-12/ONE_SHARP.md) is $144k+115$. Even with all odd indices available, the bound is sharp. With $4\mid k$, a [different choice of odd source](../research_directions/odd-landing-2026-12-12/EVEN.md) still gives the smaller bound $24k+19$ of S38.

### Why a long run helps

Let $z=L(x)\ge x$. Suppose the original trajectory visits $26\bmod27$ before $z$, and write $n$ for that first visit. Each odd step there stays in 26. The first halving leads to 13 and one more step lands at 20. To compare the two paths we can therefore work backwards from $n$, even if the remaining run is arbitrarily long.

Use the following integer weights $P$ for the residues.

| $P$ | Residues modulo 27 |
|---:|---|
| 27 | 1, 7, 10, 16, 19, 25 |
| 21 | 4, 22 |
| 18 | 2, 5, 11, 14, 23 |
| 14 | 20 |
| 12 | 8, 17 |
| 8 | 26 |

Starting at $x/2$ for even $x$, the quantity $P(v\bmod27)(v+1)$ cannot increase before a stop or first arrival at 26. Check each step on $v=i+54m$ by comparing the constant and the coefficient of $m$. The [Lean proof](../lean/Collatz/OddSource.lean) checks the entire table. At $x/2$ the weight is 27. A direct return without visiting 26 would force $28(z+1)\le27(x+2)$, impossible for $x\ge47$ and $z\ge x$. At 26 we obtain

$$
 16(n+1)\le27(x+2).
$$

While $n\equiv80\bmod81$, replace it by $(2n-1)/3$. This smaller odd predecessor still has residue 26 modulo 27 and reaches the old point in one step. At the resulting $u$, either $u\equiv53\bmod81$ or $u\equiv26\bmod81$. In the first case take $v=u$. In the second, the adjacent-run comparison gives $v=(u-1)/2$ or $v=2u+1$ when $u$ is odd. When $u\equiv2\bmod4$, use $2u+1$. The case $4\mid u$ would give $z=u/4<x$. All choices give $v\equiv53\bmod81$ with the same eventual landing and $v+1\le2(n+1)$.

Now set $y=(128v-1)/3$. The shortcut path from $y$ has prefix $1000000$, reaching $v$ through residues $17,22,11,19,23,25,26$. No earlier visit intervenes. Thus $L(y)=z$, and

$$
 y+43=\frac{128}{3}(v+1)\le144(x+2).
$$

Writing $v=81m+53$ gives $y=27(128m+83)+20$. This proves the even case. For odd $x$, a start with $11$ reaches $n$ with $4(n+1)=9(x+1)$. A start with $100$ reaches 11 modulo 27 and satisfies the same potential bound used after an initial halving. The only other start is $101$, which lands directly at $z=(9x+7)/8$. Use $v=4z\equiv53\bmod81$ there. In each case $y\le192x+149$, yielding the odd bound. See also the [proof from the target](../research_directions/odd-landing-2026-12-12/UNIVERSAL.md).

## An inverse formula and a smaller sufficient set

**Theorem S41 (exact image).** On $j=128m+83$ the map $F$ is a bijection onto $f\not\equiv1\bmod3$. For an output in this range, recover $j$ by a short computation.

1. Set $t=4f+3$. While $3\mid t$, replace $t$ by $2t/3$.
2. If $t\equiv1\bmod3$, halve $t$ once.
3. Return $j=128\lfloor t/3\rfloor+83$.

For example, $f=87$ gives $351\to234\to156\to104$. Thus $m=34$ and $j=4435$. No interval search or evaluation of a second trajectory is needed.

To see why this works, write $3m+2=2^\lambda w$ with $w$ odd. The seven-step prefix from S40 ends at $27(3m+2)-1$. There are $\lambda$ odd steps and then parities $0,b$ for $b\in\{0,1\}$. Hence

$$
 4F(j)+3=3^{\lambda+b}w .
$$

Since $3\nmid w$, step 1 leaves $2^{\lambda+b}w$. Step 2 removes precisely the extra factor $2^b$. Conversely, for $3\mid 4f+3$ the two adjacent exponents offer exactly one choice giving residue 2 modulo 3. Otherwise the only allowed exponent is zero and we need $f\equiv2\bmod3$. The last parity is forced by $4f+3\equiv3\bmod4$. See the [formal inverse](../lean/Collatz/ClassImage.lean).

**Theorem S42 (retaining only needed images).** Write

$$
 D=\{f:\exists k>0,\ k\le f=F(k)\},\qquad
 H=\{j:j\equiv83\bmod128,\ F(j)\in D\}.
$$

Convergence under $F$ on $H$ is equivalent to Collatz. The set $H$ consists of 111 disjoint arithmetic progressions of total natural density

$$
 \frac{131231}{47775744}=0.00274681227\ldots
$$

among the indices. By S40 and S41 there is exactly one representative in $H$ for each target in $D$. Give a retained index rank $j$, and an omitted positive index rank $192j+148$. Either a descent or its representative decreases rank. The [Lean implementation](../lean/Collatz/SingleClass.lean) verifies sufficiency and the unique choice for each target. The count has an ordinary proof. The [earlier predecessor test](../research_directions/index-restrictions-2026-12-12/MINIMUM.md) gives 134 ternary classes for $D$. The [exact calculation](../research_directions/odd-landing-2026-12-12/TIGHTER.md) pulls those classes back through the formula in S41 and proves that the least period of $H$ is $429981696$.

For a finite cutoff $K$ the replacements may exceed $K$. Testing for a smaller source at every shortcut step gives a [sublinear list of extra starts](../research_directions/odd-landing-2026-12-12/WINDOW.md). Among the first million indices 2,747 belong to $H$. By 252 steps the extra list is empty. Convergence on the retained starts remains a separate obligation.

### Running the compressed map

Use the normalization of S39 with any of the three choices of positive indices. Keep all odd indices, keep $83\bmod128$, or keep $H$. Use S41 at omitted nondecreasing inputs. In each case the resulting map preserves convergence from each input and existence of positive cycles. It may replace an original visit by an off-orbit source of the same successor. The restrictions describe an induction order. They do not force a cycle to visit $H$.

For the middle choice, encode $128m+83$ by $m+1$ and keep zero as zero. The resulting map `SingleClass.G` is defined on the natural numbers. For instance the compressed steps $339\to1107\to1875$ become $3\to9\to15$. The [examples](../lean/CheckOdd.lean) give executable tests and the axiom audit.

There is also an [odd source for every target](../research_directions/odd-landing-2026-12-12/ODD.md), even for outputs $1\bmod3$. A [formal right inverse](../lean/Collatz/OddSection.lean) takes at most 25 shortcut steps and four odd steps back to the target. Both budgets are optimal. Other choices give the [optimal size in terms of the target](../research_directions/odd-landing-2026-12-12/SHARP_ODD.md) or [many predecessors at prescribed scales](../research_directions/odd-landing-2026-12-12/SPARSE.md). In particular, arbitrarily sparse odd selections are possible when we allow arbitrarily large sources.

## Why shifting the index helps for one run

**Proposition S43 (an exact growing branch).** For $q>0$ write $A(q)=8q-1$ and $B(q)=1536q-45$. For either compression of S40–S42, with step $R$ on the original index coordinates,

$$
F(A(q))=F(B(q))=9q-1,\qquad R(B(8q))=B(9q).
$$

The path from $27A(q)+20$ has parities $101$. The inverse in S41 gives $B(q)$ as the retained representative. Since $F(B(8q))=A(9q)$, normalization replaces this omitted growing source by $B(9q)$.

Write $j+45=2^a3^b w$ with $\gcd(w,6)=1$. The identity $8(R(j)+45)=9(j+45)$ changes the coordinates to $(a-3,b+2,w)$. The sum $a+b$ drops even as the index grows. This is where the [coordinate idea of Williams](../research_directions/related-work-notes-2026-12-12/04-williams.md) helps. The shift comes from this particular branch.

One can skip exactly $r$ such steps from $B(8^r u)$ when $8\nmid u$. At a switch the sum can increase. For example both compressions take $339$ to $1107$, raising the sum from 8 to 9. The [Lean construction](../lean/Collatz/Replay.lean) gives a stronger warning. Specify any finite sequence of choices between growth by a factor in $(2,3)$ and one in $(7,8)$. There are arbitrarily large retained starts realizing it with the same shifted valuations 7 and 1 throughout. The starting integer depends on the word.

## A different clock at $9n-1$

Start at $v=9n-1$ and add one to a running balance for each odd shortcut input, subtracting one for each even input. Compare the first positive-time visit to $8\bmod9$ with the first balance of $+1$. Stop either search early at 1 and return index zero.

**Theorem S44 (record clock).** Both searches terminate. On positive indices they have the same two growing rules, $3n/2$ for even $n$ and $(9n+1)/8$ for $n\equiv7\bmod8$. For all other positive sources the first return satisfies $7(m+1)\le6(n+1)$ and the record satisfies $7m\le6n$, with $m$ the output. Convergence of all indices to zero for either map is equivalent to Collatz.

For the record, any prefix with nonpositive balance and $e$ even steps, avoiding 1, multiplies $v+1$ by at most $(9/10)^e$. An odd step multiplies by $3/2$ and an even step avoiding 1 gives at most $3/5$. Such a prefix has length at most $2e$, proving termination. A record after the first step ends in two odd inputs, which return to residue 8. From an arbitrary start avoiding 1, two consecutive records force some adjacent odd inputs, giving entry to the section. See [the proofs of the bounds](../research_directions/shifted-runs-2026-12-12/CLOCKS.md) and [the exact decomposition](../research_directions/shifted-runs-2026-12-12/RECORD.md).

At $n=21$, follow $188,94,47,71,107,161$. The first return ends at 71 with index 8. The record ends at 161 with index 18. Its smallest source is 12, the index at 107. The [canonical projection](../lean/Collatz/InducedBound.lean) satisfies $7C(n)\le4n$ whenever it strictly decreases, with equality here. A nontrivial shortcut cycle of least period $p$ with $q$ odd inputs has [least record period](../lean/Collatz/RecordPeriod.lean) $2q-p$.

[Report §79](../research_report/sections/shifted_sampling.tex) records three further results with ordinary proofs.

* On hypothetical cycles of increasing least shortcut period $N$, the number $J$ of visits to $20\bmod27$ satisfies $J/\log N\to\infty$.
* For a fixed positive start the largest fixed number of odd runs can contain at most $1-1/\log_2 3+o(1)$ of the odd inputs in a growing window. Growth can still be spread among many short runs.
* For fixed $A>0$, $K>1+A\log_2 3$, $L=\lfloor\log_2 x\rfloor$ and sufficiently large positive integer $x$, at most $AL$ distinct length-$L$ factors in the first $\lfloor KL\rfloor$ parity bits force a drop below $x$ within that window. The [threshold](../research_directions/shifted-runs-2026-12-12/WINDOW.md) is ineffective. The test needs the actual word beyond bit $L$.

## How to check an absolute interval

For this question induct on **all positive integers**. A smaller source can lie anywhere. A larger representative such as 4,435 for index 30 in S40 cannot be discharged by this induction alone.

**Lemma S45 (two clocks on a whole progression).** Suppose $0<p<x$, $T^k(x)=T^t(p)$ and the first path has $d\ge0$ more odd inputs than the second. If $2^t3^d\le2^k$, every $x+2^k m$ with $m\ge0$ meets the trajectory of the strictly smaller $p+2^t3^d m$.

Each endpoint moves by the same multiple of $m$, since each odd input contributes a factor of three after the input powers of two cancel. The inequality compares the two source strides. The [formal example](../lean/Collatz/PrefixLift.lean) gives

$$
T^{22}(22687+4194304m)=T^{14}(21535+3981312m).
$$

At $m=0$ the endpoint is 77,618. The difference in odd counts is five. This closes four classes modulo $2^{24}$ in a single argument. In the [complete mask comparison](../research_directions/certified-prefix-2026-12-12/BARINA.md), the standard mask retains 234,156 of the $2^{24}$ classes. The separate GPU mask retains 173,181. The inverse search using S45 leaves a subset of 172,868, eliminating 313 more. C++ and Python produced those counts. Lean proves S45 and the example.

**Theorem S46 (initial interval).** Every positive start through $2^{22}=4,194,304$ reaches 1 under the shortcut and ordinary Collatz maps.

The [Lean proof](../lean/Collatz/PrefixMerge.lean) uses a cheaper special case. If $x+1=2^a u$ with $a>0$, $u$ odd and $3^a u\equiv1\bmod4$, the first odd run ends with at least two halvings. By Hercher's adjacent-run rule from §3.10 and the discussion after S27,

$$
T^{a+2}(x)=T^{a+1}((x-1)/2)=T^{a+2}(x-1).
$$

One entire progression is settled by the previous integer. The remaining tree tests whole classes for descent. At a singleton the checker uses a smaller preimage or continues until the first drop, rejecting the check if the budget runs out. [Report §80](../research_report/sections/prefix_verification.tex) gives the induction and a separate lower bound. Even with the stronger 24-bit mask, initial mod-9 exclusions and the specified later-stage mergers, at least $1{,}689{,}937{,}342{,}306{,}752$ starts remain after 64 steps through $2^{64}$. One shared computation can still handle many survivors.

## How much can a terminating path imitate?

**Theorem S47 (terminating growth words, Lean).** Write down any finite string of zeros and ones. Interpret zero as a factor strictly between two and three and one as a factor strictly between seven and eight. There are arbitrarily large indices in $H$ realizing the string simultaneously under $F$, both compressions and both accelerations, from which all five maps reach zero. We can fix a total odd count and choose every sufficiently late exact first arrival time at 1 for the underlying shortcut trajectory.

The older construction picked a start. The [strengthened proof](../lean/Collatz/Replay.lean) keeps a whole progression of them. For $\ell$ choices the physical stride is $2^{24(\ell+1)}3^5$. After the fixed binary prefix, the current state varies as $z+3^D m$. To finish at 1 in exactly $t$ more steps with one odd input, solve

$$
3(z+3^D m)+2^w=2^t .
$$

The odd input comes after $w$ halvings. Changing **where** that input occurs can fix all the missing ternary digits, since 2 generates the units modulo $3^{D+1}$. Choose $w<2\cdot3^D$. For large $t$ the path stays strictly above 1 until the end. See [`Ternary.prescribed`](../lean/Collatz/Ternary.lean) and [`Replay.terminating`](../lean/Collatz/Replay.lean). The start changes with $t$. For arbitrary progressions and odd counts see D20.

## When the least predecessor stops iterating

Return to S44 and the **record** map $P$ at $9n-1$. Each odd input earns one unit of balance and each even input spends one. The $k$-th record is the first time the balance reaches $k$, unless the orbit first reaches 1. Write $I(m)$ for the least positive predecessor of a positive output, zero if absent, and $I(0)=0$.

**Theorem S48 (two records, Lean).** A positive $m$ is in the image of $P^2$ exactly when $I^2(m)>0$. Then $I^2(m)$ is its least two-step predecessor. For $D=I^2P^2$ and $V=DP$, termination of $V$ on the fixed points of $D$ suffices for Collatz. On those points every nonincrease under $V$ satisfies $27V(n)\le23n$, sharp at $27\to23$.

The reason is a visit to the section at balance $-1$ inside a nonempty balanced prefix. It supplies the preceding canonical word on the same path. See [the argument](../research_directions/shifted-runs-2026-12-12/DOUBLE.md) and [the Lean declarations](../lean/Collatz/Double.lean). Now try one more step. We have $P^3(59)=36$, yet

$$
 I(36)=24,\qquad I(24)=16,\qquad I(16)=0.
$$

**Proposition S49 (three records).** For $k=1,2,3$ the positive image and the set $K_k$ of its least $k$-step sources have the following natural densities.

| $k$ | Outputs of $P^k$ | Least sources $K_k$ |
|---:|---:|---:|
| 1 | $1/2$ | $2/3$ |
| 2 | $1/4$ | $4/9$ |
| 3 | $3/19$ | $32/101$ |

Why does the last row change? Two possible inverse paths can survive together. Their normalized values are consecutive integers. A single ternary digit moves both, so the [five-state count](../research_directions/shifted-runs-2026-12-12/TRIPLE.md) keeps them together. The row follows by solving five linear equations. Lean verifies the counterexample to the third canonical inverse. The count is a written proof.

## One bound for every record depth

**Theorem S50 (earlier bounded deficit, sharpened in S52).** If $n$ is the least source of a positive $k$-th record, no prefix through that record has more than **17 extra even inputs**. Both densities in the table are computable for every $k$, and

$$
 d(K_k)\le e^{-k/10}+(27/32)^k .
$$

The change of coordinates is useful here. Remove the last two canonical words and read backwards. If $b$ is the balance of the part read and $x$ is the current physical value, keep $Y=2^b x$. A whole block of inverse halvings followed by an inverse odd step has the simple form

$$
 Y\longmapsto(4Y-2^c)/3,\qquad 0\le c\le b+1 .
$$

When $b=k-2+16$, the available exponents cover a full period of 2 modulo 27. One more block suffices to return to a valid start. Two more blocks would cost more, because each multiplies $Y$ by at least $6/5$ and less than $4/3$. [Lean checks this arithmetic](../lean/Collatz/Strip.lean). [The written proof](../research_directions/shifted-runs-2026-12-12/STRIP.md) also explains the density bound. Fast records are rare among binary strings. Slow ones end low enough that distinct least sources run out of possible outputs.

A least nonterminating source would belong to all $K_k$. The density estimate alone cannot eliminate that one source. A test for the absence of any predecessor at a given target may also run forever. The [formalization inventory](../lean/README.md#sequences-and-record-predecessors) lists what is checked.

## A smaller rival while every record grows

Run the record map on these two rows of **indices**.

| Source | First record | Second | Third |
|---:|---:|---:|---:|
| 52 | 78 | 117 | 99 |
| 39 | 44 | 66 | 99 |

The top row stays above its start. Yet to prove convergence for 52
it would suffice to know it for 39. On physical shortcut values the
paths start at 467 and 350. The words $1100$ and $01$ take them
both to 263 at balance zero. The next three odd steps reach 890,
which is $9\cdot99-1$. The two paths have spent different amounts
of time. Requiring synchronized shortcut times would miss this pair.

**Theorem S51 (competition).** Let $K_k$ consist of the least
positive sources of positive $k$th outputs of $P$. The sets decrease,
and Collatz is equivalent to

$$
 \bigcap_{k\ge1}K_k=\varnothing .
$$

Every positive multiple of $2^k$ survives depth $k$. For every
$k\ge0$ a whole progression of difference $2^{3k+5}$ survives
depth $k$ and loses at the next positive record to a smaller rival.

If a source loses once, it keeps losing because the two continuations
agree. A least nonterminating source could never lose. This proves
the criterion using S44. [Lean checks the equivalence and the
example](../lean/Collatz/Competition.lean), along with the
[whole progression](../lean/Collatz/PositiveCompetition.lean).

**Theorem S52 (a sharp replacement for 17).** A source in $K_k$
can have at most **one** extra even input at any time through its
$k$th record. After an even input has occurred, every current value
$y$ at balance $b$ satisfies $v_3(y+1)\le b+1$.

Suppose balance reaches $-2$. Its next return to zero ends in
two ones. These restore the section $8\bmod9$. Each balanced pair
shrinks the shifted value, so restarting there gives a smaller
source at the same record depth. The first step of $7\mapsto8$
shows why we must allow $-1$. In the valuation test the possible
replacement is even simpler. A sufficiently large power of three
would allow us to reach the same state using only ones when
$b\ge0$. See [the proof](../research_directions/inverse-competition-2026-12-13/ONE.md), including $b=-1$,
and the [Lean strip](../lean/Collatz/StripOne.lean) and
[valuation lemma](../lean/Collatz/ValuationGate.lean).

For a least shortcut failure $4n-1$ the first two steps take it
to $9n-1$. [Lean checks](../lean/Collatz/Deficit.lean) that the
first record from there is $1$ or $011$. For every depth we need
both $n\in K_k$ and $P^k(n)\ge4n/9$. Section 6.22 explains why
keeping the second requirement matters.

## How much can a least source imitate?

**Theorem S53 (every interior word).** Every prescribed $m$-bit
shortcut pattern with $m\ge1$ fits inside a first-record path of
length $7m+5$ from an entire progression of least sources. Every
later state on this segment exceeds its start. No smaller positive
integer can meet any of these states at matching balance.

For a pattern $U$, take

$$
 1^{3(m+1)}\,0\,1^{2m}\,U\,1^{m+1}.
$$

The initial ones give room for the later contractions. The less
obvious part is why a rival cannot take a shorter route. In the
shifted value $X=x+1$ the two rules are $3X/2$ and $(X+1)/2$.
For a tail $W$ after $A$ initial ones, let $D_W$ be the numerator
obtained by applying its rules formally from $X=0$ over denominator
$2^{|W|}$. When $W$ begins with zero and has at most $A/3$ zeros,
a smaller rival at equal balance exists exactly when a tail of
the same length with fewer zeros has the same numerator. In this
construction the first zero alone would give any such rival too
large a numerator. The [full proof](../research_directions/inverse-competition-2026-12-13/PADDING.md) uses a
[Lean lemma about signed inverse steps](../lean/Collatz/Shadow.lean).

A fixed forbidden substring anywhere in the path cannot explain
eventual loss. The construction changes the start with the word.
The question still open is what happens long after the initial
bits of **one specified source** have been read.

**Proposition S54 (shorter paths).** Suppose a source survives
every depth. Consider any prefix with distinct shortcut inputs all
at least $2^{71}$. No path from the section can reach its endpoint
at the same balance with fewer odd steps.

Indeed the longer path would have to start more than $6/5$ as
high. Either path might have overshot the meeting balance.
Continue until the first record above both earlier maxima to see
why that smaller start is impossible. [The written proof](../research_directions/inverse-competition-2026-12-13/CORRECTION.md)
bounds the cumulative logarithmic correction by $1/10$, using an
exact rational computation. Applying the height hypothesis to an
unknown nonconverging trajectory uses Bařina's external verification.
The estimate permits a single traversal of a cycle. Repeated laps
can accumulate further correction.

## How long must a single source defend its record?

The temptation after S54 is to ask whether one source wins
forever. We can ask a finite question at each input. Use ordinary
shortcut steps from $9n-1$, with balance equal to odd inputs minus
even inputs. A path is **optimal** if no path from another positive
section index, or from the same index at a different time, reaches
its endpoint with equal balance and a better pair

$$
 (\text{number of steps},\ \text{starting index}).
$$

Compare the number of steps first. A shorter path wins even from
a higher index. Either path may have crossed the final balance
earlier. For endpoint $z$ and elapsed time $t$ we need only consider
starts at most $2^t z$. Alternatively go backwards from $z$ for at
most $t$ steps, keeping the valid branches. This is finite, though
it can be expensive.

**Theorem S55 (a sufficient horizon, Lean).** Write
$\ell(n)=1+\lfloor\log_2 n\rfloor$. Suppose that for **each**
positive $n$ the path from $9n-1$ reaches 1 or loses optimality
by time $2^{22}\ell(n)$. Then Collatz holds.

The universal premise is open. The measured length is that of
the index $n$, and the clock counts individual shortcut steps.
For example, at $n=52$ the path $467,701,1052,526,263$ ends
at balance zero. Index 39 gives $350,175,263$ at balance zero
in just two steps. Once the first path loses, appending any
common continuation preserves its loss. Thus every prefix of
a winning path also wins.

**Why this handles a cycle.** Assume a failure from $X=9n-1$.
Take its first visit to a very high balance $k$. Choose the best
path there at that balance, starting at $Y=9m-1$ and taking $u$
steps. This path also fails and $u\ge k$. Suppose all failures
stay at least $N$. Each excess odd step of the original is paired
with an excess even step, costing a factor at most $(3+1/N)/4$.
The remaining odd steps give

$$
 Y\le X(1+1/(3N))^u,\qquad
 \ell(m)\le\lfloor u/N\rfloor+1+\ell(X).
$$

The second estimate follows by grouping $N$ factors at a time.
Eventually $u\ge(N-1)\ell(m)$. The winning path therefore defeats
the proposed test at **its own** index $m$. The winners may change
as $k$ increases. Repeated laps cause no problem. Take $N=2^{22}+1$
from the verified interval.

[Horizon.lean](../lean/Collatz/Horizon.lean) proves the implication
as `Collatz.Optimum.criterion22`. The [cycle refinement](../research_directions/optimal-prefixes-2026-12-13/CYCLE.md)
uses Bařina's external verification for a longer allowed horizon.
It also treats an alternative rule allowing a longer rival from
a smaller start. Neither result bounds convergence times or
cycle lengths.

## What happens after the input bits run out?

**Theorem S56 (sparse starts).** Infinitely many powers of two
$n$ remain optimal for more than $4\ell(n)/3$ steps, by a margin
growing at least logarithmically in $\ell(n)$. In a separate
family $n=5\cdot2^A$, any prescribed binary word can occur
strictly after the first $\ell(n)$ steps while optimality persists.
Both results hold even if the time and the starting value are
required to be separately minimal among all positive visitors
at equal balance. The path stays above its start after time zero.

Here is the selection trick. Index $2^A$ starts with $A$ odd
inputs, reaching $9\cdot3^A-1$. Follow its next $t$ steps and
count their zeros $d$. Provided $A\ge3d$, try each exponent from
$A-d+1$ to $A$ and keep the first that matches **both** the
endpoint and the total odd count after its own initial run and
$t$ more steps. At $A=30,t=10$ this gives exponent 27. We get
37 protected steps with only 28 input bits.

Why does changing the exponent help? Those two equalities leave
the tail numerator of S53 unchanged. Choosing the earliest match
gives the fewest tail zeros at that numerator. S53 now excludes
a smaller source. A faster path even from a higher start would
overshoot the endpoint by the multiplier estimate in
[the construction](../research_directions/optimal-prefixes-2026-12-13/BEYOND.md).
The selection changes balance when it changes the exponent.
The comparison selects a new example. It does not defeat the original one at equal balance.

For a prescribed $m$-bit word $U$, instead choose the tail
$0\,1^{2m+1}U1^{m+1}$. Adjust the exponent of $5\cdot2^A$ so
that $45\cdot3^A-1$ starts this tail. The initial 011 makes
the required power of three congruent to 3 modulo 8, precisely
the residue that odd powers can lift to arbitrary binary precision.
[PowerLift.lean](../lean/Collatz/PowerLift.lean) checks this lifting
step. The full theorem uses written arguments. S56 rules out
a short universal deadline at the factor $4/3$ and also any
position-independent forbidden factor after the input bits.

## A negative orbit inside a pair of positive paths

Cancel any common final letters of two paths meeting at equal
balance. If the final digits now differ, the two inputs there
satisfy $u=3v+1$. A shared digit immediately before them must
be zero, since two odd steps would have put both at 2 modulo 3.

**Theorem S57 (signed parametrization).** Suppose the two
remaining tails are $U00,U01$, with $U$ of length $L$ and
containing $h$ ones. Their possible positive starts are exactly

$$
 A=3\cdot2^Ld-a,\qquad B=2^Ld-a,\qquad 3^hd\equiv3\pmod4,
$$

where $d,a$ are positive integers and the signed shortcut from
$-a$ follows $U$ to $-1$.

The signed starting value is $(3B-A)/2$. The common affine
map preserves this combination because its coefficients add to one.
Immediately before the last two steps the combination equals
$-1$. [Premerge.lean](../lean/Collatz/Premerge.lean) checks both
directions in `Collatz.Premerge.classification`. In the example
of 52 and 39 the tails begin at $1052$ and $350$, so $a=1$,
$d=351$ and $U$ is empty.

**Proposition S58 (a late merger needs edits).** Let two positive
starts at most $X$ meet at a nonperiodic value with distinct final
bits. Write $D$ for the edit distance of their parity words, charging
one per insertion, deletion or substitution. With $\kappa=\log_2 3$
their longer duration is at most

$$
 (1+\log_2(X+1))\,\frac{\kappa^D-1}{\kappa-1}.
$$

Each matching run of length $r$ needs a difference of states
divisible by $2^r$. The states cannot coincide earlier. Unequal
remaining times would make the endpoint periodic, and equal
remaining times would force equal final bits. At maximum clock
$p$ the two states are below $(X+1)(3/2)^p$. The next edit
therefore leaves the clock at most $\kappa p+1+\log_2(X+1)$.
Iterate this inequality from zero.

A different count ignores the leading length excess and compares
the remaining letters from the right. Assume a shorter section
rival and the floor $4n-1\ge16384$ throughout the original path.
With exactly one mismatch, the [classification and finite proof](../research_directions/optimal-prefixes-2026-12-13/EDIT.md)
leave four possible pairs $R,j$ for the two words
$R\,0^j1^u00$ and $0^j1^u01$.

| $R$ | $j$ | Example indices $n,m$ with $u=4$ |
|---|---:|---:|
| 11 | 0 | 4160, 3120 |
| 0111 | 0 | 4295, 2416 |
| 110011 | 0 | 7092, 2992 |
| 11101010 | 1 | 15496, 4903 |

The third row already loses on its first four letters, 1100,
by the first row with $u=0$. Three tests suffice for existence.
The finite proof uses [an exact checker](../research_directions/optimal-prefixes-2026-12-13/check_edit.py).
The existence of a rival with any number of differences remains open.

## Marking the steps that might need a tree rank

Write $h_j$ for the number of odd inputs among the first $j$
shortcut steps from $x$. Start at score zero and add two at an
odd input, subtract three at an even one. Mark $x>32$ if the score
stays strictly positive at every step through $\lfloor\log_2 x\rfloor$.
The three-letter test accepts 110 and rejects 101, although they
have the same counts.

**Theorem S59 (time between marks).** Suppose the first $t$
inputs from $x$ exceed 32. If $V$ of them are marked, then

$$
 t\le b(x)+33V,\qquad b(x)=\lfloor\log_2(x^{32})\rfloor .
$$

At an unmarked input above 32 there is a prefix of length
$j\le\lfloor\log_2 x\rfloor$ with $5h_j\le3j$. As long as the
inputs exceed 32, every odd multiplier is at most $97/64$.
Together the steps give $2^j(T^jx)^{32}\le x^{32}$, so the budget
$b$ pays for the whole prefix. If the clock ends earlier, its
remaining length is already covered by $b(x)$. At a mark we spend
one step and the budget can rise by at most 32. See the
[proof in Lean](../lean/Collatz/Excursion.lean).

Thus a positive input reaches a mark or the base $[1,32]$ within
$b(x)$ steps. From a mark take one step, then perform the same
bounded search. Call the result $J(x)$. For example,

$$
 63\longrightarrow95\longrightarrow91\longrightarrow103 .
$$

This is a separate clock from the landing map and the record map.
[Lean checks](../lean/Collatz/ExcursionReturn.lean) that a well-founded
decrease on all mark-to-mark jumps suffices. Given positive ordinal
labels on marks and zero on the base, let $z$ be the next mark
or base point including the current input, and let $d$ be its
distance. Then $\omega\cdot\alpha(z)+d$ decreases on every step
before the base. A jump may reset the finite part.

**A test for a tree encoding.** In binary the first jump inserts
a zero, taking 111111 to 1011111. For every $m\ge6$ the same
immediate jump takes $1^m$ to $10\,1^{m-1}$. Both points are
marked. A rank that can only increase or stay equal on digit
insertion fails this test. A useful tree construction would have
to let arithmetic reorganize the tree. [The full note](../research_directions/optimal-prefixes-2026-12-13/HYDRA.md)
explains why the order of siblings also matters.

## What would force unbounded ordinal degree?

A single terminating run has a finite countdown. If all runs
terminate, one can compute a rank simply by running to 1.
To ask a noncircular question we choose **primitive recursive**
(PR) rank computations. These allow composition, iteration for
a specified number of steps and bounded search. This is one
precise choice of permitted computations.

**Theorem S60 (fixed tuples and missed decreases).** A PR
bound on all shortcut stopping times is equivalent to a PR rank
below $\omega^k$ for some fixed $k$ on the marked returns. In
that case a PR natural-valued rank already suffices. The time
bound still follows if a PR $k$-tuple is allowed to fail to
decrease on at most $r(y)$ mark-to-mark transitions from each
initial mark $y$, with $r$ primitive recursive.

A rank below $\omega^k$ has $k$ natural coefficients. Compare them
from highest to lowest. For example, a pair $(a,b)$ represents
$\omega a+b$. If it decreases at every jump, then within $b+1$
jumps the first coordinate must drop or the run must end. Read
the new second coordinate and repeat. At most $a+1$ such blocks
are needed, even if the second coordinate can reset very high.
The same argument works by induction on any **fixed** dimension.
Iterate the resulting deadline $r(y)+1$ times. A path continuing
through all those blocks would miss at least one decrease per
block. Convert the deadline back to shortcut time by S59.
Conversely bounded search gives the exact remaining time once
a PR time bound is available.

**Theorem S61 (widely separated states).** Fix any nondecreasing
PR functions $G,L$. One can select a PR decidable set $S$ of marks
such that

$$
 y<z\text{ in }S\implies z>G(y),\qquad
 y\in S\implies T^j y>y\quad(1\le j\le y+L(y)).
$$

**Assuming no nontrivial cycles**, a PR bound on the missed
decreases of one fixed PR tuple just on paths starting in $S$
would give a global PR time bound. The comparisons include later
marks outside $S$.

For example set $G(y)=L(y)=2^y$. Assign to each input $x$ its
own band $(B,2B]$ above $x$, with successive bands as far apart
as required. If the trajectory reaches a sufficiently high value,
take the minimum after the last visit at or below $B$ before that
rise. It is at most $2B$ and has a long excursion ahead, since
no step more than doubles. A bounded search selects one such
witness per band. If it finds none, either the original path has
finished within the bound or a state repeats. This is where the
cycle hypothesis enters. The search is intentionally enormous.

Suppose now that all starts terminate but no fixed PR tuple
works. Write a proposed decreasing ordinal as $\omega^k Q+R$
with $R<\omega^k$ and PR low coefficients. Whenever $R$ fails
to decrease, $Q$ must strictly drop. For each fixed $k$ and
every proposed PR budget $r$, infinitely many $y$ in the selected
set would need **more than $r(y)$ changes in the high part**.
Finitely many exceptions could be absorbed by a constant.
This conditional conclusion does not establish that any such
starts exist.

**Theorem S62 (a test on original sources).** Choose a PR horizon
$D(n)$. Retain $n$ if no smaller positive start reaches any of its
states through time $D(n)$ within that same time allowance on the
other path. A PR time bound on the retained starts implies a
global PR time bound, with no cycle hypothesis.

Indeed either a start is retained or it meets a smaller start
within the budget. In the latter case add the budget to the time
already sufficient for smaller starts, allowing one extra step
if the meeting is on the cycle of 1. Sum the bounds by primitive
recursion. The [first overrun proof](../lean/Collatz/FirstOverrun.lean)
also excludes late visitors. This test concerns starting points.
Each selected state in S61 already has a smaller visitor in its
own history. The [extended argument](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md)
and [Lean inventory](../lean/README.md#finite-tuples-and-sparse-tests)
distinguish these reductions.

## Reading and continuation map

The sources below are the most direct entry points for continuing this chapter's work. Each separates ordinary proofs from finite validation and records the hypotheses that must survive reuse.

- [Global bridge](../research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md): primary theorem scope, strong induction, and the genuine two-arm family.
- [Dyadic lifts and one-run family](../research_directions/sufficient-set-mergers-2026-12-08/arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md): canonical normalization, exact $1/6$ density, and source/endpoint distinctions.
- [Expanding return cylinders](../research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md): every repeated cylinder, its 63 exits, five additional classes, and the bounded coverage experiments.
- [Residual inverse family](../research_directions/sufficient-set-residuals-2026-12-08/arithmetic/RESIDUAL_INVERSE_FAMILY.md) and [post-exit returns](../research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md): the depth barrier, the length-19 prefix family, growing even-run refinements, and the common no-descent prefix.
- [Recursive prefix families](../research_directions/recursive-sufficient-set-2026-12-08/arithmetic/RECURSIVE_PREFIX_FAMILIES.md) and [exact source coverage](../research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md): all eligible EE-seeded families, their fixed-source collapse, the excluded seventeenth annulus, and the finite-base obstruction.
- [Generalized certificates](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md): the complete fixed-word compiler and normalized source coordinates.
- [Inverse-language literature](../research_directions/sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md): Stérin's exact fixed-budget language, the odd-budget barrier, and source-preserving graph requirements.
- [December 9 assessment](../research_directions/strategy-assessment-2026-12-09/POST_REPORT.md): uniform-center criteria, refined anchors, bounded nonfindings, and precise continuation conditions.

For external background on finite parity coding and its $2$-adic interpretation, see [Bernstein–Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf) and [Laarhoven–de Weger, *The Collatz conjecture and De Bruijn graphs*](https://arxiv.org/pdf/1209.3495). For proof-producing complete-cover and rewriting methods, see [Applegate–Lagarias](https://arxiv.org/pdf/math/0103054) and [Yolcu–Aaronson–Heule](https://arxiv.org/pdf/2105.14697v3). Those methods motivate possible resolvers; none supplies the missing order-sensitive cover for the current annulus without an additional argument.

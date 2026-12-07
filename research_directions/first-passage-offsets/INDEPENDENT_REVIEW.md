# Independent mathematical review

Reviewed drafts:

- `CONDITIONAL_OBSTRUCTIONS.md`
- `UNIFORM_RENEWAL_PROOF.md`

The review checks the written deductions, not an independent proof of Tao's imported deterministic triangle lemma. No conclusion here transfers an ensemble estimate to an actual residual input.

## A. Conditioned-offset obstructions: passed

### A.1 Support / total-variation bound

The convolution with the uniform law on `3^k Z/3^m Z` assigns at most `3^(k-m)` to each point, because each fiber receives its total original mass divided by its cardinality. Testing on the original support gives

    TV(P, P*U) >= 1 - |supp P|/3^(m-k)
                >= 1 - binom(s-1,m-1)/3^(m-k).

This is correct for the supremum-event convention of TV. It needs no injectivity of the offset map.

For m=5q, s=8q, k=floor(q/10), the binomial bound and the displayed exact comparisons give an exponentially vanishing upper bound on the support ratio. In particular the TV distance tends to one even though `8/5 > log_2 3`. This does not contradict primitive Fourier decay: many frequencies and lower-conductor marginals must also be controlled to obtain total variation.

### A.2 Factorial moments

Differentiating `(1-zx)^(-k)(1-x)^(-(m-k))` l times in z and taking its x^t coefficient gives

    (k)^(rising l) * binom(t+m-1, t-l).

Dividing by the weak-composition count yields exactly

    E(R_k)_(falling l) = (t)_(falling l)*(k)^(rising l)/(m)^(rising l).

The k=0, k=m and l>t endpoints are covered with the stated factorial conventions. Expanding `2^R` in binomial coefficients and using `(t-i)/(m+i) <= t/m` is valid term by term until the falling factorial vanishes. The infinite negative-binomial series consequently gives `E 2^(R_k) <= (1-t/m)^(-k)`.

### A.3 Fourier normalization and the finite lower bound

At frequency `xi=2^s mod3^m`, the modular inverse of 2^s cancels exactly, so the character equals `exp(2 pi i B_m/3^m)`. This is an exact modular identity, not an unjustified comparison of real and 3-adic limits.

The lower endpoint `z_m=1-(2/3)^m` and expectation bound

    E(Z_m-z_m) <= (1/3)*sum_(k>=0)[(40/57)^k-(2/3)^k] = 2/17

are correct. All summands are nonnegative. Rotating by the phase of z_m and applying `|exp(iu)-1|<=|u|` gives the claimed uniform lower bound `1-4*pi/17`. The general delta formula and positivity condition are also correct.

The checker uses exact rational arithmetic for the logical controls; its floating-point Fourier values are explicitly illustrative. No proof conclusion depends on those numerical averages.

## B. Uniform tilted damping: passed after notation clarification

### B.1 Required notation clarification

The signed phase theta must use the modular inverse `2^(1-l) mod3^n` before division by 3^n and taking a real signed fractional part. An ordinary real dyadic number in that display would be a different phase. The character on `Z[1/2]` must likewise be defined through the ring homomorphism to `Z/3^n Z`. This was sent to the draft author, repaired, and the corrected displays were reread. The explicit lattice projection requested in B.5 was also added and checked.

### B.2 Marked renewal potential and local estimates

The identity

    U_mu(j,l)=p_mu P(B_1+...+B_(j-1)=l-3)

is exact for j>=1: each pair position is a renewal location if and only if that pair is marked, regardless of how many earlier marks occurred. The atom at (0,0) is separate. This correctly replaces the two-dimensional local-limit input.

The negative-binomial rate function in the draft has derivative zero at its mean and second derivative `1/[x(x-1)]`. Compactness of mu in a closed interval inside `(1,infinity)` gives uniform central quadratic and outer linear rate bounds. The proposed Gaussian-plus-exponential local estimate follows from these bounds and Stirling's prefactor. Conversion from j to l in the prefactor is valid in the central region and absorbed by the exponential outside it.

The first-passage convolution with U is exact because vertical renewal increments are strictly positive. The preceding point is below the threshold, and the next increment crosses it; this can happen at only one renewal index. Exponential convolution preserves the displayed local bound after reducing its constants.

### B.3 White exit probability

The first-passage upper bound plus total mass one puts a fixed positive mass in a bounded-overshoot, square-root-horizontal-window region. The horizontal margin to the original triangle's top right endpoint is

    h*(1/alpha-1/d_mu) - O(sqrt(1+h)).

Its negative part is uniformly bounded because `d_mu>alpha` has a fixed positive margin. Hence the selected exit is within a bounded distance of the old triangle. Choosing epsilon to make both triangle separation and right-boundary clearance greater than this bound proves a uniform white-exit probability. This is valid for small h as well, by increasing the fixed distance constant.

### B.4 Stopped-crossing estimate (16)

The survival indicator `1_(r>=R)` is essential and is retained. At each triangle entry, the conditional expectation of `exp(-Z_i)` at the top exit is at most `q<1`. The strong Markov property bounds the remaining survival-weighted expression uniformly by the induction hypothesis. If the next triangle never occurs, its survival factor is zero. Iteration gives q^(R-1).

Successive triangle top heights strictly increase, so the white exits being counted are distinct. The implication to (17) follows by Markov's inequality on exp(-sum Z_i). These steps are sound.

### B.5 Separated-triangle estimate (18)

The geometric argument is correct; the following explicit projection spells out its only compressed step. Let the new triangle have bottom height beta and top height l'. If beta<=l_old-1 and it contains a point (J,L) with `L-l_old=O(w)`, choose an integer horizontal coordinate at height l_old by moving J left by at most `(L-l_old)/alpha+O(1)`, clipping to the new triangle's integer left edge if needed. The assumption on beta guarantees a lattice point in that cross-section. It belongs to the new triangle and is within O(w) horizontally of J.

The central horizontal location is `j+h/d_mu+O(h^(3/5))`. The original triangle has room through at least `j+h/alpha`; the uniform positive drift margin is of order h. Since `w=O_Q(m^(1/10))` and `h>m/log^2m`, both error terms are o(h). The projected point therefore belongs to the original triangle too, a contradiction.

Thus relevant bottom heights are within O(w) of l_old. At height `l_old+floor(z/2)`, new triangles of height at least z have disjoint lattice intervals of length comparable with z, so their left edges are z-separated. The local horizontal first-passage bound assigns O(w/z) mass to O(w)-neighborhoods of such a set when z<=sqrt(h). Conditioning on the independent subsequent horizontal displacement preserves this bound. The stated ranges ensure z<=sqrt(h), and the discarded tail is absorbed by w/z. No independence between the new horizontal and vertical coordinates is assumed.

### B.6 Finite block and polynomial induction

In (21), `z_p=K0(1+p)^3` lies below m^(2/5) for all p<=m^(1/10) when m is sufficiently large. The union bound is summable in p. Bounded triangle heights and vertical increments at least three give a deterministic bound on successive top crossings. With at most M white points and with the entire block in the strip, a next black entry must occur after at most M+1 further steps. This yields a finite P after R entries. The explicit in-strip condition avoids incorrectly counting points outside the strip as white.

For shallow starts in (23), the normalized polynomial weight is at least one. Its expectation is `1+O(1/log m)` uniformly because the mean first-passage displacement is O(m/log^2 m) and its large tail is exponentially small. Subtracting `(1-exp(-lambda))*P(white exit)` is consequently valid even though the weight and white-exit indicator are dependent.

For deep starts, the choices `alpha/d_min<q0<q1<1` replace Tao's numerical cutoffs correctly. The first-passage bound and a fixed number of further increments give exponentially small probability of consuming q1*m horizontal distance. On the complementary event the full finite block is inside the strip and the normalized polynomial weight is bounded by `(1-q1)^(-A)`. The independent choices of M and delta absorb this weight, after which P and the large-m threshold are fixed. There is no circular dependence on m.

This proves the uniform nonnegative damping estimate, subject to the cited deterministic black-triangle lemma and the explicitly explained elementary local estimates. Conditioning at the mean costs O(sqrt(n)) and yields the stated primitive Fourier bound. The same conclusion for polynomial-probability pair-total events follows from the pointwise conditional damping inequality.

## C. Scope of the new positive result

The proof establishes a useful extension for a random affine ensemble. It does not prove full conditional total-variation smoothing, and Part A shows that one blanket such extension would actually be false. It does not prove a restriction theorem for H_r or membership of its actual word in any bridge event. Those gaps must remain explicit in the report and final response.

## D. Earlier comparison deductions: passed

The robust multiplier criterion follows by multiplying actual step ratios under the assumption that all inputs are at least the original N. For the residual balance target, `T=5L+6`, `s<=25L/8+2<=4L<=3N`, and `3^25<2^40` give a coefficient below 9/64; the remaining product is below 3. This replaces the current `actual_parity.tex` proof's Rhin threshold and separate small cases for this one implication. It does not replace the general first-coefficient-crossing theorem when the coefficient is arbitrarily close to one.

The common ordered-sum identity `2^(S_m)y_m=3^m y_0+B_m` follows by induction. Its forward and inverse offsets are exactly `B_m/2^(S_m)` and `-B_m/3^m`. Including b initial even steps multiplies the inverse offset by 2^b. The normalizations in the parent comparison are correct.

For fixed word length, the inverse offset `I_W(0)` determines W because it belongs to its unique 2-adic parity cylinder. The polynomial count of fixed-D sums with linearly bounded unit exponents therefore counts only polynomially many words. The 2^m concatenations of blocks 110 and 111 each have an actual positive representative at most 2^(3m); every nonempty prefix has multiplicative coefficient greater than one and positive affine offset. Thus no descent occurs during those prefixes. Their input and offset logarithmic heights are O(m). The generic compression obstruction is valid, while making no assertion that any of these words occurs at the actual residual H_r.

The finite checker `verify_bridges.py` independently verified inverse-offset injectivity on 2,046 words and actual no-descent realization on 126 such block words. It also checked all bridge rotations in 13,870 words, 9,724 selected ten-step real affine paths, and 1,000 longer nonvacuous final-window examples. These exact controls check formulas and guards; the uniform statements rely on the written proofs.

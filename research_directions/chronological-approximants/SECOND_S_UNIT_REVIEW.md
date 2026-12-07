# Independent second review: shifted states and S-units

Reviewed `carry-series-drafts/root/SHIFTED_STATE_S_UNITS.md` together with the needed normalization in `carry-series-drafts/series/ARITHMETIC_APPROXIMATION_EXTENSIONS.md`. The two primary papers named below were independently reopened during this review.

## Verdict

**Passed.** The shifted-state exit equation is nondegenerate, the direct-product group and rank are correct, and the quoted ESS bound gives the stated count of distinct transitions. The nonrepeating-orbit consequences follow with the scope stated in the draft. The comparison with the 2026 wave-minimum paper is also correct for that paper's exact prime-set definition: a classical two-variable unit equation proves the assertion labeled Conjecture 3.2 there, without its bounded-wave-height hypothesis. This does not establish a Collatz descent or convergence theorem, nor does it exclude additional positive cycles.

No mathematical correction was required. The external ESS theorem is used as a published input, not reproved by this review or by the finite controls.

## 1. Approximation normalization

For the all-one center, L_n=Q_n+t_n and

    L_n+y0=t_n(y_n+1).

Write y_n+1=2^k 3^u w with gcd(w,6)=1. The companion periodic-center argument proves u<n eventually and supplies exact denominator cancellation. Thus the reduced denominator q_n=3^(n-u), and

    p_n+y0 q_n=2^(S_n+k) w.

The natural pair of real forms contributes q_n^2(alpha-L_n); the dyadic pair contributes 2^(-S_n-k); the ternary coordinate pair contributes q_n^(-1). Their product is exactly

    q_n(alpha-L_n)2^(-S_n-k)
      =w(alpha-L_n)/(y0+L_n).

The absence of an absolute value around alpha-L_n is justified for this particular center: the strict tail inequality T_n>1 gives alpha-L_n=t_n(T_n-1)>0. The formulas are eventually reduced-pair formulas and should retain that qualification, as they do in the draft.

## 2. External ESS statement and its application

I checked Theorem 1.1, the nondegeneracy definition, and the rank convention in Evertse--Schlickewei--Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807--836, manuscript pages 807--810:

<https://arxiv.org/pdf/math/0409604>

The bound used is exp((6m)^(3m)(rank+1)). The application uses rational coordinates inside an algebraic closure of Q, so the field hypothesis is met. For the coordinates (B,C,A), the group

    U_S x <2> x U_S

has rank s+1+s=2s+1. Setting m=3 therefore gives exp(18^9(2s+2)) exactly.

For an exit of valuation a>=2, the definitions imply

    B+C-A=1,
    B=3(y+1)/2>=3,
    C=2^(a-1)>=2.

Every singleton term is nonzero. The pair sums are B+C>0, B-A=1-C<0, and C-A=1-B<0. The entire sum is one. Thus every nonempty subsum is nonzero, exactly as the theorem requires. This nondegeneracy check is essential: when a=1, B-A vanishes, and those transitions are correctly excluded.

The map from a transition to its triple is injective, because C fixes a, B fixes y, and A/C fixes y'+1. Consequently a bound on triples bounds distinct actual transitions. It does not bound the number of repeated visits to one transition in a cycle.

## 3. Nonrepeating-orbit conclusions

An eventual all-one tail is impossible: each such step reduces v_2(y+1) by one while every odd y still has v_2(y+1)>=1. Hence there are infinitely many exits. Their starting states, and therefore their transition pairs, are distinct on a nonrepeating orbit.

For any fixed finite prime set, the theorem permits only finitely many exits with both shifted endpoints supported on that set. Therefore all sufficiently late exits introduce an outside prime in the product of the two shifted states. Applying this to all primes up to a fixed bound proves that the largest prime factor of the product tends to infinity along exit indices.

Valuation-one transitions multiply y+1 by 3/2, so the cofactor prime to six stays constant on a plateau. An exit joins two consecutive plateau cofactors. Eventually no adjacent pair can both be supported on a prescribed fixed prime set. Pairing consecutive plateau indices proves the stated lower asymptotic density of one half. This is density among plateaus, not among every chronological state. The draft correctly declines to infer that each individual W_j tends to infinity or to assign a growth rate.

For K distinct exits, the union of their endpoint prime factors is finite. With d_K primes other than two and three, its size is s=d_K+2. Substitution into the ESS count gives

    log K <=18^9(2d_K+6),
    d_K >= log K/(2*18^9)-3.

The constants and inequality direction are correct. This weak lower bound concerns the number of primes seen across the selected transitions, not the height of any one solution or a last-occurrence bound.

## 4. The wave-minimum comparison

I independently checked the definitions on page 3, Theorem 1.2 on page 4, and Conjecture 3.2 on page 8 of Verger-Gaugry, *Divergent trajectories in the 3x+1 problem and a S-units equation*, Uniform Distribution Theory 21 (2026), 1--9:

<https://cervantes.erdospublish.org/archive/2026/udt.2026.21.openvl/UDT.2026.1.00001/divergent-trajectories-in-the-3x-1-problem-and-a-s-units-equation.pdf>

Its set Prm(mu) includes the factors of mu+1, the unshifted first wave iterate T(mu), and three. It therefore supports the positive units

    X=3(mu+1)/2,  Y=T(mu),  X-Y=1.

If the union of those prime sets were finite, classical two-variable unit-equation finiteness would leave only finitely many such pairs and hence finitely many wave minima. A divergent trajectory has infinitely many distinct wave minima. The contradiction proves the paper's Conjecture 3.2 without a bound on wave heights. This does not establish its distinct density conjecture, Conjecture 3.1, and the draft does not claim that it does.

This comparison uses the exact unshifted-wave definition in that paper. The main theorem of the new note concerns two shifted endpoints and has its own three-variable nondegeneracy argument. Keeping those two applications separate is necessary and is done correctly.

## 5. Remaining limitation

The result excludes a fixed finite-prime description of all late plateau cofactors. It does not give a height bound for those cofactors, a uniform real approximation rate, a contradiction for prime sets that grow with the orbit, or a source-specific carry exclusion. The final section of the reviewed note accurately states this remaining gap.

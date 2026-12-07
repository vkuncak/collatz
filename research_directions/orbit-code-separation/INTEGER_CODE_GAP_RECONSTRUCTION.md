# Reconstruction of the positive odd integer-code gap

## Attribution and status

The result in this note is already stated in Section 9 of [rStation paper 19, v2](https://rstation.ai/problems/collatz/papers/19). This is a self-contained reconstruction using the elementary uniform orbit-sparsity proof in `UNIFORM_ORBIT_SPARSITY.md`, which also records the classical Garcia--Tal (1999) antecedent for orbit sparsity. It is not a novelty claim and does not adopt the separate canonical-trace, inverse-Markov, or moving-root assertions.

The conclusions concern the two evaluations of an outer affine code. They do not identify a prescribed integer's actual forward itinerary with that code.

## 1. Definitions and order of composition

Let e=(e_1,e_2,...) be any infinite sequence of positive integers, and put

    d_j=e_1+...+e_j,
    A_j=3^j/2^d_j,
    R_j=sum_(i=1)^j 3^(i-1)/2^d_i,
    F_e(x)=(3x+1)/2^e.

Then

    F_(e_1) o F_(e_2) o ... o F_(e_j)(x)=A_j*x+R_j.

The first listed map is the outermost map. This is the opposite order from applying chronological forward steps e_1, then e_2, and so on.

The series R_j always converges in Q_3, since the ith summand has 3-adic valuation i-1. Write Z(e) for that limit. Its real partial sums increase; their real limit R(e) may initially be infinite.

Let U(x)=(3x+1)/2^(v_2(3x+1)) be the Syracuse map on positive odd integers. Here a periodic point means a itself lies on a positive U-cycle, not merely that its future eventually reaches one.

## 2. Exact inverse states from the ternary integer value

### Lemma

If Z(e)=a for a positive odd integer a, then

    x_0=a,   x_j=(a-R_j)/A_j

are positive odd integers not divisible by3, and

    x_j=(2^e_j*x_(j-1)-1)/3,
    U(x_j)=x_(j-1),
    a=R_j+A_j*x_j.

In particular 0<R_j<a for j>=1, so the real limit R(e) exists and is at most a.

#### Proof

The first term of the ternary series is a unit, and all later terms are multiples of3; hence 3 does not divide a. For every j, the ternary tail gives

    a-R_j in 3^j Z_3.

The rational number x_j has denominator dividing3^j: multiplying a-R_j by2^d_j clears every dyadic denominator. Since x_j is also 3-adically integral, this denominator cancels completely and x_j is an ordinary integer.

Substituting the definitions of A_j and R_j gives the displayed recurrence. Starting from x_0=a>0, its numerator 2^e_j*x_(j-1)-1 is positive, and division by3 preserves positivity. Inductively all x_j are odd, since an even integer minus one is odd and its integer quotient by3 remains odd.

There is also a direct ternary unit check: x_j equals the ternary value of the shifted code (e_(j+1),e_(j+2),...), whose first summand is a unit and whose later summands are divisible by3. Thus 3 does not divide x_j. Finally,

    3x_j+1=2^e_j*x_(j-1)

with x_(j-1) odd shows that the valuation is exactly e_j, proving U(x_j)=x_(j-1). Positivity in a=R_j+A_jx_j supplies the real bound.

## 3. A uniform product bound

Let

    theta=39/40,
    C0=6/[1-3^(3/5)/2^(39/40)]+3,
    B=C0/[3*(1-2^(-1/40))].

The preceding sparsity note proves, for any subset of the distinct values of one positive forward orbit,

    sum_(x odd) log(1+1/(3x)) <= B.

This constant is absolute. The proof supplies no small numerical value and no assertion of optimality.

For the inverse states above, exact multiplication gives

    (a-R_j)/a=A_j*x_j/a
      =product_(i=1)^j (1+1/(3x_i))^(-1).

This identity is the only link needed between the real code and the orbit-count bound.

## 4. Uniform separation at a nonperiodic odd integer

### Theorem

If Z(e)=a is positive odd and a is not periodic under U, then

    R(e) <= (1-exp(-B))*a.

The positive relative gap exp(-B) is independent of a and of the code.

#### Proof

The inverse states have no repetition. Indeed, if x_i=x_j with i<j, then x_i lies on a positive cycle; its forward image a=U^i(x_i) lies on that same cycle, contrary to the assumption about a.

For every finite j, the distinct points x_j,x_(j-1),...,x_1 occur in one forward orbit, namely the orbit starting at x_j. The uniform product bound therefore gives

    sum_(i=1)^j log(1+1/(3x_i)) <= B.

It follows that a-R_j>=a*exp(-B), uniformly in j. Taking the increasing real limit proves the theorem. No assertion that the entire infinite inverse path is one forward orbit is required.

## 5. Exact diagonal values at periodic roots

### Theorem

For a positive odd integer a,

    R(e)=Z(e)=a

holds exactly when a lies on a positive odd Syracuse cycle and e is the code obtained by following that cycle backwards from a, using the exact forward valuation of each chosen predecessor.

#### Proof

The nonperiodic case has already been excluded. Suppose a lies on a cycle C. Within C, each point has exactly one predecessor in C under U.

First suppose the inverse code never leaves C. Its states repeat the cycle backwards. Over a full circuit, the residual product is multiplied by

    rho=product_(x in C) 3x/(3x+1),   0<rho<1.

Thus a-R_j tends to zero, proving the real equality R(e)=a. Conversely, constructing this reversed cycle code gives a=R_j+A_jx_j with x_j in the finite cycle. The residual tends to zero both in the real metric and in the 3-adic metric, so both evaluations equal a.

Now suppose the inverse path first leaves C at a finite index J. It can never return to C: a later cycle state would have every forward image on C, including x_J, which is outside C. Nor can any later inverse state repeat, because repetition would put that state on a cycle whose forward orbit contains a, hence on C.

The finitely many terms before exit contribute a finite logarithmic sum B_prefix. Every finite portion of the post-exit path consists of distinct points on one forward orbit, so its logarithmic sum is bounded by B. Therefore

    a-R_j >= a*exp(-B_prefix-B)>0

for all j>=J. Equality on the real diagonal is impossible. This proves both directions and uniqueness of the cycle code once a is fixed.

There is no uniform positive gap over all codes at a periodic root: a code can remain on its cycle for arbitrarily many circuits before exiting. To verify existence, every positive odd unit x has arbitrarily large positive odd unit inverse predecessors: choose e so that 2^e*x is congruent to4 or7 modulo9, and then (2^e*x-1)/3 is a positive odd unit. The powers of two run through all units modulo9, so there are infinitely many such e. Choose one outside the finite cycle and continue indefinitely by the same rule. The eventual gap is no larger than the residual after the initial cycle circuits, which tends to zero as their number grows. The theorem asserts an exact characterization, not a uniform gap in that periodic case. It does not exclude additional positive cycles.

## 6. The actual-forward boundary remains

The source 5 is not itself periodic, but its actual forward orbit reaches1. Its chronological valuations are

    (4,2,2,...).

Using that same list as an outer code gives

    R=Z=1/16+(3/64)/(1-3/4)=1/4,

not5. Thus neither the integer-code hypothesis Z=a nor the simultaneous diagonal condition is an automatic property of an actual forward orbit starting at a.

Reversing a finite actual segment does produce an inverse prefix, but its root is the segment's terminal value. If the segment goes from y0 to y_n, the identity is

    y_n=F_n+(3^n/2^S_n)*y0.

As the segment length increases, that inverse root changes. A fixed-root conditional law cannot be applied to this sequence without an additional argument. Even the uniform deterministic gap proved above returns a bound on the accumulated correction product; it does not force the actual division total to cross its descent threshold.

The reconstruction therefore supplies a fully audited theoretical component of the literature connection. The source-specific forward arithmetic statement remains separate.

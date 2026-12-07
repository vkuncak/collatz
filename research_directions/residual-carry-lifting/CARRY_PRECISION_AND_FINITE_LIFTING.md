# Carry recovery, source precision, and a sharp finite lifting test

Research note for the residual-carry task. This note proves finite arithmetic reductions and countermodels. It proves no all-index residual descent assertion and makes no literature-priority claim. All statements about a formal word are explicitly distinguished from exact Syracuse realization.

## 0. Existing coverage and the incremental point

The checked repository already contains the following ingredients:

- `research_directions/first-passage-offsets/SOURCE_FILTER.md`: terminal oddness is equivalent to the complete source congruence and hence every exact intermediate valuation.
- `research_directions/source-height-gap/SMALL_TAIL_AND_CARRY.md`, Section 5: the exact terminal carry lattice and its guarded O(L) window near the original target.
- `research_directions/source-height-gap/HEIGHT_SELECTION_AND_TARGET_DEBT.md`: ordinary source height supplies a full selector; adjusted supercritical drift still has to pay the original-target debt.
- `research_directions/source-conditioned-offsets/INTERVAL_NONCONCENTRATION.md` and `research_report/sections/source_interval_windows.tex`: integer endpoints in a short real window give a short modular progression, and this JOINT integrality/window event has a small ensemble probability. Those notes explicitly retain the integrality hypothesis.
- `research_directions/source-conditioned-offsets/REAL_SOURCE_EQUIDISTRIBUTION.md`: an exact CRT source-Fourier identity, wrapped source coordinates, and the limitation of polynomial discrepancy at the single-word scale.

The deductions below do not reprove or strengthen that probability theorem. They identify (i) exactly how a logarithmic-length terminal suffix recovers the carry of an already actual word, and (ii) the much larger precision needed to turn a modular carry test into full integrality for a merely formal word. An explicit composition attains the latter grid spacing while preserving the asserted partial source filter and every formal lower-height guard.

## 1. Setup

Let z be a positive odd integer, and a=(a_1,...,a_n) a positive composition of s. Put

    S_j=a_1+...+a_j,  S_0=0,
    B_j=sum_(i=1)^j 3^(j-i) 2^(S_(i-1)),
    lambda=3^n/2^s,  F_n=B_n/2^s,
    X(a;z)=lambda*z+F_n.

The least positive odd exact-source representative R(a) is taken modulo P=2^(s+1). Thus

    3^n R(a)+B_n = 2^s times an odd integer.

For 1<=h<=s, write E_h(z) for R(a)=z modulo 2^h.

Let Y_* be the least odd integer strictly exceeding lambda*z and let delta_z=Y_*-lambda*z. Then 0<delta_z<2, and the exact source theorem gives

    a is actual from z  iff  F_n=delta_z+2J, J>=0 integral.

The actual endpoint is Y_*+2J. Under the original lower-height guards y_j>=N for 0<=j<n, set

    U=lambda*z*((1+1/(3N))^n-1).

Then F_n<=U. If y_n>=N as well, the possible carry indices form the integer interval

    J_- = max(0,ceil((N-Y_*)/2)),
    J_+ = floor((U-delta_z)/2).

An interval with J_+<J_- is empty. Otherwise write M=J_+-J_-+1. Near lambda*z=O(N), n=O(L), N=2^L-1, the existing bound gives M=O(L).

## 2. Exact recovery from the final k valuations

Fix 1<=k<=n and let b=(a_(n-k+1),...,a_n) be the final k chronological valuations. Its total is v. Define its own numerator C_k and offset

    F_k(b)=C_k/2^v.

### Proposition 1: suffix residue and carry recovery

For every formal word,

    X(a;z) = F_k(b) mod 3^k.

Consequently, for an actual word with endpoint Y_*+2J,

    J = 2^(-1)*(F_k(b)-Y_*) mod 3^k.              (1)

Here every dyadic denominator is inverted modulo the displayed odd modulus. If 3^k>=M, at most one J in [J_-,J_+] has the residue (1). Thus the final k valuations identify the actual carry, or reject this suffix if no such index lies in the guarded interval. In particular, when M=O(L), k=O(log L) suffices, provided k<=n. The case M=1 requires no suffix at all.

Proof. Split the affine word at n-k:

    X(a;z)=3^k*2^(-v)*X(a_prefix;z)+F_k(b).

The first term is zero modulo 3^k. For actual X substitute Y_*+2J and invert 2. Two distinct indices in [J_-,J_+] differ by at most M-1, so cannot be congruent modulo 3^k when M<=3^k.

An explicit recovery rule is useful. Let

    d=[2^(-1)*(F_k(b)-Y_*-2J_-)]_(3^k),
    J_candidate=J_-+d,

with 0<=d<3^k. The suffix passes the window test exactly when J_candidate<=J_+.

### Ternary digits are revealed one terminal valuation at a time

In reverse order put b_i=a_(n-i+1). Then

    F_k=sum_(i=1)^k 3^(i-1)*2^(-(b_1+...+b_i)).

Adding one earlier valuation changes this sum by a multiple of 3^k. Therefore the residues in (1) are compatible as k increases: each additional earlier valuation reveals one more ternary digit of J. This is an exact finite decoding statement, with no probabilistic premise.

It is also a conditional decoding statement: the suffix itself has to be known or arithmetically controlled. There is no argument here that the unknown suffix selected by the residual source misses the permitted digit string.

## 3. Exact backward lifting of a fixed suffix

### Proposition 2: the integer predecessor of a chosen endpoint

Let Y be a positive odd integer and b a fixed positive k-part word of total v and numerator C_k. If

    Y=F_k(b) mod3^k,

then

    Z=(2^v Y-C_k)/3^k                                  (2)

is an odd integer. If Y>F_k(b), then Z>0 and b is the exact first k Syracuse valuations of Z, ending at Y.

Proof. The congruence gives divisibility by 3^k. The numerator in (2) is odd because C_k is odd and v>=1. Positivity is the displayed strict inequality. Now 3^k Z+C_k=2^v Y with Y odd, so the repository's exact source theorem proves every intermediate valuation, not merely terminal integrality.

The universal estimate F_k(b)<=(3/2)^k-1 shows that positivity is automatic for all such suffixes when N>(3/2)^k-1 and Y>=N. For k=O(log L), this requirement is mild compared with N=2^L-1.

After Proposition 1 finds at most one candidate Y for a suffix, (2) therefore reconstructs its unique positive odd predecessor under that explicit height hypothesis. The k lower-height checks are then exact backward checks. This is a local necessary test for a full survivor. It does not identify Z with the actual (n-k)-th checkpoint of z. That remaining prefix-source match is a separate arithmetic condition.

## 4. Partial source bits give an exact dyadic grid

### Lemma 3: source bits and denominator are equivalent

For 1<=h<=s, put q=2^(s-h). Then

    E_h(z)  iff  X(a;z) lies in q^(-1) Z.                 (3)

Indeed E_h(z) is equivalent to 3^n z+B_n=0 mod2^h, since 2^s=0 mod2^h and 3 is a unit modulo powers of two. Dividing by 2^s gives (3). This equivalence uses h<=s. It does not include the terminal oddness bit.

### Proposition 4: a sharp finite CRT lifting criterion

Assume E_h(z), let 1<=k<=n, and let Y be an odd integer. If

    F_k(b)=Y mod3^k,

then

    X(a;z)-Y lies in (3^k/q) Z.                          (4)

Consequently,

    |X(a;z)-Y| < 3^k*2^(h-s)                            (5)

forces X(a;z)=Y, and hence a is the exact word of z. More generally, if both X(a;z) and Y belong to a real interval of diameter W and

    W < 3^k*2^(h-s),                                    (6)

the same conclusion follows.

Proof. By (3), q(X-Y) is an integer. By the suffix congruence and invertibility of q modulo 3^k, that integer is divisible by 3^k. A nonzero multiple has absolute value at least 3^k, proving (4)-(6). Odd Y then supplies the complete exact-source filter.

The source precision and ternary precision therefore have the exact sufficient tradeoff

    h+k*log_2(3) > s+log_2 W.                            (7)

For fixed h,k the intersection of the endpoint grid q^(-1)Z with one residue class modulo 3^k has real spacing precisely 3^k/q. Thus an interval of diameter W contains at most floor(Wq/3^k)+1 such points. Uniform uniqueness from just this grid, residue, and interval requires the strict inequality W<3^k/q; at equality a closed interval can contain two points. Section 6 supplies a composition attaining the nonzero spacing, with the specified partial source filter and formal guards.

There are two different precision tasks:

- **Recovery after integrality:** an interval of M possible integer carry indices needs 3^k>=M, so logarithmic k for M=O(L).
- **Lifting a formal endpoint to integrality:** a real interval of diameter W requires the additional factor q=2^(s-h) in (6). If s-h is linear in L, the sufficient k is linear in L, even though W=O(L).

This distinction does not invalidate the existing modular progression upper bound. Exact integrality implies modular membership, so that theorem remains a valid majorant even when modular membership is insufficient to imply integrality. Proposition 4 concerns reversing that implication, not applying a necessary condition.

## 5. What happens at the conductor retained after partial conditioning

Use the repository's censored-prefix parameters

    p=max{j:T_j<h},  m=n-p,  u=s-h+1,
    Lambda=3^m/2^u.

The modulus retained by the basic adjusted-composition theorem is 3^m. Its exact lifting spacing in Proposition 4 is

    3^m*2^(h-s)=2*Lambda.                               (8)

If the adjusted mean is supercritical, u/m>log_2 3, then Lambda<1, so this spacing is less than 2. If the mean is bounded away from critical, it decays exponentially in m. A guarded O(L)-diameter real interval consequently does not meet the uniform lifting criterion at that retained conductor.

This is a precise limitation of combining only the displayed partial source bits, retained modulus, and coarse height window. It is not an impossibility theorem for every argument using that conductor. An additional source-specific relation, an exact integer restriction, finer real localization, or a larger conductor may distinguish the remaining points.

At full conductor k=n the sufficient source-bit threshold from (7) is

    h > s-n*log_2(3)+log_2 W.

Near lambda*z comparable to N this is approximately the original height debt log_2(z/N), plus log_2 W. For the residual family that leading debt is about (log_2(3)-1)L-b0. This is a useful arithmetic reconstruction target, but it does not prove that the available partially conditioned Fourier estimate survives at k=n for those linearly many prescribed bits.

## 6. A sharp compositional false positive with every formal height guard

Choose integers n>=1 and 1<=h<2n such that

    (1+2^h)*(3/4)^n<1.

For h=1 it is enough that n>=4; every fixed h and every h=O(log n) works for sufficiently large n. Set

    a=(2,...,2),  s=2n,  lambda=(3/4)^n,
    R=1+2^(2n+1),
    z=R+2^h,
    N=1+2*3^n.

The least exact-source representative of a is 1 modulo 2^(2n+1), so a belongs to E_h(z), since z=1 mod2^h. The word a is actual from R and ends at N: its exact checkpoints are

    R_j=1+2^(2n+1)*(3/4)^j,

which are odd integers for every 0<=j<=n. They decrease to N.

Now run the same word only FORMALLY from z. Its real checkpoints are

    x_j=1+(z-1)*(3/4)^j.

They decrease, and

    x_n=N+epsilon,  epsilon=2^h*(3/4)^n,
    lambda*z=N-1+(1+2^h)*(3/4)^n<N.

Therefore every formal checkpoint is strictly above N, lambda*z/N tends to one, and n is proportional to log N. The exact formal product identity implies the same upper-offset guard used to obtain U. Yet x_n is not integral: its fractional discrepancy epsilon is a nonzero odd numerator over 2^(2n-h), and 0<epsilon<1.

At the full available ternary conductor one nevertheless has

    x_n=N mod3^n,
    |x_n-N|=epsilon=3^n*2^(h-s).                         (9)

Thus (9) attains equality at the first nonzero CRT spacing. No weak version of (5), and no coarser real tolerance, can force integrality from the information in Proposition 4. In particular, h=O(log n) gives exponentially small discrepancies despite retaining all ternary digits through conductor 3^n.

The carry language is equally explicit. Since N-1<lambda*z<N, one has Y_*=N and

    delta_z=1-(1+2^h)*lambda,
    F_n=1-lambda,
    F_n-delta_z=2^h*lambda=epsilon.

The formal word is exponentially close to the allowed carry J=0 and has the correct full ternary residue, but it misses the exact carry lattice. Its partial source filter is true; its complete source filter is false. None of this is an actual surviving residual-family example. The role of the nearby actual source R is only to verify the word and make the loss of source precision transparent.

## 7. What remains for the prescribed residual source

For z=(3^(L+2)+c_r)/2^(b0+6), the exact phase Y_* and the finite guarded interval are already known. The new finite reductions leave two genuine routes:

1. Control the last O(log L) valuations of a hypothetical actual deficient-total survivor strongly enough that their residue (1) misses its allowed carry interval, or that the unique backward suffix lift fails an actual-path guard.
2. Prove a source-specific modular relation at enough joint precision to meet the lifting tradeoff (7), then use the resulting exact source match together with a separate contradiction.

The first route still needs arithmetic control of the actual suffix; the second still needs a substantive source-specific statement beyond modular membership in a permitted carry set. Neither a coarse real neighborhood of the carry lattice nor the existing superpolynomial ensemble error establishes that the unique prescribed-source word is absent.

# Exact local progress on every expanding parity block

This is a mathematical theorem with executable validation. It is not a
Lean theorem and does not assert global Collatz descent or termination.

## Theorem

Let P be a nonempty chronological parity word of length k, with s odd bits
and affine map F(n)=(A*n+b)/d, where A=3^s, d=2^k, and b>=0. Assume A>d.
Put delta=A-d and E(n)=delta*n+b. Since A is odd and d is even, delta is
positive and odd. For every integer n>1, E(n)>0.

Then:

1. n admits P as its next k parity bits iff d divides E(n).
2. At any compatible n, E(F(n))=(A/d)*E(n), and v2(E(F(n)))=v2(E(n))-k.
3. The exact maximum number of consecutive complete copies of P is

       t(n)=floor(v2(E(n))/k).

4. After all these copies, the endpoint is the positive integer

       n_t=(A^t*(E(n)/d^t)-b)/delta,

   and its defect valuation is v2(E(n))-kt<k, so P no longer applies.

This is independently total arithmetic on the input and the fixed block.
The local rank t strictly decreases on each complete P block even though
F(n)>n. No assumption that the Collatz orbit eventually terminates appears.

## Proof

The parity-word theorem gives exactly one compatible residue modulo d.
It satisfies d|(A*n+b). Since A is odd, that congruence itself has exactly
one residue, so it characterizes compatibility. Subtracting d*n gives the
equivalent condition d|E(n).

Direct calculation gives

    delta*F(n)+b
      = [A*delta*n+delta*b+d*b]/d
      = A*(delta*n+b)/d.

The multiplier A is odd, proving the valuation identity. Compatibility and
this identity show successively that P can be repeated while at least k
valuation units remain, and fails immediately once fewer than k remain.
Iterating the E identity and solving for n yields the closed endpoint formula.
Its integrality and positivity also follow from the actual compatible
integer iterates. Algebraically, delta is coprime to d and A≡d modulo delta,
so the displayed numerator is divisible by delta.

The stopped convention requires n>1. No compatible expanding block starting
there can pass through1 internally: its endpoint exceeds n>=2, whereas
every unrestricted continuation after1 stays in{1,2}. Thus the calculation
is a valid stopped arithmetic block. At n=1 the program is already terminal;
the interface rejects it rather than using the unrestricted odd step1→2.

## Examples and the input-sensitive interpretation

For P=1, A=3,d=2,b=1, so E(n)=n+1 and t=v2(n+1). This recovers the exact
length of the initial odd run. For P=110, A=9,d=8,b=5, so E(n)=n+5 and
t=floor(v2(n+5)/3). Input27 performs one copy and reaches31; the next copy
fails because v2(31+5)=2<3. At31 the all-odd block repeats five times and
ends at242.

For the algebraic fixed point eta=-b/(A-d), one has E(n)=delta*(n-eta).
The indefinitely periodic 2-adic branch corresponds to E=0. On positive
inputs this is impossible when A>d, because delta>0 and b>=0. Thus this
theorem supplies an explicit finite-input progress argument for each fixed
expanding periodic block. It does not rank all raw dyadic splits.

## Why local progress does not yet combine globally

The theorem gives no bound on switching between different blocks. The tuple

    (v2(n+1), floor(v2(n+5)/3), bit_length(n))

is already insufficient for any strict global ordinal ranking: the legal
shortcut path12→6→3→5→8 has identical endpoint tuple(0,0,4). Thus every
function of this tuple has equal endpoint values. Local finite counters
cannot simply be assumed to combine into a global descent measure.

The revised research target is to prove compatible progress at changes of
block or between richer obligations. A larger ordinal can be useful if an
explicit rule at those changes needs it, but the switching theorem itself
must be proved rather than inferred from termination of each local loop.

## Reproduction

    python3 -m unittest collatz_ordinal.obligations.test_pumps -v

The tests compare every expanding word through length6 on inputs2..99
against direct parity dynamics, check manufactured long runs through100
copies, and preserve terminal/invalid-block and global-feature collisions.

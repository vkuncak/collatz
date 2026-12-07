# No Haar periodization at and above geometric mean two

Status: direct proof, independently checked by the conditional-offsets
assistant. This is a property of the real limiting ensemble law. It does
not put a probability law on an actual integer trajectory.

Use the limiting real offset `F_mu`, `mu>kappa=log_2(3)`, and

    phi_mu(t)=E exp(2*pi*i*t*F_mu),
    p=1/mu, q=1-p.

Its geometric recursion is equivalently the binary-map recursion with
`f_0(x)=x/2` of probability `q` and `f_1(x)=(3x+1)/2` of probability
`p`. Thus

    phi_mu(2t)=q phi_mu(t)+p exp(2*pi*i*t) phi_mu(3t).          (1)

## 1. No exact uniform circle law

**Proposition** (planned label `realtail:nonhaar`). If `mu>=2`, then
for every `h>0` the fractional part of `hF_mu` is not Haar-uniform on
the circle. Equivalently, at least one positive integer `ell` satisfies

    phi_mu(ell*h) != 0.                                      (2)

**Proof.** Suppose all nonzero integer harmonics vanish. The circle
law is Haar: for example the elementary Fejer discrepancy bound in the
report, with every finite cutoff, makes its interval discrepancy zero.

This forces the real law to be absolutely continuous. Indeed the image
under `x -> hx mod1` of any real Lebesgue-null Borel set is a countable
union of null sets, by decomposing it into intervals of length `1/h`.
Its circle Haar measure is zero; the original real set therefore has
zero probability. The resulting density is integrable, so

    phi_mu(t) -> 0 as |t| -> infinity.                        (3)

For completeness, (3) follows by approximating the density in `L1`
by finite linear combinations of bounded interval indicators; each
indicator's Fourier transform tends to zero by direct integration.

Apply (1) at `t=ell*h/2`. The supposed zeros at `ell*h` give

    |phi_mu(ell*h/2)|
      =(p/q)^j |phi_mu(3^j*ell*h/2)|  for every j>=1.         (4)

The relation can be iterated because every `3^j*ell` is still an
integer harmonic of the original lattice. When `mu>=2`, `p/q<=1`,
so (3) forces every harmonic on the halved lattice to vanish.
Repeat the same argument with `h/2`, then `h/4`, and so on. In
particular `phi_mu(h/2^r)=0` for all `r`, contrary to continuity
and `phi_mu(0)=1`.

When `mu>2`, absolute continuity is unnecessary: the factor
`(p/q)^j` itself tends to zero. The exact lower-tail exponent below
one gives another direct obstruction in that case, since Haar
periodization would imply `P(F_mu<=x)<=h*x` for `x<1/h`.
At `mu=2` the Fourier argument supplies the critical endpoint.

The proof does not cover `kappa<mu<2`. There the factor `p/q` is
greater than one, and no claim of non-Haar periodization for every
`h` is made here.

## 2. Uniform finite harmonic detection on compact parameter sets

**Corollary** (planned label `realtail:compact-harmonics`). Fix a
compact mean interval `K` inside `[2,infinity)` and
`0<h_-<=h_+<infinity`. There exist an integer `L>=1` and `c>0`
such that

    max_(1<=ell<=L) |phi_mu(ell*h)| >= c
       for every mu in K and h in [h_-,h_+].                 (5)

**Proof.** The existing finite-prefix and uniform-tail argument makes
`phi_mu(t)` jointly continuous in `(mu,t)` on these compact sets.
At each `(mu,h)`, the proposition supplies a nonzero harmonic. A
neighborhood retains a positive lower bound for that harmonic.
A finite subcover gives a finite maximum harmonic `L` and a positive
minimum lower bound `c`.

No numerical value for `L` or `c` is asserted. The same argument works
at the singleton mean `mu=2`.

## 3. Finite near-budget consequence

For clarity, the conductor consequence being formalized by the
conditional-offsets component is already visible from the exact identity

    E_(m,u) chi_(k,2^u*ell)(F_m)
       = E_(m,u) exp(2*pi*i*ell*h*F_m),
    h=2^u/3^k.

At `k=floor(u/kappa)`, `1<=h<3`. For `u/m in K`, the established
uniform real-profile error tends to zero uniformly for the finitely many
frequencies `ell*h`, `ell<=L`. Thus at every sufficiently large
admissible length some `ell<=L` gives a coefficient of magnitude at
least `c/2`.

Writing `ell=3^d*ell_0`, `3` not dividing `ell_0`, reduces this to a
primitive coefficient at conductor

    j=k-d,  k-floor(log_3 L)<=j<=k.

For `K` inside `[2,infinity)`, this is above the previously controlled
range `j<=m` for all sufficiently large `m`. Hence there is no
contradiction with the established low-conductor decay theorem.
Deterministic translations under a partial-source cylinder preserve
the magnitude and therefore preserve this obstruction.

This strengthens a positive-density subsequence statement at the
critical mean two to an every-length obstruction within bounded
conductor loss. For residual deficient totals, however,
`u/m` can lie below two; the result does not supply a pointwise bound
on those actual trajectories.

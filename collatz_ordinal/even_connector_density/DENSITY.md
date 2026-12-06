# Exact density of a new connector family

## 1. The proved subset being counted

Let P_a=1^a0 and T_q=(10)^q. The fixed connector block is

\[
A=P_5T_1\,0=111110100,
\qquad A(n)=(729n+697)/512>n.
\]

Consider the named family

\[
\left(\prod_{i=1}^{t}P_{a_i}\right)
A
\left(\prod_{j=1}^{u}P_{b_j}\right)P_hT_q,
\quad a_i,b_j\ge2,\ h\ge3,\ q\ge4,
\]

with its full exact original-target affine cutoff. The separately
reviewed arithmetic proof gives minimum frozen tier t+u+2. Its first
maximal tail ends even above the original input, so every member is
outside the previous raw adaptive grammar. When t+u>=2, it is also
outside the S_3 fallback and hence is a strict new public success.

The connector has b=1, so b<=bitlength(n) for every positive nonterminal
member. The following expanding phase supplies the odd endpoint guard;
the whole word needs no extra endpoint bit for this particular subclass.

The density below is for this named subset, not the full new selector.
Its density is a rigorous lower bound for the lower natural density of
the public gain. No orbit sampling estimates these quantities.

## 2. Canonical groups and the exact composition count

Put m=t+u+1, counting regular phases including P_h but excluding the
fixed A block, and let S be their total odd-run lengths. Then m>=1 and
S>=2m+1. Subtract two from each preliminary length and three from h.
There are binomial(S-m-2,m-1) nonnegative compositions. The m-1
preliminary phases can be split before and after A in exactly m ways.
Thus

\[
N(S,m)=m\binom{S-m-2}{m-1}.
\tag{1}
\]

The prefix before the final tail has length S+m+9 and S+6 odd bits.
Define the canonical final tail by

\[
q_0(S,m)=\min\{q\ge4:
3^{S+6+q}<2^{S+m+9+2q}\}.
\tag{2}
\]

This definition uses an independent finite search bound: q=2S contracts,
since its slope is

\[
(729/512)\,2^{-m}(27/32)^S<1.
\]

The canonical cylinder depth is K_0=S+m+9+2q_0. For a floor m>=m_0,
the density is

\[
D_{m_0}=\sum_{S\ge3}\sum_{m=m_0}^{\lfloor(S-1)/2\rfloor}
m\binom{S-m-2}{m-1}\,2^{-S-m-9-2q_0(S,m)}.
\tag{3}
\]

An empty inner range contributes zero. The strict new public subset is
exactly the named part with m>=3, because its exact frozen tier is m+1.

## 3. Disjointness and infinite cutoff exceptions

The single occurrence of00 locates A in the parity word. All earlier
and later regular phase boundaries avoid00, and the final tail also
avoids it. The odd-run-one delimiter before that00 distinguishes A's
P_5 from any preliminary P_5. The final sequence of at least four10
pairs distinguishes the terminal P_h from preliminary phases.
Consequently distinct phase groups have prefix-incomparable canonical
words and disjoint parity cylinders.

For one group, every larger final q extends the canonical q_0 word.
Its cylinder is nested inside the canonical cylinder. Smaller q has
noncontracting slope and positive affine offset and cannot descend.
The exact cutoff at q_0 removes finitely many canonical members;
all larger members are accepted. Larger compatible tails can only
recover some of those finite exceptions.

The earlier no-00 density argument cannot be reused unchanged. Here
every canonical word has exactly one00 occurrence. For a prefix length
k, let p=floor(k/2). A word with at most one overlapping00 occurrence
has at most one disjoint bit pair equal to00. The number of possible
disjoint-pair patterns is at most3^p+p*3^(p-1), so the finite union of
all such k-bit parity cylinders has density at most

\[
\left(1+\frac p3\right)(3/4)^p.
\tag{4}
\]

The unmatched bit when k is odd does not change this density bound.
The bound tends to zero. For any length cutoff, only finitely many
canonical groups are short; all other cylinders lie in the small
prefix union from(4). Therefore the complete cylinder union has natural
density equal to its disjoint sum. The short groups' cutoff exceptions
form a finite set, while all remaining exceptions lie in that same
small union. Their global upper natural density is zero.

This proves existence of the actual accepted subset's natural density
and justifies(3), including arbitrarily large individual cutoffs.

## 4. Rigorous infinite tails

The integer comparison3^12>2^19 and contracting slope imply

\[
19(S+6+q)<12(S+m+9+2q),
\]

so5q>7S-12m+6. Since2m<=S-1,

\[
5q>S+12.
\tag{5}
\]

For omitted S>L, all final tails therefore have at least

\[
Q_L=\max\left(4,\left\lfloor\frac{L+13}{5}\right\rfloor+1\right)
\]

pairs. To bound their prefix weight, use the regular phase generating
functions

\[
P(z)=\frac{z^2}{8(1-z/2)},\qquad
H(z)=\frac{z^3}{16(1-z/2)}.
\]

The fixed A contributes2^-9, while the two preliminary lists contribute
(1-P(z))^-2. At z=4/3 we have P=2/3 and H=4/9. Restricting to m>=m_0,
and writing r=m_0-1, the exact prefix moment is

\[
J_{m_0}=2^{-9}H(4/3)
\sum_{p\ge r}(p+1)(2/3)^p
=\frac{r+3}{384}(2/3)^r.
\tag{6}
\]

In particular J_1=1/128 and J_3=5/864. Positivity of the coefficients
then gives the exact rational remainder estimate

\[
0\le D_{m_0}-D_{m_0}^{S\le L}
\le J_{m_0}(3/4)^{L+1}4^{-Q_L}.
\tag{7}
\]

The implementation uses the common denominator2^(6L+9) for finite sums;
q_0<=2S and m<=(S-1)/2 imply K_0<6S+9. Every comparison and interval
endpoint is computed from integers and fractions; displayed decimals
are rounded outwards.

## 5. Results and controls

At S=7,m=3, equation(1) gives three groups, each with q_0=4 and depth27.
These are the new cylinders with residues77,304,607,112,449,563, and
128,776,443. They already contribute3/2^27 to the new public subset.

The exact computation through S=256 gives natural densities approximately

\[
D_1=7.21449225871633404754625329781293\ldots\times10^{-7},
\]

\[
D_3=2.66417771982504398307929353902687\ldots\times10^{-8}.
\]

`results.json` records full exact rational bounds and outward-rounded
decimal endpoints. D_3 is the proved strict-gain subset's density; the
full new public gain's natural density is not asserted. The simpler
uniform W-subunion from the arithmetic report lies inside this named
set, so its density must not be added again.

Five test groups independently enumerate small phase compositions,
compare canonical tails with linear integer searches, enumerate binary
prefixes to check(4), and verify exact interval refinement and the first
three cylinder weights. These checks support the implementation; the
uniform proofs above supply the parameter-wide conclusions.

```sh
python3 -m unittest -v collatz_ordinal.even_connector_density.test_density
python3 -m collatz_ordinal.even_connector_density.experiments
```

The original-target, exact-tier, and strict public-exclusion premises are
proved independently in [the arithmetic report](../even_connector_arithmetic/RESULTS.md).
The generic complete parser has a separate [scope and proof](../even_connector/REPORT.md).

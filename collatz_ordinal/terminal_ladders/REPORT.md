# General terminal ladders with a proof-derived logarithmic input bound

## 1. What changes

The previous adaptive grammar fixed its contracting tail length at 2h
and imposed a sufficient multiplier budget. Both restrictions are removed
here. The new grammar admits every original-target descent of the form

\[
W_{\mathbf a,h,q}=
\left(\prod_{i=1}^t1^{a_i}0\right)1^h0(10)^q,
\qquad a_i\ge2,\quad h\ge3,\quad q\ge4.
\tag{1}
\]

The exact affine slope and cutoff decide when a fixed word is a valid
class certificate. A complete, independently total recognizer derives
the word from its input with a finite structural budget. It does not
search arbitrary hierarchy levels or wait for an unproved orbit event.

**Theorem.** Every admitted input has exact minimum frozen-hierarchy tier
t+1. If B=bitlength(n), its full accepted word has length k<6B and the
expanding prefix before its contracting tail has length ell<5B. The
successful tier satisfies t+1<2B. These bounds apply to this grammar;
they are not universal stopping-time or level bounds for Collatz.

The public selector retains the frozen S_3 fallback. It therefore
preserves all cycle-6 public successes and strictly extends them. An
independent finite parameter proof gives its least newly covered grammar
input outside S_3 as 305,147, at exact tier four. No global coverage or
literature-priority claim is made.

## 2. Exact original-target classes

Let m=t+1 be the number of expanding one-even phases, including the final
h phase. Let s be their total number of odd steps and ell=s+m their total
parity length. Their composite multiplier is

\[
\Lambda=3^s/2^{s+m}.
\]

The full word has k=ell+2q and s+q odd steps. Its independently recomputed
affine summary is

\[
F_W(n)=\frac{3^{s+q}n+b_W}{2^k},\qquad b_W\ge0.
\]

If the slope is not contracting, positive original-target descent is
impossible. If D=2^k-3^(s+q)>0, the exact strict threshold is

\[
L_W=\max\left(2,\left\lfloor\frac{b_W}{D}\right\rfloor+1\right).
\tag{2}
\]

The certificate consists of the exact parity cylinder of W restricted
to n>=L_W. Its least eligible representative is recomputed by the prior
compressed checker. Thus (2) describes the maximal descending portion
of the positive residue class above one. No conservative multiplier
factor is needed.

The compressed program uses the earlier acyclic phase/composition/power
nodes. Its independent checker proves the final guard forces every
intermediate parity guard, then verifies the strict threshold at the
least eligible input. The named-family checker additionally verifies
the structural parameters underlying the exact-tier claim.

All pre-tail phases start above one and expand. If u is the tail entry,
the q-pair guard gives

\[
u=1+4^q b,\qquad b\ge1,
\qquad z=1+3^q b.
\tag{3}
\]

Every intermediate tail source starts at least at five. The final z is
also above one, so these displayed words are valid prefixes of stopped
executions, not merely unrestricted affine identities.

## 3. Deriving a finite bound from the input

For any one-even phase with a>=2,

\[
F_a(x)=\lambda_a x+\lambda_a-\tfrac12,
\qquad\lambda_a=3^a/2^{a+1}>1.
\]

Its offset is positive. Hence the actual tail entry satisfies
u>Lambda n. Put beta=(3/4)^q. Equation (3) yields

\[
z=\beta u+(1-\beta)>\beta\Lambda n.
\]

An admitted z<n therefore implies the necessary inequality

\[
\Lambda<(4/3)^q.
\tag{4}
\]

For every a>=2, direct integer algebra gives

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1}\ge(9/8)^{a+1}.
\]

Multiplying over **all** m phases, including the final h phase, gives

\[
(9/8)^\ell\le\Lambda^3<(4/3)^{3q}.
\tag{5}
\]

One small exact inequality supplies useful rational constants:

\[
3^{12}=531441>524288=2^{19}.
\]

It is equivalent to (9/8)^5>(4/3)^2. Cubing that comparison and squaring
(5) prove

\[
2\ell<15q.
\tag{6}
\]

Equation (3) and z<n give 3^q<n<2^B. Raising to the twelfth power and
using the same integer comparison prove

\[
19q<12B.
\tag{7}
\]

Consequently

\[
\boxed{\ell<\frac{90}{19}B<5B},
\qquad
\boxed{2k=2\ell+4q<19q<12B},
\quad\boxed{k<6B}.
\tag{8}
\]

Since 3m<=ell, we also get m<30B/19<2B. All these bounds follow from
the syntax and exact descent of (1). They do not assume that an arbitrary
Collatz input has a descending word of that syntax.

## 4. Complete recognition and independent totality

`recognize(n)` retains n and initializes the pre-tail budget 5B. At a
current checkpoint x it computes a=v_2(x+1). The next phase would consume
a+1 bits, so the parser rejects if that would exceed the original-input
budget. It then evaluates the closed odd-run endpoint and checks that
the following even run has exactly one step.

At the resulting odd entry u>1, let

\[
q_{\max}=\left\lfloor\frac{v_2(u-1)}2\right\rfloor.
\]

This is precisely the largest number of consecutive guarded 10 pairs
available at u. If a>=3 and q_max>=4, the parser computes

\[
z_{\max}=1+3^{q_{\max}}(u-1)/4^{q_{\max}}
\]

and compares it with the retained n. If it is smaller, the parser builds
the exact cutoff certificate and checks that n belongs to it.

**Why the maximal tail is complete.** For all j<=q_max, the actual
endpoints 1+(3/4)^j(u-1) decrease strictly with j. If any permitted q
closes n, q_max closes it as well. If this first nonempty alternating
tail cannot produce an admitted certificate, its next odd run already
has length one, so it cannot be skipped as another legal preliminary
phase of (1). Returning a grammar gap at that delimiter is correct.

If no positive tail is available, another preliminary phase may be
appended. Every such continuation consumes at least three units of the
fixed budget. Thus the measure 5B-consumed strictly decreases and every
input returns. There are at most floor(5B/3)+1 phase reads. Checking the
budget before evaluating a possible final phase preserves completeness
because (8) bounds the entire pre-tail segment, including that phase.

The new exact cutoff can be below or above the canonical positive
residue representative. The containment check is explicit. No argument
requires choosing depth at least bitlength(n); a residue with a lower
cutoff can represent a progression whose least member exceeds its modulus.

## 5. Exact tiers survive removal of the budget

The base-exclusion proof from cycle 6 depends only on a_i>=2, h>=3,
the absence of 00, and the presence of 10101010. It does not require
q=2h or the old amplitude inequality. The q>=4 condition supplies that
alternating separator. The terminal h=5 pumped-seed case and the
one-source expanding slope remain unchanged.

Thus S_0 rejects every admitted class. For the induction on t, the old
hereditary multiplier budget is replaced by a direct fact: all preceding
checkpoints increase, while the same full endpoint satisfies z<n.
Consequently z is below every suffix's original checkpoint too. Every
suffix therefore has its own exact descent certificate.

Lower tiers fail at the necessary lower-level suffix source. At tier
t+1, the suffix succeeds with a prefix of its guarded word. A source
endpoint that has not yet crossed the parent's original n must be a
proper tail checkpoint; it is still 1 modulo 4 and supports the known
10 source. The proved full endpoint crosses n by the finite tail's end.
The parent's returned word is again a prefix of (1).

This proves exact minimum tier t+1 on every admitted cutoff class. The
same structural ordinal call rank below omega squared still applies.
No claim is made that this rank is minimal or a rank on return events.

## 6. Preservation, strict gain, and a fresh reset obstruction

Every cycle-6 grammar word is a word (1) with q=2h>=6 and actual strict
descent, so the new recognizer accepts all its inputs. Both public
selectors use the same S_3 fallback. Therefore the entire previous
public accepted set is preserved.

The least new input outside S_3 is 305,147, with preliminary list
(2,2,2), h=4, q=5. Its full word has 24 steps and endpoint 260,983;
its exact original tier is four. The least raw grammar member is 303,
already handled at tier one. These are parameter minima, not input-scan
claims or statements about the least general S_3 gap. The independent
proof and enumeration are in `../terminal_ladder_arithmetic/RESULTS.md`.

The old reset exclusion cannot simply reuse the removed q=2h guard.
A fresh exact-descent argument proves the same raw-language complement.
For n_j=(2^(6j+2)-13)/9, its first two phases have lengths 2 and
h=6j-1, with second entry u=(3^h-1)/2. Let

\[
q=\left\lfloor\frac{2+v_2(3j-1)}2\right\rfloor=q_{\max}.
\]

The elementary valuation bound gives q<=2j. Since u-1>3^(6j-2), even
the longest tail has endpoint

\[
z>\left(\frac34\right)^{2j}3^{6j-2}
=\frac19\left(\frac{6561}{16}\right)^j
>\frac49\,64^j>n_j.
\]

The middle strict comparison follows from 6561/1024>4. Hence no permitted
tail closes the original target. The next odd-run-one delimiter ends the
preliminary grammar. Every reset input remains a raw gap; some are still
certified by S_3. In particular j=43 supplies a negative control with
four available pairs and a substantial local decrease that remains above
the original start.

## 7. Density and verification

Tail lengths for the same preliminary list and final h give nested
cylinders. Their exact descent cutoffs remove finitely many points in
each such group. `DENSITY.md` proves why the union of those exceptions
has density zero, then derives exact composition counts and rigorous
rational bounds for the total grammar, its increment beyond S_3, and
its gain over the previous public selector. No density of S_3 itself is
assumed. This is an independent arithmetic count, not a finite input
frequency.

Seven root test groups independently replay actual stopped parity words,
compare flat and compressed certificates, check representative lifts,
verify exact frozen tiers and strict new coverage, preserve earlier
families, check the tight input bounds on 20,000 inputs, test malformed
claims and guards, and reject the long local descent that fails the
original target. The finite constructor grid gives 79 contracting
parameter cases. Experiments record 12 explicit families and tier
comparisons, nine reset controls, and nine wrapper controls.

The independent arithmetic minimizer and density module have their own
tests and proofs. The internal formal guard bridge is reported separately
in `../formal_cycle7/`; this executable parser and its complete
implementation are not claimed to be extracted from Lean. The remaining
global obligation is coverage through the residual inputs.

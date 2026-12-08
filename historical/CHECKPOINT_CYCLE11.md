# Cycle 11 checkpoint: guarded even connectors and retained-target clipping

Date: 6 December 2026. This completed checkpoint extends certified
coverage beyond the previous adaptive pure-burst selector, proves exact
frozen tiers for named connector families, counts their natural densities,
and formally bounds actual phase clipping by the original input squared.

## 1. An independently total connector parser

Let P_a=1^a0 (a>=2), T_q=(10)^q (q>=1), and
B=bitlength(n) for the retained original input. The new grammar permits
at most two expanding-list/tail bursts and one maximal even connector
0^b after the first tail, with the explicit guard 1<=b<=B.
It may accept immediately after the connector or start a second
nonempty expanding list at its odd endpoint.

Every successful admitted word has full executed length K<39B;
connector-terminal success has K<31B. These are complete grammar bounds,
not empirical fuel choices. The public wrapper retains the entire
cycle-10 adaptive selector. A parser gap is a coverage gap.

A terminal connector needs guard depth K+1 to preserve its odd endpoint.
A second burst's first parity bit already supplies that guard. Program
summaries now include even-run leaves in a separate new checker; the
earlier program language remains frozen. Independent flat certificates
agree with the compressed compiler. The lower bound n>=2^(b-1)
transports the connector cap to the whole certified class.

## 2. Strict new complete classes

The fixed expanding bridge

\[
A=P_5T_1\,0,\qquad A(n)=(729n+697)/512>n
\]

supports the named words

\[
\left(\prod_{i=1}^{t}P_{a_i}\right)A
\left(\prod_{j=1}^{u}P_{b_j}\right)P_hT_q,
\quad a_i,b_j\ge2,\ h\ge3,\ q\ge4,
\]

with contracting full slope and the exact original-target cutoff.
Their exact frozen minimum tier is t+u+2. Their first tail ends even
above the original input, so they lie outside every old raw pure-burst
grammar. When t+u>=2, they also lie outside the S_3 fallback and
therefore outside the whole previous public adaptive selector.

The fresh base audit uses the unique 00 block and expansion through it;
the earlier no-00 exclusion cannot be reused. Every direct family,
both actual pullbacks, the suffix bank, and the pumped source are
checked in both relevant prefix directions.

Three complete depth-27 classes have exact frozen tier four:

| Preliminary list before A | Preliminary list after A | Residue modulo 2^27 | Exact cutoff | Endpoint after 27 steps at the least member |
|---|---|---:|---:|---:|
| Empty | (2,2) | 77,304,607 | 72 | 74,380,114 |
| (2) | (2) | 112,449,563 | 73 | 108,195,508 |
| (2,2) | Empty | 128,776,443 | 74 | 123,904,729 |

Every positive member of each displayed class exceeds its cutoff.
The parser retains an extra maximal final pair on the third least
member; the uniform 27-step certificate remains valid. No global
minimum-new-input theorem is claimed.

The subfamily P_2^t A P_2^u P_h T_(2h), h>=t+u+3,
contracts uniformly and requires more than h final tail pairs. It
supplies unbounded necessary tail work at each fixed tier. Its strict
new subunion t+u>=2 has exact density
383/(31*65025*2^27), already included in the broader density below.

## 3. Exact density of a proved strict-gain subset

Let m=t+u+1 count regular phases, excluding A, and let S count their
odd steps. For S>=2m+1 the number of phase groups is

\[
m\binom{S-m-2}{m-1}.
\]

The least contracting final tail q>=4 has the finite bound q<=2S.
Canonical groups give disjoint cylinders; larger tails within one
group are nested. A uniform prefix estimate for at most one overlapping
00 occurrence proves natural-density existence and controls all
finite-cutoff exceptions, including the infinite union.

Exact rational sums through S=256 with rigorous infinite-tail bounds give:

| Named subset | Approximate natural density |
|---|---:|
| All named fixed-bridge groups | 7.21449225871633405e-7 |
| Groups with m>=3, hence exact tier at least four | 2.66417771982504398e-8 |

The second row is a strict new subset over the previous public adaptive
selector. It is a lower bound for the lower natural density of the
whole public gain; existence of that full gain's density is not asserted.
The computation uses exact parameter counting, not trajectory sampling.

## 4. The remaining reset obstruction is identified

For even j>=2 in n_j=(2^(6j+2)-13)/9, the first failed tail ends at
E_j=(3^(6j)-1)/8. Its maximal connector has b=v_2(j)<=B=6j-1,
yet Y_j=E_j/2^b remains above n_j.

For j congruent to 6 modulo 8, Y_j is congruent to 1 modulo 4.
Its odd run has length one, so the current required second expanding
phase cannot start. This is an infinite raw grammar gap, without
a claim of an infinite public gap or divergence.

The cap b<=B is genuinely restrictive: the proved family
n=2^a(2^(3^a)+1)/3^(a+1)-1, a>=5, has a P_a T_1 endpoint
2^(3^a-3), followed by a maximal connector longer than B.
The new raw grammar rejects that parse; an unchanged older family
certifies it. Neither the cap nor a raw failure is a global hypothesis.

## 5. Exact clipping with the original target retained

For an even checkpoint x>=N>=1 and b=v_2(x), define

\[
j_*=\operatorname{bitlength}(\lfloor x/N\rfloor).
\]

Then N2^(j_*-1)<=x<N2^j_*. The run crosses strictly below N
exactly when j_*<=b; its chosen endpoint is x/2^min(j_*,b).
For an odd phase start n>1, its maximal odd run ends at
x=3^h a-1, where n+1=2^h a. Increasing odd steps cannot cross N<=n.

The separate executable adapter keeps target, full run, used prefix,
endpoint, and complete maximality guard distinct. It does not change
the frozen hierarchy or make the connector parser clip its full
connector output. A general retained-target record is pointwise;
successful own-input records also produce independently checked
dyadic-class certificates.

The local experiment compared 2,098,175 phase/even-run and retained-target
pairs with direct execution, with zero mismatches. It excludes terminal
phase start 1 under the stopped-execution convention. Large cases verify
that the closed formula need not replay unused even steps.

## 6. Internal mathematical clipping is kernel checked

Lean constructs the bounded internal set of positive crossing times
within the actual maximal phase. It selects the least one when present,
otherwise the full phase length. For every positive target N<=n and
positive odd n>1 it proves:

- The selected length is positive, finite, and at most the full length.
- The endpoint is positive and actually reached; no earlier point
  crosses N or visits terminal 1.
- The selected checkpoint lies in the even run.
- The complete maximal-phase guards remain available.
- fullEndpoint<=selectedEndpoint<=firstEven<n².
- selectedEndpoint<N if and only if fullEndpoint<N.

For N=n the clipped setup belongs to the bounded call graph and decreases
its natural rank. The four-scheme clipped-reset interface is internally
well founded. Source/continuation choices still overapproximate a concrete
selector; no exact intrinsic height for this narrower interface is claimed.

The construction uses internal leastness and classical choice. Equivalence
to Python bit length/division, serialized certificates, compiler semantics,
and the connector coverage proof remain separate refinement obligations.

## 7. Verification and continuation

The combined Python replay passed **29 new groups**: eight parser/compiler,
nine independent arithmetic, seven clipping, and five density groups,
plus four experiment jobs. Earlier recorded Python artifacts are preserved.

The pinned full Lean 4.36.0 replay passed **39 public declarations:
34 theorems and five definitions**, with all 39 representation roots
audited. All 163 recorded hashes from formal cycles 1–10 are preserved.
The kernel axioms remain propext, Classical.choice, and Quot.sound,
under the explicit SetTheory V hypothesis and documented bootstrap.

Cumulative recorded totals are **215 Python groups and 464 audited Lean
declarations: 378 theorems and 86 definitions**. These counts describe
separate recorded cycle suites; they do not claim a new replay of every
historical experiment.

The next candidates permit a direct tail after the connector and
unbounded connector lengths in named expanding bridges. Their current
status and remaining proof obligations are in [NEXT_CYCLE12_NOTES.md](NEXT_CYCLE12_NOTES.md).
The four contracts and universal coverage remain the governing goals.

Component reports and evidence:

- [Parser and compressed checker](collatz_ordinal/even_connector/REPORT.md)
- [Independent arithmetic and exact tiers](collatz_ordinal/even_connector_arithmetic/RESULTS.md)
- [Exact density and infinite tails](collatz_ordinal/even_connector_density/DENSITY.md)
- [Closed clipping specification](collatz_ordinal/phase_clipping/REPORT.md)
- [Internal formal clipping](collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md)
- [Python replay receipt](verification_cycle11/python_receipt.json)
- [Lean replay receipt](collatz_ordinal/formal_cycle11/verification_receipt.json)

Universal Collatz first descent and universal selector coverage remain unproved.

# Cycle 4: repeated transfers with independently decreasing dependencies

## Outcome and exact scope

The four requested contracts are now established for a hierarchy of total
partial selectors and explicit infinite families: the original target is
retained, source guards survive composition, local growth and valuation
resets are permitted inside finite certified work, and recursive calls
decrease independently of the Collatz conjecture.

Each selector returns a valid first-descent certificate or an explicit gap.
The hierarchy is strictly increasing at every finite level for the frozen
base grammar. No fixed finite level covers all positive inputs. The union
of its certified acceptance sets is exactly the pointwise first-descent
set, so universal union coverage remains a substantive missing theorem.

These are mathematical arguments and executable checks. The related
internal Lean results are separately documented in formal_cycle4; they
prove guarded word soundness and fixed-selector descent-or-gap closure,
not the entire Python hierarchy or its strictness theorem.

## 1. Definition of the hierarchy

Let S_0 be exactly the preceding cycle's selector, with fallback disabled.
It is independently total, returns checked certificates or a gap, and
already covers every even input and every input 1 modulo 4 above 1.

For r>=1, Resolve(r,N) first inherits S_(r-1)(N) if that succeeds. Otherwise
N is odd and greater than one. It computes the actual maximal odd/even
phase at N by finite arithmetic and valuations. The resulting current
checkpoint y may be much larger than N.

Drain(r,N,y) keeps N fixed. If y<N it closes the original obligation.
Otherwise it asks S_(r-1)(y) for a source certificate. A gap remains a gap.
An accepted source gives a finite actual word whose full endpoint is
strictly below y. The source word is replayed only as far as its first
visit below N, if any. If no such visit occurs, its endpoint z satisfies

$$
N\le z<y,
$$

and the drain continues at z with the same original N.

The procedure never invokes an unbounded search for a descending orbit.
Every local replay has a supplied, independently checked finite word.
There is no numerical orbit-step fuel argument. The hierarchy level
controls recursive source dependencies, while a separate current-value
measure controls an arbitrarily long sequence of successful transfers.

### Why clipping is necessary

A source can cross the original target and subsequently rise above it
while still ending below its own larger start. For example,

$$
13\to20\to10\to5\to8.
$$

This is a valid source descent from 13, but with retained target 7 the
successful prefix ends at 5. The full endpoint 8 would miss that success.
The implementation therefore checks the original target at every step of
each already finite source word. It stops at 1 as well, since 1<N.

## 2. Independent termination and its ordinal formulation

For fixed r and N, every same-level continuation lowers the positive
current checkpoint. If the initial checkpoint is y_0>=N, there are at most

$$
y_0-N+1
$$

source calls before either crossing the target or encountering a gap.
Each source call is at the lower hierarchy level r-1. Induction on r,
followed by induction on the current value, proves totality without
assuming any Collatz coverage.

The same proof has an explicit ordinal call-dependency rank:

$$
R(r,n)=\omega(2r+1)+n,
\qquad
D(r,N,y)=\omega(2r)+y.
$$

All ranks lie below omega squared. The distinct invocation forms matter:

| Dependency | Strict comparison |
|---|---|
| Inherit a lower selector | R(r-1,n)<R(r,n) |
| Start an arbitrarily large initial phase result | D(r,N,y)<R(r,N) |
| Request a lower-tier source | R(r-1,y)<D(r,N,y) |
| Continue after a successful source | D(r,N,z)<D(r,N,y), because z<y |

The initial phase can reset a finite numeric budget without a uniform upper
bound: its stage coefficient drops. Internal arithmetic in a source can
also grow or reset valuations. Source evaluation has a smaller tier, and
its returned endpoint must lower the caller's current checkpoint.

This ranks recursive invocation dependencies. It is not a rank that
decreases on every interpreter return or every arithmetic step. Returning
to an existing caller does not make a new recursive dependency. The
implementation uses an explicit stack, avoiding a Python recursion-limit
restriction on hierarchy levels.

The base selector's independently proved totality is a premise of this
extension theorem. Calling an assumed-terminating Collatz search a source
selector would not satisfy that premise.

## 3. Every accepted point proof is lifted to a guarded infinite class

Suppose a source begins after p arithmetic steps and has residue depth d.
Let N be the original point. Choose a dyadic depth D satisfying all of

$$
D\ge\operatorname{bitlength}(N),\qquad
D\ge p+d
$$

for every source, and D at least the length of every used parity prefix.
Also require D to exceed the initial full phase length by one bit. This
last bit preserves the phase's odd endpoint and hence the exact maximal
length of its even run, including when the execution clips earlier.

The resulting class is

$$
n=N+q2^D,\qquad q\ge0.
$$

Its least positive eligible member is N. For a fixed prefix with s odd
steps, the corresponding checkpoint changes from y at N to

$$
y+3^s q2^{D-p}.
$$

Thus D>=p+d preserves the source residue modulo 2^d. Every checkpoint is
monotone in n, so each source lower bound, already checked at N, remains
valid on the whole class. The full composed affine endpoint is checked
against the original input variable, not against any intermediate value.

The independent certificate checker verifies the concatenated word,
affine constants, least representative, contracting slope, and strict
original-target margin. Each successful result therefore certifies an
infinite guarded class, not merely its representative.

This conservative lift can be finer than necessary. The companion
recursive_dependencies module pulls every source guard back symbolically
through the accumulated affine prefix and intersects the guards. That
compiler can retain much coarser classes while preserving exactly the
same mathematical obligations.

## 4. Independent witness checks and source provenance

The public witness checker recomputes the actual phase, checks every source
certificate, checks source applicability at the recorded checkpoint, and
verifies target clipping and strict checkpoint decrease. It checks every
required cylinder depth and the final original-target transport.

By default it also replays the claimed lower-tier selector and matches the
source certificate and source name. An arbitrary valid certificate cannot
be relabelled as a level-zero source. This is separate from ordinary
arithmetic soundness.

An explicitly requested arithmetic-only mode permits supplied valid source
certificates without asserting that the deterministic hierarchy selected
them. Its result records that provenance was not checked. Internally
generated witnesses use this arithmetic check after obtaining their sources
from the actual lower-tier calls. Public strict checks then independently
validate those origins.

A valid supplied top-level proof need not be byte-identical to the canonical
resolver output if the resolver could inherit an earlier certificate; its
successful membership at the claimed tier is nevertheless sound.

Malformed transport structures are rejected. Tests distinguish a sound
flat affine certificate from a proof object that loses a claimed source
guard: flat soundness alone does not justify its annotated dependency.

## 5. Strict separation of every finite level

Let

$$
W_{t,h}=(110)^t1^h0(10)^{2h},
\qquad t\ge0,\quad h\ge\max(59,t).
$$

The companion recursive_families report proves that every positive member
of this word's exact parity cylinder is rejected by S_t and accepted by
S_(t+1). The minimum successful tier is exactly t+1.

Write A_r for the certified acceptance set of S_r, excluding terminal
input 1. These are acceptance sets, not function domains: every S_r is a
total partial-certificate selector on the positive integers. The result is

$$
A_r\subsetneq A_{r+1}
\qquad\text{for every finite }r.
$$

The proof checks the complete frozen base grammar, including its
one-phase lookup and every seed-27 suffix. The leading 110 phases expose
successively nested unresolved targets. After the long odd phase, the
guarded 10 sources have a decreasing recursion parameter and a uniform
composite endpoint bound. The successful recursive source returns a prefix
of the specified word, so its caller's remaining sources are demonstrably
available.

For h>=59, the t=0 family is outside S_0 but inside S_1 and needs strictly
more than h, and at most 2h, actual source calls before the original target
is crossed. This establishes unbounded necessary transfer work at fixed
tier one; the level is not simply an orbit-step budget.

The theorem is about the frozen hierarchy. Changing the base grammar can
change its exact minimum tiers. It does not exclude every possible ranking
method, and it does not produce a single positive input missed by all tiers.

## 6. Relative completeness is conditional on an actual descent witness

If n>1 has a first-descent witness within T shortcut steps, then S_T(n)
certifies it. Here is a proof by induction on T.

If inheritance succeeds, the claim holds. Otherwise the initial phase
makes positive arithmetic progress. If it spans the known crossing,
clipping closes the target. If not, the current value y is on the known
orbit before that crossing, is at least n, and has a descent witness to
the original endpoint in at most T-1 remaining steps.

The induction hypothesis therefore supplies the requested source at tier
T-1. If its finite word spans the original crossing, clipping catches it.
Otherwise it advances a positive number of steps along the same known
segment and leaves a shorter witness of at most T-1 steps. Induction
therefore prevents every subsequent lower-tier gap. The finite witness
and the independently established drain totality force closure.

Together with certificate soundness this gives

$$
\boxed{
\bigcup_{r\ge0}A_r
=
\{n>1:\exists T\ge1,\ C^T(n)<n\}.
}
$$

This is the pointwise first-descent set, not automatically the terminating
basin. A certificate for one n can end at a smaller input whose subsequent
behavior is not established by that certificate alone. Universal first
descent would imply Collatz termination by strong induction on n.

Searching increasing levels until success does not become independently
total on all positive inputs merely because each separate level is total.
The missing constructive target is an independently justified successful
level bound for every input, or another genuine coverage theorem. The
strictness theorem has already ruled out a fixed finite level for this
unchanged base.

## 7. Exact executed evidence

All ten test groups pass, including negative target controls, source
provenance, malformed data rejection, preservation of every source guard
on lifted inputs, the phase endpoint bit, conditional finite-witness
completeness, deep explicit-stack execution at level 1500, and the
unbounded-work family.

The finite audit of all 99,999 inputs from 2 through 100,000 gives:

| Maximum tier | Certified inputs | First gap |
|---:|---:|---:|
| 0 | 93,236 | 159 |
| 1 | 97,326 | 327 |
| 2 | 98,927 | 495 |
| 3 | 99,546 | 703 |

At tier 3 there are 453 gaps in this finite range. No asymptotic density,
universal coverage, or numerical verification record is claimed.

Concrete new certificates include:

- 159 at tier 1, in 21 steps, ending at 122.
- 327 at tier 2, in 21 steps, ending at 250.
- 1819 at tier 3, in 61 steps, ending at 1067.
- 116507 at tier 3, in 104 steps, ending at 59173.

The reset family audit checks its first twenty parameters through tier 4.
Thirteen receive certificates and seven remain gaps. This finite evidence
does not prove the parameter-uniform reset-family goal.

The experiment records also check eight strict hierarchy examples with
minimum levels one through eight, and include independently rechecked
witness objects for the diagnostic inputs.

## 8. Reproduction

From the research root:

    python3 -m unittest -v collatz_ordinal.repeated_transfer.test_closure
    python3 -m collatz_ordinal.repeated_transfer.experiments

The main APIs are resolve(n,level), select_certificate(n,level),
check_witness, and dependency_rank. The source selector remains frozen.
Every reported success has an independently accepted affine transport;
every failure stays an explicit coverage gap.

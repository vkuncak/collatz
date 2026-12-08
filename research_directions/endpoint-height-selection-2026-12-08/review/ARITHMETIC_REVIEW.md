# Independent review of endpoint candidates and the full-exposure target

Date: 8 December 2026. Reviewer: arithmetic direction, separate from the
strategy and dynamics authors. The exact final input versions are bound
in arithmetic_review.json.

**Disposition: accepted with the stated hypotheses.** The candidate proof,
both dynamics notes, their report fragments and drivers, and the root
selection note and fragment have been read. No mathematical defect was
found. The companion arithmetic proof is an authored dependency of this
reviewer, so it is not represented as an independently reviewed result
in this receipt.

## 1. Candidate carry and reduced ratios

The band endpoints retain the actual initial carry. Dividing by the
critical terminal coefficient gives a corridor for epsilon(Y) minus e_p,
with lower phase terms 2/(3 Gamma) and 7/(9 Gamma_p). The inherited
rotation calibration therefore gives the displayed strict lower bound
on carry added after the certified prefix. Removing the initial visit
leaves 4/(9 Gamma_p), which is still positive; this is the term needed
by the separate cutoff-nine ledger.

The shifted candidate cofactor is Q(Y-1)-E, with Q a power of two and
E odd. Its central placement gives positivity and the strict bound
M(Y)>Qw. For two distinct odd labels, their even difference Delta has
an odd common divisor with M(Y), so that divisor is at most Delta/2.
This justifies the factor two in the reduced-coordinate lower bound.
The bound remains strict even when both labels are at the interval
endpoints. The bit-length statement is an integer consequence of
coordinates strictly greater than 2 raised to the terminal precision.

The candidate count includes both closed interval endpoints: each of
the two classes modulo six contributes at most floor(w/6)+1 labels.
The proof and fragment treat zero or one label without inventing a pair.
Two alternative labels are never used as simultaneous actual orbit
relations. The theorem also does not restrict arbitrary signed
combinations of genuine prefix rows.

The independent controls include a sharp generic family. With odd g,
Q a power of two, w=2g and eta=g/Q, its two cofactors reduce to
(2Q+1,4Q+1). Thus the minimum reduced coordinate approaches the proved
2Q threshold, despite a real ratio below two and nontrivial odd gcd.
These are algebraic boundary controls, not prescribed-source candidates.
They are different from the author's complete base-band enumeration.

## 2. The full-exposure ledger

The new partition stops after visits p through n-1, inclusive. Its
cost is e_n-e_p and its baseline contains exactly m visits. The initial
visit is included once; no initial-visit subtraction belongs in this
all-charge upper ledger. The final visit is also included once.
The crossing of the final truncated block need not be observed, and
neither a valuation nor a guard at n+1 occurs in its cost.

The terminal prices are inherited local inequalities. Their proof
uses the original phase and positive internal valuations and is
independent of the old exposed cut. Summing those prices over the new
partition is therefore legitimate. Its charged class has no entry
cutoff. Full actual survival through n supplies the original barriers;
an endpoint inequality alone would not supply those guards.

The strict full-band lower bound and the all-charge upper ledger give
exact slopes 5711/4860000 and 10193/2430000 for the weighted and count
criteria, with intercept 201053/30000. Their first positive integer
arguments are 5704 and 1598. These are conditional exclusion criteria,
not estimates established for the source.

The optional cutoff-nine ledger uses a different charged subset on
this same new interval. The old first stop is before the old q, hence
also before the new cut. Replacing its remaining length by m-1 in
the inherited phase-compensated proof gives precisely the stated
slope and boundary. Subtracting the initial visit from the lower
band leaves the positive 4/(9 Gamma_p) term. The two exact additional
thresholds are 42047 and 747. No implication between the two different
weighted premises is assumed.

The independent formal controls use constant terminal slack one,
five or thirty-one after the certified prefix, with the original
source power and C_0=13. Their first new valuation differs from the
actual one, so their formal scope is explicit. They verify the complete
telescoping and both boundary visits without running the author's
profile generator. At slack one, restarting a new tail at the old q
would overcount the final weight by 79648. This directly checks why
the new partition is not the old ledger plus a separately restarted
tail.

The independent shortcut-step replay confirms that the actual base
first descends at time 435, whereas its first odd checkpoint below the
target is checkpoint 216 at time 436. It makes no actual full central
survivor claim.

## 3. The incoming-state correction

The auxiliary dynamics note retains the full incoming cofactor in
h=v_2(y_q+1). Its next h-1 valuations are one and its h-th valuation
is at least two. The exact positive-impulse identity has internal
indices q+1 through n-1; the final valuation at n is absent from this
future carry sum.

Consequently h<t supplies the stated positive correction, while h=t
attains the lower carry value and supplies no positive correction.
The boundary still needs exact terminal oddness. The displayed formula
for the final endpoint at h=t includes the full final valuation and
has the correct exponent M-t. Under the retained critical total,
h>t would force all t valuations to be one, contradicting M>t.

The correction is a bounded term, less than 2/3 under the original
guard. The proof does not add restarted lower bounds at overlapping
indices. Its last proposed occupation route would require distinct
positive impulses and a new source theorem; that theorem is not claimed.
The independent checks target h<t with exact equality, h=t with exact
terminal oddness, and h>t with total t, using separately labelled
ordinary positive odd starts.

## 4. Root anchor count, precision and nonvanishing

Every charged block supplies a distinct terminal with slack at most
five. A terminal at most n-15 has fifteen subsequent guarded steps.
The integer comparison 3^15<2^24 bounds their total by 29, so some
valuation is one. The final usable witness may end exactly at n;
no n+1 guard is introduced.

Only fourteen allowed terminal positions lie after n-15. Strict
weight excess requires floor(21000m/100304)+1 blocks. Removing these
fourteen positions and the ceil(L/3)-p early positions gives exactly
the root note's two count formulas. The comparison

    21000m/100304 - (ceil(L/3)-2)
      >= (25696L-606784)/300912 > 0

is correct for L>=163 and proves the late count is positive. The
final truncated block is counted once. A fourteen-step all-two
formal word at the original phase a=23, starting at slack five,
remains guarded and ends at slack zero; the independent control
shows why silently shortening the witness window to fourteen would
not follow from this envelope.

The lattice range starts at the witness's incoming precision and
extends to P_n. This establishes applicability and a coefficient
representation, without a small coefficient or small-height bound.
The proposed box with height floor(B/[K(r+2)]) would contradict the
proved direct-pair certificate if it existed with the required odd
coprime coordinates. Its existence from heavy charge is explicitly
left open. The many anchors do not provide independent residues.

At the counted late anchors, P_n<4L and a>=ceil(L/3) imply
2^ceil(B/2)<=2^(2L)<3^(L+a+2). The ordinary short vector therefore
has strictly positive source expression. This handles nonvanishing
at the enlarged precision. Even reduction loses its exact number
of dyadic bits; a new row representation still needs the witness
range at the lower precision.

The independent negative control at the base exponent and the early
anchor p=16 shows that the generic full-precision box can contain
(1,-3^181). This is an exact-zero pair, with no claim that the base
actually survives to the declared endpoint. It illustrates why a
late-anchor restriction cannot simply be dropped from this particular
nonvanishing argument; the stated cutoff is not claimed to be optimal.

## 5. Verification and limits

The accompanying driver uses exact integers and rational numbers.
Its independent controls are recorded separately in arithmetic_controls.json.
The strategy and dynamics canonical receipts were inspected and all
their input hashes checked. Their 483 and 4218 assertions are not
added to the independent review total, and their drivers were not
replayed by this review.

The receipt binds the final reviewed proofs, fragments, drivers and
receipts, the root selection files, the necessary inherited sources,
and this review's driver and controls. A control-character scan
covers the bound text sources. No authored stable file, report,
Git state or frozen component was changed by this review.

The uniform conclusions rest on the ordinary proofs. Finite controls
do not establish the missing actual-source charge estimate, small-pair
selection, other endpoint cases or universal coverage. No external
peer review, historical-suite replay, Lean replay or nonbase full
trajectory is claimed.

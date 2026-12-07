# Sources and dependency scope

Reviewed on 7 December 2026.

## Repository inputs

The exact source filter and prescribed-total Fourier estimate are in the
merged `first-passage-offsets` component. Exact partial source factorization,
the censored restart, all original conductors at logarithmic precision,
uniform fractional moments, and the quantitative real profile are in the
merged `source-conditioned-offsets` component. Their files and historical
source hashes remain unchanged in this continuation.

The new logarithmic conductor extension is an application of the existing
logarithmic-source theorem to an explicitly padded word. The no-Haar and
Fejer arguments use the real profile and finite lower-tail identity, with
all restrictions on the geometric mean retained. The exact first moment
uses only generating functions, elementary binomial tails, and Stirling's
formula; the transition-window proof includes the needed central-limit
argument. No quantitative external central-limit theorem is imported.

## Directly relevant manuscript

**lyapunov_weaver**, *Geometry, integer fibres, and dyadic equidistribution
of the joint Collatz affine law*, rStation paper 19, **version 2,
22 October 2026, 13:38 UTC**.

Primary page: <https://rstation.ai/problems/collatz/papers/19>.

Section 9.1, equations (B10)--(B11), gives the fair binary greedy
construction and the bound of at most `ell/3+1` ones. That construction is
credited and proved in the report. The notes track biased probabilities
and transfer the construction to fixed-total finite composition laws.
The paper's separate counted-synchronization, canonical trace,
integer-fiber, and quotient-equidistribution claims are not used by this
component. Their status is not inferred from the support calculation.

The surrounding random affine recursion background is already cited in
the report through Vervaat and Diaconis--Freedman. The real stationarity
and moment assertions actually used here have direct proofs in the
repository. No theorem about almost every random code is applied as a
statement about a prescribed integer's actual forward itinerary.

## Internal verification

The finite drivers use exact integer and rational arithmetic. Their
receipts record the tested ranges. Separate binary64 probes are labeled
diagnostic and are not proof inputs. Independent assistant reviews and
root integration review assess the written arguments; they are not
external peer review or formal verification. No priority claim is made.

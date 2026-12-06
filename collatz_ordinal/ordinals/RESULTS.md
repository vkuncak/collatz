# Ordinal calibration and the role of branching

These are ordinary mathematical proofs with executable finite checks. They are
not presented as kernel-checked theorems in Jech's internal set universe.

## 1. The terminating Collatz component

Use the ordinary map, stopped at 1. On its basin B, let tau(n) be the least
number of ordinary steps to 1. This definition is legitimate on B; extending
its totality to all positive integers would require the conjecture.

The unique immediate successor of n>1 has tau(n)-1 remaining steps, so the
well-founded relation rank is exactly tau(n), by induction on tau(n). Since
tau(2^k)=k for every natural k, the height is omega. This is an unconditional
statement about B, not a proof that B contains every positive integer.

## 2. Exact rank of arbitrary finite copying

First use an independent, total countdown model. A state is a finite multiset
of natural numbers k. An occurrence of 0 may be erased. An occurrence k>0 may
be replaced by any finite number of occurrences k-1, including none. Set

    P(M) = omega^K m_K + ... + omega m_1 + m_0.

Every move lowers its highest changed coefficient, so P strictly decreases.
To prove exactness, use well-founded induction on P. Every child P' is lower,
and therefore P'+1 <= P. For the opposite inequality:

* If m_0>0, erasing one zero gives exactly the predecessor P-1.
* Otherwise let k>0 be the least occupied rank. Write
  P=A+omega^k*m_k, with A containing only higher exponents. Replacing one
  rank-k occurrence by t rank-(k-1) occurrences gives
  A+omega^k*(m_k-1)+omega^(k-1)*t. The successor ranks of these children,
  as t ranges over the naturals, have supremum P. This includes k=1.

Thus P is the exact transition rank. Every finite Cantor polynomial below
omega^omega occurs, so a root choosing any multiset has rank omega^omega.
Substitute tau(n) for countdown ranks on the Collatz basin to obtain the
expanded computation in the plan. Powers of two supply every countdown rank.
On the full positive carrier the root relation is well-founded iff Collatz:
termination gives the rank above; a nonterminating trajectory gives an
infinite branch by always choosing one replacement copy.

## 3. A finite-copy control

If each replacement is restricted to at most c copies, define

    w_0=1,  w_(k+1)=1+c*w_k,  W(M)=sum_(k in M) w_k.

Every permitted move lowers W by at least 1. Choosing exactly c copies
lowers it by exactly 1, so W is the exact natural derivation rank. Explicitly,
w_k=k+1 when c=1, and w_k=(c^(k+1)-1)/(c-1) when c!=1 (including c=0).
The implementation checks this formula against the recursively enumerated
transition rank on small finite states. This isolates the effect of allowing
unbounded branching at a single occurrence: the uncapped construction can
have a transfinite state rank, whereas each fixed cap has natural ranks.

## 4. Finitely branching termination has natural state ranks

In any well-founded relation with finitely many immediate successors per
state, each state has a natural rank. Well-founded induction proves this:
all successor ranks are natural by the induction hypothesis, and the maximum
of finitely many successor ranks plus 1 is natural. A state with no successor
has rank zero. Consequently a stopped deterministic Collatz computation and
a terminating finite-string, finite-rule rewrite computation have finite
intrinsic ranks at every individual state.

The ten-rule subsystem admits strings Lf^kR of derivation length k, so its
global height is exactly omega. A convenient ordinal interpretation of its
states can have a much larger range without being its exact relation rank.
Likewise, Goodstein-style ordinal assignments can be useful for proving
termination even though a terminating deterministic run has finite length.
Relation rank, the range of a proposed certificate, and proof-theoretic
strength are three different notions. Nothing here supplies a
proof-theoretic ordinal for Collatz.

## Executable scope

polynomial.py represents finite Cantor polynomials, compares them, and
implements the countdown-copy transitions. It does not compute unknown
Collatz stopping times or turn a bounded test into a transfinite proof.
Run from the research bundle root:

    python3 -m unittest collatz_ordinal.ordinals.test_polynomial -v

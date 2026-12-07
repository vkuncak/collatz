# Actual parity sequences through the residual index r=12

## Exact outcome

The actual shortcut trajectories of

\[
N_r=2^{L_r}-1,\qquad L_r=2\cdot3^r+1,
\]

were computed for r=1,...,12. In every case the first coefficient
crossing is also the first actual descent below the original N_r.
The new cases r=9,...,12 extend the previous eight actual-prefix checks.
Every trajectory was additionally followed through the first 4L_r steps
after the common checkpoint H_r, retaining its exact maximal phase list.

The proposed 4L-tail condition

\[
\boxed{a_r(4L_r)\le\lfloor17L_r/8\rfloor}
\tag{1}
\]

passes all twelve cases. Here a_r(q) is the number of odd inputs in the
actual q-step tail starting at H_r. In contrast, the stronger balanced
3L-tail condition 2a_r(3L_r)<=3L_r fails at r=4,6,7,8,9,11.
At r=6 the first coefficient crossing itself occurs 28 steps after
the 3L-tail endpoint. Thus a uniform claim of crossing within 3L tail
steps is already false.

These are finite computations. They do not prove (1) for all r or
provide an induction between residual indices.

## 1. First crossing versus first actual descent

The actual checkpoint is

\[
H_r=C^{L_r+6}(N_r)
=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=\begin{cases}29&r\text{ odd},\\13&r\text{ even},\end{cases}
\]

with L_r+2 odd steps already taken. This formula and the actual counts
were checked independently at every computed index. Let t,s be the
total step count and odd count at the first coefficient crossing, and
put q=t-(L+6), a=s-(L+2), D=q-2a. All the t values in the following
table are also the first actual descent times.

| r | L | First crossing t | Odd count s | Tail length q | Tail odd count a | Tail balance D |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 7 | 15 | 9 | 2 | 0 | 2 |
| 2 | 19 | 56 | 35 | 31 | 14 | 3 |
| 3 | 55 | 135 | 85 | 74 | 28 | 18 |
| 4 | 163 | 604 | 381 | 435 | 216 | 3 |
| 5 | 487 | 1,823 | 1,150 | 1,330 | 661 | 8 |
| 6 | 1,459 | 5,870 | 3,703 | 4,405 | 2,242 | -79 |
| 7 | 4,375 | 17,075 | 10,773 | 12,694 | 6,396 | -98 |
| 8 | 13,123 | 50,085 | 31,600 | 36,956 | 18,475 | 6 |
| 9 | 39,367 | 151,442 | 95,549 | 112,069 | 56,180 | -291 |
| 10 | 118,099 | 448,733 | 283,119 | 330,628 | 165,018 | 592 |
| 11 | 354,295 | 1,357,031 | 856,191 | 1,002,730 | 501,894 | -1,058 |
| 12 | 1,062,883 | 4,044,912 | 2,552,055 | 2,982,023 | 1,489,170 | 3,683 |

Every crossing has been checked with exact integer powers:

\[
t=\operatorname{bitlength}(3^s),\qquad
N_r(2^t-3^s)>s3^{s-1}.
\tag{2}
\]

The second inequality is the established coarse exceptional-size test
N_r>tau(s), and therefore confirms the use of the first-crossing
descent theorem at the actual observed event. The code also independently
locates the first state below N_r. It does not infer the event merely
from a multiplier or from the sufficient size theorem.

For r>=4 the observed odd counts also fit the single uniform Rhin budget

\[
s\le2^{\lfloor(10L_r-133)/143\rfloor}.
\]

The smaller three cases are covered by (2) and by the previously computed
finite envelopes; the simple uniform budget alone does not certify their
observed odd counts.

## 2. The concrete tail-density target and its failed stronger version

At any tail length q, define the actual imbalance

\[
D_r(q)=\#\{\text{even inputs}}-\#\{\text{odd inputs}\}
       =q-2a_r(q).
\]

The proposed condition (1) is exactly D_r(4L)>=-L/4. The column
M_4=17L-8a_r(4L)=L+4D_r(4L) gives its integer margin.

| r | a_r(3L) | 3L-2a_r(3L) | a_r(4L) | M_4 | Minimum D_r(q), 0<=q<=4L |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8 | 5 | 11 | 31 | 0 |
| 2 | 25 | 7 | 34 | 51 | -2 |
| 3 | 78 | 9 | 108 | 71 | -2 |
| 4 | 248 | -7 | 328 | 147 | -17 |
| 5 | 728 | 5 | 987 | 383 | -34 |
| 6 | 2,230 | -83 | 2,971 | 1,035 | -139 |
| 7 | 6,599 | -73 | 8,798 | 3,991 | -121 |
| 8 | 19,698 | -27 | 26,179 | 13,659 | -54 |
| 9 | 59,107 | -113 | 78,726 | 39,431 | -321 |
| 10 | 176,895 | 507 | 236,080 | 119,043 | -207 |
| 11 | 532,114 | -1,343 | 709,137 | 349,919 | -1,718 |
| 12 | 1,592,503 | 3,643 | 2,123,480 | 1,081,171 | -45 |

The failed balanced-3L rows do not all mean that crossing occurs later
than 3L. That balance condition is sufficient but stronger than necessary.
The r=6 row separately supplies an actual late crossing, since
q=4,405>3L=4,377.

Condition (1) is connected to a proof target rather than chosen solely
as a description of these values. It gives at time 5L+6 an odd count
at most (25/8)L+2. The strict integer comparison 3^25<2^40 forces
the coefficient below one by that time. The established first-crossing
threshold can then control the offset, with the finite small cases handled
separately. A uniform proof still has to establish (1) for the actual
trajectory; this computation does not establish it from the parameter's
formula or from a probabilistic model.

## 3. What the new prefixes say about recurrence attempts

Let alpha=log_2(3) and delta=t-alpha*s at the first crossing, so
0<delta<1. The exact identity

\[
\boxed{(2-\alpha)s=L-2-D_r(q)+\delta}
\tag{3}
\]

explains how crossing-count deviations depend on actual parity imbalance.
If D were small compared with L, then s/L would be close to
1/(2-alpha), approximately 2.4094. The table is consistent with that
scale in its larger cases, but it supplies no uniform discrepancy bound.
Equation (3), rather than a fitted recurrence between different r values,
is the useful exact relation.

A simple constant-correction recurrence s_(r+1)=3s_r+c is false in
these data. The corrections for r=8->9->10->11->12 are respectively
749, -3528, 6834, and -16518. Neither their signs nor their sizes give
an induction. The observed longest odd run after the initial Mersenne
run reaches 22 at r=11; the stored run histograms are finite controls,
not a universal upper bound on run lengths.

The separate structural theorem in `../structure/STRUCTURE.md` gives
the precise recurrence for finite parameter residues. On either parity
branch r=2u+epsilon, the H checkpoint is a 2-adic isometry in u.
Thus the actual tails for distinct indices of the same parity share
exactly v_2(r-s)-1 initial bits. All 30 same-parity pairs among these
twelve indices agree with that exact formula. In particular, shifting
r by two changes the very first post-H bit; the next trajectory is not
obtained by simply copying a common post-H prefix.

The structural classifier also permits arbitrarily long initial odd
tails at suitable parameter classes. That fact does not refute a density
bound at the much larger parameter-dependent length 4L. It does rule out
justifying the target by a fixed universal maximum on the observed run
lengths.

## 4. How the actual sequences are represented and verified

The engine starts from the full integer N_r and follows its actual map.
At an odd state n it computes

\[
a=v_2(n+1),\qquad
v=3^a\frac{n+1}{2^a}-1,\qquad b=v_2(v),\qquad n'=v/2^b.
\]

This is the complete actual phase 1^a0^b, with both maximality guards
enforced by the valuations. Odd portions increase the coefficient and
even portions decrease it; the engine locates the first crossing inside
the relevant even portion. It likewise locates the first actual descent
inside an even portion. No prefix before either event is skipped in the
comparison.

A 64-bit fixed-point interval for log_2(3) is proved using exact rational
atanh series and an explicit remainder. At every phase it certifies
ceil(s log_2 3); an ambiguous interval would trigger an exact integer-power
fallback. The observed event is additionally checked by the direct power
identity in (2). No floating-point logarithm determines a parity bit or a
crossing.

The receipt contains:

- all twelve compressed complete-phase traces, containing 1,594,289
  maximal phases in total;
- SHA256 hashes of the canonical unsigned-LEB128 phase data, parity-byte
  prefixes, and exact checkpoint integers;
- independent elementary Python replay of every stored step for r<=8,
  and agreement with all eight previously published parity-prefix hashes;
- an additional independent 256-step elementary replay from each actual
  H_r checkpoint, checked against the compressed trace where it overlaps;
- exact 3L and 4L odd counts, imbalance extrema, run histograms, and
  comparisons of the actual states with the original input;
- explicit completion status, with all twelve requested
  crossings and checkpoints reached.

The compressed phase file may include the rest of its last maximal even
run after the final requested time. Event records give exact truncation
times, and the reader uses those recorded counts. The first three
256-bit readable tail blocks continue beyond the short 4L windows by
the independently checked elementary replay.

## 5. Reproduction and readable extraction

The accelerated computation requires a C++17 compiler and GMP. All other
code uses Python's standard library. From this directory, run

```sh
python3 trajectories.py --r 1 2 3 4 5 6 7 8 9 10 11 12
```

The default resource limits are 20L+100 total steps and 600 seconds
per index. Reusing unchanged engine outputs avoids recomputing the actual
large integers while rerunning the Python validations:

```sh
python3 trajectories.py --reuse --r 1 2 3 4 5 6 7 8 9 10 11 12
```

`PREFIXES.md` displays all twelve actual 256-bit tails, grouped into
64-bit lines. The receipt also stores both 128- and 256-bit readable
versions. To extract a chosen actual prefix or phase list:

```sh
python3 read_trace.py bits --r 12 --canonical --length 256 --plain
python3 read_trace.py bits --r 12 --start 1062883 --length 128
python3 read_trace.py runs --r 12 --start 0 --length 20
```

Step and phase offsets are zero-based. The reader verifies the stored
phase hash before extraction and refuses requests outside the recorded
trace, except for the explicitly stored 256-step canonical replay.
The compiled executable is ignored by version control; the source,
receipts, and all twelve compact traces are retained.

No larger r values were attempted. The r=12 engine took approximately
77 seconds in this environment; the r=11 run took approximately nine
seconds. These timings are operational observations, not deterministic
parts of the mathematical receipt.

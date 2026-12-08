# Follow-up candidate: inverse families at every ternary depth

Date: 8 December 2026.

**Status: next theorem candidate.** Its algebra was checked in discussion
between the arithmetic and dynamics directions, but it is **outside the
current independently hash-bound theorem set and is not used by the
current proofs or report**. This file preserves the proposed statement
and derivation for the next task. No new checker or independent review
is claimed for this candidate.

Provenance: the dynamics direction (`charge_potential`) proposed the
recursive inverse prefix below; the arithmetic direction (`source_inverse`)
checked its residue cases and supplied the exact linear length bounds
using `8<9`. The lead requested this durable provisional record before
freezing the present checkpoint.

## 1. A recursive prefix depending on the ternary depth

Retain the shortcut map `T`, the positive sufficient set
`S={x:x=20 mod27}`, and inverse operations

\[
E(z)=2z,\qquad O(z)=(2z-1)/3,
\]

written in order of application. Fix `N>=3` and put `k=N-3`.
Begin at 20 with the inverse prefix `EE`, whose value is `Z_0=80`
and whose length is `D_0=2`. For `i=0,...,k-1`, append
`O E^(v_i)`, choosing

| Current `Z_i mod81` | `O(Z_i) mod27` | `v_i` |
|---|---|---|
| 80 | 26 | 0 |
| 53 | 8 | 6 |
| 26 | 17 | 12 |

These are the only three lifts of `Z_i=26 mod27`. Since
`2^6=10 mod27` and `2^12=19 mod27`, each row returns the value to
26 modulo 27. In particular every odd inverse is integral and positive.
The recursion is

\[
Z_{i+1}=2^{v_i}(2Z_i-1)/3,
\qquad D_{i+1}=D_i+1+v_i.
\]

Let `P_N` be the resulting prefix, `D=D_k`, and `Z=Z_k`.
It has exactly `k` odd inversions and

\[
D\le2+13k,\qquad Z=27U-1,\quad U=(Z+1)/27\ge1.
\tag{1}
\]

Every inverse word has affine form
`P_N(x)=(2^D x-C)/3^k` with an integer `C>=0`. Hence for the
entire source progression `x=20+3^N s`, `s>=0`,

\[
\boxed{P_N(x)=27(U+2^D s)-1.}
\tag{2}
\]

This is a positive integer. The inverse-integrality lemma in the
current arithmetic note therefore supplies every preceding inverse
guard. The recursion is defined from the base value 20, but (2)
retains the actual source parameter; it does not assume independently
chosen parity bits at that source.

## 2. Proposed smaller-S certificate and exact size budget

Choose an integer

\[
r\ge\max(3,2D-3k)
\tag{3}
\]

and require positive integral `w` and nonnegative integral `s` with

\[
\boxed{U+2^D s=3^{r-2}w,\qquad 2^r w\equiv7\pmod9.}
\tag{4}
\]

Appending `O^r` to (2) would give the exact positive states

\[
O^j(P_N(x))=2^j3^{r+1-j}w-1
\quad(0\le j\le r)
\]

and the proposed target

\[
\boxed{y=3\,2^r w-1\in S.}
\tag{5}
\]

The full affine expression is

\[
y=\frac{2^{D+r}x-
       \bigl(2^r C+3^k(3^r-2^r)\bigr)}{3^{k+r}}.
\tag{6}
\]

Its subtracted constant is strictly positive for `r>=1`. Condition
(3) gives `2(D+r)<=3(k+r)`, so the exact integer comparison

\[
2^{2(D+r)}\le8^{k+r}<9^{k+r}=3^{2(k+r)}
\]

makes its slope strictly smaller than one. Thus the proposed complete
certificate has `0<y<x` and `T^(D+r)(y)=x` with the reversed parity
word. Membership, positivity and strict size are separate conditions
in this derivation.

A uniform choice avoiding logarithms or a search is

\[
\boxed{r=4+23k.}
\tag{7}
\]

Indeed `2D-3k<=4+23k` by (1). This choice would give the bounds

\[
\boxed{D+r\le6+36(N-3),\qquad
       k+r=4+24(N-3).}
\tag{8}
\]

They bound the certificate length and odd count **on the selected
progressions**, not the lengths needed for arbitrary sources at that
ternary depth.

## 3. Exact source classes and every expanding depth

For fixed `N` and an eligible `r`, condition (4) specifies one class

\[
s\equiv\bigl(7\,3^{r-2}2^{-r}-U\bigr)2^{-D}
\pmod{3^r}.
\tag{9}
\]

Equivalently, choose the unit `beta=7*2^(-r) mod9` and impose
`U+2^D s=3^(r-2) beta mod3^r`. This fixes the exact valuation
`v_3(U+2^D s)=r-2` and the required normalized unit. It has
infinitely many `s>=0`; positivity of `w` then follows from `U>=1`.
The corresponding source modulus is `3^(N+r)` and the target step
is `27*2^(D+r)`.

For every additional prescribed expanding depth `h>=1`, the exact
initial word `(111100)^h` imposes

\[
s\equiv-405(17\,3^N)^{-1}\pmod{64^h}.
\tag{10}
\]

The moduli in (9) and (10) are coprime. Thus the proposed rule has
one nonempty joint source progression modulo `3^(N+r)64^h` for
every such `N,r,h`. For `N>=12`, these sources lie in the residual
family of the present checkpoint. One may express the same merger
from `F^h(x)` by first undoing the expanding prefix with
`(EEOOOO)^h`; that undoing is not an additional size gain.

At `N=3`, the construction has `k=0`, `P_N=EE`, `D=2`, `U=3`
and the choice (7) gives `r=4`. Its class is `s=42 mod81`, yielding

\[
x=1154+2187v,\qquad y=911+1728v,\qquad v\ge0.
\]

The inverse word is `EEOOOO`, so this boundary case recovers the
already known inverse of `111100`; it is a calibration, not a new
base-family claim.

## 4. Scope and next verification task

The proposed extension supplies selected certificate families at
unbounded ternary depth with an explicit linear word-length budget.
It is compatible with the proved lower obstruction: a direct smaller
ancestor near `20 mod3^N` needs at least `N-2` odd inversions, and
the chosen certificates use more than that bound.

It does **not** say that every `x=20 mod3^N` meets (4), that the
union over `N,r` covers `S`, or that any whole expanding exit class
is solved. At a fixed `N,r`, all other parameter residues modulo
`3^r` remain outside that particular rule. If `r` is allowed to vary,
both the valuation and the normalized-unit condition in (4) remain
necessary for this construction; there is no assertion that one
must eventually succeed for a given input. The ternary and binary
conditions are combined by exact CRT, not multiplied as independent
trajectory frequencies.

The next task is to turn this record into a separately reviewed
ordinary theorem, verify the recursive cases and boundary examples
with exact controls, and assess whether the new families give a
useful reduction of an explicit remaining class. Universal smaller-S
merger coverage and the Collatz conjecture remain open.

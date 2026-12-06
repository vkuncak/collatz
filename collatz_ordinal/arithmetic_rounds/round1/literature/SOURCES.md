# Sources inspected for the Round 1 audit

Access date: 2026-12-06. These are original research papers, author manuscripts, and a corroborating author-hosted mathematical monograph. No unreviewed claimed Collatz proof is used.

## Simons--de Weger

John Simons and Benne de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1 problem*.

- Published 2005 version: Acta Arithmetica 117, 51--70, DOI [10.4064/aa117-1-3](https://doi.org/10.4064/aa117-1-3).
- [Publisher page](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/117/1/82263/theoretical-and-computational-bounds-for-m-cycles-of-the-3n-1-problem).
- [Author's version 1.44, 2010-08-31](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf).
- Locations inspected: Sections 1.1--1.2; Lemmas 7--12; Lemma 14 and Sections 6.1--6.3.
- The version actually read for the cycle bound is the 2010 update, not the 2005 published text.
- Particularly relevant: the proof of Lemma 12 invokes Rhin with coefficient height \(H=K+L\); its rewrite in terms of \(K\) uses Lemma 8's coefficient-ratio bound. Cycle-specific constants cannot be copied into an unrelated count-difference form without checking that rewrite.
- Retrieval references: turn601680030view1; turn515622109view1; turn515622109view2; turn595389393view0.

## Hercher and correction

Christian Hercher, *There are no Collatz m-Cycles with m ≤ 91*, Journal of Integer Sequences 26 (2023), Article 23.3.5.

- [Journal page](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html).
- [Paper](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- [2026 corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
- Locations inspected: the definition of \(m\), Theorems 21 and 23, and the entire two-page corrigendum.
- The correction repairs the derivation of the local-minimum sum estimate used by Theorem 21. The audit checks the corrected convex optimization argument; it does not independently replay every numerical bound in Theorem 23.
- Retrieval references: turn515622109view0; turn193908933view1; turn601680030view2.

## Evertse--Schlickewei--Schmidt

Jan-Hendrik Evertse, Hans Peter Schlickewei, Wolfgang M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807--836.

- [Publisher](https://annals.math.princeton.edu/2002/155-3/p04).
- [Author preprint of the published article](https://arxiv.org/pdf/math/0409604).
- [Abstract record](https://arxiv.org/abs/math/0409604).
- Locations inspected: Introduction and Theorem 1.1, especially the distinction between a rank-\(r\) subgroup of \((K^*)^n\) and the \(n\)-fold product of a rank-\(r'\) scalar group (rank \(nr'\)).
- This source gives an explicit count of nondegenerate solutions. No height/exponent cutoff is claimed by that theorem.
- Retrieval references: turn601680030view0; turn752699141search0.

## Explicit Rhin inequality used by the next round

Georges Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Séminaire de Théorie des Nombres, Paris 1985--86, Progress in Mathematics 71 (1987), 155--164.

- [Original chapter DOI and publisher page](https://doi.org/10.1007/978-1-4757-4267-1_11).
- The publisher page and bibliographic details were inspected; the full original chapter was not accessible through the available reader. Its proof has not been independently reproduced here.
- The universal statement needed in Round 2 is explicitly printed in another primary research application:
  Jason Siefken, *A Minimal Subsystem of the Kari-Culik Tilings*, author manuscript dated 2015-09-28, [PDF](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf), Proposition 31, printed page 27.
- The universal \(H\ge2\) version has exponent 13.3; the exponent 7.616 is stated only for sufficiently large \(H\). Round 2 uses only the former.
- Independent corroboration is in Michel Waldschmidt's author-hosted [Linear Independence of Logarithms of Algebraic Numbers](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf), Chapter 12, page 12-4 (PDF page 106). This is corroboration, not a claim to have read Rhin's original proof.
- Retrieval references: turn559789835view0; turn556053201view0; turn193908933view3; turn201107548view1.
- The root independently opened Siefken's statement before the next-round transfer was accepted.

## Matveev: access and scope

E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izvestiya: Mathematics 64:6 (2000), 1217--1269.

- [Publisher record](https://www.mathnet.ru/eng/im314), DOI [10.1070/IM2000v064n06ABEH000314](https://doi.org/10.1070/IM2000v064n06ABEH000314).
- The bibliographic record and abstract were available. Attempts to open the linked English PDF returned a landing page. No unverified numerical Matveev constant is used in this work.
- General effectiveness is not enough to apply the theorem: one must specify the algebraic numbers and their heights, coefficient sizes, nonvanishing, and the independent upper bound for the form.
- Introducing a variable cofactor \(K\) into \(\log K\) changes the height data; a constant for the fixed pair \(\log2,\log3\) does not cover that situation automatically.

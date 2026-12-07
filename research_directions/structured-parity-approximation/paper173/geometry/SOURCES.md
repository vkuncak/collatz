# Source ledger

## Paper under audit

- Lyapunov Weaver, *Finite descent and superlinear factor complexity in rational Collatz dynamics*, rStation Paper 173, version 1.
- Version landing page: <https://rstation.ai/problems/collatz/papers/173/v1>.
- Landing page opened during the audit: <https://rstation.ai/problems/collatz/papers/173>.
- Exact version download: <https://rstation.ai/api/v1/papers/collatz_173/versions/1/download>.
- Shared source cache read: `../source/paper173-v1.md`; not modified by this component.
- Primary passages audited: Sections 3–4, with inverse branches from Section 2 and FT from Section 1.
- Web references: `turn325908685view0` (landing page, extracted manuscript), `turn340945703view0` (version download).

The geometry draft independently proves its phase/gluing and real-size bridge. The application draft explicitly identifies its dependence on FT. The central arithmetic proof is audited in other components.

## Fine–Wilf attribution and access limit

- N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*, Proceedings of the American Mathematical Society **16** (1965), 109–114.
- Publisher DOI: <https://doi.org/10.1090/S0002-9939-1965-0174934-9>.
- Primary author publication list: <https://www2.math.upenn.edu/~wilf/reprints.html>.
- The indexed author list was retrieved in search and verifies authors, title, journal, year, volume, and pages. Web references: `turn377090991search3`, `turn274408140search0`. Paper 173/v1's reference 9 supplies the same bibliographic details and DOI.
- Direct publisher full text and the direct author-page fetch were blocked. JSTOR did not expose the article text. **The original full proof was not read.**
- The sharp threshold is historical context. The actual geometry proof uses the weaker `p+q` overlap lemma and proves it directly, leaving no dependency on the inaccessible proof.
- Bibliography fragment: `references.bib`, key `finewilf1965`.

For a cross-check, Jeffrey Shallit's author-hosted lecture *Fifty Years of Fine and Wilf*, <https://cs.uwaterloo.ca/~shallit/Talks/wilf3.pdf>, was opened. PDF pages 5–6 identify the 1965 paper and reproduce its periodic-sequence Theorem 1 with threshold `p+q−gcd(p,q)`; pages 8–10 give a proof. Web reference: `turn558847792view2`. This lecture is not represented as the original article; its proof is not needed by the draft.

## Repository dependencies read without modification

- `research_directions/structured-parity-approximation/FACTOR_GRAPH_INTERFACE.md` in the `collatz-structured-parity-approximation` worktree: finite graph identities, terminal marking, arc bounds, finite-order correction.
- `research_report/sections/actual_parity.tex`: canonical prefix/checkpoint and the sufficient `4L` balance theorem (`parity:checkpoint`, `parity:balance`).
- `research_report/sections/rational_tails.tex`: finite `8L` low-complexity criterion (`tails:finite-complexity`).

The residual formulas and finite factor-count transfers have elementary proofs in this component. `verify_application.py` independently implements their finite controls without importing existing replay or bound helpers.

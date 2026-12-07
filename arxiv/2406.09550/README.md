# Lean 4 Formalization of `arXiv:2406.09550v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrew C. Brady, *New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*, `arXiv:2406.09550v2` (*The Electronic Journal of Combinatorics*, 2024, DOI `10.37236/13296`).

All mathematical claims formalized in this directory compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *New Strongly Regular Graphs Found via Local Search for Partial Difference Sets*
- **Author(s)**: Andrew C. Brady
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.09550 (`arXiv:2406.09550v2`); DOI: https://doi.org/10.37236/13296; The Electronic Journal of Combinatorics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

Every mathematical theorem, group construction, partial difference set verification, abelian nonexistence proof, and algebraic property of the local-search formulation in `SRG_paper_tex.tex` (`arXiv:2406.09550v2`) is formally verified under standard Lean axioms:

- **Main Result (Theorem 1)**: [`Papers.arxiv_2406_09550.exists_srg_144_52_16_20_and_147_66_25_33`](Papers/arxiv_2406_09550/Umbrella.lean) proves the existence of strongly regular graphs with parameters `(144, 52, 16, 20)` and `(147, 66, 25, 33)` via explicit Cayley graphs of regular partial difference sets.
- **Explicit PDSs in Table 1 (`newSRG`)**:
  - Order `144`: explicit `52`-element regular `(144, 52, 16, 20)` partial difference sets in pairwise non-isomorphic nonabelian groups `SmallGroup144SixtyEight` (`SmallGrp(144, 68)`) and `SmallGroup144OneTwentySix` (`SmallGrp(144, 126)`), using GAP's exact `shortlex` polycyclic normal-form indexing from lines 161–162 of the source.
  - Order `147`: explicit `66`-element regular `(147, 66, 25, 33)` partial difference sets in pairwise non-isomorphic nonabelian groups `SmallGroup147Three` (`SmallGrp(147, 3)`) and `SmallGroup147Four` (`SmallGrp(147, 4)`), using GAP's exact `shortlex` polycyclic normal-form indexing from lines 164–165 of the source.
- **Genuinely Nonabelian Property (Section 4.2)**:
  - Self-contained proofs that no finite abelian group (multiplicative or additive) admits a regular `(144, 52, 16, 20)` partial difference set (corresponding to the cited De Winter–Kamischke–Wang criterion) or a regular `(147, 66, 25, 33)` partial difference set (corresponding to Ma's multiplier argument), bundled in `new_pds_families_nonabelian`.
- **Local Search State Space & Group-Ring Error Function (Sections 1 & 3)**:
  - Naive `|G|.choose k` and regular `(|G| - 1).choose k` state spaces, single-element swaps `swapElem`, `#D * (|G| - 1)` candidate swap counts vs `#D * (|G| - 1 - #D)` valid swap counts, strictly improving swap moves, local minima, sharp `α = (n - 1)k` vs `(n - 1)k - 1` neighbor-exhaustion bounds, integral group-ring residual `Diff(D)` and `l₂` error `e(D)`, exact `e(D) = 0` partial difference set characterizations (including the `D = {1}` boundary case), and the `O(k)` incremental support bound `4 * (#D - 1) + 4` in noncommutative `MonoidAlgebra ℤ G`.

### Empirical / Software Sections Outside Theorem Scope

Sections 3 (GAP/C++/SLURM/Mersenne-Twister execution environment), 4.1 (empirical recall trials on the `267` groups of order `64`), 4.3 (`EA(512)` experimental trial counts), and Table 2 (`trialstab` heuristic trial budgets) describe C++ stochastic search experiments and hardware timings rather than mathematical theorems; the mathematical group-ring and swap-algebra model behind them is formalized in `LocalSearch.lean`.

## Module Map

- [`Umbrella.lean`](Papers/arxiv_2406_09550/Umbrella.lean) — Entrypoint exporting all modules, Theorem 1 (`exists_srg_144_52_16_20_and_147_66_25_33`), and `new_pds_families_nonabelian`.
- [`LocalSearch.lean`](Papers/arxiv_2406_09550/LocalSearch.lean) — Squared `ℓ₂` norm on `MonoidAlgebra ℤ G`, regular state space, swaps, convergence threshold, group-ring error function `e(D)`, and `O(k)` incremental swap updates.
- [`PcgsOrder.lean`](Papers/arxiv_2406_09550/PcgsOrder.lean) — Polycyclic normal-form `shortlex` ordering and 1-indexed GAP `Elements(G)` extraction helpers.
- [`Grid2D.lean`](Papers/arxiv_2406_09550/Grid2D.lean) — 2D coordinate-grid multiplicity accumulator and exact counting invariants.
- [`GridCert.lean`](Papers/arxiv_2406_09550/GridCert.lean) — Decidable 2D-bucketed regular PDS certificate checker `checkCoordRegularPDS` and soundness bridge.
- [`Group144.lean`](Papers/arxiv_2406_09550/Group144.lean) — Semidirect product models `SmallGroup144SixtyEight` and `SmallGroup144OneTwentySix`, cardinalities, non-commutativity, and non-isomorphism.
- [`Order144PDS.lean`](Papers/arxiv_2406_09550/Order144PDS.lean) — GAP `shortlex` enumerations and certified `(144, 52, 16, 20)` regular PDSs and strongly regular Cayley graphs.
- [`Order144Nonabelian.lean`](Papers/arxiv_2406_09550/Order144Nonabelian.lean) — Proof that no finite abelian group admits a regular `(144, 52, 16, 20)` partial difference set.
- [`Group147.lean`](Papers/arxiv_2406_09550/Group147.lean) — Semidirect product models `SmallGroup147Three` and `SmallGroup147Four`, cardinalities, non-commutativity, centers, and non-isomorphism.
- [`Order147PDS.lean`](Papers/arxiv_2406_09550/Order147PDS.lean) — GAP `shortlex` enumerations and certified `(147, 66, 25, 33)` regular PDSs and strongly regular Cayley graphs.
- [`Order147Nonabelian.lean`](Papers/arxiv_2406_09550/Order147Nonabelian.lean) — Proof that no finite abelian group admits a regular `(147, 66, 25, 33)` partial difference set.

Reusable strongly regular Cayley graph equivalences, integral group-ring PDS characterizations, and the homomorphism fiber second-moment identity were placed in `PaperLib.Combinatorics.DifferenceSet.StronglyRegular`.

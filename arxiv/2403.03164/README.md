# A Remark on $\mathscr{C}^\infty$ Definable Equivalence (`arXiv:2403.03164`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A remark on $\mathscr{C}^\infty$ definable equivalence*
- **Author(s)**: Anna Valette, Guillaume Valette
- **Copyright**: Copyright © 2024 Anna Valette, Guillaume Valette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03164 (`arXiv:2403.03164v2`); DOI: https://doi.org/10.4064/ap230321-10-8; Annales Polonici Mathematici vol. 131.1 (2023), 79-84 (Rank #156)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, theorems, corollaries, and proofs from `main.tex` (`arXiv:2403.03164`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical o-minimal and embedded-submanifold carriers on `EuclideanSpace ℝ (Fin n)` inside `namespace Papers.arxiv_2403_03164`.

## Source Correspondence

| Source Location | Result | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2 (lines 176–178) | Definable $\mathscr{C}^{k-1}$ tubular neighborhood of a $\mathscr{C}^k$ ($k \ge 2$) definable submanifold | [`exists_definableTubularNhds_sub_one`](Papers/arxiv_2403_03164/RetractionDiffeomorphism.lean) |
| Section 2, Theorem 2.1 (`\label{iso}`, lines 179–182) | Definable diffeomorphism via tubular retraction for $\mathscr{C}^1$-close definable submanifolds (plus $\mathscr{C}^1$/$\mathscr{C}^q$ generalization) | [`retraction_diffeomorph_of_c1_close`](Papers/arxiv_2403_03164/RetractionDiffeomorphism.lean), [`retraction_isSubmanifoldDiffeomorphOn_c1`](Papers/arxiv_2403_03164/RetractionDiffeomorphism.lean) |
| Section 2, Definition (`\label{eq_istopie_approx}`, lines 225–231) | Definable deformation, $(\varepsilon, \mathscr{C}^p)$ trivialization, and definable $(\varepsilon, \mathscr{C}^p)$ triviality | [`IsDefinableDeformation`](Papers/arxiv_2403_03164/Defs.lean), [`IsTrivializingFamily`](Papers/arxiv_2403_03164/Defs.lean), [`IsEpsCpTrivial`](Papers/arxiv_2403_03164/Defs.lean), [`IsDefinablyEpsCpTrivial`](Papers/arxiv_2403_03164/Defs.lean) |
| Section 2, Corollary 2.3 (lines 232–235) | Any $(\delta, \mathscr{C}^{k-1})$ trivial definable deformation of a closed definable $\mathscr{C}^k$ ($k \ge 2$, including $\infty$) submanifold is $(\varepsilon, \mathscr{C}^{k-1})$ definably trivial | [`exists_delta_definably_trivial_of_deformation`](Papers/arxiv_2403_03164/DefinableDeformation.lean), [`exists_delta_definably_trivial_of_deformation_nat`](Papers/arxiv_2403_03164/DefinableDeformation.lean), [`exists_delta_definably_trivial_of_deformation_infty`](Papers/arxiv_2403_03164/DefinableDeformation.lean) |

## Module Structure

- [`Papers/arxiv_2403_03164.lean`](Papers/arxiv_2403_03164/): root module exporting the full formalization.
- [`Defs.lean`](Papers/arxiv_2403_03164/Defs.lean): definitions and closure API for definable deformations and $(\varepsilon, \mathscr{C}^p)$ trivializations.
- [`BallMinorant.lean`](Papers/arxiv_2403_03164/BallMinorant.lean): radially nonincreasing definable minorants on closed balls and uniform definable derivative modulus bounds.
- [`RetractionDiffeomorphism.lean`](Papers/arxiv_2403_03164/RetractionDiffeomorphism.lean): tubular neighborhood existence specialization and Theorem 2.1 (with $\mathscr{C}^1$/$\mathscr{C}^q$ regularity refinement).
- [`TangentMinorant.lean`](Papers/arxiv_2403_03164/TangentMinorant.lean): definability of the embedded tangent bundle and uniform definable tangent-subspace semigap minorants.
- [`DefinableDeformation.lean`](Papers/arxiv_2403_03164/DefinableDeformation.lean): Corollary 2.3 for general `k : ℕ∞` (`2 ≤ k`), finite `k : ℕ`, and `C^∞`.
- [`Witnesses.lean`](Papers/arxiv_2403_03164/Witnesses.lean): non-degenerate positive witnesses on the semialgebraic parabola and sharp negative witnesses for Theorem 2.1 and Corollary 2.3.

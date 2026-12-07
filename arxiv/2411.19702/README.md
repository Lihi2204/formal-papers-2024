# Fast Mutual Information Computation for Large Binary Datasets (`arXiv:2411.19702v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, matrix identities, operation-count bounds, and asymptotic regularization properties in:

> Andre O. Falcao, *"Fast Mutual Information Computation for Large Binary Datasets"*, `arXiv:2411.19702v1` (2024).

## Source & Attribution

- **Title**: *Fast Mutual Information Computation for Large Binary Datasets*
- **Author(s)**: Andre O. Falcao
- **Copyright**: Copyright © 2024 Andre O. Falcao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19702 (`arXiv:2411.19702v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic reductions, information-theoretic properties, and asymptotic limits in Sections 1–3 of `arXiv:2411.19702v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and `PaperLib.InformationTheory.Entropy.Shannon`. Section 4 of the preprint reports empirical CPU runtime benchmarks across NumPy/Numba, SciPy, and PyTorch implementations rather than mathematical claims.

## Module Overview

- [`Papers/arxiv_2411_19702.lean`](Papers/arxiv_2411_19702/): Root re-export module for `Papers.arxiv_2411_19702`.
- [`Papers/arxiv_2411_19702/GramMatrices.lean`](Papers/arxiv_2411_19702/GramMatrices.lean):
  - Binary matrix predicate (`IsBinaryMatrix`), entrywise idempotence, and complementary matrix `¬D = 1 - D` (`complementMatrix`, Section 2, Step 1).
  - Co-occurrence Gram matrices `G₁₁ = Dᵀ * D`, `G₀₀ = (¬D)ᵀ * (¬D)`, `G₀₁ = (¬D)ᵀ * D`, and `G₁₀ = Dᵀ * (¬D)` (`gram11`, `gram00`, `gram01`, `gram10`, Section 2, Step 2), together with exact row-filter co-occurrence cardinality formulas (`gram11_apply_eq_card_filter`, `gram00_apply_eq_card_filter`, `gram01_apply_eq_card_filter`, `gram10_apply_eq_card_filter`) and total sample count conservation (`gram11_add_gram10_add_gram01_add_gram00`).
  - Low-dimensional summary matrices `sampleCountMatrix` (`N`), `colSumVec` (`v`), and `colSumMatrix` (`C`), proving the single-multiplication Gram reductions `G₀₀ = N - C - Cᵀ + G₁₁` (`gram00_eq_optimized`, Equation (5)), `G₀₁ = C - G₁₁` (`gram01_eq_optimized`, Equation (6)), and `G₁₀ = Cᵀ - G₁₁` (`gram10_eq_optimized`).
  - Scalar multiplication count comparison between the four-Gram algorithm (`4 m² n`) and the single-Gram optimization (`m² n`) (`optimizedGramMultOps_add_savings`, Section 3.2).
- [`Papers/arxiv_2411_19702/BulkMutualInformation.lean`](Papers/arxiv_2411_19702/BulkMutualInformation.lean):
  - Empirical joint probability matrices `P_{ab} = n⁻¹ • G_{ab}` (`jointProb11`, `jointProb00`, `jointProb01`, `jointProb10`), diagonal marginal probability vectors `P₁`, `P₀` (`marginalProb1`, `marginalProb0`), marginal-sum consistency, and outer-product independence matrices `E_{ab} = P_a ⊗ P_bᵀ` (`expectedProb11`, `expectedProb00`, `expectedProb10`, `expectedProb01`, Section 2, Steps 2–4).
  - Equivalence between pairwise Shannon mutual information (`pairwiseMI`, Equations (1)–(2)) and the Hadamard-product bulk mutual information matrix (`bulkMIMatrix`, Equation (3)) (`bulkMIMatrix_apply_eq_pairwiseMI`).
  - End-to-end equivalence of the single-multiplication bulk MI algorithm (`fastBulkMIMatrix_eq_bulkMIMatrix`, `fastBulkMIMatrix_apply_eq_pairwiseMI`).
  - Bridge to `InformationTheory.discreteKLDiv` (`bulkMIMatrix_apply_mul_log_two_eq_discreteKLDiv`), non-negativity (`bulkMIMatrix_nonneg`), and symmetry (`bulkMIMatrix_transpose`).
  - Convergence of the `ε`-regularized bulk MI matrix (`epsRegMIMatrix`) as `ε → 0⁺` (`tendsto_epsRegMIMatrix_apply`, Section 2, Step 5), plus concrete dataset verification (`sampleBinaryDataset`).

# Formalization of `arXiv:2412.01554`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andy Wathen, *"A note on indefinite matrix splitting and preconditioning"* (`arXiv:2412.01554`, `2025-04-07`, `indefsplit_revised.tex`).

## Source & Attribution

- **Title**: *A note on indefinite matrix splitting and preconditioning*
- **Author(s)**: Andy Wathen
- **Copyright**: Copyright © 2025 Andy Wathen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01554 (`arXiv:2412.01554v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness**: Every compiled mathematical definition, lemma, remark, proposition, corollary, and numerical example in `indefsplit_revised.tex` is formalized in `Papers/arxiv-2412.01554/`. Three minor discrepancies in the source text (the `(2, 2)` block entry of a displayed saddle-point factor, two local claims in the avoidance-of-crossing proof, and the reciprocal eigenvalues printed for `M⁻¹ A` in the `5 × 5` numerical example) are formalized via explicit counterexamples together with repaired/unconditional proofs and documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`indefsplit_revised.tex`) | Key Declarations (`Papers.arxiv_2412_01554`) |
| --- | --- | --- |
| [Papers/arxiv-2412.01554.lean](Papers/arxiv_2412_01554/) | Umbrella re-export | Re-exports all four submodules |
| [SplittingInertia.lean](Papers/arxiv_2412_01554/SplittingInertia.lean) | `statit` (L130–141), inertia & definiteness (L204–208), Main Lemma / `T` / Remark 1 (L210–233), Remarks 2–3 (L236–248), definite preconditioning (L259–277) | `homotopyPencil`, `forall_tendsto_splittingStep_iterate_complex_iff_ball_one`, `forall_tendsto_splittingStep_iterate_real_iff_ball_one`, `not_contractive_of_eigenvalue_re_nonpos`, `posDef_iff_inertia_eq`, `negDef_iff_inertia_eq`, `mainLemma_homotopy_singular_of_inertia_ne`, `mainLemma_neg_eigenvalue_of_inertia_ne`, `mainLemma_not_contractive_of_inertia_ne`, `mainLemma_one_lt_spectralRadius_real`, `remark2_same_inertia_not_contractive`, `remark3_same_inertia_nonreal_eigenvalue`, `definite_pencil_eigenvalues_real`, `posDef_precond_similarity` |
| [SaddlePoint.lean](Papers/arxiv_2412_01554/SaddlePoint.lean) | `saddlept` (L289–294), Keller–Gould–Wathen (L295–302), saddle-point congruence & inertia `(m, 0, n)` (L308–320), Vanka splitting & Chebyshev impossibility (L323–369) | `saddlePointMatrix`, `isHermitian_saddlePointMatrix`, `saddlePoint_paper_factorization_counterexample`, `saddlePoint_paper_factorization_ne_of_mul_ne_zero`, `saddlePoint_congruence_repair`, `schur_complement_posDef_of_posDef_of_fullRowRank`, `saddlePoint_inertia`, `constraint_precond_same_inertia`, `keller_gould_wathen_eigenvalues_real_pos`, `keller_gould_wathen_inv_mul_eigenvalues_real_pos`, `vanka_splitting_not_contractive_of_inertia_ne`, `vanka_splitting_neg_eigenvalue_of_inertia_ne`, `chebyshevAccelPoly`, `chebyshevAccelPoly_eval_zero`, `chebyshevAccelPoly_abs_eval_le_one_on_Icc`, `chebyshevAccelPoly_one_lt_eval_of_neg`, `chebyshevAccelPoly_exponential_growth_of_neg`, `chebyshevAccel_not_convergent_of_neg_eigenvalue`, `chebyshevAccel_not_convergent_of_inertia_ne`, `vanka_chebyshevAccel_not_convergent_of_inertia_ne` |
| [EigenvalueCounting.lean](Papers/arxiv_2412_01554/EigenvalueCounting.lean) | "Avoidance of crossing" Proposition (L384–402), proof gap (L390–399), Corollary (L449–465) | `negRealEigenvalueCount`, `posRealEigenvalueCount`, `nullity_sub_smul_le_rootMultiplicity_charpoly`, `det_sign_of_isHermitian`, `negRealEigenvalueCount_of_inertia`, `posRealEigenvalueCount_of_inertia`, `proposition_proof_avoidance_counterexample`, `proposition_proof_tangency_counterexample` |
| [Examples.lean](Papers/arxiv_2412_01554/Examples.lean) | `5 × 5` Example & `homotop.eps` (L404–442, L464–466) | `A₅Q`, `M₅Q`, `A₅R`, `M₅R`, `example5_A_inertia`, `example5_M_inertia`, `example5_inertia_parameters`, `example5_splitting_not_contractive`, `example5_charpoly_inv_M_mul_A`, `example5_charpoly_inv_A_mul_M`, `example5_no_nonneg_real_eigenvalues`, `example5_three_neg_real_eigenvalues`, `example5_paper_eigenvalues_erratum` |

## Formalization Notes

All references are to `indefsplit_revised.tex` (`arXiv:2412.01554`, `2025-04-07`). Each item below is a minor repairable discrepancy between the literal printed source text and the valid mathematical statement formalized in `Papers.arxiv_2412_01554`.

### 1. `(2, 2)` Block Entry in Displayed Saddle-Point Congruence (`indefsplit_revised.tex:311–315`)

- **Source statement**: The unnumbered displayed factorization of `A = [[H, Bᵀ], [B, 0]]` prints `[[I, 0], [B H⁻¹, 0]]` as the left factor, with `0` instead of `I` in the `(2, 2)` block.
- **Why literal claim fails**: Multiplying the printed factors produces `(2, 2)` block `B * H⁻¹ * Bᵀ` rather than `0`, so the identity fails whenever `B * H⁻¹ * Bᵀ ≠ 0` (e.g., `H = 1`, `B = 1` on `Fin 1`).
- **Formalized counterexamples and repair**:
  - `Papers.arxiv_2412_01554.saddlePoint_paper_factorization_eq` and `Papers.arxiv_2412_01554.saddlePoint_paper_factorization_ne_of_mul_ne_zero`
  - `Papers.arxiv_2412_01554.saddlePoint_paper_factorization_counterexample` (`Fin 1` witness)
  - Repair (`(2, 2)` block set to `1`): `Papers.arxiv_2412_01554.saddlePoint_congruence_repair`, feeding directly into `Papers.arxiv_2412_01554.saddlePoint_inertia`.

### 2. Distinctness and Evenness Claims in the Avoidance-of-Crossing Proof (`indefsplit_revised.tex:390–399`)

- **Source statement**: The proof of the Proposition asserts (a) that eigenvalue avoidance prevents trajectories of `T(θ) = (1 - θ) A + θ M` from intersecting, forcing `|r|` *distinct* singular parameters `θ̂_j ∈ (0, 1)`, and (b) that any additional singular `θ ∈ (0, 1)` arises from intersections with `λ = 0` occurring an *even* number of times; the Proposition also writes the upper bound `⌊(p + n - r) / 2⌋` (`indefsplit_revised.tex:387`).
- **Why the proof steps fail as literal distinct-parameter claims**:
  - For `A = I₂, M = -I₂` (`p = 2, n = 0, r = -2`), `T(θ) = (1 - 2θ) I₂` has a coinciding crossing at the single parameter `θ = 1/2`, and `M⁻¹ A = -I₂` has only **1** distinct negative eigenvalue (with algebraic multiplicity `2`), not `|r| = 2` distinct values.
  - For `A = [[0, -1], [-1, 1]]` and `M = [[0, 1], [1, 0]]` (both with inertia `(1, 0, 1)`, `r = 0`), `det T(θ) = -(2θ - 1)^2` vanishes at a **single** (odd) parameter `θ = 1/2 ∈ (0, 1)` where an eigenvalue curve touches `λ = 0` tangentially without crossing (`nullity = 1`), and `M⁻¹ A = [[-1, 1], [0, -1]]` is defective with only **1** distinct negative eigenvalue `-1` (geometric multiplicity `1`, algebraic multiplicity `2`).
- **Formalized counterexamples and unconditional theorem/corollary**:
  - `Papers.arxiv_2412_01554.proposition_proof_avoidance_counterexample`
  - `Papers.arxiv_2412_01554.proposition_proof_tangency_counterexample`
  - Unconditional Proposition and Corollary (counting real eigenvalues by algebraic multiplicity via `negRealEigenvalueCount` / `posRealEigenvalueCount`, and proving both the sharp bound `s ≤ (p + n - |r|) / 2` and `s ≤ (p + n - r) / 2`): `Papers.arxiv_2412_01554.negRealEigenvalueCount_of_inertia` and `Papers.arxiv_2412_01554.posRealEigenvalueCount_of_inertia`.

### 3. Reciprocal Eigenvalues Printed for `M⁻¹ A` in the `5 × 5` Example (`indefsplit_revised.tex:437`)

- **Source statement**: After listing the three singular homotopy parameters `θ̂ = 0.2907, 0.8021, 0.9518` (`indefsplit_revised.tex:441`, matching the plot `homotop.eps`), the source displays `λ_{M⁻¹ A} = -2.4405, -0.2468, -0.0506, 1.7245 ± 0.8315 i` (`indefsplit_revised.tex:437`).
- **Why literal claim fails**: Under `T(θ) = (1 - θ) A + θ M`, a singular parameter `θ̂ ∈ (0, 1)` gives eigenvalue `θ̂ / (θ̂ - 1)` of `M⁻¹ A`, not `(θ̂ - 1) / θ̂` (its reciprocal, which is an eigenvalue of `A⁻¹ M`). For the matrices `A₅, M₅` (`indefsplit_revised.tex:406–419`), the negative eigenvalues of `M₅⁻¹ A₅` lie in `(-19.79, -19.77)`, `(-4.06, -4.051)`, and `(-0.410, -0.409)` (`≈ -19.7805, -4.0516, -0.4098`, with complex conjugate pair `≈ 0.4705 ± 0.2269 i`), whereas `-2.4405, -0.2468, -0.0506, 1.7245 ± 0.8315 i` are the eigenvalues of `A₅⁻¹ M₅`.
- **Formalized proof and correction**:
  - `Papers.arxiv_2412_01554.example5_three_neg_real_eigenvalues` (exact root isolation and `θ̂ = λ / (λ - 1)` correspondence)
  - `Papers.arxiv_2412_01554.example5_paper_eigenvalues_erratum` (non-membership for `M₅⁻¹ A₅` and negative root intervals for both `A₅⁻¹ M₅` and `M₅⁻¹ A₅`).

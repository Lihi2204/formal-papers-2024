# Sparse Sub-Gaussian Random Projections for Semidefinite Programming Relaxations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Monse Guedes-Ayala, Pierre-Louis Poirion, Lars Schewe, and Akiko Takeda, *"Sparse Sub-gaussian Random Projections for Semidefinite Programming Relaxations"* (`arXiv:2406.14249v1`, 2024).

## Source & Attribution

- **Title**: *Sparse Sub-gaussian Random Projections for Semidefinite Programming Relaxations*
- **Author(s)**: Monse Guedes-Ayala, Pierre-Louis Poirion, Lars Schewe, Akiko Takeda
- **Copyright**: Copyright © 2024 Monse Guedes-Ayala, Pierre-Louis Poirion, Lars Schewe, Akiko Takeda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14249v1 (`arXiv:2406.14249v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Archived source version**: `main.tex` (`arXiv:2406.14249v1`).
- **Mathematical coverage**: All formal mathematical definitions, propositions, lemmas, theorems, and corollaries in `main.tex` (Sections 2–4, together with the diagonal outer-product projection identity `congruenceMap_diagUnit` used for `MAXCUT` and `MAX-2-SAT` in Sections 5–6) are formalized; Sections 1 and 7 are introductory and concluding prose, Section 5 discusses big-O interior-point runtime complexity, and Section 6 reports empirical Python/Mosek computational benchmarks (Tables 1–7 and Figure 1).
- **Formalization notes and repaired statements**: Seven discrepancies in the compiled source statements and proofs are documented in [Formalization Notes](#formalization-notes). For each affected result, [`ErrataCounterexamples.lean`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) and [`ErrataDualityCounterexamples.lean`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean) prove Lean counterexamples satisfying all standing assumptions of the paper, and the main modules prove the sharp repaired forms.

## Module Overview

All declarations live in `namespace Papers.arxiv_2406_14249`, exported publicly through [`Papers/arxiv_2406_14249.lean`](Papers/arxiv_2406_14249/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2406_14249/Defs.lean) | Frobenius pairing, `congruenceMap`, `liftMap`, `SdpData`, `DualBounds`, `RegPrimalVar`, regularized/auxiliary programs, `IsSparseSubgaussianProjector`, `IsSparseSubgaussianIsotropicMatrix`, and canonical product probability measure `sparseSubgaussianMeasure` / `canonicalSparseProjector`. |
| [`FeasibilityLifting.lean`](Papers/arxiv_2406_14249/FeasibilityLifting.lean) | Weak duality for `(P)/(D)` and `(P_λ)/(D_λ)`, primal feasibility lifting, dual feasibility inclusion, regularized/auxiliary duality bridges, `diagUnit` outer-product identity, and a `Fin 3 → Fin 2` witness (`witnessSdp`, `witness_primalOptVal_lt_projected`). |
| [`SparseSubgaussian.lean`](Papers/arxiv_2406_14249/SparseSubgaussian.lean) | Entrywise Bernoulli–Gaussian sub-Gaussian MGF, mean-zero and second-moment identities, mutual independence of entries and rows, squared-norm preservation (`lemma_squared_result`), sparse Johnson–Lindenstrauss (`lemma_jll_subgaussian`), and inner-product preservation (`lemma_subgaussian_vector_inner_product`). |
| [`SpectralBound.lean`](Papers/arxiv_2406_14249/SpectralBound.lean) | Isotropic rescaling (`mul_sqrt_isotropic`), column independence, sphere-net and $\psi_1$-Orlicz Bernstein spectral concentration (`lemma_subgaussian_spectral_bound`, `lemma_subgaussian_spectral_bound_exp`, `lemma_subgaussian_spectral_bound_diff_sq`). |
| [`MatrixConcentration.lean`](Papers/arxiv_2406_14249/MatrixConcentration.lean) | Compact-SVD quadratic-form and Frobenius–nuclear inner-product bounds (`lemma_subgaussian_quadratic_form_sharp`, `lemma_subgaussian_quadratic_form`, `lemma_frobenius_and_nuclear_bound_sharp`, `lemma_frobenius_and_nuclear_bound`), plus the Frobenius sketching impossibility theorem (`thm_negative_result_frobenius_norm_linear`, `thm_negative_result_frobenius_norm`). |
| [`OptimalityBounds.lean`](Papers/arxiv_2406_14249/OptimalityBounds.lean) | Carathéodory approximate feasibility (`lemma_approx_feasibility_sharp`, `lemma_approx_feasibility`), conic duality on `SymmFrobenius` for `(P_λ)/(D_λ)` (`regDualOptVal_eq_regPrimalOptVal`, `lemma_bounded_dual`, `lemm_strong_duality_of_projected`), Stiemke-based primal equivalence (`prop_equivalence_of_primal_of_bounded_dual`), main optimality bounds (`thm_main_projected_sdp_optimality_sharp`, `thm_main_projected_sdp_optimality`, `cor_optimality_bounds_of_original_problem*`), linear dimension threshold (`target_dim_lower_bound`), and concrete witnesses. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | Standing-assumption-compliant Lean counterexamples for Items 1–5 and 7 in [Formalization Notes](#formalization-notes). |
| [`ErrataDualityCounterexamples.lean`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean) | Standing-assumption-compliant Lean counterexamples for Item 6 in [Formalization Notes](#formalization-notes). |

Reusable mathematical infrastructure built cleanly atop `Mathlib` and `TauCeti` (`HansonWright`, `OrliczSpace`, `ExpPowerOrlicz`, `SubgaussianMatrixRIP`, `NuclearNorm`, `SingularSubspacePerturbation`, `SymmFrobenius`, `SemidefiniteCone`, `Duality`) is imported from `PaperLib`.

## Section-to-Module Map

| Source Section / Label | Lean Declarations | Status |
| :--- | :--- | :--- |
| Sec. 2: `(P)`, `(D)`, `(RP)`, `(RD)` | `SdpData`, `SdpData.project`, `congruenceMap`, `liftMap` | Faithful |
| Sec. 2: Proposition 1 | `SdpData.liftMap_mem_primalFeasibleSet`, `SdpData.primalObj_liftMap`, `prop_feasibility_of_lifting` | Faithful |
| Sec. 2: Proposition 2 | `SdpData.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet`, `prop_feasibility_of_dual` | Faithful |
| Sec. 2: Corollary 1 | `SdpData.liftedProjectedPrimalFeasibleSet_subset`, `SdpData.dualFeasibleSet_subset_projected`, `inclusion_of_feasible_regions` | Faithful |
| Sec. 3: Sparse projector model | `IsSparseSubgaussianProjector`, `canonicalSparseProjector`, `sparseSubgaussianMeasure`, `HasSubgaussianMGF` lemmas | Faithful |
| Sec. 3: Lemma 1 | `lemma_subgaussian_spectral_bound`, `_exp`, `_diff_sq` (and isotropic forms) | Repaired ([Item 1](#formalization-notes)) |
| Sec. 3: Lemma 2 | `lemma_jll_subgaussian` | Repaired ([Item 2](#formalization-notes)) |
| Sec. 3: Lemma 3 | `lemma_squared_result` | Repaired ([Item 2](#formalization-notes)) |
| Sec. 3: Lemma 4 | `lemma_subgaussian_vector_inner_product` | Repaired ([Item 2](#formalization-notes)) |
| Sec. 3: Lemma 5 | `lemma_subgaussian_quadratic_form_sharp`, `lemma_subgaussian_quadratic_form` | Repaired ([Item 3](#formalization-notes)) |
| Sec. 3: Theorem 6 | `thm_negative_result_frobenius_norm_linear`, `thm_negative_result_frobenius_norm` | Faithful (clarifying typo `k = Ω(k)` as `(3/5) n ≤ k`) |
| Sec. 3: Lemma 7 | `lemma_frobenius_and_nuclear_bound_sharp`, `lemma_frobenius_and_nuclear_bound` | Repaired ([Item 3](#formalization-notes)) |
| Sec. 4: Theorem 8 | `lemma_approx_feasibility_sharp`, `lemma_approx_feasibility` | Repaired ([Item 4](#formalization-notes)) |
| Sec. 4: `(P_λ)`, `(D_λ)`, `(RP_λ)`, `(RD_λ)` | `DualBounds`, `RegPrimalVar`, `regPrimalObj`, `IsRegPrimalFeasible`, `IsRegDualFeasible` | Faithful |
| Sec. 4: Lemma 9 | `lemma_bounded_dual` | Faithful |
| Sec. 4: Lemma 10 | `isRegPrimalSlater_self`, `lemm_strong_duality_of_projected`, `IsRegPrimalSlater.projected_of_surjective` | Conclusion faithful; proof repaired ([Item 5](#formalization-notes)) |
| Sec. 4: Proposition 3 | `prop_equivalence_of_primal_of_optimal_dual`, `prop_equivalence_of_primal_of_bounded_dual` | Repaired ([Item 6](#formalization-notes)) |
| Sec. 4: Proposition 4 | `prop_optimal_original_is_better_than_projected` | Faithful |
| Sec. 4: Theorem 11 | `thm_main_projected_sdp_optimality_sharp`, `thm_main_projected_sdp_optimality` | Repaired ([Item 7](#formalization-notes)) |
| Sec. 4: Corollary 2 | `cor_optimality_bounds_of_original_problem_sharp`, `cor_optimality_bounds_of_original_problem` | Repaired ([Item 7](#formalization-notes)) |
| Sec. 4: Target dimension `k` lower bound | `target_dim_lower_bound` | Repaired (`k ≥ log(R / δ) / (c ε^2 γ^2)`) |
| Secs. 5–6: Diagonal outer-product algebra (`MAXCUT` / `MAX-2-SAT`) | `diagUnit`, `nuclearNorm_diagUnit`, `frobeniusNorm_diagUnit`, `rank_diagUnit`, `congruenceMap_diagUnit` | Faithful |

## Non-Degenerate Intended-Domain Witnesses

To verify that all main hypotheses are jointly consistent on genuine SDPs and sparse random projectors (and not vacuous):

- `witnessSdp` (`3 × 3` symmetric SDP with two diagonal constraints) and surjective `2 × 3` matrix `witnessProj` realize strict primal separation `witnessSdp.primalOptVal < (witnessSdp.project witnessProj).primalOptVal` (`2 < 3`) alongside primal lifting and dual inclusion (`FeasibilityLifting.lean`).
- `witnessCompactDualSdp` (`3 × 3` symmetric SDP with two constraints whose entire dual feasible polygon lies strictly inside `witnessCompactDualBounds = (-6, 6)^2`) jointly satisfies all hypotheses of `prop_equivalence_of_primal_of_bounded_dual`, `exists_isRegDualOptimal_projected`, and `cor_optimality_bounds_of_original_problem_sharp` under `sparseSubgaussianMeasure 2 3 (1/2)` (`OptimalityBounds.lean`).
- `witnessBoundedTraceSdp` (`2 × 2` SDP with `X.trace ≤ (√2)^2`) realizes `lemma_approx_feasibility_sharp` under `sparseSubgaussianMeasure 2 2 (1/2)` (`OptimalityBounds.lean`).

## Formalization Notes

This note records mathematical discrepancies identified during the Lean 4 formalization of Monse Guedes-Ayala, Pierre-Louis Poirion, Lars Schewe, and Akiko Takeda, *"Sparse Sub-gaussian Random Projections for Semidefinite Programming Relaxations"* (`main.tex`, `arXiv:2406.14249v1`).

Every discrepancy below concerns a compiled LaTeX statement or proof step before `\end{document}` and is paired with both a standing-assumption-compliant Lean counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) or [`ErrataDualityCounterexamples.lean`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean) and a repaired theorem in the main formalization modules.

### Summary

| Item | Compiled Source Location | Summary of Discrepancy | Lean Counterexample | Repaired Lean Theorem(s) |
| :--- | :--- | :--- | :--- | :--- |
| 1 | Lemma 1 (Section 3, lines 304–386) | Unscaled `(1/k) P P^\top` instead of `(k/n) P P^\top`; `√ε γ k` / `√k` exponent scaling | [`erratum_spectral_bound_rank_n_one`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), [`erratum_spectral_bound_k_inv`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | `lemma_subgaussian_spectral_bound`, `_exp`, `_diff_sq` |
| 2 | Lemmas 2, 3, 4 (Section 3, lines 388–512) | Double `1/√k` normalization and `k^5 γ^4` failure exponent instead of `k γ^2` | [`erratum_jll_double_scaling`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), [`erratum_subgaussian_k5_exponent`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | `lemma_squared_result`, `lemma_jll_subgaussian`, `lemma_subgaussian_vector_inner_product` |
| 3 | Lemmas 5, 7 (Section 3, lines 514–585) | Missing `√rank` or nuclear-norm / `ε √rank ≤ 1` scaling in matrix concentration | [`erratum_quadratic_and_frobenius_nuclear_prob_le`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), [`erratum_quadratic_and_frobenius_nuclear_missing_sqrt_rank`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | `lemma_subgaussian_quadratic_form_sharp`, `lemma_subgaussian_quadratic_form`, `lemma_frobenius_and_nuclear_bound_sharp`, `lemma_frobenius_and_nuclear_bound` |
| 4 | Theorem 8 (Section 4, lines 592–682) | `k^5 γ^4` exponent, missing `√(rank A_i)` / nuclear-norm scaling, and `16 ∑ r_{A_i}` vs `8(m+1) ∑ r_{A_i}` prefactor | [`erratum_approx_feasibility_k5_exponent`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | `lemma_approx_feasibility_sharp`, `lemma_approx_feasibility` |
| 5 | Lemma 10 proof (Section 4, lines 727–756) | Proof assumes `P X P^\top ≻ 0` whenever `X ≻ 0` without full row rank | [`erratum_lemma10_congruence_not_posDef_det`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), [`erratum_lemma10_congruence_not_posDef_prob`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | `isRegPrimalSlater_self`, `lemm_strong_duality_of_projected`, `IsRegPrimalSlater.projected_of_surjective` |
| 6 | Proposition 3 (Section 4, lines 758–787) | Omits `(D)`-feasibility under the global-box reading, and strong duality when `F_{(D)}` is unbounded | [`exists_sdp_duality_gap_with_optimal_dual_in_box`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean), [`exists_sdp_dual_infeasible_primal_gap`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean) | `prop_equivalence_of_primal_of_optimal_dual`, `prop_equivalence_of_primal_of_bounded_dual` |
| 7 | Theorem 11, Corollary 2 (Section 4, lines 815–907) | Inherits `k^5 γ^4` exponent (and `1/5`-root threshold), missing `√rank` scaling, and omits `ε` in `-3 z_i^* ‖A_i‖_F ‖X^*‖_*` | [`erratum_thm11_cor2_k5_exponent`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) | `thm_main_projected_sdp_optimality_sharp`, `thm_main_projected_sdp_optimality`, `cor_optimality_bounds_of_original_problem*`, `target_dim_lower_bound` |

---

### Item 1: Spectral-Norm Concentration Scaling and Exponent (Lemma 1)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 3, lines 304–386.
- **Discrepancy**: The lemma writes `‖(1/k) P P^\top - I_k‖_2 ≤ ε` with probability at least `1 - 2 exp(-(√ε γ k / C - √k)^2)` for `P ∈ ℝ^{k × n}` having independent entries `B_{ij} G_{ij}` with `B_{ij} ~ Bernoulli(γ)` and `G_{ij} ~ N(0, (k γ)^{-1})` (variance `(k γ)^{-1}`, so `E[P_{ij}^2] = 1/k` and `E[(P P^\top)_{ii}] = n/k`, whereas line 305 writes `(k γ)^{-1/2}` as standard deviation and line 349 substitutes `1/(k γ)`). Under the normalized law `IsSparseSubgaussianProjector μ k n γ P`:
  1. For `n = 1` and `k ≥ 2`, `c • (P P^\top)` has rank at most `1`, so `‖c • (P P^\top) - I_k‖_2 ≥ 1` deterministically for every matrix `P` and scalar `c`.
  2. Even for `n = k ≥ 5` with `γ = 1/2` and `ε = 1/2`, `E[((1/k) P P^\top)_{00}] = 1/k`, so Markov's inequality bounds the probability of `‖(1/k) P P^\top - I_k‖_2 ≤ 1/2` above by `2/k → 0`, whereas `1 - 2 exp(-(√ε γ k / C - √k)^2) → 1` as `k → ∞`.
  3. In addition, the sub-exponential Bernstein tail for products of sub-Gaussian vectors has linear parameter scaling `(ε γ)^2 n` rather than `ε γ^2 k^2` inside the exponent.
- **Lean counterexamples**: [`erratum_spectral_bound_rank_n_one`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), [`erratum_spectral_bound_rank_n_one_empty`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), [`erratum_spectral_bound_k_inv_prob_le`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean), and [`erratum_spectral_bound_k_inv`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean).
- **Repaired statements**: [`SpectralBound.lean`](Papers/arxiv_2406_14249/SpectralBound.lean) establishes the isotropic normalization `‖(k / n) P P^\top - I_k‖_2 ≤ ε` (equivalently `‖n^{-1} Q Q^\top - I_k‖_2 ≤ ε` for `Q = √k P`) with failure probability at most `2 * 81^k * exp(-((ε γ / 384)^2 n))`, `2 * exp(-((ε γ / 384)^2 n - 5k))`, and `2 * exp(-((ε γ / 384) √n - √(5k))^2)` in `lemma_subgaussian_spectral_bound`, `lemma_subgaussian_spectral_bound_exp`, and `lemma_subgaussian_spectral_bound_diff_sq`.

---

### Item 2: Double `1/√k` Normalization and `k^5 γ^4` Exponent (Lemmas 2, 3, and 4)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 3, lines 388–512.
- **Discrepancy**:
  1. Lemma 2 (line 389) samples `Q` with entry variance `(k γ)^{-1}` (already scaled so `E[‖Q x‖_2^2] = ‖x‖_2^2`) and then defines `P = (1/√k) Q`, giving `E[‖P x‖_2^2] = k^{-1} ‖x‖_2^2`. The same double normalization appears in Lemma 3 (line 464, defining `Q = (1/√k) P` from `P` with entry variance `(k γ)^{-1}`). By Markov's inequality on `x = e_0`, `P(‖P e_0‖_2^2 ≥ 1 - ε) ≤ (k (1 - ε))^{-1} → 0`.
  2. Lines 393, 468, and 508 replace the concentration exponent `k γ^2` with `k^5 γ^4` (e.g., `1 - 2 exp(-C ε^2 k^5 γ^4)`). In the proof (lines 411, 448–452), the row sub-Gaussian bound `K ≤ C₁ / (k γ)` is misquoted and raised without compensating the extra `1/k` factors, making the stated probability `1 - 2 exp(-C ε^2 k^5 γ^4)` strictly exceed `1 - (1 - γ)^k`, which upper-bounds the probability that at least one row of a `k × 1` projector is nonzero (since on `P = 0`, `‖P [1]‖_2^2 = 0`).
- **Lean counterexamples**: [`erratum_jll_double_scaling`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) and [`erratum_subgaussian_k5_exponent`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean).
- **Repaired statements**: [`SparseSubgaussian.lean`](Papers/arxiv_2406_14249/SparseSubgaussian.lean) proves `lemma_squared_result`, `lemma_jll_subgaussian`, and `lemma_subgaussian_vector_inner_product` for the properly normalized `IsSparseSubgaussianProjector` using the Hanson–Wright inequality with exponent `-sparseSubgaussianConst * ε^2 * k * γ^2` (`sparseSubgaussianConst = 1 / 1040`).

---

### Item 3: Missing `√rank` or Nuclear-Norm Factor in Matrix Concentration Bounds (Lemmas 5 and 7)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 3, lines 514–523 and 552–585.
- **Discrepancy**:
  1. Lemma 5 (line 517) states `|x^\top P^\top (P Q P^\top) P y - x^\top Q y| ≤ 3 ε ‖x‖_2 ‖y‖_2 ‖Q‖_F` with probability `1 - 8 r exp(-C ε^2 k^5 γ^4)` for any square matrix `Q` of rank `r`. Summing rank-one terms over the SVD `Q = ∑_{l=1}^r σ_l u_l v_l^\top` naturally yields the nuclear norm `‖Q‖_* = ∑_l σ_l ≤ √r ‖Q‖_F` rather than `‖Q‖_F`, together with a quadratic `ε^2` error term `(2 ε + ε^2)` from perturbing both `u_l` and `v_l` simultaneously.
  2. Lemma 7 (line 555) states `|⟨A, B⟩ - ⟨P A P^\top, P B P^\top⟩| ≤ 3 ε ‖A‖_F ‖B‖_*` with probability `1 - 8 r_A r_B exp(-C ε^2 k^5 γ^4)` for all `ε ∈ (0, 1)`, applying the missing-`√rank` quadratic-form bound (line 564) term-by-term to the SVD of `B`.
  3. On `Q = I_n` (`x = e_0`, `y = e_0`) and `(A, B) = (I_n, e_0 e_0^\top)` with `400 ≤ k`, `n = k^4`, `ε = 1/2`, and `γ = 1/2`, a second-moment Paley–Zygmund bound shows that the off-diagonal sum `∑_{j ≠ 0} (∑_i P_{i0} P_{ij})^2` (whose expectation is `(n - 1)/k ~ k^3`) exceeds `(k^3 / 2) ≫ 1 + (3/2) k^2 = 1 + (3/2) ‖I_n‖_F` with probability at least `1/8`, so the good event has probability at most `7/8` while the claimed bound `1 - 8 n exp(-C (1/2)^2 k^5 (1/2)^4) → 1`.
- **Lean counterexamples**: [`erratum_quadratic_and_frobenius_nuclear_prob_le`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) and [`erratum_quadratic_and_frobenius_nuclear_missing_sqrt_rank`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean).
- **Repaired statements**: [`MatrixConcentration.lean`](Papers/arxiv_2406_14249/MatrixConcentration.lean) proves the sharp SVD + Bessel bounds `lemma_subgaussian_quadratic_form_sharp` (error `(2 ε + ε^2) ‖x‖_2 ‖y‖_2 ‖Q‖_*`) and `lemma_frobenius_and_nuclear_bound_sharp` (error `(2 ε ‖A‖_F + ε^2 ‖A‖_*) ‖B‖_*`), together with the rank-explicit Frobenius versions `lemma_subgaussian_quadratic_form` (error `3 ε √(Q.rank) ‖x‖_2 ‖y‖_2 ‖Q‖_F`) and `lemma_frobenius_and_nuclear_bound` (error `3 ε ‖A‖_F ‖B‖_*` under the condition `ε √(A.rank) ≤ 1`), each with failure probability bound in `-sparseSubgaussianConst * ε^2 * k * γ^2`.

---

### Item 4: Approximate Feasibility Exponent, Rank Scaling, and Union-Bound Prefactor (Theorem 8)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 4, lines 592–682.
- **Discrepancy**: Theorem 8 assumes `ε ≥ 3 (m + 1) δ w^2 max_i ‖A_i‖_F` and claims `ε`-feasibility of `(RP)` with probability at least `1 - 16 (∑_i r_{A_i}) exp(-C δ^2 k^5 γ^4)`:
  1. As in Item 2, the exponent `k^5 γ^4` exceeds the true linear `k γ^2` scaling; on the `1 × 1` SDP `C = 0, A_0 = [1], b_0 = 1` with `w = 1, δ = 1/12, ε = 1/2, γ = 1/2` (where `m = 1` and `16 = 8(m + 1)`), the zero-projector event `P = 0` occurs with probability `(1/2)^k` and prevents `(RP)` from being `(1/2)`-feasible, refuting `1 - 16 exp(-C (1/12)^2 k^5 (1/2)^4)` for every `C > 0`.
  2. The Carathéodory union bound in proof lines 618 and 681 produces prefactor `8 (m + 1) ∑_i rank(A_i)` rather than `16 ∑_i rank(A_i)` for general `m`, and bounding the quadratic-form error inherits the nuclear-norm / `√(rank A_i)` factor from Item 3.
- **Lean counterexample**: [`erratum_approx_feasibility_k5_exponent`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean).
- **Repaired statements**: [`OptimalityBounds.lean`](Papers/arxiv_2406_14249/OptimalityBounds.lean) proves `lemma_approx_feasibility_sharp` (assuming `(2 δ + δ^2) w^2 ‖A_i‖_* ≤ ε` for each `i`) and `lemma_approx_feasibility` (assuming `3 δ w^2 √((A_i).rank) ‖A_i‖_F ≤ ε` for each `i`), with probability at least `1 - 8 (m + 1) (∑_i (A_i).rank) exp(-sparseSubgaussianConst * δ^2 * k * γ^2)`.

---

### Item 5: Strict Positive Definiteness in the Proof of Slater's Condition (Lemma 10)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 4, lines 727–756.
- **Discrepancy**: In the proof of Lemma 10, line 746 asserts that "positive definiteness is preserved by applying the map `φ_P`", constructing `Ŷ = P X̂ P^\top ≻ 0` from `X̂ ≻ 0`. Whenever `P ∈ ℝ^{k × n}` fails to have full row rank `k` (including `k > n`, or any `P` with a vanishing row), `P X̂ P^\top` is singular and fails to be positive definite for every `X̂`.
  Nevertheless, the lemma's conclusion holds unconditionally without projecting `X̂`: taking `Y = I_k ≻ 0` and slacks `β̄_i, β̲_i > 0` satisfying `β̄_i - β̲_i = b_i - ⟨P A_i P^\top, I_k⟩` places `(I_k, β̄, β̲)` in the strict interior of `(RP_λ)` for every `S` and `P`.
- **Lean counterexamples**: [`erratum_lemma10_congruence_not_posDef_det`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) and [`erratum_lemma10_congruence_not_posDef_prob`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean) (showing row-`0` vanishing happens with probability `1/8` for `k = 2, n = 3, γ = 1/2`).
- **Repaired / unconditional statements**: [`OptimalityBounds.lean`](Papers/arxiv_2406_14249/OptimalityBounds.lean) proves both the unconditional Slater theorems `isRegPrimalSlater_self` / `lemm_strong_duality_of_projected` and the surjective-projector version `IsRegPrimalSlater.projected_of_surjective` (assuming `Function.Surjective P.mulVec`).

---

### Item 6: `(D)`-Feasibility and Strong-Duality Omissions in Primal-Value Equivalence (Proposition 3)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 4, lines 758–787.
- **Discrepancy**: Proposition 3 states that if `(P)` is bounded and feasible and "all the dual variables `y_i` are within the bounded intervals `(ub_i, lb_i)`", then `(P)` and `(P_λ)` have the same optimal solution, while its proof (lines 779–782) invokes feasibility of `(D)` and strong duality (`val(P) = val(D)`). Two readings arise from the wording:
  1. **Dual-optimizer-in-box reading**: if `(P)` and `(D)` are both nonempty with finite optimal values and an optimal dual solution `y^*` lies strictly inside the open box `(lb_i, ub_i)` while `F_{(D)}` is unbounded, strong duality need not hold without an explicit assumption. On the symmetric `3 × 2` SDP `C = diag(1, 0, 0)`, `A_0 = e_1 e_1^\top`, `A_1 = [[1,0,0],[0,0,1],[0,1,0]]`, `b = (0, 1)` with `B = ⟨(-2, -1), (2, 1)⟩`, `(P)` and `(D)` are nonempty with finite optimal values `val(P) = 1` and `val(D) = 0`, `F_{(D)} = {(y_0, 0) : y_0 ≤ 0}` is an unbounded ray of dual optimal vectors containing `y^* = (0, 0)` strictly inside `(-2, 2) × (-1, 1)`, yet Slater's condition fails and `val(P) = 1 ≠ 0 = val(D) = val(P_λ)`.
  2. **Literal global-box reading (`∀ y ∈ F_{(D)}, lb_i < y_i < ub_i`)**: when `(D)` is also assumed nonempty (`S.dualFeasibleSet.Nonempty`), global open-box containment forces `F_{(D)}` to be compact (zero dual recession cone), which implies Slater's condition and strong duality automatically. If `(D)`-feasibility is omitted, however, `∀ y ∈ F_{(D)}, lb_i < y_i < ub_i` holds vacuously whenever `F_{(D)} = ∅`: on the symmetric `2 × 1` SDP `C = [[0, 1], [1, 0]]`, `A_0 = e_1 e_1^\top`, `b_0 = 0` with `B = ⟨[-1], [1]⟩`, `(P)` is nonempty and bounded (`val(P) = 0`), `F_{(D)} = ∅`, yet `val(P_λ) = ⊥ ≠ 0 = val(P)`.
- **Lean counterexamples**: [`exists_sdp_duality_gap_with_optimal_dual_in_box`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean) and [`exists_sdp_dual_infeasible_primal_gap`](Papers/arxiv_2406_14249/ErrataDualityCounterexamples.lean).
- **Repaired statements**: [`OptimalityBounds.lean`](Papers/arxiv_2406_14249/OptimalityBounds.lean) provides two formulations:
  1. `prop_equivalence_of_primal_of_optimal_dual`, assuming zero duality gap `S.primalOptVal = S.dualOptVal` and a dual optimizer `ystar` in the open box `(lb_i, ub_i)`.
  2. `prop_equivalence_of_primal_of_bounded_dual`, assuming `S.IsSymmetric`, `S.primalFeasibleSet.Nonempty`, `S.dualFeasibleSet.Nonempty`, and that *every* dual feasible vector `y ∈ F_{(D)}` lies strictly inside `(lb_i, ub_i)` — proving via the conic Stiemke alternative that global open-box dual boundedness forces the dual recession cone to be `{0}` and hence implies Slater feasibility and zero duality gap for `(P)`.

---

### Item 7: Projected Optimality Bounds — Exponent, Rank Scaling, and Error-Term Typo (Theorem 11 and Corollary 2)

- **Source location**: `main.tex` (`arXiv:2406.14249v1`), Section 4, lines 815–821, 884–890, and 903–907.
- **Discrepancy**:
  1. Theorem 11 (line 816) and Corollary 2 (line 885) use failure probability `8 (r_C r_{X^*} + ∑_i r_{A_i} r_{X^*}) exp(-C ε^2 k^5 γ^4)` (with line 906 writing `(ln(... / δ) / (C ε^2 γ^2))^{1/5}`). On the `1 × 1` SDP `C = 0, A_0 = [1], b_0 = 1` with `B = ⟨![-1], ![2]⟩`, `ε = 1/6`, and `γ = 1/2`, the event `P = 0` occurs with probability `(1/2)^k` and gives `val(RP_λ) = 2`, dual optimizer `z^* = [2]`, and error term `E = 1`, yielding `val(RP_λ) - E = 1 > 0 = val(P_λ) = val(P)`.
  2. The Frobenius error term `3 ε ‖·‖_F ‖X^*‖_*` requires either the sharp nuclear–Frobenius bound `(2 ε ‖M‖_F + ε^2 ‖M‖_*) ‖X^*‖_*` or the rank hypotheses `ε √(C.rank) ≤ 1` and `ε √((A_i).rank) ≤ 1` (from Item 3).
  3. As a typographical discrepancy in lines 820 and 889, the second argument of `max` in `E` omits `ε` (`-3 z_i^* ‖A_i‖_F ‖X^*‖_*`), whereas proof line 866 correctly carries `-3 z_i^* ε ‖A_i‖_F ‖X^*‖_*` (matching `3 ε |z_i^*| ‖A_i‖_F ‖X^*‖_*`).
- **Lean counterexample**: [`erratum_thm11_cor2_k5_exponent`](Papers/arxiv_2406_14249/ErrataCounterexamples.lean).
- **Repaired statements**: [`OptimalityBounds.lean`](Papers/arxiv_2406_14249/OptimalityBounds.lean) proves `thm_main_projected_sdp_optimality_sharp`, `thm_main_projected_sdp_optimality`, `cor_optimality_bounds_of_original_problem_sharp`, `cor_optimality_bounds_of_original_problem`, and the linear target-dimension threshold `target_dim_lower_bound`.

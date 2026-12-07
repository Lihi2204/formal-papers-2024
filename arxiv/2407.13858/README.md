# Lean 4 Formalization of `arXiv:2407.13858v2`: *Quantum Natural Stochastic Pairwise Coordinate Descent*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source discrepancies discovered during formalization are proved inside Lean under standard Lean axioms and documented in [Formalization Notes](#formalization-notes):
1. **Eq. (5) / Supp Note 4**: Squared Uhlmann fidelity is not jointly concave (`erratum1_counterexample` gives `1/4 < 1/2` on `erratum1PQC`, a `LayeredPQC 2 2` circuit); repairing via joint concavity of `rootUhlmannFidelity` preserves both end-to-end bounds (`uhlmannFidelity_ge_ensembleFidelity`, `buresDist_channel_le_ensembleDist`).
2. **Supp Note 2 Eq. (A.5) & Theorem A.1**: Omitting the square on the quadratic norm forces any differentiable QGI function on `ℝ` to be constant (`unsquared_quadSmooth_and_qgi_forces_const`), and `μ / L = 1` is attained on `L(θ) = (1/2) θ₀²` (`qngd_ratio_eq_one_attained`).
3. **Supp Note 3 (1-qubit VQE)**: The saddle-point limit of `∇Lᵀ F⁻¹ ∇L` equals `4` rather than `1` (`vqe_saddle_limit_eq_four_pos`, `vqe_saddle_limit_eq_four_neg`), and uniform QGI fails on `[0, π) × [π/2, 3π/2]` near `(π, π)` (`vqe_not_uniform_QGI_on_R`) while holding sharply on `[0, θ₀] × [π/2, 3π/2]` for `θ₀ ∈ [0, π)` (`vqe_repaired_QGI_on_subrect`).
4. **Informal sample-complexity threshold**: `k ≥ ((1 - σ)/σ) ln(r₀/(ε - Δ))` is necessary (`informal_iter_bound_necessary`) rather than sufficient (`erratum4_counterexample` at `σ = 1/2, k = 1`); the sufficient bound is `k ≥ (1/σ) ln(r₀/(ε - Δ))` (`sample_complexity_sufficient`, `twoQnscd_sampleComplexity_isBigO`).
5. **Theorem 3 Assumption 2 & uniform `α²` bound**: Global `SatisfiesRegQGI` on all of `ℝ^c` (`c > 1`) forces any `4π`-periodic PQC expected loss to be constant (`erratum5_pqc_global_regQGI_forces_const`), and more generally forces any differentiable loss with a global uniform gradient or unbiased gradient-estimator second-moment bound to be constant (`erratum5_bounded_grad_global_regQGI_forces_const`, `erratum5_bounded_moment_global_regQGI_forces_const`). On a forward-invariant domain `Ω`, the general-loss Theorem 3 (`general_twoQnscd_convergence_on`) is instantiated end-to-end for all `t : ℕ` on the non-constant quadratic loss `L(θ) = (1/2) (θ ⬝ᵥ θ)` with `witness1PQC` and `witness1Ensemble` on the unit ball `B(0, 1)` (`witness1_general_twoQnscd_convergence`), while `witness2_escapes_bounded_basin` shows that unprojected Algorithm 1 trajectories on the `0-1` PQC loss `witness2PQC` exit the bounded basin `|θ₀ + θ₁ + θ₂| ≤ π/2` with strictly positive probability.

*Notation note (Supplementary Note 14 `4Q` circuit)*: `SupplementMaterial_npj.tex:862` informally refers to two macro-layers (each combining `R_Y` and `R_Z` rotations followed by an entangling layer), while the explicit `4`-qubit diagram (`SupplementMaterial_npj.tex:866-872`) and `β`-threshold table (`SupplementMaterial_npj.tex:928`) have `L = 4` single-axis rotation layers (`R_Y`, `R_Z`, `R_Y`, `R_Z`, `16` parameters) interleaved with two CNOT entangling layers, modeled verbatim in `pqc4Q : LayeredPQC 4 4` and `suppNote14_pqc_param_counts`.

This document records five mathematical statement discrepancies identified while formalizing Mohammad Aamir Sohail, Mohsen Heidari, and S. Sandeep Pradhan, *Quantum Natural Stochastic Pairwise Coordinate Descent* (`arXiv:2407.13858v2`). Each discrepancy is verified with an explicit counterexample and amended statement proved under standard Lean axioms in `Papers.arxiv_2407_13858`.

---

### 1. Non-Concavity of Squared Uhlmann Fidelity in Eq. (5) and Supplementary Note 4

- **Source locations**: `ArticleFile_npj.tex:4091-4092` (`eqn:lowerbound_UhlmannFidelity`) and `SupplementMaterial_npj.tex:415-422` (Supplementary Note 4, step (a)).
- **Note**: Eq. (5) and step (a) of Supplementary Note 4 invoke the "joint concavity of Uhlmann fidelity" to claim that for a convex mixture `ρ(θ) = ∑_x Q_X(x) |φ_x(θ)⟩⟨φ_x(θ)|`,
  $$f_\rho(\theta, \theta') \ge \sum_x Q_X(x) \lvert\langle \phi_x(\theta) \mid \phi_x(\theta')\rangle\rvert^2,$$
  and in Supplementary Note 4 step (a) that `f_ρ(∑_x Q_X(x) ρ_x^φ, ∑_x Q_X(x) ρ_x^ψ) ≥ ∑_x Q_X(x) f_ρ(ρ_x^φ, ρ_x^ψ)`. However, it is the **root** Uhlmann fidelity `F_root(ρ, σ) = Re Tr √(√ρ σ √ρ)` that is jointly concave, whereas the squared Uhlmann fidelity `F(ρ, σ) = F_root(ρ, σ)²` is not jointly concave.
- **Formal counterexamples**:
  - `Papers.arxiv_2407_13858.erratum1_counterexample` (`Papers/arxiv_2407_13858/EnsembleMetric.lean`): constructs a concrete 2-qubit, 2-layer PQC `erratum1PQC : LayeredPQC 2 2` (with CNOT entangling layer 0 and `PauliAxis.Z` rotations), ensemble `erratum1Ensemble` (`Q_X = [1/2, 1/2]`), and parameter vectors `erratum1Theta0`, `erratum1Theta1`, where `f_ρ(θ₀, θ₁) = 1/4 < 1/2 = ∑_x Q_X(x) |⟨φ_x(θ₀)|φ_x(θ₁)⟩|²` (`erratum1_uhlmannFidelity_eq`, `erratum1_sum_sq_overlap_eq`).
  - `Matrix.exists_uhlmannFidelity_not_jointlyConcave_fin_three` (`PaperLib/InformationTheory/QuantumChannel/Fidelity.lean`): minimal diagonal `Fin 3` counterexample (`1/4 < 1/2`).
- **Formalized statement**: Both end-to-end conclusions — `f_ρ(θ, θ') ≥ f_E(θ, θ')` and CPTP Bures-distance monotonicity `d_B(Φ(ρ₁), Φ(ρ₂)) ≤ d_E(E₁, E₂)` — remain valid when proved through joint concavity of `Matrix.rootUhlmannFidelity` (`Matrix.sum_smul_rootUhlmannFidelity_le`) combined with convexity of `|·|²` (`rootUhlmannFidelity_ge_sum_abs_overlap`, `uhlmannFidelity_ge_ensembleFidelity`, `buresDistSq_le_ensembleDistSq`, `buresDist_channel_le_ensembleDist`).

---

### 2. Unsquared Quadratic Norm in Eq. (A.5) and Strict Bound `μ / L < 1` in Supplementary Note 2

- **Source locations**: `SupplementMaterial_npj.tex:250` (`eqn:LsmoothQuadratic1`, item (a)) and `SupplementMaterial_npj.tex:288` (proof of Theorem A.1 `thm:QNGDconv`).
- **Note**:
  1. Item (a) of the smoothness assumption in `SupplementMaterial_npj.tex:250` writes `(L / 2) ‖θ₂ - θ₁‖_{F(θ₁)}` instead of the squared quadratic norm `(L / 2) ‖θ₂ - θ₁‖_{F(θ₁)}²` (note that `SupplementMaterial_npj.tex:277` in the proof of Theorem A.1 uses the squared quadratic norm `‖F(θ^{(t)})⁻¹ ∇L(θ^{(t)})‖_{F(θ^{(t)})}²`). On all of `ℝ^c`, any differentiable function satisfying both the QGI inequality (`μ > 0`) and the literal unsquared inequality (A.5) must be bounded above and have bounded gradient, forcing it to be constant.
  2. Line 288 of the proof of Theorem A.1 asserts the strict inequality `0 < μ / L < 1`, whereas QGI + quadratic `L`-smoothness only implies `0 < μ / L ≤ 1` (for non-constant `L`).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2407_13858.unsquared_quadSmooth_and_qgi_forces_const` (`Papers/arxiv_2407_13858/QNGDConvergence.lean`): proves that any differentiable `f : ℝ → ℝ` with global minimum `xStar` satisfying QGI (`μ > 0`) and the unsquared Eq. (A.5) satisfies `∀ x, f x = f xStar`.
  - `Papers.arxiv_2407_13858.qngd_ratio_eq_one_attained` (`Papers/arxiv_2407_13858/QNGDConvergence.lean`): on `Fin 1 → ℝ`, the non-constant quadratic loss `L(θ) = (1/2) θ₀²` with `F = 1`, `μ = 1`, `L = 1` satisfies every hypothesis of Theorem A.1 with `μ / L = 1`.
  - Formalizing `IsQuadSmooth` with the squared quadratic norm `quadNormSq (F θ₁) (θ₂ - θ₁)` yields the sharp inequality `qngd_mu_le_L` (`0 < μ / L` and either `L` constant or `μ / L ≤ 1`) and full Theorem A.1 (`qngd_convergence`).

---

### 3. VQE Saddle-Point Limit (`4` vs. `1`) and Uniform QGI Failure on `[0, π) × [π/2, 3π/2]` in Supplementary Note 3

- **Source locations**: `SupplementMaterial_npj.tex:395-397` (1-qubit Pauli-X VQE example).
- **Note**: For `U(θ, φ)` on `R = [0, π) × [π/2, 3π/2]`, `L(θ, φ) = cos θ cos φ`, and `F(θ, φ) = diag(cos² φ / 4, 1 / 4)`:
  1. Whenever `cos φ ≠ 0`, `∇L(θ, φ)ᵀ F(θ, φ)⁻¹ ∇L(θ, φ) = 4 (1 - cos² θ cos² φ)`. Hence its limit as `(θ, φ) → (π/2, π/2)` or `(π/2, 3π/2)` is `4`, not `1` as written in `SupplementMaterial_npj.tex:396`.
  2. Uniform QGI (`(1/2) ∇Lᵀ F⁻¹ ∇L ≥ μ (L(θ, φ) - L(0, π))`) does **not** hold for any fixed `μ > 0` over all of `R = [0, π) × [π/2, 3π/2]`: along `φ = π` as `θ → π⁻`, `L(θ, π) - (-1) = 1 - cos θ → 2`, while `(1/2) ∇Lᵀ F⁻¹ ∇L = 2 (1 - cos² θ) → 0`, so their ratio `2 (1 + cos θ) → 0`.
- **Formal disproofs and adjusted formulation** (`Papers/arxiv_2407_13858/QNGDConvergence.lean`):
  - `Papers.arxiv_2407_13858.vqe_qgi_identity`, `vqe_saddle_limit_eq_four_pos`, and `vqe_saddle_limit_eq_four_neg` prove the exact value and limits equal to `4`.
  - `Papers.arxiv_2407_13858.vqe_not_uniform_QGI_on_R` refutes uniform QGI on `[0, π) × [π/2, 3π/2]` for every `μ > 0`.
  - `Papers.arxiv_2407_13858.vqe_repaired_QGI_on_subrect` and `vqe_repaired_QGI_on_subrect_metric` prove that uniform QGI holds on every closed subrectangle `[0, θ₀] × [π/2, 3π/2]` (`0 ≤ θ₀ < π`) with sharp constant `μ₀ = 2 (1 + min(0, cos θ₀)) > 0` (in particular `μ₀ = 2` on `[0, π/2] × [π/2, 3π/2]`).

---

### 4. Informal Iteration-Complexity Threshold in `ArticleFile_npj.tex:3999-4002`

- **Source location**: `ArticleFile_npj.tex:3999-4002` (Results overview, Sample Complexity paragraph).
- **Note**: The article writes that to ensure `𝔼[L(θ^(k)) - L(θ*)] ≤ ε` (assuming `ε > Δ`), "the number of iterations needed ... is given by `k ≥ ((1 - σ) / σ) ln(r₀ / (ε - Δ))`." Because `1 - σ ≤ exp(-σ)` yields the weaker lower bound `-σ / (1 - σ) ≤ ln(1 - σ)`, the factor `(1 - σ) / σ` is **necessary** for `(1 - σ)^k r₀ + Δ ≤ ε`, not **sufficient**.
- **Formal proof, disproof, and repair** (`Papers/arxiv_2407_13858/SampleComplexity.lean`):
  - `Papers.arxiv_2407_13858.informal_iter_bound_necessary` proves necessity: `(1 - σ)^k r₀ + Δ ≤ ε` implies `((1 - σ)/σ) ln(r₀/(ε - Δ)) ≤ k`.
  - `Papers.arxiv_2407_13858.erratum4_counterexample` refutes sufficiency using `σ = 1/2`, `r₀ = 1`, `Δ = 0`, `ε = exp(-1)`, `k = 1`, where `((1 - σ)/σ) ln(r₀/(ε - Δ)) = 1 ≤ k` yet `(1 - σ)^k r₀ + Δ = 1/2 > exp(-1) = ε`.
  - `Papers.arxiv_2407_13858.sample_complexity_sufficient`, `twoQnscd_sampleComplexity_bound`, and `twoQnscd_sampleComplexity_isBigO` formalize the sharp sufficient threshold `k ≥ (1/σ) ln(r₀/(ε - Δ))` (and hence the stated `O(c² ln(r₀/(ε - Δ)))` sample complexity of Theorem 4, `thm:2QNSCDsample-comp`).

---

### 5. Global Regularized QGI (Assumption 2) with Uniformly Bounded Gradient Moments and `4π`-Periodic PQC Losses in Theorem 3

- **Source location**: `ArticleFile_npj.tex:4265-4294` (Assumption 2 and Theorem 3 `thm:2QNCDconv`), `SupplementMaterial_npj.tex:784-792` (Supplementary Note 13, step `T₂` defining `α² = max_{(i,j)} 𝔼[‖|Z̃_{[i,j]}^{(t)} - (2β/c) I₂|⁻¹‖²] 𝔼[‖[g_i^{(t)}, g_j^{(t)}]‖²]` at line 790).
- **Note**:
  1. **Periodicity obstruction on PQC losses**: Assumption 2 requires the regularized QGI inequality globally for **all** `θ ∈ ℝ^c` (`μBar > 0`, `β > 0`). However, every layered PQC unitary `C.unitary θ` built from single-qubit Pauli rotations `exp(-i θ_k σ_k / 2)` is `4π`-periodic in every coordinate (`LayeredPQC.unitary_add_four_pi_int`). Consequently, any PQC expected loss `L_PQC(θ) = expectedLoss Q φ Λ ℓ (C.unitary θ)` is continuous and `4π`-periodic on `ℝ^c`, so it attains a **global maximum** `θMax` where `∇L_PQC(θMax) = 0`. Since `(c - 1)⁻¹ F(θMax) + 2β I ≥ 2β I > 0` (`c > 1`, `β > 0`), Assumption 2 forces `0 ≥ μBar (L_PQC(θMax) - L_PQC(θ*))`, making `L_PQC` globally constant.
  2. **Global bounded-gradient / bounded-moment incompatibility**: More generally, even for an arbitrary differentiable function `L : (Coord d L → ℝ) → ℝ` (not necessarily periodic or PQC-derived), global `SatisfiesRegQGI` on all of `ℝ^c` (`μBar > 0`, `β > 0`) implies global Polyak–Łojasiewicz with constant `2β μBar` (`2 * β * μBar`, `satisfiesRegQGI_implies_PL`), which in turn forces quadratic growth at infinity if `L` is non-constant; hence **no** non-constant loss on `ℝ^c` can simultaneously satisfy global `SatisfiesRegQGI` and have uniformly bounded gradient norm `‖∇L(θ)‖ ≤ B` — or, a fortiori, a finite global uniform gradient-estimator second-moment bound `sup_{θ ∈ ℝ^c} 𝔼[‖g(θ)‖²] < ∞` as assumed by Supplementary Note 13 (`twoQnscdAlphaSq` / `genAlphaSqOn`).
  3. **Basin escape on unprojected PQC trajectories**: On a genuine non-constant PQC loss (`witness2PQC`), the basin-restricted regularized QGI holds on `Ω = {θ | |θ₀ + θ₁ + θ₂| ≤ π/2}`, whereas the unprojected Algorithm 1 step rule can jump out of `Ω` with strictly positive probability (`witness2_badStep_escapes_t1`, `witness2_escapes_bounded_basin`).
- **Formal proofs and scoped non-vacuous theorem** (`Papers/arxiv_2407_13858/SampleComplexity.lean`, `Convergence2QNSCD.lean`, `GeneralConvergence.lean`, `WitnessTrajectories.lean`):
  - `Papers.arxiv_2407_13858.erratum5_pqc_global_regQGI_forces_const` proves under `1 < c`, `β > 0`, and `μBar > 0` that global `SatisfiesRegQGI` on all of `ℝ^c` forces any `4π`-periodic PQC expected loss `expectedLoss Q φ Λ ℓ (C.unitary θ)` to be constant.
  - `Papers.arxiv_2407_13858.erratum5_bounded_grad_global_regQGI_forces_const` and `Papers.arxiv_2407_13858.erratum5_bounded_moment_global_regQGI_forces_const` prove that global `SatisfiesRegQGI` on all of `ℝ^c` (`μBar > 0`, `β > 0`) combined with either a global uniform gradient bound or a global uniform unbiased-estimator second-moment bound forces any differentiable loss `L` to be globally constant.
  - Both the Algorithm 3 PQC Theorem 3 (`twoQnscd_convergence_on`, `twoQnscd_convergence`) and the general-loss Theorem 3 (`general_twoQnscd_convergence_on`, `general_twoQnscd_convergence`) are formalized on trajectory-invariant domains `Ω` (with finite local moment bound `genAlphaSqOn` / `twoQnscdAlphaSq`) as well as globally, paired with explicit intended-domain witnesses:
    - `Papers.arxiv_2407_13858.witness1_general_twoQnscd_convergence`: full end-to-end instantiation of `general_twoQnscd_convergence_on` for **all** `t : ℕ` on the non-constant quadratic loss `L(θ) = (1/2) (θ ⬝ᵥ θ)` paired with the genuine 1-qubit, 3-layer PQC `witness1PQC`, 2-state mixed ensemble `witness1Ensemble`, unbiased noisy gradient oracle `witness1GradG`, and forward-invariant unit ball `Ω = {θ | ∑_k θ_k² ≤ 1}` (on which `genReachable` stays inside `Ω` at every step `t` and all hypotheses including smoothness, regularized QGI, finite `α²`, and `0 < σ ≤ 1` hold jointly).
    - `Papers.arxiv_2407_13858.nonvacuity_general_loss_global_assumptions` and `Papers.arxiv_2407_13858.nonvacuity_pqc_basin_assumptions`: static joint witnesses for global Assumption 1–2 (`witness1PQC`) and for the `0-1` PQC classification loss on `Ω = {θ | |θ₀ + θ₁ + θ₂| ≤ π/2}` (`witness2PQC`, `witness2POVM`, `witness2Ensemble`), complemented by `witness2_badStep_escapes_t1` and `witness2_escapes_bounded_basin` demonstrating that unprojected Algorithm 1 trajectories exit `Ω` with positive probability.

## Source & Attribution

- **Title**: *Quantum Natural Stochastic Pairwise Coordinate Descent*
- **Author(s)**: Mohammad Aamir Sohail, Mohsen Heidari, S. Sandeep Pradhan
- **Copyright**: Copyright © 2025 Mohammad Aamir Sohail, Mohsen Heidari, S. Sandeep Pradhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13858 (`arXiv:2407.13858v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Formalized version**: `arXiv:2407.13858v2` (`ArticleFile_npj.tex` and `SupplementMaterial_npj.tex`, submitted 2025-06-03, updated 2025-06-05).
- **Mathematical scope**: All compiled definitions, lemmas, propositions, theorems, algorithms, remarks, dataset/circuit/POVM/RQSGD constructions, and mathematical examples from the main article and Supplementary Notes 1–14 are formalized (incorporating verified repairs and scope clarifications detailed in `## Formalization Notes` and explicit counterexample theorems under standard Lean axioms).
- **Experimental / empirical figures and tables**: Numerical Pennylane simulation runs and empirical accuracy curves/tables (`Figure_2`, `Figure_3` plots, `Figure_A1` trajectory plots, `Figure_A2`, and `table:accuracy`) are outside theorem-proving scope; the underlying multi-qubit synthetic dataset states and label marginals (`ArticleFile_npj.tex:4607-4631`, `Figure_3`), VQE energy landscape and singular boundaries (`Figure_A1`), Holevo–Helstrom optimal loss benchmark (`eqn:optimalLoss`), and Supplementary Note 14 readout parity POVMs, `3Q`–`6Q` PQCs, regularization thresholds, and `2-RQSGD`/`6-RQSGD` unbiasedness proofs are formalized mathematically.

---

## Architecture & Module Map

### Reusable Library Foundation (`PaperLib/`)

- `PaperLib/InformationTheory/QuantumChannel/Fidelity.lean`: Universe-polymorphic finite-dimensional theory of root Uhlmann fidelity (`Matrix.rootUhlmannFidelity`), squared Uhlmann fidelity (`Matrix.uhlmannFidelity`), and Bures distance (`Matrix.buresDistSq`, `Matrix.buresDist`) over `RCLike 𝕜`:
  - Trace-norm identity `‖√ρ √σ‖₁`, symmetry, self-fidelity, scaling, isometric invariance, diagonal Bhattacharyya formula, and pure-state evaluations.
  - Purely algebraic/spectral Watrous block-PSD SDP characterization, trace Cauchy–Schwarz, density-matrix bounds, and `d_B(ρ, σ) = 0 ↔ ρ = σ`.
  - Joint concavity of `Matrix.rootUhlmannFidelity` (`Matrix.sum_smul_rootUhlmannFidelity_le`, `Matrix.concaveOn_rootUhlmannFidelity`), CPTP data-processing inequality (`QuantumInformation.QuantumChannel.uhlmannFidelity_le`, `QuantumChannel.buresDistSq_le`), and a `Fin 3` witness that squared Uhlmann fidelity is not jointly concave.

### Paper Modules (`Papers/arxiv_2407_13858/`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Umbrella.lean` | Umbrella export | Exports all 12 leaf modules under `namespace Papers.arxiv_2407_13858` |
| `Defs.lean` | Results (PQC & QML Model), Eq. (`eq:utheta`), Eqs. (`eqn:persampleloss`)–(`eqn:ensemble_dist`), Supp Note 1 Defs 1–2 | `PureEnsemble`, `observableCov`, `ensembleOverlap`, `ensembleFidelity`, `ensembleDist`, `LayeredPQC`, `bornProb`, `perSampleLoss`, `expectedLoss`, `fubiniStudyMetric`, `buresMetricEntry` |
| `EnsembleMetric.lean` | Eq. (5), Supp Note 4, Thm 1 (`thm:EQFI`), Lemma 1 (`lem:QNN_EQFI`), Supp Notes 5–6 | `ensembleDist_eq_zero_iff`, `uhlmannFidelity_ge_ensembleFidelity`, `buresDist_channel_le_ensembleDist`, `erratum1_counterexample`, `eqfiMatrix`, `eqfi_eq_half_mixed_partial`, `eqfiMatrix_pure_eq_fubiniStudyMetric`, `LayeredPQC.eqfiMatrix_diag`, `pqcEqfi` |
| `QFIMEstimator.lean` | Lemma 2 (`lem:seq_meas_anticommutator`), Algorithm 2 (`alg:qfimEst`), Lemma 3 (`lem:2x2estimateQFIM`), Theorem 2 (`thm:unbiasedQFIM`), Remark 2 (`rem:beta`), Supp Notes 7–9 & 14 | `seq_meas_anticommutator`, `qfimSampleProb`, `zSubmatEst`, `unbiased_zSubmatEst`, `zBarMat`, `unbiased_zBarMat`, `shiftedZSubmat_posDef_iff`, `suppNote14_beta_thresholds_posDef` |
| `GradEstimator.lean` | Supp Notes 10–12, Lemma A.1 (`lem:param_rule`), Lemma 4 (`lem:obs_commutator`), Algorithm 3 (`alg:gradientEst`), Lemma 5 (`thm:unbiasedgrad`), Eq. (`eqn:optimalLoss`) | `expectedLoss_partialDeriv`, `commutator_eq_exp_sub_exp`, `trace_commutator_eq_ancilla_obs`, `unbiased_coordGradEst`, `unbiased_gradEstimator`, `holevo_helstrom_lower_bound`, `holevo_helstrom_attained` |
| `QNGDConvergence.lean` | Supp Note 2 (Defs 3–4, Example 1, Theorem A.1 `thm:QNGDconv`), Supp Note 3 (1-qubit VQE example) | `SatisfiesPL`, `satisfiesPL_iff_isPolyakLojasiewicz`, `SatisfiesQGI`, `IsQuadSmooth`, `qngd_convergence`, `unsquared_quadSmooth_and_qgi_forces_const`, `qngd_ratio_eq_one_attained`, `polarLoss_not_PL`, `polarLoss_satisfies_QGI`, `vqeFubiniStudy_eq`, `vqe_saddle_limit_eq_four_pos`, `vqe_not_uniform_QGI_on_R`, `vqe_repaired_QGI_on_subrect` |
| `UpdateEquiv.lean` | Eqs. (`eq:2QNCD update`), (`eqn:updaterule2QNSCDfinal`), (`eqn:2QNSCDfinalequivalent`), Assumptions 1–2 | `matAbs`, `twoQnscd_updateVec_equiv`, `IsPairwiseSmooth`, `IsPairwiseSmoothOn`, `regEqfiMetric`, `SatisfiesRegQGI`, `SatisfiesRegQGIOn`, `satisfiesRegQGI_implies_PL`, `regQGI_contraction_le` |
| `Algorithm2QNSCD.lean` | Algorithm 1 (`alg:2-QNSCD`), Supp Note 13 (`α²` moment bound) | `StepSample`, `stepSampleProb`, `qnscdStep`, `qnscdPathState`, `qnscdPathProb`, `qnscdExpectation_succ`, `twoQnscdAlphaSq`, `twoQnscdAlphaSq_nonneg_and_le` |
| `Convergence2QNSCD.lean` | Theorem 3 (`thm:2QNCDconv`, Eq. `eq:2QNCDconvergence_rate`), Supp Note 13 (Algorithm 3 PQC losses) | `step_t2_bound`, `one_step_qnscd_descent`, `basin_contraction_le`, `twoQnscd_convergence_on`, `twoQnscd_convergence` |
| `GeneralConvergence.lean` | Theorem 3 (`thm:2QNCDconv`, Supp Note 13) for general smooth losses with unbiased coordinate-gradient oracle; global bounded-moment obstruction | `GenStepSample`, `genQnscdStep`, `genQnscdExpectation`, `genAlphaSqOn`, `genReachable`, `general_one_step_qnscd_descent`, `general_twoQnscd_convergence_on`, `general_twoQnscd_convergence`, `erratum5_bounded_grad_global_regQGI_forces_const`, `erratum5_bounded_moment_global_regQGI_forces_const` |
| `SampleComplexity.lean` | Theorem 4 (`thm:2QNSCDsample-comp`), informal sample-complexity & fixed-budget remarks, Note 5 periodicity obstruction, static non-vacuity witnesses | `sample_complexity_sufficient`, `twoQnscd_sampleComplexity_bound`, `twoQnscd_sampleComplexity_isBigO`, `informal_iter_bound_necessary`, `erratum4_counterexample`, `fixed_budget_tradeoff`, `erratum5_pqc_global_regQGI_forces_const`, `nonvacuity_general_loss_global_assumptions`, `nonvacuity_pqc_basin_assumptions`, `nonvacuity_pqc_eqfi_nontrivial` |
| `WitnessTrajectories.lean` | End-to-end trajectory instantiation of Theorem 3 on Witness 1 (`B(0, 1)` forward-invariant ball) and bounded-basin escape for Witness 2 | `witness1GradP`, `witness1GradG`, `witness1Theta0`, `witness1_general_twoQnscd_convergence`, `witness2BadStep`, `witness2_badStep_escapes_t1`, `witness2_escapes_bounded_basin` |
| `ExperimentSetup.lean` | Methods (Dataset Generation, `Figure_3`), Supp Note 14 (readout parity POVMs, `3Q`–`6Q` circuits, `2-RQSGD` & `6-RQSGD` unbiasedness) | `qubitBinEquiv`, `datasetPhi1`, `datasetPhi2`, `datasetPhi3`, `dataset_two_qubit_figure3`, `dataset_three_qubit_eval`, `dataset_label_marginals`, `suppNote14POVM3Q`, `suppNote14POVMEven`, `cnotGate`, `pqc3Q`–`pqc6Q2`, `suppNote14_pqc_param_counts`, `unbiased_rqsgd2Estimator`, `unbiased_rqsgd6Estimator` |

---

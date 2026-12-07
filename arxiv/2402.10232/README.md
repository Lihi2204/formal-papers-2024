# Formalization of `arXiv:2402.10232v4`: *Simple, unified analysis of Johnson-Lindenstrauss with applications*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Simple, unified analysis of Johnson-Lindenstrauss with applications*
- **Author(s)**: Yingru Li
- **Copyright**: Copyright © 2024 Yingru Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10232 (`arXiv:2402.10232v4`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, lemma, proposition, and theorem in `arXiv:2402.10232v4` (Sections 1–5 and Appendices A–B of `main.tex`) is formalized in Lean 4 inside `namespace Papers.arxiv_2402_10232`.
- Both headline constant `64` / `8` results (`thm:hdhw`, `thm:hdhw-gen`) and the constant `64` covariance-factorization tradeoff (`prop:statistics-computation-tradeoff`) hold literally as stated and are proved with exact constants.
- Six minor source-statement discrepancies identified during formalization (`thm:hdhw-diag`, `lem:mgf-beta`, `lem:bernoulli-complex-moment`, `lem:spectral-norm-eps-net`, `def:bernstein`, and the `1/m` constant in `ex:unifcube`) have explicit genuine-carrier counterexamples in `Papers/arxiv-2402.10232/Errata.lean` and sharp repaired theorems in the main modules; see `## Formalization Notes` below.

## Shared Mathematical Carriers

The formalization reuses canonical carriers and probability/matrix infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Sub-Gaussian scalar & vector distributions**: `ProbabilityTheory.HasSubgaussianMGF` (`Mathlib.Probability.Moments.SubGaussian`), `ProbabilityTheory.IsSubgaussianVec` (`PaperLib.Statistics.HighDimensional.SubgaussianProcess`).
- **Beta, spherical, Rademacher, and Gaussian laws**: `ProbabilityTheory.betaMeasure` (`Mathlib.Probability.Distributions.Beta`, `TauCeti.Probability.Distributions.Beta.{Basic,Symmetric,Reflection}`), `TauCeti.Probability.uniformSphereMeasure` (`TauCeti.Probability.Distributions.Uniform.Sphere.*`), `ProbabilityTheory.rademacherProductMeasure` (`TauCeti.Probability.Distributions.Uniform.Finite`), `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.chiSquaredMeasure`, and `ProbabilityTheory.jlGaussianMatrixMeasure` (`PaperLib.Probability.Concentration.JohnsonLindenstrauss`).
- **Concentration & negative correlation**: `HasSubGammaMGF` / `HasTwoSidedSubGammaMGF` (`PaperLib.Probability.Concentration.SubGamma`), `HasBernsteinMomentBound` (`PaperLib.Probability.Concentration.SubWeibullBernstein`), `IsNegativelyCorrelatedBool` / hypergeometric Chernoff bounds (`PaperLib.Probability.Concentration.NegativeCorrelation`), `Matrix.offDiagPart` (`PaperLib.Probability.Concentration.HansonWright.Basic`).
- **Covering numbers & spectral matrix theory**: `TauCeti.exists_finset_isCover_sphere` (`TauCeti.Analysis.Normed.Module.CoveringNumber`), `CFC.sqrt` (`TauCeti.Analysis.Matrix.Sqrt`), `Matrix.toEuclideanLin` / `Matrix.l2_opNorm_*` (`TauCeti.Analysis.Matrix.{EuclideanLin,Eigenvalues.OperatorNorm}`, `PaperLib.Analysis.Matrix.{OperatorNormFrobenius,RayleighBound}`).

## Module Map

- `Papers/arxiv-2402.10232.lean` — Root module re-exporting all 13 submodules.
- `Papers/arxiv-2402.10232/Defs.lean` — `IsGeometryPreserving`, `IsSubgaussianK`, `IsSubgaussianVecK`, matrix constructions (`gaussianJLMatrixMeasure`, `binaryJLMatrixMeasure`, `sphericalJLMatrixMeasure`, `sparseJLMatrixMeasure`, `IsBernsteinJL`, `IsRepairedBernsteinJL`, `IsSubExponentialJL`), and the squared-norm decomposition (`norm_sq_jlProjApply_sub_norm_sq`).
- `Papers/arxiv-2402.10232/BetaSphere.lean` — Beta central-moment recurrence (`betaMeasure_centralMoment_recurrence`), repaired MGF bound (`integral_exp_mul_sub_betaMeasure_le`), symmetric Beta sub-Gaussianity (`hasSubgaussianMGF_centered_betaMeasure`), and uniform sphere / scaled binary cube vector sub-Gaussianity (`isSubgaussianVecK_uniformSphere`, `isSubgaussianVecK_binaryJLVec`).
- `Papers/arxiv-2402.10232/Gaussianization.lean` — Squared-norm Gaussianization (`lem:mgf-squared-norm`) and centered squared-norm MGF and upper tail bounds (`lemma:upper-squared-norm`, `eq:mgf-squared-norm-1`, `eq:prob-squared-norm`).
- `Papers/arxiv-2402.10232/HansonWrightEngine.lean` — Hadamard-scaled matrices, logarithmic bounds on `[0, 9/16]` and `[0, 21/100]`, Gaussian comparison, and Bourgain selector decoupling (`mgf_vecQuadFormOffDiag_hadamard_le_of_block_le`).
- `Papers/arxiv-2402.10232/HansonWright.lean` — Generalized and standard high-dimensional Hanson-Wright inequalities (`thm:hdhw-gen`, `thm:hdhw`, exact constants `64` and `8`) and the rank-1 sharpened `16` / `4` specialization (`measureReal_abs_vecQuadFormOffDiag_vecMulVec_ge_le`).
- `Papers/arxiv-2402.10232/HansonWrightDiag.lean` — Diagonal sub-gamma tail (`eq:hdhw-diag`) and repaired non-negative diagonal high-dimensional Hanson-Wright inequality (`measureReal_quadForm_ge_le_of_diag_nonneg`).
- `Papers/arxiv-2402.10232/TailMoments.lean` — Moment-tail equivalence (`equivalent_condition_iff`, `equivalent_condition_nat_iff`) and repaired $s$-hot mask intersection moment bounds (`sparseMaskVec_inner_moment_le`, `sparseMaskVec_inner_moment_le_of_le`).
- `Papers/arxiv-2402.10232/JLUnitSparse.lean` — Unified unit-norm (binary-coin and spherical, constant `64`) and sparse JL geometry preservation (`prop:djl-unit-norm`, `prop:djl-sparse-jl`, including two-sided $\Theta(\cdot)$ bounds `sparseJLMatrixMeasure_exists_isGeometryPreserving_theta`).
- `Papers/arxiv-2402.10232/JLGaussianBernstein.lean` — Gaussian (`prop:djl-gaussian`, constant `8 (1 + 2 √2)^2`), literal and repaired Bernstein JL (`def:bernstein`), and unified sub-exponential sub-Gaussian JL (`IsSubExponentialJL`, subsuming Gaussian with `m`-independent parameters `v₀ = 2, c₀ = 2`, spherical, and binary-coin constructions with `O(ε⁻² log(2 / δ))`), plus Gaussian and zero-matrix witnesses.
- `Papers/arxiv-2402.10232/JLConstructions.lean` — Umbrella module re-exporting `JLUnitSparse` and `JLGaussianBernstein`, distributional JL existence (`lem:djl`), and concrete witnesses.
- `Papers/arxiv-2402.10232/SphereNet.lean` — Sphere covering (`lem:covering-sphere-1`) and repaired spectral-norm $\varepsilon$-net bound (`lem:spectral-norm-eps-net`).
- `Papers/arxiv-2402.10232/CovarianceFactorization.lean` — Incremental covariance matrix factorization identities, statistics-computation tradeoff (`prop:statistics-computation-tradeoff`, constant `64`) for both finite query sets and the unit sphere, and `covFactor_nonvacuity_witness`.
- `Papers/arxiv-2402.10232/Errata.lean` — Genuine-carrier counterexamples under standing assumptions for all six source-statement discrepancies.

## Formalization Notes

Six minor statement and proof discrepancies were identified while formalizing `arXiv:2402.10232v4` under standard Lean axioms. All six items are locally repairable without invalidating any downstream proposition or theorem; explicit genuine-carrier counterexamples under the paper's standing hypotheses are proved in `Papers/arxiv-2402.10232/Errata.lean`.

1. **Unshifted Diagonal High-Dimensional Hanson-Wright (`thm:hdhw-diag`, `appendix/nnd-hdhw.tex:2-10, 26`, `arXiv:2402.10232v4`)**:
   - The statement omits the diagonal expectation shift `m * ∑ i, a_{ii} K_i^2`, omits the prefactor `2` (needed for the diagonal + off-diagonal union bound), and takes an absolute value around `∑ i j, a_{ij} ⟪X_i, X_j⟫`. As noted in `appendix/nnd-hdhw.tex:75`, sub-Gaussianity alone yields only a one-sided upper tail for squared norms. Proof line `:26` also prints an undefined `‖Γ‖_2` factor in the choice of `λ` (absent from `eq:hdhw-diag` on line `:16`).
   - **Counterexample**: `Papers.arxiv_2402_10232.thm_hdhw_diag_counterexample` (`Errata.lean`) takes `n = 1`, `m = 1`, `A = 1`, and `X_0 = rademacherEuclideanVec (Fin 1)`, where at `t = 1` the event has probability `1 > exp (-C * min ...)` for every `C > 0`.
   - **Repair**: `Papers.arxiv_2402_10232.measureReal_quadForm_ge_le_of_diag_nonneg` (`HansonWrightDiag.lean`) proves the shifted one-sided upper tail with prefactor `2` and constant `1 / 256` from `eq:hdhw-diag` (`measureReal_diag_norm_sq_sub_ge_le`) and `thm:hdhw`.

2. **Asymmetric Beta Centered MGF and Central-Moment Proof Step (`lem:mgf-beta`, `sections/jl.tex:244-249, 259-263`, `arXiv:2402.10232v4`)**:
   - For `α > β > 0`, `Beta(α, β)` is negatively skewed, so `E[exp (λ (X - E[X]))] ≤ exp (λ^2 Var(X) / 2)` holds only for `λ ≥ 0` (omitted in `sections/jl.tex:248`, though line `:264` switches to `t ≥ 0`). In the proof (`sections/jl.tex:259-263`), `(β - α) * E[(X - μ)^{p-1}] > 0` for even `p` when `α > β`, so the first term of Skorski's recurrence (`sections/jl.tex:256`) cannot be dropped and `m_p = E[(X - μ)^p] / p!` fails `m_p ≤ Var(X)^{p/2} / p!!` for even `p ≥ 4`.
   - **Counterexamples**: `Papers.arxiv_2402_10232.lem_mgf_beta_neg_lam_counterexample` (`Beta(2, 1)`, `λ = -6`) and `Papers.arxiv_2402_10232.lem_mgf_beta_proof_kurtosis_counterexample` (`Beta(5, 1)`, `p = 4`) in `Errata.lean`.
   - **Repair**: `Papers.arxiv_2402_10232.integral_exp_mul_sub_betaMeasure_le` (`BetaSphere.lean`) proves the sharp bound for `0 < β ≤ α` and `λ ≥ 0` via the integrating-factor cumulant ODE, and `hasSubgaussianMGF_centered_betaMeasure` proves the unrestricted `λ ∈ ℝ` bound in the symmetric case `α = β` used by `ex:sphere`.

3. **Sparse-Mask Intersection Moment Hypothesis and Mean Shift (`lem:bernoulli-complex-moment`, `sections/jl.tex:144-150`, `arXiv:2402.10232v4`)**:
   - The statement omits `i ≠ j` (when `i = j`, `∑ k, η_{ik}^2 = s`) and omits the mean shift `+ s^2 / m` (for `i ≠ j`, `(E[(∑ k, η_{ik} η_{jk})^p])^{1/p} ≥ s^2 / m`). In `prop:djl-sparse-jl` (`sections/jl.tex:125, 130`), the lemma is only invoked for `i ≠ j` with `p ≃ s^2 / m`, where `s^2 / m` is dominated by `p`.
   - **Counterexamples**: `Papers.arxiv_2402_10232.lem_bernoulli_complex_moment_diag_counterexample` (`i = j`) and `Papers.arxiv_2402_10232.lem_bernoulli_complex_moment_offdiag_counterexample` (`i ≠ j`, `s = m`, `p = 1`) in `Errata.lean`.
   - **Repair**: `Papers.arxiv_2402_10232.sparseMaskVec_inner_moment_le` (`TailMoments.lean`) proves `(E[(∑ k, η_{ik} η_{jk})^p])^{1/p} ≤ s^2 / m + 24 * (√(s^2 / m * p) + p)` for `1 ≤ s ≤ m`, `i ≠ j`, `1 ≤ p`, and `sparseMaskVec_inner_moment_le_of_le` proves `≤ 25 * (√(s^2 / m * p) + p)` under `s^2 / m ≤ p`.

4. **Spectral-Norm $\varepsilon$-Net Parameter Range (`lem:spectral-norm-eps-net`, `sections/cov-factor.tex:8, 22-28`, `arXiv:2402.10232v4`)**:
   - `lem:spectral-norm-eps-net` states `ε ∈ (0, 1)` rather than `ε ∈ (0, 1 / 2)` (for `ε ≥ 1 / 2`, `(1 - 2 ε)⁻¹` is undefined or negative). Separately, `sections/cov-factor.tex:8` omits the outer `⁻¹` in writing `Σ = (Σ₀⁻¹ + σ⁻² ∑ x_t x_tᵀ)` (corrected on line `:49`).
   - **Counterexample**: `Papers.arxiv_2402_10232.lem_spectral_norm_eps_net_counterexample` (`Errata.lean`) takes `d = 1`, `A = 1`, `ε = 3 / 4 ∈ (0, 1)`, and `C = {-e₀, e₀}`, where `(1 - 2 ε)⁻¹ = -2 < 1 = ‖A‖`.
   - **Repair**: `Papers.arxiv_2402_10232.isHermitian_l2_opNorm_le_of_isCover` and `isHermitian_l2_opNorm_le_sSup_of_isCover` (`SphereNet.lean`) formalize the bound for `0 < ε < 1 / 2` (applied in `prop:statistics-computation-tradeoff` at `ε = 1 / 4`).

5. **Bernstein / Sub-Exponential Sub-Gaussian JL Condition (`def:bernstein`, `sections/jl.tex:223-236`, `arXiv:2402.10232v4`)**:
   - `def:bernstein` omits the unit expected squared-norm normalization `𝔼‖z_i‖^2 = 1` (allowing the degenerate `z_i ≡ 0` to satisfy the literal definition) and writes moment bounds for `k ≥ 3` with `(1/m)^{(k-2)/2}` scaling. Because `‖z_i‖^2 - 1` for Gaussian columns has fourth central moment `Θ(m⁻²)` rather than `O(m⁻³)`, a single-variable Bernstein moment bound `HasBernsteinMomentBound (·) (v₀ / m) (b₀ / m)` requires `b₀ = Θ(√m)` for Gaussian columns (`gaussianJL_isRepairedBernsteinJL`), whereas the sub-exponential composition argument cited in the remark (`sections/jl.tex:234-236`) works directly on two-sided sub-gamma MGF parameters `(v₀ / m, c₀ / m)` with `m`-independent constants.
   - **Counterexample**: `Papers.arxiv_2402_10232.def_bernstein_degenerate_counterexample` (`Errata.lean`) proves `m = 1, n = 1, z ≡ 0` satisfies literal `IsBernsteinJL` while failing `IsGeometryPreserving` for every `ε ∈ (0, 1)` and `δ < 1`.
   - **Repair**: `gaussianJL_isBernsteinJL` (`JLGaussianBernstein.lean`) verifies literal `IsBernsteinJL` for Gaussian columns (`5 ≤ m`). `IsSubExponentialJL` (`Defs.lean`) formalizes the sharp sub-exponential condition (`𝔼‖z_i‖^2 = 1` and `HasTwoSidedSubGammaMGF (‖z_i‖^2 - 1) (v₀ / m) (c₀ / m) P`), which uniformly subsumes Gaussian with `m`-independent constants `v₀ = 2, c₀ = 2` (`gaussianJL_isSubExponentialJL`), spherical (`sphericalJL_isSubExponentialJL`), binary-coin (`binaryJL_isSubExponentialJL`), and `IsRepairedBernsteinJL` (`IsRepairedBernsteinJL.isSubExponentialJL`), and establishes `m = O(ε⁻² log(2 / δ))` geometry preservation (`subExponentialJL_isGeometryPreserving` and `repairedBernsteinJL_isGeometryPreserving`, `JLGaussianBernstein.lean`).

6. **Sub-Gaussian Parameter of the Scaled Binary Cube (`ex:unifcube`, `sections/jl.tex:283`, `arXiv:2402.10232v4`)**:
   - Line `:283` writes "`1 / m`-sub-Gaussian", whereas the proof calculation on lines `:286-290` establishes MGF bound `exp (λ^2 / (2 m)) = exp (λ^2 (1 / √m)^2 / 2)`, corresponding to sub-Gaussian parameter `K = 1 / √m` (used accurately in `prop:djl-unit-norm`, lines `:44, 52`).
   - **Counterexample**: `Papers.arxiv_2402_10232.ex_unifcube_constant_counterexample` (`Errata.lean`) evaluates the MGF of `binaryJLVec 2` at `v = e₀`, `λ = 1` as `cosh (1 / √2) > exp (1 / 8)`, refuting `1 / 2`-sub-Gaussianity at `m = 2`.
   - **Repair**: `Papers.arxiv_2402_10232.isSubgaussianVecK_binaryJLVec` (`BetaSphere.lean`) proves `binaryJLVec m` is `(1 / √m)`-sub-Gaussian.

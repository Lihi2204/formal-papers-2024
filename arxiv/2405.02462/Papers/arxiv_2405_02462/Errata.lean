module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02462.Defs
public import TauCeti.Probability.Distributions.Wishart.Basic

import PaperLib.Probability.Distributions.InverseWishartMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Canonical Probability Witnesses and Source-Errata Counterexamples

This module constructs canonical product probability spaces realizing the random-design Gaussian
regression model in matrix and scalar form, establishes joint non-vacuity witnesses on
non-degenerate dimensions, and proves genuine-carrier counterexamples for every compiled
mathematical discrepancy documented in `README.md#formalization-notes`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».gdCanonicalSpace`, `gdCanonicalMeasure`,
  `gdCanonicalMeasure_joint_laws`: Product probability space and joint `HasLaw` / sequential
  `IndepFun` witnesses for multi-output regression tuples `(X, Z, x̂, ẑ)`.
* `Papers.«arxiv-2405.02462».scalarCanonicalSpace`, `scalarCanonicalMeasure`,
  `scalarCanonicalMeasure_joint_laws`: Product probability space and joint `HasLaw` / sequential
  `IndepFun` witnesses for scalar-output regression tuples `(X, z, x̂, ẑ)`.
* `Papers.«arxiv-2405.02462».witness_multiOutput_gd_intended_domain`,
  `witness_lsq_underparametrized_intended_domain`, `witness_lsq_overparametrized_intended_domain`,
  `witness_gd_bound_intended_domain`: Concrete non-degenerate intended-domain joint witnesses at
  `(m, n, N) = (2, 5, 8)`, `(n, N) = (6, 2)`, `(n, N) = (2, 6)`, and `(n, N) = (5, 8)`.
* `Papers.«arxiv-2405.02462».counterexample_thm_ee_multiOutput_noise`: Multi-output expected loss
  counterexample at `(m, n, N) = (2, 1, 1)` showing `4 ≠ 3`.
* `Papers.«arxiv-2405.02462».counterexample_thm_ee_sigma_sq_noise`,
  `counterexample_thm_bb_sigma_sq_variance`, `counterexample_thm_lsq_sigma_sq_noise`:
  Counterexamples at `σ = 2` refuting the literal `σ² z_i` training-noise prose scale.
* `Papers.«arxiv-2405.02462».counterexample_gdWeightUpdate_not_ae_posSemidef`,
  `counterexample_gdWeightUpdate_zero_noise_not_ae_posSemidef`: Counterexamples showing the
  gradient descent weight increment `ΔW` is not almost surely positive semidefinite, in contrast
  with `TauCeti.Probability.ae_posSemidef_wishartGramMeasure`.
* `Papers.«arxiv-2405.02462».counterexample_thm_lsq_under_first_boundary`,
  `counterexample_thm_lsq_over_first_boundary`, `counterexample_thm_lsq_under_second_boundary`:
  Boundary non-integrability of noisy least-squares loss at `(n, N) = (2, 1)`, `(1, 2)`, and
  second moment at `(n, N) = (4, 1)`.

## Source correspondence

* `arXiv:2405.02462v2` (`ex_article.tex`):
  * Expected generalization error (`\label{sec:exgenerr}`, `\label{thm:EE}`).
  * Finite-sample variance and probabilistic bounds (`\label{sec:bounds}`, `\label{thm:BB}`).
  * Centered minimum-norm and least-squares regression (`\label{sec:LSQ}`, `\label{thm:LSQ}`).

* Formalization notes (`README.md#formalization-notes`):
  * `\label{thm:EE}` (`ex_article.tex:66`) displays noise term `σ² (m + η² n / N)` instead of
    `m σ² (1 + η² n / N)`; refuted at `(m, n, N) = (2, 1, 1)` (`4 ≠ 3`).
  * `\label{thm:EE}`, `\label{thm:BB}`, and `\label{thm:LSQ}` (`ex_article.tex:65, 163, 333`)
    write `y_i = W₁ x_i + σ² z_i` in prose instead of `y_i = W₁ x_i + σ z_i`; refuted at `σ = 2`.
  * Proof of `\label{thm:EE}` (`ex_article.tex:79-80`) writes `ΔW ~ 𝒲(...)`, whereas Wishart laws
    concentrate on symmetric positive-semidefinite matrices and `ΔW` takes negative entries with
    positive probability.
  * `\label{thm:LSQ}` (`ex_article.tex:336, 337, 340`) states inclusive inequalities `N ≤ n - 1`,
    `n + 1 ≤ N`, and `n ≥ N + 3`; at `σ ≠ 0` the boundary cases `N = n - 1`, `N = n + 1`, and
    `n = N + 3` fail integrability.
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

/-! ### Four-factor product probability space infrastructure -/

private theorem measurePreserving_prodAssoc_symm {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ) [SFinite ν] [SFinite κ] :
    MeasurePreserving (⇑(MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ).symm)
      (μ.prod (ν.prod κ)) ((μ.prod ν).prod κ) :=
  ⟨MeasurableEquiv.prodAssoc.symm.measurable, by
    rw [← (measurePreserving_prodAssoc μ ν κ).map_eq,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp⟩

private theorem four_prod_joint_laws {α₁ α₂ α₃ α₄ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace α₄]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃) (μ₄ : Measure α₄)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    let P := μ₁.prod (μ₂.prod (μ₃.prod μ₄))
    HasLaw (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.1) μ₁ P ∧
      HasLaw (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.2.1) μ₂ P ∧
      HasLaw (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.2.2.1) μ₃ P ∧
      HasLaw (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.2.2.2) μ₄ P ∧
      IndepFun (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.1) (fun ω ↦ ω.2.1) P ∧
      IndepFun (fun ω : α₁ × α₂ × α₃ × α₄ ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1) P ∧
      IndepFun (fun ω : α₁ × α₂ × α₃ × α₄ ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2) P := by
  let P := μ₁.prod (μ₂.prod (μ₃.prod μ₄))
  have mp1 : MeasurePreserving (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.1) P μ₁ := measurePreserving_fst
  have mp2 : MeasurePreserving (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.2.1) P μ₂ :=
    measurePreserving_fst.comp measurePreserving_snd
  have mp3 : MeasurePreserving (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.2.2.1) P μ₃ :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have mp4 : MeasurePreserving (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ω.2.2.2) P μ₄ :=
    measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  have mp_123_4 : MeasurePreserving
      (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ((ω.1, ω.2.1, ω.2.2.1), ω.2.2.2))
      P ((μ₁.prod (μ₂.prod μ₃)).prod μ₄) :=
    (measurePreserving_prodAssoc_symm μ₁ (μ₂.prod μ₃) μ₄).comp
      ((MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc_symm μ₂ μ₃ μ₄))
  have mp_12_3 : MeasurePreserving
      (fun ω : α₁ × α₂ × α₃ × α₄ ↦ ((ω.1, ω.2.1), ω.2.2.1)) P ((μ₁.prod μ₂).prod μ₃) :=
    (measurePreserving_prodAssoc_symm μ₁ μ₂ μ₃).comp (measurePreserving_fst.comp mp_123_4)
  exact ⟨mp1.hasLaw, mp2.hasLaw, mp3.hasLaw, mp4.hasLaw,
    indepFun_prod (X := id) (Y := Prod.fst) measurable_id measurable_fst,
    (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.comp mp_12_3).hasLaw
      mp3.hasLaw).mpr mp_12_3.hasLaw,
    (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.comp mp_123_4).hasLaw
      mp4.hasLaw).mpr mp_123_4.hasLaw⟩

/-! ### Canonical multi-output and scalar product probability spaces -/

/-- Sample space for multi-output random-design regression tuples `(X, Z, x̂, ẑ)`. -/
abbrev gdCanonicalSpace (m n N : ℕ) : Type :=
  Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ×
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

/-- Product Gaussian law on `gdCanonicalSpace m n N` with independent standard normal factors. -/
noncomputable def gdCanonicalMeasure (m n N : ℕ) : Measure (gdCanonicalSpace m n N) :=
  (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin N) ℝ) 1 1).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m)))))

theorem gdCanonicalMeasure_def (m n N : ℕ) :
    gdCanonicalMeasure m n N =
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
        ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin m) (Fin N) ℝ) 1 1).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin m))))) := by rfl

instance instIsProbabilityMeasureGdCanonicalMeasure (m n N : ℕ) :
    IsProbabilityMeasure (gdCanonicalMeasure m n N) := by
  rw [gdCanonicalMeasure_def]; infer_instance

/-- Joint marginal Gaussian laws and sequential independence of `(X, Z, x̂, ẑ)` on
`gdCanonicalMeasure m n N`. -/
theorem gdCanonicalMeasure_joint_laws (m n N : ℕ) :
    HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (gdCanonicalMeasure m n N) ∧
      HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.2.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (gdCanonicalMeasure m n N) ∧
      HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.2.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) (gdCanonicalMeasure m n N) ∧
      HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.2.2.2)
        (stdGaussian (EuclideanSpace ℝ (Fin m))) (gdCanonicalMeasure m n N) ∧
      IndepFun (fun ω : gdCanonicalSpace m n N ↦ ω.1) (fun ω ↦ ω.2.1)
        (gdCanonicalMeasure m n N) ∧
      IndepFun (fun ω : gdCanonicalSpace m n N ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
        (gdCanonicalMeasure m n N) ∧
      IndepFun (fun ω : gdCanonicalSpace m n N ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
        (gdCanonicalMeasure m n N) := by
  rw [gdCanonicalMeasure_def]; exact four_prod_joint_laws _ _ _ _

/-- First-coordinate design matrix `HasLaw` on `gdCanonicalMeasure m n N`. -/
theorem hasLaw_fst_gdCanonicalMeasure (m n N : ℕ) :
    HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.1)
      (TauCeti.Probability.matrixNormalMeasure 0 1 1) (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).1

/-- Second-coordinate training-noise matrix `HasLaw` on `gdCanonicalMeasure m n N`. -/
theorem hasLaw_snd_fst_gdCanonicalMeasure (m n N : ℕ) :
    HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.2.1)
      (TauCeti.Probability.matrixNormalMeasure 0 1 1) (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).2.1

/-- Third-coordinate test covariate `HasLaw` on `gdCanonicalMeasure m n N`. -/
theorem hasLaw_snd_snd_fst_gdCanonicalMeasure (m n N : ℕ) :
    HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.2.2.1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).2.2.1

/-- Fourth-coordinate test noise `HasLaw` on `gdCanonicalMeasure m n N`. -/
theorem hasLaw_snd_snd_snd_gdCanonicalMeasure (m n N : ℕ) :
    HasLaw (fun ω : gdCanonicalSpace m n N ↦ ω.2.2.2)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).2.2.2.1

/-- Independence of `X` and `Z` on `gdCanonicalMeasure m n N`. -/
theorem indepFun_gdCanonicalMeasure_12 (m n N : ℕ) :
    IndepFun (fun ω : gdCanonicalSpace m n N ↦ ω.1) (fun ω ↦ ω.2.1)
      (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).2.2.2.2.1

/-- Independence of `(X, Z)` and `x̂` on `gdCanonicalMeasure m n N`. -/
theorem indepFun_gdCanonicalMeasure_12_3 (m n N : ℕ) :
    IndepFun (fun ω : gdCanonicalSpace m n N ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
      (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).2.2.2.2.2.1

/-- Independence of `(X, Z, x̂)` and `ẑ` on `gdCanonicalMeasure m n N`. -/
theorem indepFun_gdCanonicalMeasure_123_4 (m n N : ℕ) :
    IndepFun (fun ω : gdCanonicalSpace m n N ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
      (gdCanonicalMeasure m n N) :=
  (gdCanonicalMeasure_joint_laws m n N).2.2.2.2.2.2

/-- Sample space for scalar-output random-design regression tuples `(X, z, x̂, ẑ)`. -/
abbrev scalarCanonicalSpace (n N : ℕ) : Type :=
  Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ

/-- Product Gaussian law on `scalarCanonicalSpace n N` with independent standard normal laws. -/
noncomputable def scalarCanonicalMeasure (n N : ℕ) : Measure (scalarCanonicalSpace n N) :=
  (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
    ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))

theorem scalarCanonicalMeasure_def (n N : ℕ) :
    scalarCanonicalMeasure n N =
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))) := by rfl

instance instIsProbabilityMeasureScalarCanonicalMeasure (n N : ℕ) :
    IsProbabilityMeasure (scalarCanonicalMeasure n N) := by
  rw [scalarCanonicalMeasure_def]; infer_instance

/-- Joint marginal Gaussian laws and sequential independence of `(X, z, x̂, ẑ)` on
`scalarCanonicalMeasure n N`. -/
theorem scalarCanonicalMeasure_joint_laws (n N : ℕ) :
    HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (scalarCanonicalMeasure n N) ∧
      HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin N))) (scalarCanonicalMeasure n N) ∧
      HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.2.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) (scalarCanonicalMeasure n N) ∧
      HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.2.2.2)
        (gaussianReal 0 1) (scalarCanonicalMeasure n N) ∧
      IndepFun (fun ω : scalarCanonicalSpace n N ↦ ω.1) (fun ω ↦ ω.2.1)
        (scalarCanonicalMeasure n N) ∧
      IndepFun (fun ω : scalarCanonicalSpace n N ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
        (scalarCanonicalMeasure n N) ∧
      IndepFun (fun ω : scalarCanonicalSpace n N ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
        (scalarCanonicalMeasure n N) := by
  rw [scalarCanonicalMeasure_def]; exact four_prod_joint_laws _ _ _ _

/-- First-coordinate design matrix `HasLaw` on `scalarCanonicalMeasure n N`. -/
theorem hasLaw_fst_scalarCanonicalMeasure (n N : ℕ) :
    HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.1)
      (TauCeti.Probability.matrixNormalMeasure 0 1 1) (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).1

/-- Second-coordinate training-noise vector `HasLaw` on `scalarCanonicalMeasure n N`. -/
theorem hasLaw_snd_fst_scalarCanonicalMeasure (n N : ℕ) :
    HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.2.1)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).2.1

/-- Third-coordinate test covariate `HasLaw` on `scalarCanonicalMeasure n N`. -/
theorem hasLaw_snd_snd_fst_scalarCanonicalMeasure (n N : ℕ) :
    HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.2.2.1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).2.2.1

/-- Fourth-coordinate scalar test noise `HasLaw` on `scalarCanonicalMeasure n N`. -/
theorem hasLaw_snd_snd_snd_scalarCanonicalMeasure (n N : ℕ) :
    HasLaw (fun ω : scalarCanonicalSpace n N ↦ ω.2.2.2)
      (gaussianReal 0 1) (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).2.2.2.1

/-- Independence of `X` and `z` on `scalarCanonicalMeasure n N`. -/
theorem indepFun_scalarCanonicalMeasure_12 (n N : ℕ) :
    IndepFun (fun ω : scalarCanonicalSpace n N ↦ ω.1) (fun ω ↦ ω.2.1)
      (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).2.2.2.2.1

/-- Independence of `(X, z)` and `x̂` on `scalarCanonicalMeasure n N`. -/
theorem indepFun_scalarCanonicalMeasure_12_3 (n N : ℕ) :
    IndepFun (fun ω : scalarCanonicalSpace n N ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
      (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).2.2.2.2.2.1

/-- Independence of `(X, z, x̂)` and `ẑ` on `scalarCanonicalMeasure n N`. -/
theorem indepFun_scalarCanonicalMeasure_123_4 (n N : ℕ) :
    IndepFun (fun ω : scalarCanonicalSpace n N ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
      (scalarCanonicalMeasure n N) :=
  (scalarCanonicalMeasure_joint_laws n N).2.2.2.2.2.2

/-! ### Non-degenerate intended-domain joint witnesses -/

private theorem unit_euclidean_witness {k : ℕ} [NeZero k] :
    ∃ w₁ : EuclideanSpace ℝ (Fin k),
      w₁ ≠ (0 : EuclideanSpace ℝ (Fin k)) ∧ ‖w₁ - (0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 1 := by
  let w₁ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single 0 1
  have hnorm : ‖w₁ - (0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [w₁]
  exact ⟨w₁, fun h ↦ by simp [h] at hnorm, hnorm⟩

/-- Non-degenerate intended-domain witness for multi-output gradient descent at
`(m, n, N) = (2, 5, 8)` with `W₁ ≠ W₀`, `σ = 1`, and `η = 1 / 2`. -/
theorem witness_multiOutput_gd_intended_domain :
    ∃ (W₀ W₁ : Matrix (Fin 2) (Fin 5) ℝ) (σ η : ℝ),
      W₁ ≠ W₀ ∧ ‖W₁ - W₀‖ ^ 2 = 1 ∧ σ = 1 ∧ η = 1 / 2 ∧
      0 < optimalStepSize W₀ W₁ σ 8 ∧ optimalStepSize W₀ W₁ σ 8 < 1 ∧
      HasLaw (fun ω : gdCanonicalSpace 2 5 8 ↦ ω.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (gdCanonicalMeasure 2 5 8) ∧
      HasLaw (fun ω : gdCanonicalSpace 2 5 8 ↦ ω.2.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (gdCanonicalMeasure 2 5 8) ∧
      HasLaw (fun ω : gdCanonicalSpace 2 5 8 ↦ ω.2.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 5))) (gdCanonicalMeasure 2 5 8) ∧
      HasLaw (fun ω : gdCanonicalSpace 2 5 8 ↦ ω.2.2.2)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) (gdCanonicalMeasure 2 5 8) ∧
      IndepFun (fun ω : gdCanonicalSpace 2 5 8 ↦ ω.1) (fun ω ↦ ω.2.1)
        (gdCanonicalMeasure 2 5 8) ∧
      IndepFun (fun ω : gdCanonicalSpace 2 5 8 ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
        (gdCanonicalMeasure 2 5 8) ∧
      IndepFun (fun ω : gdCanonicalSpace 2 5 8 ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
        (gdCanonicalMeasure 2 5 8) := by
  let W₁ : Matrix (Fin 2) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 0
  have hne : W₁ ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [W₁] at h00
  have hnorm : ‖W₁ - (0 : Matrix (Fin 2) (Fin 5) ℝ)‖ ^ 2 = 1 := by
    rw [sub_zero, frobenius_norm_sq_eq_sum_sq]; simp [W₁]
  refine ⟨0, W₁, 1, 1 / 2, hne, hnorm, rfl, rfl, ?_, ?_, gdCanonicalMeasure_joint_laws 2 5 8⟩
  · rw [optimalStepSize_def, hnorm]; norm_num
  · rw [optimalStepSize_def, hnorm]; norm_num

/-- Non-degenerate intended-domain witness for under-parametrized least-squares regression at
`(n, N) = (6, 2)` (`1 ≤ N` and `N + 3 < n`) with `w₁ ≠ w₀` and `σ = 1`. -/
theorem witness_lsq_underparametrized_intended_domain :
    ∃ (w₀ w₁ : EuclideanSpace ℝ (Fin 6)) (σ : ℝ),
      1 ≤ (2 : ℕ) ∧ (2 : ℕ) + 3 < 6 ∧ w₁ ≠ w₀ ∧ ‖w₁ - w₀‖ ^ 2 = 1 ∧ σ = 1 ∧
      HasLaw (fun ω : scalarCanonicalSpace 6 2 ↦ ω.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (scalarCanonicalMeasure 6 2) ∧
      HasLaw (fun ω : scalarCanonicalSpace 6 2 ↦ ω.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) (scalarCanonicalMeasure 6 2) ∧
      HasLaw (fun ω : scalarCanonicalSpace 6 2 ↦ ω.2.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 6))) (scalarCanonicalMeasure 6 2) ∧
      HasLaw (fun ω : scalarCanonicalSpace 6 2 ↦ ω.2.2.2)
        (gaussianReal 0 1) (scalarCanonicalMeasure 6 2) ∧
      IndepFun (fun ω : scalarCanonicalSpace 6 2 ↦ ω.1) (fun ω ↦ ω.2.1)
        (scalarCanonicalMeasure 6 2) ∧
      IndepFun (fun ω : scalarCanonicalSpace 6 2 ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
        (scalarCanonicalMeasure 6 2) ∧
      IndepFun (fun ω : scalarCanonicalSpace 6 2 ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
        (scalarCanonicalMeasure 6 2) := by
  rcases unit_euclidean_witness (k := 6) with ⟨w₁, hne, hnorm⟩
  exact ⟨0, w₁, 1, by omega, by omega, hne, hnorm, rfl, scalarCanonicalMeasure_joint_laws 6 2⟩

/-- Non-degenerate intended-domain witness for over-parametrized least-squares regression at
`(n, N) = (2, 6)` (`n + 3 < N`) with `w₁ ≠ w₀` and `σ = 1`. -/
theorem witness_lsq_overparametrized_intended_domain :
    ∃ (w₀ w₁ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
      (2 : ℕ) + 3 < 6 ∧ w₁ ≠ w₀ ∧ ‖w₁ - w₀‖ ^ 2 = 1 ∧ σ = 1 ∧
      HasLaw (fun ω : scalarCanonicalSpace 2 6 ↦ ω.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (scalarCanonicalMeasure 2 6) ∧
      HasLaw (fun ω : scalarCanonicalSpace 2 6 ↦ ω.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 6))) (scalarCanonicalMeasure 2 6) ∧
      HasLaw (fun ω : scalarCanonicalSpace 2 6 ↦ ω.2.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) (scalarCanonicalMeasure 2 6) ∧
      HasLaw (fun ω : scalarCanonicalSpace 2 6 ↦ ω.2.2.2)
        (gaussianReal 0 1) (scalarCanonicalMeasure 2 6) ∧
      IndepFun (fun ω : scalarCanonicalSpace 2 6 ↦ ω.1) (fun ω ↦ ω.2.1)
        (scalarCanonicalMeasure 2 6) ∧
      IndepFun (fun ω : scalarCanonicalSpace 2 6 ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
        (scalarCanonicalMeasure 2 6) ∧
      IndepFun (fun ω : scalarCanonicalSpace 2 6 ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
        (scalarCanonicalMeasure 2 6) := by
  rcases unit_euclidean_witness (k := 2) with ⟨w₁, hne, hnorm⟩
  exact ⟨0, w₁, 1, by omega, hne, hnorm, rfl, scalarCanonicalMeasure_joint_laws 2 6⟩

/-- Non-degenerate intended-domain witness for the unit-step gradient descent generalization
bound at `(n, N) = (5, 8)` with `w₁ ≠ w₀`, `σ = 1`, and `δ = 1 / 4`. -/
theorem witness_gd_bound_intended_domain :
    ∃ (w₀ w₁ : EuclideanSpace ℝ (Fin 5)) (σ δ : ℝ),
      0 < (8 : ℕ) ∧ w₁ ≠ w₀ ∧ ‖w₁ - w₀‖ ^ 2 = 1 ∧ σ = 1 ∧ δ = 1 / 4 ∧ 0 < δ ∧ δ < 1 ∧
      0 < gdVarianceBound w₀ w₁ σ 8 ∧
      HasLaw (fun ω : scalarCanonicalSpace 5 8 ↦ ω.1)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) (scalarCanonicalMeasure 5 8) ∧
      HasLaw (fun ω : scalarCanonicalSpace 5 8 ↦ ω.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 8))) (scalarCanonicalMeasure 5 8) ∧
      HasLaw (fun ω : scalarCanonicalSpace 5 8 ↦ ω.2.2.1)
        (stdGaussian (EuclideanSpace ℝ (Fin 5))) (scalarCanonicalMeasure 5 8) ∧
      HasLaw (fun ω : scalarCanonicalSpace 5 8 ↦ ω.2.2.2)
        (gaussianReal 0 1) (scalarCanonicalMeasure 5 8) ∧
      IndepFun (fun ω : scalarCanonicalSpace 5 8 ↦ ω.1) (fun ω ↦ ω.2.1)
        (scalarCanonicalMeasure 5 8) ∧
      IndepFun (fun ω : scalarCanonicalSpace 5 8 ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
        (scalarCanonicalMeasure 5 8) ∧
      IndepFun (fun ω : scalarCanonicalSpace 5 8 ↦ (ω.1, ω.2.1, ω.2.2.1)) (fun ω ↦ ω.2.2.2)
        (scalarCanonicalMeasure 5 8) := by
  rcases unit_euclidean_witness (k := 5) with ⟨w₁, hne, hnorm⟩
  have hV : 0 < gdVarianceBound 0 w₁ 1 8 := by rw [gdVarianceBound_def, hnorm]; positivity
  exact ⟨0, w₁, 1, 1 / 4, by omega, hne, hnorm, rfl, rfl, by norm_num, by norm_num, hV,
    scalarCanonicalMeasure_joint_laws 5 8⟩

/-! ### Gaussian moments, Fubini helpers, and matrix-normal rank lemmas -/

private theorem hasLaw_integrable_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P) {f : α → ℝ}
    (hf : Integrable f μ) : Integrable (fun ω ↦ f (X ω)) P := by
  rw [← hX.map_eq] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable).mp hf

private theorem hasLaw_integral_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P) {f : α → ℝ}
    (hf : Measurable f) : (∫ ω, f (X ω) ∂P) = ∫ a, f a ∂μ :=
  hX.integral_comp (f := f) hf.aestronglyMeasurable

private theorem integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal m v) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (memLp_id_gaussianReal (μ := m) (v := v) k).integrable_norm_pow'.mono'
      (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by simp)

private theorem poly4_gaussianReal_zero_one (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Integrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
        (gaussianReal 0 1) ∧
      (∫ t, c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 ∂gaussianReal 0 1) =
        c₀ + c₂ + 3 * c₄ := by
  have i0 : Integrable (fun _ : ℝ ↦ c₀) (gaussianReal 0 1) := integrable_const c₀
  have i1 : Integrable (fun t : ℝ ↦ c₁ * t) (gaussianReal 0 1) := by
    simpa using (integrable_pow_gaussianReal 0 1 1).const_mul c₁
  have i2 : Integrable (fun t : ℝ ↦ c₂ * t ^ 2) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 0 1 2).const_mul c₂
  have i3 : Integrable (fun t : ℝ ↦ c₃ * t ^ 3) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 0 1 3).const_mul c₃
  have i4 : Integrable (fun t : ℝ ↦ c₄ * t ^ 4) (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 0 1 4).const_mul c₄
  have i01 : Integrable (fun t : ℝ ↦ c₀ + c₁ * t) (gaussianReal 0 1) := i0.add i1
  have i02 : Integrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) (gaussianReal 0 1) := i01.add i2
  have i03 : Integrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) (gaussianReal 0 1) :=
    i02.add i3
  have i04 : Integrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
      (gaussianReal 0 1) := i03.add i4
  have h3 : (∫ t, t ^ 3 ∂gaussianReal 0 1) = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have h4 : (∫ t, t ^ 4 ∂gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  refine ⟨i04, ?_⟩
  rw [integral_add i03 i4, integral_add i02 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal 0 1, h3, h4]
  simp; ring

private theorem sq_linear_gaussianReal_zero_one (a b : ℝ) :
    Integrable (fun g : ℝ ↦ (a * g - b) ^ 2) (gaussianReal 0 1) ∧
      (∫ g, (a * g - b) ^ 2 ∂gaussianReal 0 1) = a ^ 2 + b ^ 2 := by
  have heq : (fun g : ℝ ↦ (a * g - b) ^ 2) =
      fun g ↦ b ^ 2 + (-2 * a * b) * g + a ^ 2 * g ^ 2 + 0 * g ^ 3 + 0 * g ^ 4 := by ext g; ring
  have hp := poly4_gaussianReal_zero_one (b ^ 2) (-2 * a * b) (a ^ 2) 0 0
  rw [heq]; exact ⟨hp.1, hp.2.trans (by ring)⟩

private theorem pow_four_linear_gaussianReal_zero_one (a b : ℝ) :
    Integrable (fun g : ℝ ↦ (a * g - b) ^ 4) (gaussianReal 0 1) ∧
      (∫ g, (a * g - b) ^ 4 ∂gaussianReal 0 1) = 3 * a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4 := by
  have heq : (fun g : ℝ ↦ (a * g - b) ^ 4) = fun g ↦
      b ^ 4 + (-4 * a * b ^ 3) * g + (6 * a ^ 2 * b ^ 2) * g ^ 2 +
        (-4 * a ^ 3 * b) * g ^ 3 + a ^ 4 * g ^ 4 := by ext g; ring
  have hp := poly4_gaussianReal_zero_one (b ^ 4) (-4 * a * b ^ 3) (6 * a ^ 2 * b ^ 2)
    (-4 * a ^ 3 * b) (a ^ 4)
  rw [heq]; exact ⟨hp.1, hp.2.trans (by ring)⟩

private theorem hasLaw_inner_stdGaussian {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪u, x⟫_ℝ)
      (gaussianReal 0 (‖u‖ ^ 2).toNNReal) (stdGaussian (EuclideanSpace ℝ (Fin k))) where
  aemeasurable := (innerSL ℝ u).continuous.measurable.aemeasurable
  map_eq := by
    change (stdGaussian (EuclideanSpace ℝ (Fin k))).map (innerSL ℝ u) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]

private theorem integrable_inner_pow_stdGaussian {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪u, x⟫_ℝ ^ d)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
  hasLaw_integrable_comp (hasLaw_inner_stdGaussian u)
    (integrable_pow_gaussianReal 0 (‖u‖ ^ 2).toNNReal d)

private theorem integral_inner_sq_stdGaussian {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    (∫ x, ⟪u, x⟫_ℝ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin k))) = ‖u‖ ^ 2 := by
  rw [hasLaw_integral_comp (hasLaw_inner_stdGaussian u) (f := fun t : ℝ ↦ t ^ 2) (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ (sq_nonneg ‖u‖)]
  ring

private theorem integral_inner_pow_four_stdGaussian {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    (∫ x, ⟪u, x⟫_ℝ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin k))) = 3 * ‖u‖ ^ 4 := by
  rw [hasLaw_integral_comp (hasLaw_inner_stdGaussian u) (f := fun t : ℝ ↦ t ^ 4) (by fun_prop)]
  have hg := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (‖u‖ ^ 2).toNNReal
  simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg ‖u‖)] at hg
  rw [hg]; ring

private theorem hasLaw_apply_matrixNormal_zero_one {p q : ℕ} (i : Fin p) (r : Fin q) :
    HasLaw (fun X : Matrix (Fin p) (Fin q) ℝ ↦ X i r) (gaussianReal 0 1)
      (TauCeti.Probability.matrixNormalMeasure 0 1 1) where
  aemeasurable := (Matrix.measurable_apply (i := i) (j := r)).aemeasurable
  map_eq := by
    simpa using TauCeti.Probability.map_apply_matrixNormalMeasure
      (0 : Matrix (Fin p) (Fin q) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one i r

private theorem ae_apply_ne_zero_matrixNormal_zero_one {p q : ℕ} (i : Fin p) (r : Fin q) :
    ∀ᵐ X ∂TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin q) ℝ) 1 1,
      X i r ≠ 0 := by
  rw [ae_iff]
  have hset : {X : Matrix (Fin p) (Fin q) ℝ | ¬ X i r ≠ 0} = (fun X ↦ X i r) ⁻¹' {0} := by
    ext X; simp
  rw [hset, ← Measure.map_apply (Matrix.measurable_apply (i := i) (j := r))
    (measurableSet_singleton 0), (hasLaw_apply_matrixNormal_zero_one i r).map_eq]
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton 0

private theorem integrable_and_integral_prod_of_nonneg {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν]
    (f : α × β → ℝ) (hmeas : Measurable f) (hnn : ∀ p, 0 ≤ f p)
    (hIntR : ∀ x, Integrable (fun y ↦ f (x, y)) ν)
    (g : α → ℝ) (hg : ∀ᵐ x ∂μ, (∫ y, f (x, y) ∂ν) = g x) (hgInt : Integrable g μ) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) = ∫ x, g x ∂μ := by
  have hnorm_ae : (fun x ↦ ∫ y, ‖f (x, y)‖ ∂ν) =ᵐ[μ] g := by
    filter_upwards [hg] with x hx
    simpa only [Real.norm_of_nonneg (hnn (x, _))] using hx
  have hfInt : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hIntR, hgInt.congr hnorm_ae.symm⟩
  exact ⟨hfInt, (integral_prod f hfInt).trans (integral_congr_ae hg)⟩

private theorem not_integrable_prod_of_nonneg {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ} {g : α → ℝ} (hg : Measurable g) (hgg : ∀ x, 0 ≤ g x)
    (hle : ∀ᵐ x ∂μ, g x ≤ ∫ y, f (x, y) ∂ν) (hnot : ¬ Integrable g μ) :
    ¬ Integrable f (μ.prod ν) := by
  intro hf
  refine hnot ((hf.integral_prod_left).mono' hg.aestronglyMeasurable ?_)
  filter_upwards [hle] with x hx
  rw [Real.norm_of_nonneg (hgg x)]; exact hx

/-! ### Scalar four-coordinate Gaussian reduction for `n = N = 1` -/

private theorem measurePreserving_euclidean_coord {k : ℕ} (i : Fin k) :
    MeasurePreserving (fun v : EuclideanSpace ℝ (Fin k) ↦ v i)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) (gaussianReal 0 1) := by
  have hLaw := hasLaw_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ))
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left] at hLaw
  simp only [conj_trivial, PiLp.single_eq_same, mul_one, Real.toNNReal_one] at hLaw
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable, ?_⟩
  have heq : (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) =
      fun v ↦ ⟪EuclideanSpace.single i 1, v⟫_ℝ := by
    ext v; simp [EuclideanSpace.inner_single_left]
  rw [heq, hLaw.map_eq]

private theorem pow_four_nonneg (t : ℝ) : 0 ≤ t ^ 4 := by
  have h : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [h]; exact sq_nonneg _

private theorem step_prod_poly4 {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    (f : ℝ × β → ℝ) (hm : Measurable f) (hnn : ∀ p, 0 ≤ f p) (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hIntR : ∀ t : ℝ, Integrable (fun y : β ↦ f (t, y)) ν)
    (hEq : ∀ t : ℝ, (∫ y, f (t, y) ∂ν) =
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) :
    Integrable f ((gaussianReal 0 1).prod ν) ∧
      (∫ p, f p ∂(gaussianReal 0 1).prod ν) = c₀ + c₂ + 3 * c₄ := by
  have hp := poly4_gaussianReal_zero_one c₀ c₁ c₂ c₃ c₄
  have h := integrable_and_integral_prod_of_nonneg f hm hnn hIntR _
    (Filter.Eventually.of_forall hEq) hp.1
  exact ⟨h.1, h.2.trans hp.2⟩

private theorem one_dim_quad_moments (a c : ℝ) :
    let P := scalarCanonicalMeasure 1 1
    let ℓ : scalarCanonicalSpace 1 1 → ℝ := fun ω ↦
      (a * ω.2.2.2 - c * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2
    Integrable ℓ P ∧ Integrable (fun ω ↦ ℓ ω ^ 2) P ∧
      (∫ ω, ℓ ω ∂P) = a ^ 2 + c ^ 2 ∧
      (∫ ω, ℓ ω ^ 2 ∂P) = 3 * a ^ 4 + 6 * a ^ 2 * c ^ 2 + 27 * c ^ 4 := by
  intro P ℓ
  let μg := gaussianReal 0 1
  let Ψ : scalarCanonicalSpace 1 1 → ℝ × ℝ × ℝ × ℝ :=
    fun ω ↦ (ω.1 0 0, ω.2.1 0, ω.2.2.1 0, ω.2.2.2)
  have hΨ_mp : MeasurePreserving Ψ P (μg.prod (μg.prod (μg.prod μg))) := by
    change MeasurePreserving Ψ (scalarCanonicalMeasure 1 1) _
    rw [scalarCanonicalMeasure_def]
    have hmp0 : MeasurePreserving (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0)
        (TauCeti.Probability.matrixNormalMeasure 0 1 1) μg :=
      ⟨Matrix.measurable_apply (i := 0) (j := 0),
        (hasLaw_apply_matrixNormal_zero_one 0 0).map_eq⟩
    exact hmp0.prod
      ((measurePreserving_euclidean_coord 0).prod
        ((measurePreserving_euclidean_coord 0).prod (MeasurePreserving.id μg)))
  have hm_base : Measurable fun r : ℝ × ℝ × ℝ × ℝ ↦
      a * r.2.2.2 - c * (r.1 * r.2.1 * r.2.2.1) := by fun_prop
  have h1_3 (x z : ℝ) := step_prod_poly4
    (fun p : ℝ × ℝ ↦ (a * p.2 - c * (x * z * p.1)) ^ 2) (by fun_prop) (fun _ ↦ sq_nonneg _)
    (a ^ 2) 0 (c ^ 2 * x ^ 2 * z ^ 2) 0 0
    (fun u ↦ (sq_linear_gaussianReal_zero_one a (c * (x * z * u))).1)
    (fun u ↦ by rw [(sq_linear_gaussianReal_zero_one a (c * (x * z * u))).2]; ring)
  have h1_2 (x : ℝ) := step_prod_poly4
    (fun q : ℝ × ℝ × ℝ ↦ (a * q.2.2 - c * (x * q.1 * q.2.1)) ^ 2) (by fun_prop)
    (fun _ ↦ sq_nonneg _) (a ^ 2) 0 (c ^ 2 * x ^ 2) 0 0
    (fun z ↦ (h1_3 x z).1) (fun z ↦ by rw [(h1_3 x z).2]; ring)
  have h1_1 := step_prod_poly4
    (fun r : ℝ × ℝ × ℝ × ℝ ↦ (a * r.2.2.2 - c * (r.1 * r.2.1 * r.2.2.1)) ^ 2)
    (hm_base.pow_const 2) (fun _ ↦ sq_nonneg _) (a ^ 2) 0 (c ^ 2) 0 0
    (fun x ↦ (h1_2 x).1) (fun x ↦ by rw [(h1_2 x).2]; ring)
  have h2_3 (x z : ℝ) := step_prod_poly4
    (fun p : ℝ × ℝ ↦ (a * p.2 - c * (x * z * p.1)) ^ 4) (by fun_prop) (fun _ ↦ pow_four_nonneg _)
    (3 * a ^ 4) 0 (6 * a ^ 2 * c ^ 2 * x ^ 2 * z ^ 2) 0 (c ^ 4 * x ^ 4 * z ^ 4)
    (fun u ↦ (pow_four_linear_gaussianReal_zero_one a (c * (x * z * u))).1)
    (fun u ↦ by rw [(pow_four_linear_gaussianReal_zero_one a (c * (x * z * u))).2]; ring)
  have h2_2 (x : ℝ) := step_prod_poly4
    (fun q : ℝ × ℝ × ℝ ↦ (a * q.2.2 - c * (x * q.1 * q.2.1)) ^ 4) (by fun_prop)
    (fun _ ↦ pow_four_nonneg _) (3 * a ^ 4) 0 (6 * a ^ 2 * c ^ 2 * x ^ 2) 0 (3 * c ^ 4 * x ^ 4)
    (fun z ↦ (h2_3 x z).1) (fun z ↦ by rw [(h2_3 x z).2]; ring)
  have h2_1 := step_prod_poly4
    (fun r : ℝ × ℝ × ℝ × ℝ ↦ (a * r.2.2.2 - c * (r.1 * r.2.1 * r.2.2.1)) ^ 4)
    (hm_base.pow_const 4) (fun _ ↦ pow_four_nonneg _)
    (3 * a ^ 4) 0 (6 * a ^ 2 * c ^ 2) 0 (9 * c ^ 4)
    (fun x ↦ (h2_2 x).1) (fun x ↦ by rw [(h2_2 x).2]; ring)
  have hℓ2 : (fun ω ↦ ℓ ω ^ 2) = fun ω ↦
      (a * (Ψ ω).2.2.2 - c * ((Ψ ω).1 * (Ψ ω).2.1 * (Ψ ω).2.2.1)) ^ 4 := by
    ext ω; dsimp only [ℓ, Ψ]; ring
  refine ⟨hasLaw_integrable_comp hΨ_mp.hasLaw h1_1.1, ?_, ?_, ?_⟩
  · rw [hℓ2]; exact hasLaw_integrable_comp hΨ_mp.hasLaw h2_1.1
  · rw [hasLaw_integral_comp hΨ_mp.hasLaw (hm_base.pow_const 2), h1_1.2]; ring
  · rw [hℓ2, hasLaw_integral_comp hΨ_mp.hasLaw (hm_base.pow_const 4), h2_1.2]; ring

private theorem variance_one_dim_quad (a c : ℝ) :
    Var[fun ω : scalarCanonicalSpace 1 1 ↦
        (a * ω.2.2.2 - c * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2;
      scalarCanonicalMeasure 1 1] = 2 * a ^ 4 + 4 * a ^ 2 * c ^ 2 + 26 * c ^ 4 := by
  have hm := one_dim_quad_moments a c
  have hmem : MemLp (fun ω : scalarCanonicalSpace 1 1 ↦
      (a * ω.2.2.2 - c * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2) 2 (scalarCanonicalMeasure 1 1) :=
    (memLp_two_iff_integrable_sq hm.1.aestronglyMeasurable).mpr hm.2.1
  rw [variance_eq_sub hmem]
  change (∫ ω, ((a * ω.2.2.2 - c * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2) ^ 2
      ∂scalarCanonicalMeasure 1 1) -
    (∫ ω, (a * ω.2.2.2 - c * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2
      ∂scalarCanonicalMeasure 1 1) ^ 2 = _
  rw [hm.2.2.2, hm.2.2.1]; ring

private noncomputable def projGdOutput {m : ℕ} (i : Fin m) (ω : gdCanonicalSpace m 1 1) :
    scalarCanonicalSpace 1 1 :=
  (ω.1, EuclideanSpace.single 0 (ω.2.1 i 0), ω.2.2.1, ω.2.2.2 i)

private theorem measurePreserving_projGdOutput {m : ℕ} (i : Fin m) :
    MeasurePreserving (projGdOutput i) (gdCanonicalMeasure m 1 1)
      (scalarCanonicalMeasure 1 1) := by
  rw [gdCanonicalMeasure_def, scalarCanonicalMeasure_def]
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  have hemb_meas : Measurable emb :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hm0 : Measurable fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hmp_Z : MeasurePreserving
      (fun Z : Matrix (Fin m) (Fin 1) ℝ ↦ EuclideanSpace.single (0 : Fin 1) (Z i 0))
      (TauCeti.Probability.matrixNormalMeasure 0 1 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
    have hfn : (fun Z : Matrix (Fin m) (Fin 1) ℝ ↦ EuclideanSpace.single (0 : Fin 1) (Z i 0)) =
        emb ∘ (fun Z ↦ Z i 0) := by ext Z j; fin_cases j; simp [emb]
    rw [hfn]
    refine ⟨hemb_meas.comp (Matrix.measurable_apply (i := i) (j := 0)), ?_⟩
    rw [← Measure.map_map hemb_meas (Matrix.measurable_apply (i := i) (j := 0)),
      (hasLaw_apply_matrixNormal_zero_one i 0).map_eq]
    have hcomp : (emb ∘ fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) = id := by
      funext v; ext j; rw [Subsingleton.elim j 0]; rfl
    have hid : stdGaussian (EuclideanSpace ℝ (Fin 1)) =
        Measure.map (emb ∘ fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
          (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by rw [hcomp, Measure.map_id]
    rw [hid, ← Measure.map_map hemb_meas hm0,
      (measurePreserving_euclidean_coord (0 : Fin 1)).map_eq]
  exact (MeasurePreserving.id _).prod
    (hmp_Z.prod ((MeasurePreserving.id _).prod (measurePreserving_euclidean_coord i)))

private theorem measurable_scalar_quad (a c : ℝ) :
    Measurable fun q : scalarCanonicalSpace 1 1 ↦
      (a * q.2.2.2 - c * (q.1 0 0 * q.2.1 0 * q.2.2.1 0)) ^ 2 := by
  have mX := (Matrix.measurable_apply (i := 0) (j := 0)).comp
    (measurable_fst : Measurable fun q : scalarCanonicalSpace 1 1 ↦ q.1)
  have mz := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
    (measurable_fst.comp (measurable_snd : Measurable fun q : scalarCanonicalSpace 1 1 ↦ q.2))
  have mx := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
    (measurable_fst.comp (measurable_snd.comp
      (measurable_snd : Measurable fun q : scalarCanonicalSpace 1 1 ↦ q.2)))
  have mg : Measurable fun q : scalarCanonicalSpace 1 1 ↦ q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact ((measurable_const.mul mg).sub (measurable_const.mul ((mX.mul mz).mul mx))).pow_const 2

/-! ### 1. Multi-output expected loss noise-term counterexample (`m = 2`) -/

/-- At `(m, n, N) = (2, 1, 1)` with `W₀ = 0`, `W₁ = 0`, `σ = 1`, and `η = 1` on
`gdCanonicalMeasure 2 1 1`, the expected gradient descent loss equals `4`, whereas the expression
with unscaled `σ² (m + η² n / N)` evaluates to `3`. -/
theorem counterexample_thm_ee_multiOutput_noise :
    Integrable (fun ω : gdCanonicalSpace 2 1 1 ↦
        gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) (gdCanonicalMeasure 2 1 1) ∧
      (∫ ω, gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
        ∂gdCanonicalMeasure 2 1 1) = 4 ∧
      (‖(0 : Matrix (Fin 2) (Fin 1) ℝ) - 0‖ ^ 2 *
          ((1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2 * ((1 : ℝ) + 1) / 1) +
        (1 : ℝ) ^ 2 * ((2 : ℝ) + (1 : ℝ) ^ 2 * (1 : ℝ) / 1)) = 3 ∧
      (∫ ω, gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
        ∂gdCanonicalMeasure 2 1 1) ≠
        ‖(0 : Matrix (Fin 2) (Fin 1) ℝ) - 0‖ ^ 2 *
          ((1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2 * ((1 : ℝ) + 1) / 1) +
        (1 : ℝ) ^ 2 * ((2 : ℝ) + (1 : ℝ) ^ 2 * (1 : ℝ) / 1) := by
  let q1 : scalarCanonicalSpace 1 1 → ℝ :=
    fun q ↦ (1 * q.2.2.2 - 1 * (q.1 0 0 * q.2.1 0 * q.2.2.1 0)) ^ 2
  have hm := one_dim_quad_moments 1 1
  have hpt : (fun ω : gdCanonicalSpace 2 1 1 ↦
      gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) =
      fun ω ↦ q1 (projGdOutput 0 ω) + q1 (projGdOutput 1 ω) := by
    ext ω
    rw [gdPointwiseLoss_eq_norm_gdResidualMatrix, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [q1, projGdOutput, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]; ring
  have hmp0 := measurePreserving_projGdOutput (0 : Fin 2)
  have hmp1 := measurePreserving_projGdOutput (1 : Fin 2)
  have hi0 : Integrable (fun ω ↦ q1 (projGdOutput 0 ω)) (gdCanonicalMeasure 2 1 1) :=
    hasLaw_integrable_comp hmp0.hasLaw hm.1
  have hi1 : Integrable (fun ω ↦ q1 (projGdOutput 1 ω)) (gdCanonicalMeasure 2 1 1) :=
    hasLaw_integrable_comp hmp1.hasLaw hm.1
  have hInt : Integrable (fun ω : gdCanonicalSpace 2 1 1 ↦
      gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) (gdCanonicalMeasure 2 1 1) := by
    rw [hpt]; exact hi0.add hi1
  have hval : (∫ ω, gdPointwiseLoss 0 0 1 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
      ∂gdCanonicalMeasure 2 1 1) = 4 := by
    rw [hpt, integral_add hi0 hi1,
      hasLaw_integral_comp hmp0.hasLaw (f := q1) (measurable_scalar_quad 1 1),
      hasLaw_integral_comp hmp1.hasLaw (f := q1) (measurable_scalar_quad 1 1), hm.2.2.1]
    norm_num
  have hrhs : (‖(0 : Matrix (Fin 2) (Fin 1) ℝ) - 0‖ ^ 2 *
        ((1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2 * ((1 : ℝ) + 1) / 1) +
      (1 : ℝ) ^ 2 * ((2 : ℝ) + (1 : ℝ) ^ 2 * (1 : ℝ) / 1)) = 3 := by simp; norm_num
  exact ⟨hInt, hval, hrhs, by rw [hval, hrhs]; norm_num⟩

/-! ### 2. Counterexamples to the `σ² z_i` vs `σ z_i` noise scale typo at `σ = 2` -/

/-- At `(m, n, N) = (1, 1, 1)`, `W₀ = 0`, `W₁ = 0`, `η = 1`, and `σ = 2` on
`gdCanonicalMeasure 1 1 1`, using literal training noise `σ² • Z` yields expected test error `20`
(with test noise `σ • ẑ`) or `32` (with test noise `σ² • ẑ`), refuting `σ² (1 + 1) = 8`. -/
theorem counterexample_thm_ee_sigma_sq_noise :
    let P := gdCanonicalMeasure 1 1 1
    let σ : ℝ := 2
    let ℓ_mixed : gdCanonicalSpace 1 1 1 → ℝ := fun ω ↦
      ‖(0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ω.2.2.1 + σ • ω.2.2.2 -
        (gdUpdatedWeights 1 0 ω.1 (linearResponse 0 (σ ^ 2) ω.1 ω.2.1)).toEuclideanLin
          ω.2.2.1‖ ^ 2
    let ℓ_both : gdCanonicalSpace 1 1 1 → ℝ := fun ω ↦
      gdPointwiseLoss 0 0 (σ ^ 2) 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    let rhs : ℝ := ‖(0 : Matrix (Fin 1) (Fin 1) ℝ) - 0‖ ^ 2 *
        ((1 - (1 : ℝ)) ^ 2 + (1 : ℝ) ^ 2 * ((1 : ℝ) + 1) / 1) +
      σ ^ 2 * ((1 : ℝ) + (1 : ℝ) ^ 2 * (1 : ℝ) / 1)
    (∫ ω, ℓ_mixed ω ∂P) = 20 ∧ (∫ ω, ℓ_both ω ∂P) = 32 ∧ rhs = 8 ∧
      (∫ ω, ℓ_mixed ω ∂P) ≠ rhs ∧ (∫ ω, ℓ_both ω ∂P) ≠ rhs := by
  intro P σ ℓ_mixed ℓ_both rhs
  have hmp := measurePreserving_projGdOutput (0 : Fin 1)
  have hmix_eq : ℓ_mixed = fun ω ↦
      (2 * (projGdOutput 0 ω).2.2.2 -
        4 * ((projGdOutput 0 ω).1 0 0 * (projGdOutput 0 ω).2.1 0 *
          (projGdOutput 0 ω).2.2.1 0)) ^ 2 := by
    ext ω; dsimp only [ℓ_mixed, projGdOutput, σ]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]; ring
  have hboth_eq : ℓ_both = fun ω ↦
      (4 * (projGdOutput 0 ω).2.2.2 -
        4 * ((projGdOutput 0 ω).1 0 0 * (projGdOutput 0 ω).2.1 0 *
          (projGdOutput 0 ω).2.2.1 0)) ^ 2 := by
    ext ω; dsimp only [ℓ_both, projGdOutput, σ]
    rw [gdPointwiseLoss_eq_norm_gdResidualMatrix, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]; ring
  have hImix : (∫ ω, ℓ_mixed ω ∂P) = 20 := by
    rw [hmix_eq, hasLaw_integral_comp hmp.hasLaw (measurable_scalar_quad 2 4),
      (one_dim_quad_moments 2 4).2.2.1]; norm_num
  have hIboth : (∫ ω, ℓ_both ω ∂P) = 32 := by
    rw [hboth_eq, hasLaw_integral_comp hmp.hasLaw (measurable_scalar_quad 4 4),
      (one_dim_quad_moments 4 4).2.2.1]; norm_num
  have hrhs : rhs = 8 := by dsimp only [rhs, σ]; simp; norm_num
  exact ⟨hImix, hIboth, hrhs, by rw [hImix, hrhs]; norm_num, by rw [hIboth, hrhs]; norm_num⟩

/-- At `(n, N) = (1, 1)`, `w₀ = 0`, `w₁ = 0`, `η = 1`, and `σ = 2` on
`scalarCanonicalMeasure 1 1`, using literal training noise `σ² z` yields generalization-loss
variance `6944` (with test noise `σ ẑ`) or `8192` (with test noise `σ² ẑ`), both strictly
exceeding `gdVarianceBound 0 0 2 1 = 512`. -/
theorem counterexample_thm_bb_sigma_sq_variance :
    let P := scalarCanonicalMeasure 1 1
    let σ : ℝ := 2
    let ℓ_mixed : scalarCanonicalSpace 1 1 → ℝ := fun ω ↦
      (⟪(0 : EuclideanSpace ℝ (Fin 1)), ω.2.2.1⟫_ℝ + σ * ω.2.2.2 -
        ⟪gdScalarUpdatedWeights 1 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1),
          ω.2.2.1⟫_ℝ) ^ 2
    let ℓ_both : scalarCanonicalSpace 1 1 → ℝ := fun ω ↦
      gdScalarPointwiseLoss 0 0 (σ ^ 2) 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    gdVarianceBound (0 : EuclideanSpace ℝ (Fin 1)) 0 σ 1 = 512 ∧
      Var[ℓ_mixed; P] = 6944 ∧ Var[ℓ_both; P] = 8192 ∧
      gdVarianceBound (0 : EuclideanSpace ℝ (Fin 1)) 0 σ 1 < Var[ℓ_mixed; P] ∧
      gdVarianceBound (0 : EuclideanSpace ℝ (Fin 1)) 0 σ 1 < Var[ℓ_both; P] := by
  intro P σ ℓ_mixed ℓ_both
  have hV : gdVarianceBound (0 : EuclideanSpace ℝ (Fin 1)) 0 σ 1 = 512 := by
    rw [gdVarianceBound_def]; dsimp only [σ]; simp; norm_num
  have hmix_eq : ℓ_mixed = fun ω : scalarCanonicalSpace 1 1 ↦
      (2 * ω.2.2.2 - 4 * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2 := by
    ext ω; dsimp only [ℓ_mixed, σ]
    rw [inner_zero_left, zero_add, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mulVec, dotProduct]; ring
  have hboth_eq : ℓ_both = fun ω : scalarCanonicalSpace 1 1 ↦
      (4 * ω.2.2.2 - 4 * (ω.1 0 0 * ω.2.1 0 * ω.2.2.1 0)) ^ 2 := by
    ext ω; dsimp only [ℓ_both, σ]
    rw [gdScalarPointwiseLoss_def, inner_zero_left, zero_add,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mulVec, dotProduct]; ring
  have hVar1 : Var[ℓ_mixed; P] = 6944 := by
    rw [hmix_eq, variance_one_dim_quad 2 4]; norm_num
  have hVar2 : Var[ℓ_both; P] = 8192 := by
    rw [hboth_eq, variance_one_dim_quad 4 4]; norm_num
  exact ⟨hV, hVar1, hVar2, by rw [hV, hVar1]; norm_num, by rw [hV, hVar2]; norm_num⟩

private theorem lsq_zero_weights_inner_partial {n N : ℕ} (s c : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    let ν := (stdGaussian (EuclideanSpace ℝ (Fin N))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))
    let f : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun q ↦
      (⟪(0 : EuclideanSpace ℝ (Fin n)), q.2.1⟫_ℝ + s * q.2.2 -
        ⟪lsqScalarWeights 0 X (scalarLinearResponse 0 c X q.1), q.2.1⟫_ℝ) ^ 2
    Integrable f ν ∧ (∫ q, f q ∂ν) = s ^ 2 + c ^ 2 * (X.pinvᵀ * X.pinv).trace := by
  intro ν f
  let μz := stdGaussian (EuclideanSpace ℝ (Fin N))
  let μx := stdGaussian (EuclideanSpace ℝ (Fin n))
  let u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) := fun z ↦
    WithLp.toLp 2 ((c • X.pinvᵀ) *ᵥ z.ofLp)
  have hf_eq (q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ) :
      f q = (s * q.2.2 - ⟪u q.1, q.2.1⟫_ℝ) ^ 2 := by
    dsimp only [f, u]; rw [inner_zero_left, zero_add]; congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mulVec, dotProduct, mul_assoc, mul_left_comm]
  have hmeas_u : Measurable u := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun j ↦ Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable))
  have hStep2 (z : EuclideanSpace ℝ (Fin N)) :
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (s * p.2 - ⟪u z, p.1⟫_ℝ) ^ 2)
          (μx.prod (gaussianReal 0 1)) ∧
        (∫ p, (s * p.2 - ⟪u z, p.1⟫_ℝ) ^ 2 ∂μx.prod (gaussianReal 0 1)) = s ^ 2 + ‖u z‖ ^ 2 := by
    have i0 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ s ^ 2) μx := integrable_const (s ^ 2)
    have i2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u z, x⟫_ℝ ^ 2) μx :=
      integrable_inner_pow_stdGaussian (u z) 2
    have h := integrable_and_integral_prod_of_nonneg
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (s * p.2 - ⟪u z, p.1⟫_ℝ) ^ 2)
      (((measurable_const.mul measurable_snd).sub
        ((innerSL ℝ (u z)).continuous.measurable.comp measurable_fst)).pow_const 2)
      (fun _ ↦ sq_nonneg _) (fun x ↦ (sq_linear_gaussianReal_zero_one s ⟪u z, x⟫_ℝ).1)
      (fun x ↦ s ^ 2 + ⟪u z, x⟫_ℝ ^ 2)
      (Filter.Eventually.of_forall fun x ↦ (sq_linear_gaussianReal_zero_one s ⟪u z, x⟫_ℝ).2)
      (i0.add i2)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [integral_add i0 i2, integral_const, integral_inner_sq_stdGaussian]; simp
  let rowVec (j : Fin n) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun r ↦ c * X.pinv r j
  have hnorm_u (z : EuclideanSpace ℝ (Fin N)) : ‖u z‖ ^ 2 = ∑ j : Fin n, ⟪rowVec j, z⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, rowVec, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs, mul_comm, mul_assoc]
  have i_sum : Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin n, ⟪rowVec j, z⟫_ℝ ^ 2)
      μz :=
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_inner_pow_stdGaussian (rowVec j) 2
  have i_const : Integrable (fun _ : EuclideanSpace ℝ (Fin N) ↦ s ^ 2) μz :=
    integrable_const (s ^ 2)
  have hm_all : Measurable f := by
    have hinner : Measurable fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪u q.1, q.2.1⟫_ℝ :=
      continuous_inner.measurable.comp
        ((hmeas_u.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    have hsub : Measurable fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        s * q.2.2 - ⟪u q.1, q.2.1⟫_ℝ :=
      ((measurable_snd.comp measurable_snd).const_mul s).sub hinner
    have hm' : Measurable fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        (s * q.2.2 - ⟪u q.1, q.2.1⟫_ℝ) ^ 2 := hsub.pow_const 2
    rw [funext hf_eq]; exact hm'
  have h1 := integrable_and_integral_prod_of_nonneg f hm_all
    (fun q ↦ by rw [hf_eq]; exact sq_nonneg _)
    (fun z ↦ by simpa only [hf_eq] using (hStep2 z).1) (fun z ↦ s ^ 2 + ‖u z‖ ^ 2)
    (Filter.Eventually.of_forall fun z ↦ by simpa only [hf_eq] using (hStep2 z).2)
    (by simp_rw [hnorm_u]; exact i_const.add i_sum)
  refine ⟨h1.1, h1.2.trans ?_⟩
  simp_rw [hnorm_u]
  rw [integral_add i_const i_sum, integral_const,
    integral_finsetSum Finset.univ (fun j _ ↦ integrable_inner_pow_stdGaussian (rowVec j) 2)]
  simp only [integral_inner_sq_stdGaussian]
  have hsum : (∑ j : Fin n, ‖rowVec j‖ ^ 2) = c ^ 2 * (X.pinvᵀ * X.pinv).trace := by
    simp only [EuclideanSpace.norm_sq_eq, rowVec, Real.norm_eq_abs, sq_abs, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_; ring
  rw [hsum]; simp

private theorem vecMul_injective_and_pinv_gram_of_apply_ne_zero {N : ℕ} [NeZero N]
    {X : Matrix (Fin 1) (Fin N) ℝ} (h0 : X 0 0 ≠ 0) :
    Function.Injective X.vecMul ∧ X.pinvᵀ * X.pinv = (X * Xᵀ)⁻¹ := by
  have hinj : Function.Injective X.vecMul := fun u v huv ↦ by
    ext i; fin_cases i
    have h00 := congr_fun huv 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one] at h00
    exact mul_right_cancel₀ h0 h00
  have hUnit : IsUnit (X * Xᵀ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr hinj
  have hsym : (X * Xᵀ)ᵀ = X * Xᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hinj, ?_⟩
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hsym,
    Matrix.mul_assoc, ← Matrix.mul_assoc X Xᵀ,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.mul_one]

private theorem mulVec_injective_and_pinv_gram_of_apply_ne_zero {n : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin 1) ℝ} (h0 : X 0 0 ≠ 0) :
    Function.Injective X.mulVec ∧ X.pinv * X.pinvᵀ = (Xᵀ * X)⁻¹ := by
  have hinj : Function.Injective X.mulVec := fun u v huv ↦ by
    ext r; fin_cases r
    have h00 := congr_fun huv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h00
    exact mul_left_cancel₀ h0 h00
  have hUnit : IsUnit (Xᵀ * X) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mpr hinj
  have hsym : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨hinj, ?_⟩
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hsym,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.mul_one]

/-- At `(n, N) = (1, 3)` (`n + 1 < N`), `w₀ = 0`, `w₁ = 0`, and `σ = 2` on
`scalarCanonicalMeasure 1 3`, using literal training noise `σ² z` yields expected least-squares
test error `20` (with test noise `σ ẑ`) or `32` (with test noise `σ² ẑ`), refuting
`σ² (1 + n / (N - n - 1)) = 8`. -/
theorem counterexample_thm_lsq_sigma_sq_noise :
    let P := scalarCanonicalMeasure 1 3
    let σ : ℝ := 2
    let ℓ_mixed : scalarCanonicalSpace 1 3 → ℝ := fun ω ↦
      (⟪(0 : EuclideanSpace ℝ (Fin 1)), ω.2.2.1⟫_ℝ + σ * ω.2.2.2 -
        ⟪lsqScalarWeights 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1), ω.2.2.1⟫_ℝ) ^ 2
    let ℓ_both : scalarCanonicalSpace 1 3 → ℝ := fun ω ↦
      lsqScalarPointwiseLoss 0 0 (σ ^ 2) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    let rhs : ℝ := σ ^ 2 * (1 + (1 : ℝ) / ((3 : ℝ) - 1 - 1))
    (∫ ω, ℓ_mixed ω ∂P) = 20 ∧ (∫ ω, ℓ_both ω ∂P) = 32 ∧ rhs = 8 ∧
      (∫ ω, ℓ_mixed ω ∂P) ≠ rhs ∧ (∫ ω, ℓ_both ω ∂P) ≠ rhs := by
  intro P σ ℓ_mixed ℓ_both rhs
  let μX := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin 1) (Fin 3) ℝ) 1 1
  have hXLaw :
      HasLaw (id : Matrix (Fin 1) (Fin 3) ℝ → Matrix (Fin 1) (Fin 3) ℝ) μX μX := HasLaw.id
  have htr_val : (∫ X, ((X * Xᵀ)⁻¹).trace ∂μX) = 1 :=
    (hXLaw.integral_trace_inv_mul_transpose_matrixNormal_zero_one (by omega)).trans (by norm_num)
  have htr_int : Integrable (fun X : Matrix (Fin 1) (Fin 3) ℝ ↦ ((X * Xᵀ)⁻¹).trace) μX := by
    by_contra hnot; linarith [integral_undef hnot, htr_val]
  have hae_gram : ∀ᵐ X ∂μX, (X.pinvᵀ * X.pinv).trace = ((X * Xᵀ)⁻¹).trace := by
    filter_upwards [ae_apply_ne_zero_matrixNormal_zero_one (p := 1) (q := 3) 0 0] with X h0
    rw [(vecMul_injective_and_pinv_gram_of_apply_ne_zero h0).2]
  have heval (s : ℝ) :
      (∫ ω : scalarCanonicalSpace 1 3, (⟪(0 : EuclideanSpace ℝ (Fin 1)), ω.2.2.1⟫_ℝ +
        s * ω.2.2.2 -
        ⟪lsqScalarWeights 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1),
          ω.2.2.1⟫_ℝ) ^ 2 ∂P) = s ^ 2 + 16 := by
    let g_all : scalarCanonicalSpace 1 3 → ℝ := fun ω ↦
      (⟪(0 : EuclideanSpace ℝ (Fin 1)), ω.2.2.1⟫_ℝ + s * ω.2.2.2 -
        ⟪lsqScalarWeights 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1), ω.2.2.1⟫_ℝ) ^ 2
    have hm : Measurable g_all := by
      have mpinv : Measurable fun ω : scalarCanonicalSpace 1 3 ↦ ω.1.pinv :=
        measurable_pinv.comp measurable_fst
      have heq : (fun ω : scalarCanonicalSpace 1 3 ↦
          ⟪lsqScalarWeights 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1), ω.2.2.1⟫_ℝ) =
          fun ω ↦ (∑ r : Fin 3, ω.1.pinv r 0 * (σ ^ 2 * ω.2.1 r)) * ω.2.2.1 0 := by
        ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have mlin : Measurable fun ω : scalarCanonicalSpace 1 3 ↦
          ⟪lsqScalarWeights 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1), ω.2.2.1⟫_ℝ := by
        rw [heq]
        exact (Finset.measurable_sum Finset.univ fun r _ ↦
          ((Matrix.measurable_apply (i := r) (j := 0)).comp mpinv).mul
            (measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
              (measurable_fst.comp measurable_snd)))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      dsimp only [g_all]; simp only [inner_zero_left, zero_add]
      exact ((measurable_const.mul
        (measurable_snd.comp (measurable_snd.comp measurable_snd))).sub mlin).pow_const 2
    have i0 : Integrable (fun _ : Matrix (Fin 1) (Fin 3) ℝ ↦ s ^ 2) μX := integrable_const (s ^ 2)
    have i1 : Integrable (fun X : Matrix (Fin 1) (Fin 3) ℝ ↦
        (σ ^ 2) ^ 2 * ((X * Xᵀ)⁻¹).trace) μX := htr_int.const_mul _
    have i01 : Integrable (fun X : Matrix (Fin 1) (Fin 3) ℝ ↦
        s ^ 2 + (σ ^ 2) ^ 2 * ((X * Xᵀ)⁻¹).trace) μX := i0.add i1
    change (∫ ω, g_all ω ∂scalarCanonicalMeasure 1 3) = s ^ 2 + 16
    rw [scalarCanonicalMeasure_def, (integrable_and_integral_prod_of_nonneg g_all hm
      (fun _ ↦ sq_nonneg _) (fun X ↦ (lsq_zero_weights_inner_partial s (σ ^ 2) X).1) _
      (by filter_upwards [hae_gram] with X hX
          rw [(lsq_zero_weights_inner_partial s (σ ^ 2) X).2, hX])
      i01).2, integral_add i0 i1, integral_const, integral_const_mul, htr_val]
    dsimp only [σ]; simp; ring
  have hImix : (∫ ω, ℓ_mixed ω ∂P) = 20 := by rw [heval σ]; dsimp only [σ]; norm_num
  have hIboth : (∫ ω, ℓ_both ω ∂P) = 32 := by
    have heq : ℓ_both = fun ω : scalarCanonicalSpace 1 3 ↦
        (⟪(0 : EuclideanSpace ℝ (Fin 1)), ω.2.2.1⟫_ℝ + σ ^ 2 * ω.2.2.2 -
          ⟪lsqScalarWeights 0 ω.1 (scalarLinearResponse 0 (σ ^ 2) ω.1 ω.2.1),
            ω.2.2.1⟫_ℝ) ^ 2 := by
      ext ω; exact lsqScalarPointwiseLoss_def 0 0 (σ ^ 2) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    rw [heq, heval (σ ^ 2)]; dsimp only [σ]; norm_num
  have hrhs : rhs = 8 := by dsimp only [rhs, σ]; norm_num
  exact ⟨hImix, hIboth, hrhs, by rw [hImix, hrhs]; norm_num, by rw [hIboth, hrhs]; norm_num⟩

/-! ### 3. Counterexamples to the Wishart distribution slip on `ΔW` -/

private theorem not_posSemidef_one_by_one_of_neg {M : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 < 0) :
    ¬ M.PosSemidef := fun hpsd ↦ by linarith [hpsd.diag_nonneg (i := 0)]

private theorem gaussianReal_Ioo_ne_zero (a b : ℝ) (hab : a < b) :
    gaussianReal 0 1 (Set.Ioo a b) ≠ 0 := by
  intro h0
  have hac := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hac
  linarith

/-- Every Wishart distribution `wishartGramMeasure ν S` concentrates almost surely on positive
semidefinite matrices, whereas at `(m, n, N) = (1, 1, 1)`, `W₀ = 0`, `W₁ = 0`, `η = 1`, `σ = 1`
on `gdCanonicalMeasure 1 1 1`, the weight increment `ΔW` fails to be positive semidefinite with
strictly positive probability. -/
theorem counterexample_gdWeightUpdate_not_ae_posSemidef :
    (∀ (p ν : ℕ) (S : Matrix (Fin p) (Fin p) ℝ),
      ∀ᵐ (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
        ∂TauCeti.Probability.wishartGramMeasure ν S,
        (A : Matrix (Fin p) (Fin p) ℝ).PosSemidef) ∧
      gdCanonicalMeasure 1 1 1
        {ω : gdCanonicalSpace 1 1 1 |
          ¬ (gdWeightUpdate 1 0 ω.1 (linearResponse 0 1 ω.1 ω.2.1)).PosSemidef} ≠ 0 := by
  refine ⟨fun p ν S ↦ TauCeti.Probability.ae_posSemidef_wishartGramMeasure ν S, ?_⟩
  let P := gdCanonicalMeasure 1 1 1
  have hIoi : gaussianReal 0 1 (Set.Ioi (0 : ℝ)) ≠ 0 := fun h0 ↦
    gaussianReal_Ioo_ne_zero 0 1 zero_lt_one (measure_mono_null Set.Ioo_subset_Ioi_self h0)
  have hIio : gaussianReal 0 1 (Set.Iio (0 : ℝ)) ≠ 0 := fun h0 ↦
    gaussianReal_Ioo_ne_zero (-1) 0 (by norm_num) (measure_mono_null Set.Ioo_subset_Iio_self h0)
  have hPair : HasLaw (fun ω : gdCanonicalSpace 1 1 1 ↦ (ω.1 0 0, ω.2.1 0 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod
      ((hasLaw_apply_matrixNormal_zero_one 0 0).comp (hasLaw_fst_gdCanonicalMeasure 1 1 1))
      ((hasLaw_apply_matrixNormal_zero_one 0 0).comp
        (hasLaw_snd_fst_gdCanonicalMeasure 1 1 1))).mp
      ((indepFun_gdCanonicalMeasure_12 1 1 1).comp
        (Matrix.measurable_apply (i := 0) (j := 0)) (Matrix.measurable_apply (i := 0) (j := 0)))
  let S : Set (gdCanonicalSpace 1 1 1) :=
    (fun ω : gdCanonicalSpace 1 1 1 ↦ (ω.1 0 0, ω.2.1 0 0)) ⁻¹'
      (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  have hS_pos : P S ≠ 0 := by
    have hPair_meas : Measurable fun ω : gdCanonicalSpace 1 1 1 ↦ (ω.1 0 0, ω.2.1 0 0) :=
      ((Matrix.measurable_apply (i := 0) (j := 0)).comp measurable_fst).prodMk
        ((Matrix.measurable_apply (i := 0) (j := 0)).comp (measurable_fst.comp measurable_snd))
    have hmap : P S =
        (P.map fun ω : gdCanonicalSpace 1 1 1 ↦ (ω.1 0 0, ω.2.1 0 0))
          (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      (Measure.map_apply hPair_meas (measurableSet_Iio.prod measurableSet_Ioi)).symm
    rw [hmap, hPair.map_eq, Measure.prod_prod]; exact mul_ne_zero hIio hIoi
  have hsub : S ⊆ {ω : gdCanonicalSpace 1 1 1 |
      ¬ (gdWeightUpdate 1 0 ω.1 (linearResponse 0 1 ω.1 ω.2.1)).PosSemidef} := by
    rintro ω ⟨hXneg, hZpos⟩
    apply not_posSemidef_one_by_one_of_neg
    simp only [gdWeightUpdate_apply, linearResponse_apply, Fin.sum_univ_one, Matrix.zero_apply,
      zero_mul, zero_add, one_mul, zero_sub, neg_mul]
    linarith [mul_neg_of_pos_of_neg hZpos hXneg]
  exact fun hzero ↦ hS_pos (measure_mono_null hsub hzero)

/-- Even in the noiseless regime `σ = 0`, at `(m, n, N) = (1, 1, 1)`, `W₀ = 1`, `W₁ = 0`, and
`η = 1` on `gdCanonicalMeasure 1 1 1`, the weight increment `ΔW` is almost surely not positive
semidefinite (`P {ω | ¬ (ΔW ω).PosSemidef} = 1`). -/
theorem counterexample_gdWeightUpdate_zero_noise_not_ae_posSemidef :
    (∀ᵐ ω ∂gdCanonicalMeasure 1 1 1,
      ¬ (gdWeightUpdate 1 1 ω.1 (linearResponse 0 0 ω.1 ω.2.1)).PosSemidef) ∧
      gdCanonicalMeasure 1 1 1
        {ω : gdCanonicalSpace 1 1 1 |
          ¬ (gdWeightUpdate 1 1 ω.1 (linearResponse 0 0 ω.1 ω.2.1)).PosSemidef} = 1 := by
  have haeX : ∀ᵐ ω ∂gdCanonicalMeasure 1 1 1, ω.1 0 0 ≠ 0 := by
    rw [gdCanonicalMeasure_def]
    exact (measurePreserving_fst (μ := TauCeti.Probability.matrixNormalMeasure 0 1 1)
      (ν := _)).quasiMeasurePreserving.ae (ae_apply_ne_zero_matrixNormal_zero_one 0 0)
  have hae : ∀ᵐ ω ∂gdCanonicalMeasure 1 1 1,
      ¬ (gdWeightUpdate 1 1 ω.1 (linearResponse 0 0 ω.1 ω.2.1)).PosSemidef := by
    filter_upwards [haeX] with ω hX0
    apply not_posSemidef_one_by_one_of_neg
    simp only [gdWeightUpdate_apply, linearResponse_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      Matrix.zero_apply, zero_mul, add_zero, one_mul, sub_zero]
    nlinarith [sq_pos_of_ne_zero hX0]
  have hc : (gdCanonicalMeasure 1 1 1)
      {ω : gdCanonicalSpace 1 1 1 |
        ¬ (gdWeightUpdate 1 1 ω.1 (linearResponse 0 0 ω.1 ω.2.1)).PosSemidef}ᶜ = 0 :=
    ae_iff.mp hae
  refine ⟨hae, le_antisymm prob_le_one ?_⟩
  have h1 := measure_univ_le_add_compl (μ := gdCanonicalMeasure 1 1 1)
    {ω : gdCanonicalSpace 1 1 1 |
      ¬ (gdWeightUpdate 1 1 ω.1 (linearResponse 0 0 ω.1 ω.2.1)).PosSemidef}
  simpa [hc] using h1

/-! ### 4. Boundary non-integrability counterexamples for noisy least-squares regression -/

private theorem measurable_trace_inv_one_by_one :
    Measurable fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ (A⁻¹).trace := by
  have heq : (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ (A⁻¹).trace) = fun A ↦ (A 0 0)⁻¹ := by
    ext A; simp [Matrix.trace, Ring.inverse_eq_inv']
  rw [heq]; exact (Matrix.measurable_apply (i := 0) (j := 0)).inv

private theorem hasLaw_transpose_matrixNormal_zero_one (p q : ℕ) :
    HasLaw (fun X : Matrix (Fin p) (Fin q) ℝ ↦ Xᵀ)
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin p) ℝ) 1 1)
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin q) ℝ) 1 1) := by
  refine ⟨continuous_id.matrix_transpose.measurable.aemeasurable, ?_⟩
  rw [TauCeti.Probability.map_transpose_matrixNormalMeasure]; simp

/-- At the under-parametrized boundary `N = n - 1` with `(n, N) = (2, 1)` (`1 ≤ N ≤ n - 1`),
`w₀ = 0`, `w₁ = 0`, and `σ = 1`, `lsqScalarPointwiseLoss` is not integrable on
`scalarCanonicalMeasure 2 1`. -/
theorem counterexample_thm_lsq_under_first_boundary :
    ¬ Integrable (fun ω : scalarCanonicalSpace 2 1 ↦
        lsqScalarPointwiseLoss 0 0 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
      (scalarCanonicalMeasure 2 1) := by
  let μX := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1
  have hnot_tr : ¬ Integrable (fun X : Matrix (Fin 2) (Fin 1) ℝ ↦ ((Xᵀ * X)⁻¹).trace) μX := by
    have hT := HasLaw.not_integrable_trace_inv_mul_transpose_matrixNormal_zero_one
      (hasLaw_transpose_matrixNormal_zero_one 2 1) (by omega) (by omega) (by omega)
    simpa only [Matrix.transpose_transpose] using hT
  have htr_nn (X : Matrix (Fin 2) (Fin 1) ℝ) : 0 ≤ ((Xᵀ * X)⁻¹).trace := by
    simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Ring.inverse_eq_inv']
    refine inv_nonneg.mpr ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.transpose_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hae_le : ∀ᵐ X ∂μX, ((Xᵀ * X)⁻¹).trace ≤
      ∫ q, lsqScalarPointwiseLoss 0 0 1 X q.1 q.2.1 q.2.2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (gaussianReal 0 1)) := by
    filter_upwards [ae_apply_ne_zero_matrixNormal_zero_one (p := 2) (q := 1) 0 0] with X h0
    have hpart := (lsq_zero_weights_inner_partial 1 1 X).2
    simp only [← lsqScalarPointwiseLoss_def] at hpart
    rw [hpart, Matrix.trace_mul_comm X.pinvᵀ X.pinv,
      (mulVec_injective_and_pinv_gram_of_apply_ne_zero h0).2]
    linarith
  rw [scalarCanonicalMeasure_def]
  exact not_integrable_prod_of_nonneg
    (measurable_trace_inv_one_by_one.comp (TauCeti.measurable_matrix_mul.comp
      (continuous_id.matrix_transpose.measurable.prodMk measurable_id)))
    htr_nn hae_le hnot_tr

/-- At the over-parametrized boundary `N = n + 1` with `(n, N) = (1, 2)` (`n + 1 ≤ N`), `w₀ = 0`,
`w₁ = 0`, and `σ = 1`, `lsqScalarPointwiseLoss` is not integrable on
`scalarCanonicalMeasure 1 2`. -/
theorem counterexample_thm_lsq_over_first_boundary :
    ¬ Integrable (fun ω : scalarCanonicalSpace 1 2 ↦
        lsqScalarPointwiseLoss 0 0 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
      (scalarCanonicalMeasure 1 2) := by
  let μX := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 1
  have hXLaw :
      HasLaw (id : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ) μX μX := HasLaw.id
  have hnot_tr : ¬ Integrable (fun X : Matrix (Fin 1) (Fin 2) ℝ ↦ ((X * Xᵀ)⁻¹).trace) μX :=
    hXLaw.not_integrable_trace_inv_mul_transpose_matrixNormal_zero_one
      (by omega) (by omega) (by omega)
  have htr_nn (X : Matrix (Fin 1) (Fin 2) ℝ) : 0 ≤ ((X * Xᵀ)⁻¹).trace := by
    simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Ring.inverse_eq_inv']
    refine inv_nonneg.mpr ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.transpose_apply]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hae_le : ∀ᵐ X ∂μX, ((X * Xᵀ)⁻¹).trace ≤
      ∫ q, lsqScalarPointwiseLoss 0 0 1 X q.1 q.2.1 q.2.2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod (gaussianReal 0 1)) := by
    filter_upwards [ae_apply_ne_zero_matrixNormal_zero_one (p := 1) (q := 2) 0 0] with X h0
    have hpart := (lsq_zero_weights_inner_partial 1 1 X).2
    simp only [← lsqScalarPointwiseLoss_def] at hpart
    rw [hpart, (vecMul_injective_and_pinv_gram_of_apply_ne_zero h0).2]; linarith
  rw [scalarCanonicalMeasure_def]
  exact not_integrable_prod_of_nonneg
    (measurable_trace_inv_one_by_one.comp (TauCeti.measurable_matrix_mul.comp
      (measurable_id.prodMk continuous_id.matrix_transpose.measurable)))
    htr_nn hae_le hnot_tr

/-- At the second-moment boundary `n = N + 3` with `(n, N) = (4, 1)` (`n ≥ N + 3`), `w₀ = 0`,
`w₁ = 0`, and `σ = 1`, `(lsqScalarPointwiseLoss) ^ 2` is not integrable on
`scalarCanonicalMeasure 4 1`. -/
theorem counterexample_thm_lsq_under_second_boundary :
    ¬ Integrable (fun ω : scalarCanonicalSpace 4 1 ↦
        (lsqScalarPointwiseLoss 0 0 1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ^ 2)
      (scalarCanonicalMeasure 4 1) := by
  let μX := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin 4) (Fin 1) ℝ) 1 1
  let μz := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let μx := stdGaussian (EuclideanSpace ℝ (Fin 4))
  let μg := gaussianReal 0 1
  have hnot_tr_sq : ¬ Integrable
      (fun X : Matrix (Fin 4) (Fin 1) ℝ ↦ (((Xᵀ * X)⁻¹) * ((Xᵀ * X)⁻¹)).trace) μX := by
    have hT := HasLaw.not_integrable_trace_sq_inv_mul_transpose_matrixNormal_zero_one
      (hasLaw_transpose_matrixNormal_zero_one 4 1) (by omega) (by omega) (by omega)
    simpa only [Matrix.transpose_transpose] using hT
  have htr_sq_eq (X : Matrix (Fin 4) (Fin 1) ℝ) :
      (((Xᵀ * X)⁻¹) * ((Xᵀ * X)⁻¹)).trace = (((Xᵀ * X)⁻¹).trace) ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have htr_sq_meas : Measurable
      fun X : Matrix (Fin 4) (Fin 1) ℝ ↦ (((Xᵀ * X)⁻¹) * ((Xᵀ * X)⁻¹)).trace := by
    simp_rw [htr_sq_eq]
    exact (measurable_trace_inv_one_by_one.comp (TauCeti.measurable_matrix_mul.comp
      (continuous_id.matrix_transpose.measurable.prodMk measurable_id))).pow_const 2
  have hpart4 (X : Matrix (Fin 4) (Fin 1) ℝ) :
      (∫ q, (lsqScalarPointwiseLoss 0 0 1 X q.1 q.2.1 q.2.2) ^ 2 ∂μz.prod (μx.prod μg)) =
        3 + 6 * (X.pinv * X.pinvᵀ).trace + 9 * ((X.pinv * X.pinvᵀ).trace) ^ 2 := by
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun j ↦ X.pinv 0 j
    have hpt (q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 4) × ℝ) :
        (lsqScalarPointwiseLoss 0 0 1 X q.1 q.2.1 q.2.2) ^ 2 =
          (1 * q.2.2 - q.1 0 * ⟪v, q.2.1⟫_ℝ) ^ 4 := by
      have hloss : lsqScalarPointwiseLoss 0 0 1 X q.1 q.2.1 q.2.2 =
          (1 * q.2.2 - q.1 0 * ⟪v, q.2.1⟫_ℝ) ^ 2 := by
        rw [lsqScalarPointwiseLoss_def, inner_zero_left, zero_add]; congr 2
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp [v, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      rw [hloss]; ring
    simp_rw [hpt]
    have hStep2 (z : EuclideanSpace ℝ (Fin 1)) :
        Integrable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ (1 * p.2 - z 0 * ⟪v, p.1⟫_ℝ) ^ 4)
            (μx.prod μg) ∧
          (∫ p, (1 * p.2 - z 0 * ⟪v, p.1⟫_ℝ) ^ 4 ∂μx.prod μg) =
            3 + (6 * ‖v‖ ^ 2) * z 0 ^ 2 + (3 * ‖v‖ ^ 4) * z 0 ^ 4 := by
      have i0 : Integrable (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (3 : ℝ)) μx := integrable_const 3
      have i2 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ (6 * z 0 ^ 2) * ⟪v, x⟫_ℝ ^ 2) μx :=
        (integrable_inner_pow_stdGaussian v 2).const_mul _
      have i02 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
          3 + (6 * z 0 ^ 2) * ⟪v, x⟫_ℝ ^ 2) μx := i0.add i2
      have i4 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 4 * ⟪v, x⟫_ℝ ^ 4) μx :=
        (integrable_inner_pow_stdGaussian v 4).const_mul _
      have h := integrable_and_integral_prod_of_nonneg
        (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ (1 * p.2 - z 0 * ⟪v, p.1⟫_ℝ) ^ 4)
        (((measurable_const.mul measurable_snd).sub
          (measurable_const.mul ((innerSL ℝ v).continuous.measurable.comp
            measurable_fst))).pow_const 4)
        (fun _ ↦ pow_four_nonneg _)
        (fun x ↦ (pow_four_linear_gaussianReal_zero_one 1 (z 0 * ⟪v, x⟫_ℝ)).1)
        (fun x ↦ 3 + (6 * z 0 ^ 2) * ⟪v, x⟫_ℝ ^ 2 + z 0 ^ 4 * ⟪v, x⟫_ℝ ^ 4)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [(pow_four_linear_gaussianReal_zero_one 1 (z 0 * ⟪v, x⟫_ℝ)).2]; ring)
        (i02.add i4)
      refine ⟨h.1, h.2.trans ?_⟩
      rw [integral_add i02 i4, integral_add i0 i2, integral_const, integral_const_mul,
        integral_const_mul, integral_inner_sq_stdGaussian, integral_inner_pow_four_stdGaussian]
      simp; ring
    have mp_z0 := measurePreserving_euclidean_coord (0 : Fin 1)
    have hpz := poly4_gaussianReal_zero_one 3 0 (6 * ‖v‖ ^ 2) 0 (3 * ‖v‖ ^ 4)
    have hpoly_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦
        3 + (6 * ‖v‖ ^ 2) * z 0 ^ 2 + (3 * ‖v‖ ^ 4) * z 0 ^ 4) =
        fun z ↦ 3 + 0 * z 0 + (6 * ‖v‖ ^ 2) * z 0 ^ 2 + 0 * z 0 ^ 3 + (3 * ‖v‖ ^ 4) * z 0 ^ 4 := by
      ext z; ring
    have hm_q : Measurable fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 4) × ℝ ↦
        (1 * q.2.2 - q.1 0 * ⟪v, q.2.1⟫_ℝ) ^ 4 :=
      ((measurable_const.mul (measurable_snd.comp measurable_snd)).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp measurable_fst).mul
          ((innerSL ℝ v).continuous.measurable.comp
            (measurable_fst.comp measurable_snd)))).pow_const 4
    have h1 := integrable_and_integral_prod_of_nonneg
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 4) × ℝ ↦
        (1 * q.2.2 - q.1 0 * ⟪v, q.2.1⟫_ℝ) ^ 4)
      hm_q (fun _ ↦ pow_four_nonneg _) (fun z ↦ (hStep2 z).1) _
      (Filter.Eventually.of_forall fun z ↦ (hStep2 z).2)
      (by rw [hpoly_eq]; exact hasLaw_integrable_comp mp_z0.hasLaw hpz.1)
    have hv_tr : ‖v‖ ^ 2 = (X.pinv * X.pinvᵀ).trace := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, Matrix.trace, Matrix.mul_apply, sq]
    have hv_tr4 : ‖v‖ ^ 4 = ((X.pinv * X.pinvᵀ).trace) ^ 2 := by
      calc ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 := by ring
        _ = ((X.pinv * X.pinvᵀ).trace) ^ 2 := by rw [hv_tr]
    have hmp_poly : Measurable fun t : ℝ ↦
        3 + 0 * t + (6 * ‖v‖ ^ 2) * t ^ 2 + 0 * t ^ 3 + (3 * ‖v‖ ^ 4) * t ^ 4 := by
      fun_prop
    rw [h1.2, hpoly_eq, hasLaw_integral_comp mp_z0.hasLaw hmp_poly, hpz.2, hv_tr, hv_tr4]
    ring
  have hae_le : ∀ᵐ X ∂μX, (((Xᵀ * X)⁻¹) * ((Xᵀ * X)⁻¹)).trace ≤
      ∫ q, (lsqScalarPointwiseLoss 0 0 1 X q.1 q.2.1 q.2.2) ^ 2 ∂μz.prod (μx.prod μg) := by
    filter_upwards [ae_apply_ne_zero_matrixNormal_zero_one (p := 4) (q := 1) 0 0] with X h0
    rw [hpart4 X, (mulVec_injective_and_pinv_gram_of_apply_ne_zero h0).2, htr_sq_eq X]
    have htr_nn : 0 ≤ ((Xᵀ * X)⁻¹).trace := by
      rw [← (mulVec_injective_and_pinv_gram_of_apply_ne_zero h0).2]
      simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    nlinarith [sq_nonneg ((Xᵀ * X)⁻¹).trace]
  rw [scalarCanonicalMeasure_def]
  exact not_integrable_prod_of_nonneg htr_sq_meas (fun X ↦ by rw [htr_sq_eq]; exact sq_nonneg _)
    hae_le hnot_tr_sq

end Papers.arxiv_2405_02462

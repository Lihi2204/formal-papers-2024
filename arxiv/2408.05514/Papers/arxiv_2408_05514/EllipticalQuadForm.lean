module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.QuadFormMoments

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Elliptical Quadratic-Form Covariances and `L^8` Concentration

Formalizes quadratic-form expectations and covariances (`lem:quadform`, Hu et al. 2019 Lemma A.1),
population variance and kurtosis identities for elliptical observations (`eqn:kurt`,
`eq:definitionofkappa1`), and `L^q` (`1 ≤ q ≤ 8`) concentration of spherical and elliptical
quadratic forms (`eq:8thmomentofu`, `lem:8thquadformofu`).

## Main declarations

* `integral_inner_mul_inner_stdGaussian`: exact bilinear second moment for Gaussian quadratic forms.
* `integral_inner_toEuclideanLin_ellipticalObs`, `integral_inner_mul_inner_ellipticalObs`:
  first- and second-order moments of quadratic forms under elliptical observations.
* `cov_xi_sq_quadForm`, `cov_quadForm_ellipticalObs`: `lem:quadform` (Hu et al. 2019, Lemma A.1).
* `varsigmaSq_ellipticalObs`, `popKurtosis_ellipticalObs_eq_three_mul_ellipticalRatio`,
  `coord_kurtosis_ellipticalObs_eq_popKurtosis`: exact population variance and kurtosis formulas.
* `eLpNorm_quadForm_sphere_sub_le`: uniform-sphere `L⁸` quadratic-form bound (`eq:8thmomentofu`).
* `eLpNorm_quadForm_ellipticalObs_sub_le`, `exists_bound_eLpNorm_quadForm_obsVec`: `L^q`
  (`1 ≤ q ≤ 8`) concentration for elliptical quadratic forms (`lem:8thquadformofu`).

## Source correspondence

Formalizes `eqn:kurt`, `eq:definitionofkappa1`, `lem:quadform`, `eq:8thmomentofu`, and
`lem:8thquadformofu` of `JASA_resubmit.tex`.

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Bilinear Quadratic Moments and `lem:quadform` -/

section EllipticalQuadCovariances

private lemma memLp_of_integrable_norm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop hf_meas,
    ENNReal.toReal_natCast]
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (k : ℝ) ∂μ < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) := by
      ext ω
      rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
      pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral
  exact ENNReal.rpow_lt_top_iff_of_pos (by positivity) |>.mpr hlt

private lemma toEuclideanLin_sqrt_symm {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt S).IsSymm :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm

private lemma inner_toEuclideanLin_ellipticalObs_eq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (ξ : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    ⟪ellipticalObs S ξ u, M.toEuclideanLin (ellipticalObs S ξ u)⟫_ℝ =
      ξ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin p)),
        (CFC.sqrt S * M * CFC.sqrt S).toEuclideanLin (u : EuclideanSpace ℝ (Fin p))⟫_ℝ := by
  have hR_symm : (CFC.sqrt S).IsSymm := toEuclideanLin_sqrt_symm S
  rw [ellipticalObs_apply, map_smul, inner_smul_left, inner_smul_right,
    Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
    hR_symm.eq, conj_trivial]
  ring

private lemma inner_toEuclideanLin_sqrt_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (M : Matrix (Fin p) (Fin p) ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    ⟪(CFC.sqrt S).toEuclideanLin z, M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin z)⟫_ℝ =
      ⟪z, (CFC.sqrt S * M * CFC.sqrt S).toEuclideanLin z⟫_ℝ := by
  have hR_symm : (CFC.sqrt S).IsSymm := toEuclideanLin_sqrt_symm S
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
    hR_symm.eq]

private lemma trace_sqrt_mul_sqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (M : Matrix (Fin p) (Fin p) ℝ) : (CFC.sqrt S * M * CFC.sqrt S).trace = (M * S).trace := by
  rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.trace_mul_comm]

private lemma trace_sqrt_mul_sqrt_mul {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    ((CFC.sqrt S * M₁ * CFC.sqrt S) * (CFC.sqrt S * M₂ * CFC.sqrt S)).trace =
      (M₁ * S * M₂ * S).trace := by
  have hmul : (CFC.sqrt S * M₁ * CFC.sqrt S) * (CFC.sqrt S * M₂ * CFC.sqrt S) =
      CFC.sqrt S * (M₁ * S * M₂) * CFC.sqrt S := by
    calc (CFC.sqrt S * M₁ * CFC.sqrt S) * (CFC.sqrt S * M₂ * CFC.sqrt S)
        = CFC.sqrt S * M₁ * (CFC.sqrt S * CFC.sqrt S) * M₂ * CFC.sqrt S := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt S * (M₁ * S * M₂) * CFC.sqrt S := by
          rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.trace_mul_comm]

private lemma trace_sqrt_mul_sqrt_mul_transpose {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    ((CFC.sqrt S * M₁ * CFC.sqrt S) * (CFC.sqrt S * M₂ * CFC.sqrt S)ᵀ).trace =
      (M₁ * S * M₂ᵀ * S).trace := by
  have hR_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := (toEuclideanLin_sqrt_symm S).eq
  have ht : (CFC.sqrt S * M₂ * CFC.sqrt S)ᵀ = CFC.sqrt S * M₂ᵀ * CFC.sqrt S := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_symm, Matrix.mul_assoc]
  rw [ht, trace_sqrt_mul_sqrt_mul hS M₁ M₂ᵀ]

/-- Exact bilinear second moment of Gaussian quadratic forms `E[(zᵀ M₁ z)(zᵀ M₂ z)]` for
`z ~ N(0, I_p)` without symmetry assumptions on `M₁, M₂`. -/
theorem integral_inner_mul_inner_stdGaussian {p : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin p), ⟪z, M₁.toEuclideanLin z⟫_ℝ * ⟪z, M₂.toEuclideanLin z⟫_ℝ
      ∂stdGaussian (EuclideanSpace ℝ (Fin p)) =
      M₁.trace * M₂.trace + (M₁ * M₂).trace + (M₁ * M₂ᵀ).trace := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M₁.toEuclideanLin z⟫_ℝ ^ 2) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian M₁ 2
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M₂.toEuclideanLin z⟫_ℝ ^ 2) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian M₂ 2
  have hint_prod : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      ⟪z, M₁.toEuclideanLin z⟫_ℝ * ⟪z, M₂.toEuclideanLin z⟫_ℝ) μ := by
    refine (hint1.add hint2).mono'
      (((continuous_id.inner M₁.toEuclideanLin.continuous_of_finiteDimensional).mul
        (continuous_id.inner M₂.toEuclideanLin.continuous_of_finiteDimensional))
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|⟪z, M₁.toEuclideanLin z⟫_ℝ| - |⟪z, M₂.toEuclideanLin z⟫_ℝ|),
      sq_abs ⟪z, M₁.toEuclideanLin z⟫_ℝ, sq_abs ⟪z, M₂.toEuclideanLin z⟫_ℝ]
  have hadd : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      ⟪z, M₁.toEuclideanLin z⟫_ℝ ^ 2 +
        2 * (⟪z, M₁.toEuclideanLin z⟫_ℝ * ⟪z, M₂.toEuclideanLin z⟫_ℝ)) μ :=
    hint1.add (hint_prod.const_mul 2)
  have hsum_eq : (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, (M₁ + M₂).toEuclideanLin z⟫_ℝ ^ 2) =
      fun z ↦ (⟪z, M₁.toEuclideanLin z⟫_ℝ ^ 2 +
        2 * (⟪z, M₁.toEuclideanLin z⟫_ℝ * ⟪z, M₂.toEuclideanLin z⟫_ℝ)) +
        ⟪z, M₂.toEuclideanLin z⟫_ℝ ^ 2 := funext fun z ↦ by
    simp only [map_add, LinearMap.add_apply, inner_add_right]
    ring
  have hq := ProbabilityTheory.integral_quadraticForm_sq_stdGaussian (M₁ + M₂)
  rw [hsum_eq, integral_add hadd hint2, integral_add hint1 (hint_prod.const_mul 2),
    integral_const_mul] at hq
  have hq1 := ProbabilityTheory.integral_quadraticForm_sq_stdGaussian M₁
  have hq2 := ProbabilityTheory.integral_quadraticForm_sq_stdGaussian M₂
  have htr_T : (M₂ᵀ * M₁).trace = (M₁ᵀ * M₂).trace := by
    calc (M₂ᵀ * M₁).trace = ((M₂ᵀ * M₁)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (M₁ᵀ * M₂).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr_T' : (M₁ᵀ * M₂).trace = (M₁ * M₂ᵀ).trace := by
    calc (M₁ᵀ * M₂).trace = (M₂ * M₁ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((M₂ * M₁ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (M₁ * M₂ᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr_M : (M₂ * M₁).trace = (M₁ * M₂).trace := Matrix.trace_mul_comm _ _
  have htr_plus1 : ((M₁ + M₂)ᵀ * (M₁ + M₂)).trace =
      (M₁ᵀ * M₁).trace + 2 * (M₁ᵀ * M₂).trace + (M₂ᵀ * M₂).trace := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr_T]
    ring
  have htr_plus2 : ((M₁ + M₂) * (M₁ + M₂)).trace =
      (M₁ * M₁).trace + 2 * (M₁ * M₂).trace + (M₂ * M₂).trace := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr_M]
    ring
  rw [Matrix.trace_add, add_sq, htr_plus1, htr_plus2, htr_T'] at hq
  change (∫ z, ⟪z, M₁.toEuclideanLin z⟫_ℝ ^ 2 ∂μ) +
      2 * ∫ z, ⟪z, M₁.toEuclideanLin z⟫_ℝ * ⟪z, M₂.toEuclideanLin z⟫_ℝ ∂μ +
      ∫ z, ⟪z, M₂.toEuclideanLin z⟫_ℝ ^ 2 ∂μ = _ at hq
  change _ = _ at hq1 hq2
  linarith

private lemma integrable_inner_mul_inner_stdGaussian {p : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      ⟪z, M₁.toEuclideanLin z⟫_ℝ * ⟪z, M₂.toEuclideanLin z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M₁.toEuclideanLin z⟫_ℝ ^ 2) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian M₁ 2
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪z, M₂.toEuclideanLin z⟫_ℝ ^ 2) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian M₂ 2
  refine (hint1.add hint2).mono'
    (((continuous_id.inner M₁.toEuclideanLin.continuous_of_finiteDimensional).mul
      (continuous_id.inner M₂.toEuclideanLin.continuous_of_finiteDimensional)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|⟪z, M₁.toEuclideanLin z⟫_ℝ| - |⟪z, M₂.toEuclideanLin z⟫_ℝ|),
    sq_abs ⟪z, M₁.toEuclideanLin z⟫_ℝ, sq_abs ⟪z, M₂.toEuclideanLin z⟫_ℝ]

/-- First-order expectation of a quadratic form under `ellipticalObs S ξ u`. -/
theorem integral_inner_toEuclideanLin_ellipticalObs {p : ℕ} (hp : 0 < p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ2 : Integrable (fun ω ↦ ξ ω ^ 2) P) (M : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun ω ↦
        ⟪ellipticalObs S (ξ ω) (u ω), M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ) P ∧
      ∫ ω, ⟪ellipticalObs S (ξ ω) (u ω), M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ ∂P =
        ellipticalRatio P p ξ 1 * (M * S).trace := by
  let f : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ ⟪v, M.toEuclideanLin v⟫_ℝ
  have hf_meas : Measurable f :=
    (continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hf_hom : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin p)), 0 ≤ c →
      f (c • v) = c ^ (2 * 1) * f v := fun c v _ ↦ by
    simp only [f, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hf_int : Integrable (fun z ↦ f ((CFC.sqrt S).toEuclideanLin z))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    simpa only [f, inner_toEuclideanLin_sqrt_eq, pow_one] using
      integrable_inner_toEuclideanLin_pow_stdGaussian (CFC.sqrt S * M * CFC.sqrt S) 1
  obtain ⟨hi, heq⟩ := integral_ellipticalObs_homogeneous hp S hu hξ_meas hξ_nn hind 1 hξ2
    hf_meas hf_hom hf_int
  refine ⟨hi, heq.trans ?_⟩
  congr 1
  simp_rw [f, inner_toEuclideanLin_sqrt_eq M]
  rw [ProbabilityTheory.integral_quadraticForm_stdGaussian, trace_sqrt_mul_sqrt hS M]

/-- Second-order cross-moment of two quadratic forms under `ellipticalObs S ξ u`. -/
theorem integral_inner_mul_inner_ellipticalObs {p : ℕ} (hp : 0 < p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ4 : Integrable (fun ω ↦ ξ ω ^ 4) P) (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun ω ↦
        ⟪ellipticalObs S (ξ ω) (u ω), M₁.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ *
        ⟪ellipticalObs S (ξ ω) (u ω), M₂.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ) P ∧
      ∫ ω, ⟪ellipticalObs S (ξ ω) (u ω), M₁.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ *
          ⟪ellipticalObs S (ξ ω) (u ω), M₂.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ ∂P =
        ellipticalRatio P p ξ 2 * ((M₁ * S).trace * (M₂ * S).trace +
          (M₁ * S * M₂ * S).trace + (M₁ * S * M₂ᵀ * S).trace) := by
  let f : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦
    ⟪v, M₁.toEuclideanLin v⟫_ℝ * ⟪v, M₂.toEuclideanLin v⟫_ℝ
  have hf_meas : Measurable f :=
    ((continuous_id.inner M₁.toEuclideanLin.continuous_of_finiteDimensional).mul
      (continuous_id.inner M₂.toEuclideanLin.continuous_of_finiteDimensional)).measurable
  have hf_hom : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin p)), 0 ≤ c →
      f (c • v) = c ^ (2 * 2) * f v := fun c v _ ↦ by
    simp only [f, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hf_int : Integrable (fun z ↦ f ((CFC.sqrt S).toEuclideanLin z))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    simpa only [f, inner_toEuclideanLin_sqrt_eq] using
      integrable_inner_mul_inner_stdGaussian (CFC.sqrt S * M₁ * CFC.sqrt S)
        (CFC.sqrt S * M₂ * CFC.sqrt S)
  obtain ⟨hi, heq⟩ := integral_ellipticalObs_homogeneous hp S hu hξ_meas hξ_nn hind 2 hξ4
    hf_meas hf_hom hf_int
  refine ⟨hi, heq.trans ?_⟩
  congr 1
  simp_rw [f, inner_toEuclideanLin_sqrt_eq]
  rw [integral_inner_mul_inner_stdGaussian, trace_sqrt_mul_sqrt hS M₁,
    trace_sqrt_mul_sqrt hS M₂, trace_sqrt_mul_sqrt_mul hS M₁ M₂,
    trace_sqrt_mul_sqrt_mul_transpose hS M₁ M₂]

private lemma integrable_pow_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} (hξ4 : MemLp ξ 4 P) : Integrable (fun ω ↦ ξ ω ^ 4) P := by
  have h4 : (4 : ℝ≥0∞) = ((4 : ℕ) : ℝ≥0∞) := by norm_num
  have hmem : MemLp ξ ((4 : ℕ) : ℝ≥0∞) P := h4 ▸ hξ4
  refine (MemLp.integrable_norm_pow hmem (by decide)).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma memLp_two_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ4 : MemLp ξ 4 P) :
    MemLp (fun ω ↦ ξ ω ^ 2) 2 P := by
  refine memLp_of_integrable_norm_pow (by decide : 0 < 2)
    (hξ_meas.pow_const 2).aestronglyMeasurable ?_
  refine (integrable_pow_four_of_memLp_four hξ4).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, abs_of_nonneg (sq_nonneg _), ← pow_mul]

private lemma memLp_two_inner_ellipticalObs {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin p) (Fin p) ℝ}
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ4 : MemLp ξ 4 P)
    (M : Matrix (Fin p) (Fin p) ℝ) :
    MemLp (fun ω ↦
      ⟪ellipticalObs S (ξ ω) (u ω), M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ) 2 P := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let C : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖T‖ ^ 2
  have hmeas : AEStronglyMeasurable (fun ω ↦
      ⟪ellipticalObs S (ξ ω) (u ω), M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ) P := by
    have hobs : AEMeasurable (fun ω ↦ ellipticalObs S (ξ ω) (u ω)) P :=
      (measurable_ellipticalObs S).comp_aemeasurable (hξ_meas.prodMk hu.aemeasurable)
    exact ((continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).measurable
      |>.comp_aemeasurable hobs).aestronglyMeasurable
  have hξ2_mem : MemLp (fun ω ↦ ξ ω ^ 2) 2 P := memLp_two_sq_of_memLp_four hξ_meas hξ4
  refine (hξ2_mem.const_mul C).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hnorm_obs : ‖ellipticalObs S (ξ ω) (u ω)‖ ≤ |ξ ω| * ‖T‖ := by
    rw [ellipticalObs_apply, norm_smul, Real.norm_eq_abs]
    have hu1 : ‖(u ω : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
    exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans (by rw [hu1, mul_one])) (abs_nonneg _)
  rw [Real.norm_eq_abs]
  calc |⟪ellipticalObs S (ξ ω) (u ω), M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ|
      ≤ ‖ellipticalObs S (ξ ω) (u ω)‖ * ‖M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))‖ :=
          abs_real_inner_le_norm _ _
    _ ≤ ‖ellipticalObs S (ξ ω) (u ω)‖ *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖ellipticalObs S (ξ ω) (u ω)‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm _)
            (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖ellipticalObs S (ξ ω) (u ω)‖ ^ 2 := by ring
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * (|ξ ω| * ‖T‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_obs 2) (norm_nonneg _)
    _ = C * ξ ω ^ 2 := by dsimp only [C]; rw [mul_pow, sq_abs]; ring

/-- Covariance of quadratic forms in `ellipticalObs S ξ u` (`lem:quadform` generalized to
arbitrary positive semidefinite scatter `S`). -/
theorem cov_quadForm_ellipticalObs {p : ℕ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ4 : MemLp ξ 4 P) (hξ_sq : ∫ ω, ξ ω ^ 2 ∂P = p) (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    cov[fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω), M₁.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ,
        fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω), M₂.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ;
        P] =
      ellipticalRatio P p ξ 2 * ((M₁ * S).trace * (M₂ * S).trace +
          (M₁ * S * M₂ * S).trace + (M₁ * S * M₂ᵀ * S).trace) -
        (M₁ * S).trace * (M₂ * S).trace := by
  have hm1 := memLp_two_inner_ellipticalObs (S := S) hu hξ_meas hξ4 M₁
  have hm2 := memLp_two_inner_ellipticalObs (S := S) hu hξ_meas hξ4 M₂
  have hr1 : ellipticalRatio P p ξ 1 = 1 := by
    rw [ellipticalRatio_def, mul_one, hξ_sq, integral_norm_pow_two_mul_stdGaussian hp 1]
    simp [(Nat.cast_pos.mpr hp).ne']
  have hξ2_int : Integrable (fun ω ↦ ξ ω ^ 2) P :=
    (memLp_two_sq_of_memLp_four hξ_meas hξ4).integrable one_le_two
  have hξ4_int : Integrable (fun ω ↦ ξ ω ^ 4) P := integrable_pow_four_of_memLp_four hξ4
  have he1 := (integral_inner_toEuclideanLin_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ2_int M₁).2
  have he2 := (integral_inner_toEuclideanLin_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ2_int M₂).2
  have he12 :=
    (integral_inner_mul_inner_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ4_int M₁ M₂).2
  rw [covariance_eq_sub hm1 hm2]
  dsimp only [Pi.mul_apply]
  rw [he12, he1, he2, hr1, one_mul, one_mul]

/-- **Hu–Li–Lu–Zheng quadratic-form covariance identity** (`lem:quadform`, Hu et al. 2019,
Lemma A.1): for `u` uniform on the unit sphere in `ℝ^p`, independent of `ξ ≥ 0` with
`E[ξ²] = p` and `ξ ∈ L⁴`, `Cov(ξ² uᵀ M₁ u, ξ² uᵀ M₂ u) =
(E[ξ⁴] / (p(p + 2))) (tr M₁ tr M₂ + tr(M₁ M₂) + tr(M₁ M₂ᵀ)) - tr M₁ tr M₂`. -/
theorem cov_xi_sq_quadForm {p : ℕ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ4 : MemLp ξ 4 P) (hξ_sq : ∫ ω, ξ ω ^ 2 ∂P = p) (M₁ M₂ : Matrix (Fin p) (Fin p) ℝ) :
    cov[fun ω ↦ ξ ω ^ 2 * ⟪(u ω : EuclideanSpace ℝ (Fin p)), M₁.toEuclideanLin (u ω)⟫_ℝ,
        fun ω ↦ ξ ω ^ 2 * ⟪(u ω : EuclideanSpace ℝ (Fin p)), M₂.toEuclideanLin (u ω)⟫_ℝ; P] =
      (∫ ω, ξ ω ^ 4 ∂P) / ((p : ℝ) * ((p : ℝ) + 2)) *
          (M₁.trace * M₂.trace + (M₁ * M₂).trace + (M₁ * M₂ᵀ).trace) -
        M₁.trace * M₂.trace := by
  have hcov := cov_quadForm_ellipticalObs hp Matrix.PosSemidef.one hu hξ_meas hξ_nn hind hξ4
    hξ_sq M₁ M₂
  have hobs (M : Matrix (Fin p) (Fin p) ℝ) :
      (fun ω ↦ ⟪ellipticalObs 1 (ξ ω) (u ω), M.toEuclideanLin (ellipticalObs 1 (ξ ω) (u ω))⟫_ℝ) =
        fun ω ↦ ξ ω ^ 2 * ⟪(u ω : EuclideanSpace ℝ (Fin p)), M.toEuclideanLin (u ω)⟫_ℝ := by
    ext ω
    rw [inner_toEuclideanLin_ellipticalObs_eq M 1, CFC.sqrt_one, Matrix.mul_one, Matrix.one_mul]
  have hr2 : ellipticalRatio P p ξ 2 = (∫ ω, ξ ω ^ 4 ∂P) / ((p : ℝ) * ((p : ℝ) + 2)) := by
    rw [ellipticalRatio_def, show 2 * 2 = 4 by rfl, integral_norm_pow_two_mul_stdGaussian hp 2,
      Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
  simpa only [hobs M₁, hobs M₂, Matrix.mul_one, hr2] using hcov

/-- Population variance of squared norm for elliptical observations:
`ς² = Var(‖ξ S^{1/2} u‖²) = r₂ (ν₁² + 2ν₂) - ν₁²`. -/
theorem varsigmaSq_ellipticalObs {p : ℕ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ4 : MemLp ξ 4 P) (hξ_sq : ∫ ω, ξ ω ^ 2 ∂P = p) :
    varsigmaSq P (fun ω ↦ ellipticalObs S (ξ ω) (u ω)) =
      ellipticalRatio P p ξ 2 * (nu S 1 ^ 2 + 2 * nu S 2) - nu S 1 ^ 2 := by
  have hcov := cov_quadForm_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ4 hξ_sq 1 1
  have hnorm (ω : Ω) : ‖ellipticalObs S (ξ ω) (u ω)‖ ^ 2 =
      ⟪ellipticalObs S (ξ ω) (u ω),
        (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ := by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [varsigmaSq_def, ← covariance_self]
  · simp_rw [hnorm]
    rw [hcov]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, nu_def, pow_one, sq]
    ring
  · have hm := memLp_two_inner_ellipticalObs (S := S) hu hξ_meas hξ4 1
    exact (hm.ae_eq (Eventually.of_forall fun ω ↦ (hnorm ω).symm)).aemeasurable

/-- Under elliptical null assumptions with `ν₁² + 2ν₂ ≠ 0`, `popKurtosis = 3 * r₂`
(`eq:definitionofkappa1`). -/
theorem popKurtosis_ellipticalObs_eq_three_mul_ellipticalRatio {p : ℕ} (hp : 0 < p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hden : nu S 1 ^ 2 + 2 * nu S 2 ≠ 0)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ4 : MemLp ξ 4 P) (hξ_sq : ∫ ω, ξ ω ^ 2 ∂P = p) :
    popKurtosis P S (fun ω ↦ ellipticalObs S (ξ ω) (u ω)) = 3 * ellipticalRatio P p ξ 2 := by
  rw [popKurtosis_def, divOne_of_ne_zero hden,
    varsigmaSq_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ4 hξ_sq]
  field_simp [hden]
  ring

/-- Marginal coordinate moments and kurtosis of `ellipticalObs S ξ u` (`eqn:kurt`):
`E[x_j²] = S_{jj}`, `E[x_j⁴] = 3 r₂ S_{jj}²`, and `E[x_j⁴] / E[x_j²]² = popKurtosis` for
all `j : Fin p` when `S` has positive diagonal entries. -/
theorem coord_kurtosis_ellipticalObs_eq_popKurtosis {p : ℕ} (hp : 0 < p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hdiag : ∀ j : Fin p, 0 < S j j)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P)
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) (hξ_nn : ∀ ω, 0 ≤ ξ ω) (hind : IndepFun u ξ P)
    (hξ4 : MemLp ξ 4 P) (hξ_sq : ∫ ω, ξ ω ^ 2 ∂P = p) (j : Fin p) :
    ∫ ω, ellipticalObs S (ξ ω) (u ω) j ^ 2 ∂P = S j j ∧
      ∫ ω, ellipticalObs S (ξ ω) (u ω) j ^ 4 ∂P = 3 * ellipticalRatio P p ξ 2 * S j j ^ 2 ∧
      (∫ ω, ellipticalObs S (ξ ω) (u ω) j ^ 4 ∂P) /
          (∫ ω, ellipticalObs S (ξ ω) (u ω) j ^ 2 ∂P) ^ 2 =
        popKurtosis P S (fun ω ↦ ellipticalObs S (ξ ω) (u ω)) := by
  let E : Matrix (Fin p) (Fin p) ℝ := Matrix.single j j 1
  have hE_apply (v : EuclideanSpace ℝ (Fin p)) (b : Fin p) :
      (E.toEuclideanLin v) b = if b = j then v j else 0 := by
    simp only [Matrix.toLpLin_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [E, Ne.symm hx]) (by simp)]
    simp [E, Matrix.single_apply, eq_comm]
  have hE_quad (ω : Ω) :
      ⟪ellipticalObs S (ξ ω) (u ω), E.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ =
        ellipticalObs S (ξ ω) (u ω) j ^ 2 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun b _ hb ↦ by simp [hE_apply _ b, hb])
      (by simp), hE_apply _ j, ite_eq_left rfl, RCLike.inner_apply, conj_trivial, sq]
  have hES (a k : Fin p) : (E * S) a k = if a = j then S j k else 0 := by
    rw [Matrix.mul_apply,
      Finset.sum_eq_single j (fun x _ hx ↦ by simp [E, Ne.symm hx]) (by simp)]
    simp [E, Matrix.single_apply, eq_comm]
  have hES_tr : (E * S).trace = S j j := by
    rw [Matrix.trace, Finset.sum_eq_single j (fun b _ hb ↦ by simp [Matrix.diag_apply, hES, hb])
      (by simp)]
    simp [Matrix.diag_apply, hES]
  have hESE (a l : Fin p) : (E * S * E) a l = if a = j ∧ l = j then S j j else 0 := by
    rw [Matrix.mul_apply,
      Finset.sum_eq_single j (fun x _ hx ↦ by simp [E, Ne.symm hx]) (by simp)]
    simp only [E, Matrix.single_apply, hES]
    by_cases ha : a = j <;> by_cases hl : l = j <;>
      simp only [ha, hl, true_and, false_and, ite_true, ite_false, ite_self, mul_ite, mul_one,
        mul_zero]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl
  have hESES_tr : (E * S * E * S).trace = S j j ^ 2 := by
    have hmul (a b : Fin p) : (E * S * E * S) a b = if a = j then S j j * S j b else 0 := by
      rw [Matrix.mul_apply,
        Finset.sum_eq_single j (fun x _ hx ↦ by rw [hESE]; simp [hx]) (by simp)]
      rw [hESE]; simp
    rw [Matrix.trace, Finset.sum_eq_single j (fun b _ hb ↦ by simp [Matrix.diag_apply, hmul, hb])
      (by simp)]
    simp [Matrix.diag_apply, hmul, sq]
  have hE_symm : Eᵀ = E := by
    ext a b; simp [E, Matrix.single_apply, and_comm]
  have hr1 : ellipticalRatio P p ξ 1 = 1 := by
    rw [ellipticalRatio_def, mul_one, hξ_sq, integral_norm_pow_two_mul_stdGaussian hp 1]
    simp [(Nat.cast_pos.mpr hp).ne']
  have hξ2_int : Integrable (fun ω ↦ ξ ω ^ 2) P :=
    (memLp_two_sq_of_memLp_four hξ_meas hξ4).integrable one_le_two
  have hξ4_int : Integrable (fun ω ↦ ξ ω ^ 4) P := integrable_pow_four_of_memLp_four hξ4
  have he2 : ∫ ω, ellipticalObs S (ξ ω) (u ω) j ^ 2 ∂P = S j j := by
    simp_rw [← hE_quad]
    rw [(integral_inner_toEuclideanLin_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ2_int E).2,
      hr1, one_mul, hES_tr]
  have he4 : ∫ ω, ellipticalObs S (ξ ω) (u ω) j ^ 4 ∂P =
      3 * ellipticalRatio P p ξ 2 * S j j ^ 2 := by
    have hpow : (fun ω ↦ ellipticalObs S (ξ ω) (u ω) j ^ 4) =
        fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω), E.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ *
          ⟪ellipticalObs S (ξ ω) (u ω), E.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ :=
      funext fun ω ↦ by rw [hE_quad ω]; ring
    rw [hpow,
      (integral_inner_mul_inner_ellipticalObs hp hS hu hξ_meas hξ_nn hind hξ4_int E E).2,
      hES_tr, hE_symm, hESES_tr]
    ring
  have hden : nu S 1 ^ 2 + 2 * nu S 2 ≠ 0 := by
    have hpos := nu_pos_of_diag_pos hp hS hdiag
    linarith [hpos.1, hpos.2.1, sq_pos_of_pos hpos.1]
  refine ⟨he2, he4, ?_⟩
  rw [he2, he4, popKurtosis_ellipticalObs_eq_three_mul_ellipticalRatio hp hS hden hu hξ_meas hξ_nn
    hind hξ4 hξ_sq]
  field_simp [(hdiag j).ne']

end EllipticalQuadCovariances

/-! ### 2. `L^8` and `L^q` Concentration of Elliptical Quadratic Forms (`lem:8thquadformofu`) -/

section EllipticalQuadConcentration

private lemma abs_trace_le_sqrt_card_mul_trace_mul_transpose {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) : |A.trace| ≤ √(p : ℝ) * √((A * Aᵀ).trace) := by
  have htr : (A * Aᵀ).trace = ∑ j : Fin p, ∑ k : Fin p, A j k ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, sq]
  have hdiag_le : ∑ j : Fin p, A j j ^ 2 ≤ (A * Aᵀ).trace := by
    rw [htr]
    exact Finset.sum_le_sum fun j _ ↦
      Finset.single_le_sum (f := fun k ↦ A j k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsq : A.trace ^ 2 ≤ (p : ℝ) * (A * Aᵀ).trace := by
    calc A.trace ^ 2 = (∑ j : Fin p, A j j) ^ 2 := rfl
      _ ≤ (Fintype.card (Fin p) : ℝ) * ∑ j : Fin p, A j j ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (p : ℝ) * ∑ j : Fin p, A j j ^ 2 := by simp
      _ ≤ (p : ℝ) * (A * Aᵀ).trace := mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg p)
  rw [← Real.sqrt_sq_eq_abs]
  calc √(A.trace ^ 2) ≤ √((p : ℝ) * (A * Aᵀ).trace) := Real.sqrt_le_sqrt hsq
    _ = √(p : ℝ) * √((A * Aᵀ).trace) := Real.sqrt_mul (Nat.cast_nonneg p) _

private lemma eLpNorm_eight_toReal_pow_eight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f μ) :
    (eLpNorm f 8 μ).toReal ^ 8 = ∫ ω, |f ω| ^ 8 ∂μ := by
  have h80 : (8 : ℝ≥0∞) ≠ 0 := by norm_num
  have h8top : (8 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h80 h8top hf_meas, ENNReal.toReal_ofNat,
    ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (1 / (8 : ℝ)) * (8 : ℝ) = 1 by norm_num, Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ pow_nonneg (abs_nonneg (f ω)) 8)
      ((continuous_abs.pow 8).comp_aestronglyMeasurable hf_meas)]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.rpow_ofNat, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]

private lemma eLpNorm_eight_comp_prod_mul {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω} {μ₁ : Measure Ω₁}
    {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {φ₁ : Ω → Ω₁} {φ₂ : Ω → Ω₂}
    (hφ : P.map (fun ω ↦ (φ₁ ω, φ₂ ω)) = μ₁.prod μ₂)
    (hφ_meas : AEMeasurable (fun ω ↦ (φ₁ ω, φ₂ ω)) P)
    {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ} (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_int : Integrable (fun x ↦ |f₁ x| ^ 8) μ₁)
    (hf₂_int : Integrable (fun y ↦ |f₂ y| ^ 8) μ₂) :
    (eLpNorm (fun ω ↦ f₁ (φ₁ ω) * f₂ (φ₂ ω)) 8 P).toReal =
      (eLpNorm f₁ 8 μ₁).toReal * (eLpNorm f₂ 8 μ₂).toReal := by
  have hprod_meas : Measurable (fun q : Ω₁ × Ω₂ ↦ f₁ q.1 * f₂ q.2) :=
    (hf₁_meas.comp measurable_fst).mul (hf₂_meas.comp measurable_snd)
  have hprod_int : Integrable (fun q : Ω₁ × Ω₂ ↦ |f₁ q.1 * f₂ q.2| ^ 8) (μ₁.prod μ₂) := by
    have heq : (fun q : Ω₁ × Ω₂ ↦ |f₁ q.1 * f₂ q.2| ^ 8) =
        fun q ↦ |f₁ q.1| ^ 8 * |f₂ q.2| ^ 8 := funext fun q ↦ by rw [abs_mul, mul_pow]
    rw [heq]
    exact hf₁_int.mul_prod hf₂_int
  have hP_int : Integrable (fun ω ↦ |f₁ (φ₁ ω) * f₂ (φ₂ ω)| ^ 8) P := by
    rw [← hφ] at hprod_int
    exact (integrable_map_measure
      ((continuous_abs.pow 8).measurable.comp hprod_meas).aestronglyMeasurable
      hφ_meas).mp hprod_int
  have hP_meas : AEStronglyMeasurable (fun ω ↦ f₁ (φ₁ ω) * f₂ (φ₂ ω)) P :=
    (hprod_meas.comp_aemeasurable hφ_meas).aestronglyMeasurable
  have hpow : (eLpNorm (fun ω ↦ f₁ (φ₁ ω) * f₂ (φ₂ ω)) 8 P).toReal ^ 8 =
      ((eLpNorm f₁ 8 μ₁).toReal * (eLpNorm f₂ 8 μ₂).toReal) ^ 8 := by
    rw [eLpNorm_eight_toReal_pow_eight hP_meas, mul_pow,
      eLpNorm_eight_toReal_pow_eight hf₁_meas.aestronglyMeasurable,
      eLpNorm_eight_toReal_pow_eight hf₂_meas.aestronglyMeasurable]
    have hmap_int : ∫ ω, |f₁ (φ₁ ω) * f₂ (φ₂ ω)| ^ 8 ∂P =
        ∫ q : Ω₁ × Ω₂, |f₁ q.1 * f₂ q.2| ^ 8 ∂(μ₁.prod μ₂) := by
      rw [← hφ]
      exact (integral_map hφ_meas
        (Measurable.aestronglyMeasurable (f := fun q : Ω₁ × Ω₂ ↦ |f₁ q.1 * f₂ q.2| ^ 8)
          (by fun_prop))).symm
    rw [hmap_int]
    simp_rw [abs_mul, mul_pow]
    exact integral_prod_mul (fun x ↦ |f₁ x| ^ 8) (fun y ↦ |f₂ y| ^ 8)
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by decide)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hpow.le)
    (le_of_pow_le_pow_left₀ (by decide) ENNReal.toReal_nonneg hpow.ge)

/-- Uniform-sphere `L⁸` quadratic-form concentration (`eq:8thmomentofu`):
`p * ‖u ↦ uᵀ A u - p⁻¹ tr(A)‖_{L⁸(sph)} ≤ C * √(tr(A Aᵀ))` for an absolute constant `C > 0`
independent of `p` and `A`. -/
theorem eLpNorm_quadForm_sphere_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, 0 < p → ∀ (A : Matrix (Fin p) (Fin p) ℝ),
      (eLpNorm (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
          (p : ℝ) * ⟪(u : EuclideanSpace ℝ (Fin p)), A.toEuclideanLin u⟫_ℝ - A.trace)
        8 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p)))).toReal ≤
        C * √((A * Aᵀ).trace) := by
  obtain ⟨C₀, hC₀, hgauss⟩ := eLpNorm_inner_sub_trace_stdGaussian_le (q := (8 : ℝ)) (by norm_num)
  refine ⟨C₀ ^ 2 + 2 * C₀, by positivity, fun {p} hp A ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin p)
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have : Nontrivial E := inferInstance
  let μ := stdGaussian E
  let sph := TauCeti.Probability.uniformSphereMeasure E
  let chi := TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1
  have : IsProbabilityMeasure sph := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have : IsProbabilityMeasure chi :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  let e₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p)).1 ⟨0, hp⟩⟩
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪(u : E), A.toEuclideanLin u⟫_ℝ
  have hφ_cont : Continuous φ :=
    continuous_subtype_val.inner (A.toEuclideanLin.continuous_of_finiteDimensional.comp
      continuous_subtype_val)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_bdd : ∀ u : Metric.sphere (0 : E) 1, |φ u| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
    intro u
    have hu1 : ‖(u : E)‖ = 1 := by simp
    have hnorm := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (u : E)
    rw [Matrix.toEuclideanCLM_apply, hu1, mul_one] at hnorm
    dsimp only [φ]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hu1, one_mul]; exact hnorm)
  have hφ_int : Integrable (fun u ↦ |φ u| ^ 8) sph :=
    Integrable.of_bound ((continuous_abs.pow 8).comp hφ_cont).aestronglyMeasurable
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 8) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd u) 8)
  have hdir_norm : μ.map (fun z : E ↦ (TauCeti.sphereDirection e₀ z, ‖z‖)) = sph.prod chi :=
    TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀
  have hdn_meas : Measurable (fun z : E ↦ (TauCeti.sphereDirection e₀ z, ‖z‖)) :=
    (TauCeti.measurable_sphereDirection e₀).prodMk measurable_norm
  have hchi_sq_int : Integrable (fun r : ℝ ↦ |r ^ 2| ^ 8) chi := by
    have hnorm_int : Integrable (fun z : E ↦ ‖z‖ ^ 16) μ := by
      simpa only [id_eq] using (IsGaussian.memLp_id μ 16 (by norm_num)).integrable_norm_pow
        (by norm_num)
    dsimp only [chi]
    rw [← TauCeti.Probability.stdGaussian_map_norm E]
    refine (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_norm.aemeasurable).mpr ?_
    refine hnorm_int.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [abs_of_nonneg (sq_nonneg ‖z‖), ← pow_mul]
  have hchi_sub_int : Integrable (fun r : ℝ ↦ |(p : ℝ) - r ^ 2| ^ 8) chi := by
    have hdom : Integrable (fun r : ℝ ↦ (2 : ℝ) ^ 8 * ((p : ℝ) ^ 8 + |r ^ 2| ^ 8)) chi :=
      ((integrable_const _).add hchi_sq_int).const_mul _
    refine hdom.mono' ((continuous_abs.pow 8).comp (continuous_const.sub (continuous_pow 2))
      |>.aestronglyMeasurable) (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hle : |(p : ℝ) - r ^ 2| ≤ 2 * max (p : ℝ) (r ^ 2) := by
      have htri : |(p : ℝ) - r ^ 2| ≤ |(p : ℝ)| + |r ^ 2| := abs_sub (p : ℝ) (r ^ 2)
      rw [abs_of_nonneg hp0, abs_of_nonneg (sq_nonneg r)] at htri
      linarith [le_max_left (p : ℝ) (r ^ 2), le_max_right (p : ℝ) (r ^ 2)]
    have hmax : max (p : ℝ) (r ^ 2) ^ 8 ≤ (p : ℝ) ^ 8 + |r ^ 2| ^ 8 := by
      have habs : |r ^ 2| = r ^ 2 := abs_of_nonneg (sq_nonneg r)
      rcases le_total (p : ℝ) (r ^ 2) with h | h
      · rw [max_eq_right h, habs]
        linarith [pow_nonneg hp0 8]
      · rw [max_eq_left h]
        linarith [pow_nonneg (abs_nonneg (r ^ 2)) 8]
    calc |(p : ℝ) - r ^ 2| ^ 8 ≤ (2 * max (p : ℝ) (r ^ 2)) ^ 8 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 8
      _ = 2 ^ 8 * max (p : ℝ) (r ^ 2) ^ 8 := mul_pow _ _ _
      _ ≤ 2 ^ 8 * ((p : ℝ) ^ 8 + |r ^ 2| ^ 8) := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hgauss_A :
      (eLpNorm (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ - A.trace) 8 μ).toReal ≤
        C₀ * √((A * Aᵀ).trace) := by
    simpa only [show ENNReal.ofReal (8 : ℝ) = (8 : ℝ≥0∞) by norm_num] using hgauss A
  have hgauss_one : (eLpNorm (fun z : E ↦ ‖z‖ ^ 2 - (p : ℝ)) 8 μ).toReal ≤ C₀ * √(p : ℝ) := by
    have h1 := hgauss (1 : Matrix (Fin p) (Fin p) ℝ)
    have hnorm_eq : (fun z : E ↦ ⟪z, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z⟫_ℝ -
        (1 : Matrix (Fin p) (Fin p) ℝ).trace) = fun z : E ↦ ‖z‖ ^ 2 - (p : ℝ) := funext fun z ↦ by
      rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, Matrix.trace_one,
        Fintype.card_fin]
    rw [hnorm_eq] at h1
    simp only [show ENNReal.ofReal (8 : ℝ) = (8 : ℝ≥0∞) by norm_num, Matrix.one_mul,
      Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin] at h1
    exact h1
  have hchi_sub_le : (eLpNorm (fun r : ℝ ↦ (p : ℝ) - r ^ 2) 8 chi).toReal ≤ C₀ * √(p : ℝ) := by
    have heq_map : eLpNorm (fun r : ℝ ↦ (p : ℝ) - r ^ 2) 8 chi =
        eLpNorm (fun z : E ↦ ‖z‖ ^ 2 - (p : ℝ)) 8 μ := by
      dsimp only [chi, μ]
      rw [← TauCeti.Probability.stdGaussian_map_norm E,
        eLpNorm_map_measure
          (Measurable.aestronglyMeasurable (f := fun r : ℝ ↦ (p : ℝ) - r ^ 2) (by fun_prop))
          measurable_norm.aemeasurable]
      have hneg : ((fun r : ℝ ↦ (p : ℝ) - r ^ 2) ∘ fun z : E ↦ ‖z‖) =
          fun z : E ↦ -(‖z‖ ^ 2 - (p : ℝ)) := funext fun _ ↦ by simp
      rw [hneg]
      exact eLpNorm_neg (fun z : E ↦ ‖z‖ ^ 2 - (p : ℝ)) 8 (stdGaussian E)
    rw [heq_map]; exact hgauss_one
  have hchi_sq_ge : (p : ℝ) ≤ (eLpNorm (fun r : ℝ ↦ r ^ 2) 8 chi).toReal := by
    have h1 : (p : ℝ) ^ 8 ≤ (eLpNorm (fun r : ℝ ↦ r ^ 2) 8 chi).toReal ^ 8 := by
      rw [eLpNorm_eight_toReal_pow_eight ((continuous_pow 2).aestronglyMeasurable)]
      have hint_eq : ∫ r : ℝ, |r ^ 2| ^ 8 ∂chi = ∫ z : E, ‖z‖ ^ (2 * 8) ∂μ := by
        dsimp only [chi]
        rw [← TauCeti.Probability.stdGaussian_map_norm E,
          integral_map measurable_norm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [abs_of_nonneg (sq_nonneg ‖z‖), ← pow_mul, mul_comm]
      rw [hint_eq]
      exact card_pow_le_integral_norm_pow_two_mul_stdGaussian hp 8
    exact (le_of_pow_le_pow_left₀ (by decide) ENNReal.toReal_nonneg h1)
  have hquad_norm_le :
      (eLpNorm (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ) 8 μ).toReal ≤
        (C₀ + √(p : ℝ)) * √((A * Aᵀ).trace) := by
    let g₁ : E → ℝ := fun z ↦ ⟪z, A.toEuclideanLin z⟫_ℝ - A.trace
    let g₂ : E → ℝ := fun _ ↦ A.trace
    have hg1_mem : MemLp g₁ 8 μ := memLp_of_integrable_norm_pow (by decide : 0 < 8)
      ((continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional).sub continuous_const
        |>.aestronglyMeasurable)
      (by
        have htri : ∀ z : E, |g₁ z| ^ 8 ≤ 2 ^ 8 * (|⟪z, A.toEuclideanLin z⟫_ℝ| ^ 8 +
            |A.trace| ^ 8) := fun z ↦ by
          have h1 : |g₁ z| ≤ 2 * max |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace| := by
            dsimp only [g₁]
            linarith [abs_sub ⟪z, A.toEuclideanLin z⟫_ℝ A.trace,
              le_max_left |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace|,
              le_max_right |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace|]
          calc |g₁ z| ^ 8 ≤ (2 * max |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace|) ^ 8 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 8
            _ = 2 ^ 8 * max |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace| ^ 8 := mul_pow _ _ _
            _ ≤ 2 ^ 8 * (|⟪z, A.toEuclideanLin z⟫_ℝ| ^ 8 + |A.trace| ^ 8) := by
                rcases le_total |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace| with h | h
                · rw [max_eq_right h]; gcongr
                  linarith [pow_nonneg (abs_nonneg ⟪z, A.toEuclideanLin z⟫_ℝ) 8]
                · rw [max_eq_left h]; gcongr
                  linarith [pow_nonneg (abs_nonneg A.trace) 8]
        have hint_a8 : Integrable (fun z : E ↦ |⟪z, A.toEuclideanLin z⟫_ℝ| ^ 8) μ :=
          (integrable_inner_toEuclideanLin_pow_stdGaussian A 8).congr
            (Eventually.of_forall fun z ↦ by
              dsimp only
              rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, ← sq_abs, ← pow_mul])
        exact ((hint_a8.add (integrable_const _)).const_mul _).mono'
          ((continuous_abs.pow 8).comp ((continuous_id.inner
            A.toEuclideanLin.continuous_of_finiteDimensional).sub continuous_const)
            |>.aestronglyMeasurable) (Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_pow, abs_abs]; exact htri z))
    have hsum : (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ) = g₁ + g₂ := funext fun z ↦ by
      dsimp [g₁, g₂]; ring
    have htri := eLpNorm_add_le (μ := μ) (p := (8 : ℝ≥0∞)) (f := g₁) (g := g₂) (by norm_num)
    rw [← hsum] at htri
    have htri_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hg1_mem.eLpNorm_ne_top, (memLp_const A.trace).eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hg1_mem.eLpNorm_ne_top (memLp_const A.trace).eLpNorm_ne_top] at htri_real
    have hg2_norm : (eLpNorm g₂ 8 μ).toReal = |A.trace| := by
      rw [eLpNorm_const A.trace (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    calc (eLpNorm (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ) 8 μ).toReal
        ≤ (eLpNorm g₁ 8 μ).toReal + (eLpNorm g₂ 8 μ).toReal := htri_real
      _ ≤ C₀ * √((A * Aᵀ).trace) + √(p : ℝ) * √((A * Aᵀ).trace) :=
          add_le_add hgauss_A (hg2_norm ▸ abs_trace_le_sqrt_card_mul_trace_mul_transpose A)
      _ = (C₀ + √(p : ℝ)) * √((A * Aᵀ).trace) := by ring
  have hprod_id1 :
      (eLpNorm (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ) 8 μ).toReal =
        (eLpNorm φ 8 sph).toReal * (eLpNorm (fun r : ℝ ↦ r ^ 2) 8 chi).toReal := by
    have heq : (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ) =
        fun z ↦ φ (TauCeti.sphereDirection e₀ z) * ‖z‖ ^ 2 := funext fun z ↦ by
      have hz := TauCeti.norm_smul_sphereDirection e₀ z
      dsimp only [φ]
      calc ⟪z, A.toEuclideanLin z⟫_ℝ
          = ⟪‖z‖ • (TauCeti.sphereDirection e₀ z : E),
              A.toEuclideanLin (‖z‖ • (TauCeti.sphereDirection e₀ z : E))⟫_ℝ := by rw [hz]
        _ = ⟪(TauCeti.sphereDirection e₀ z : E),
              A.toEuclideanLin (TauCeti.sphereDirection e₀ z : E)⟫_ℝ * ‖z‖ ^ 2 := by
            rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [heq]
    exact eLpNorm_eight_comp_prod_mul hdir_norm hdn_meas.aemeasurable hφ_meas
      (measurable_id.pow_const 2) hφ_int hchi_sq_int
  have hφ_le : (p : ℝ) * (eLpNorm φ 8 sph).toReal ≤ (C₀ + √(p : ℝ)) * √((A * Aᵀ).trace) := by
    calc (p : ℝ) * (eLpNorm φ 8 sph).toReal
        ≤ (eLpNorm (fun r : ℝ ↦ r ^ 2) 8 chi).toReal * (eLpNorm φ 8 sph).toReal :=
          mul_le_mul_of_nonneg_right hchi_sq_ge ENNReal.toReal_nonneg
      _ = (eLpNorm (fun z : E ↦ ⟪z, A.toEuclideanLin z⟫_ℝ) 8 μ).toReal := by
          rw [mul_comm, hprod_id1]
      _ ≤ (C₀ + √(p : ℝ)) * √((A * Aᵀ).trace) := hquad_norm_le
  have hprod_id2 :
      (eLpNorm (fun z : E ↦ φ (TauCeti.sphereDirection e₀ z) * ((p : ℝ) - ‖z‖ ^ 2)) 8 μ).toReal =
        (eLpNorm φ 8 sph).toReal * (eLpNorm (fun r : ℝ ↦ (p : ℝ) - r ^ 2) 8 chi).toReal :=
    eLpNorm_eight_comp_prod_mul hdir_norm hdn_meas.aemeasurable hφ_meas
      (measurable_const.sub (measurable_id.pow_const 2)) hφ_int hchi_sub_int
  have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsqrt_ge : (1 : ℝ) ≤ √(p : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hp)
  have hterm1_le :
      (eLpNorm (fun z : E ↦ φ (TauCeti.sphereDirection e₀ z) * ((p : ℝ) - ‖z‖ ^ 2)) 8 μ).toReal ≤
        (C₀ ^ 2 + C₀) * √((A * Aᵀ).trace) := by
    rw [hprod_id2]
    have hratio : (eLpNorm φ 8 sph).toReal * (C₀ * √(p : ℝ)) ≤
        (C₀ ^ 2 + C₀) * √((A * Aᵀ).trace) := by
      have h1 : (p : ℝ) * ((eLpNorm φ 8 sph).toReal * (C₀ * √(p : ℝ))) ≤
          (p : ℝ) * ((C₀ ^ 2 + C₀) * √((A * Aᵀ).trace)) := by
        calc (p : ℝ) * ((eLpNorm φ 8 sph).toReal * (C₀ * √(p : ℝ)))
            = ((p : ℝ) * (eLpNorm φ 8 sph).toReal) * (C₀ * √(p : ℝ)) := by ring
          _ ≤ ((C₀ + √(p : ℝ)) * √((A * Aᵀ).trace)) * (C₀ * √(p : ℝ)) :=
              mul_le_mul_of_nonneg_right hφ_le (by positivity)
          _ = (C₀ ^ 2 * √(p : ℝ) + C₀ * (√(p : ℝ) * √(p : ℝ))) * √((A * Aᵀ).trace) := by ring
          _ = (C₀ ^ 2 * √(p : ℝ) + C₀ * (p : ℝ)) * √((A * Aᵀ).trace) := by
              rw [Real.mul_self_sqrt hp_real.le]
          _ ≤ (C₀ ^ 2 * (p : ℝ) + C₀ * (p : ℝ)) * √((A * Aᵀ).trace) := by
              have hle_p : √(p : ℝ) ≤ (p : ℝ) := by nlinarith [Real.sq_sqrt hp_real.le, hsqrt_ge]
              gcongr
          _ = (p : ℝ) * ((C₀ ^ 2 + C₀) * √((A * Aᵀ).trace)) := by ring
      exact le_of_mul_le_mul_left h1 hp_real
    exact (mul_le_mul_of_nonneg_left hchi_sub_le ENNReal.toReal_nonneg).trans hratio
  have hsph_eq_gauss :
      eLpNorm (fun u : Metric.sphere (0 : E) 1 ↦ (p : ℝ) * φ u - A.trace) 8 sph =
        eLpNorm (fun z : E ↦ φ (TauCeti.sphereDirection e₀ z) * ((p : ℝ) - ‖z‖ ^ 2) +
          (⟪z, A.toEuclideanLin z⟫_ℝ - A.trace)) 8 μ := by
    have hmap_u : μ.map (TauCeti.sphereDirection e₀) = sph := by
      have hfst : TauCeti.sphereDirection e₀ =
          Prod.fst ∘ (fun z : E ↦ (TauCeti.sphereDirection e₀ z, ‖z‖)) := rfl
      rw [hfst, ← Measure.map_map measurable_fst hdn_meas, hdir_norm, Measure.map_fst_prod,
        measure_univ, one_smul]
    have hlhs : eLpNorm (fun u : Metric.sphere (0 : E) 1 ↦ (p : ℝ) * φ u - A.trace) 8 sph =
        eLpNorm (fun z : E ↦ (p : ℝ) * φ (TauCeti.sphereDirection e₀ z) - A.trace) 8 μ := by
      rw [← hmap_u]
      exact eLpNorm_map_measure ((continuous_const.mul hφ_cont).sub continuous_const
        |>.measurable.aestronglyMeasurable) (TauCeti.measurable_sphereDirection e₀).aemeasurable
    rw [hlhs]
    congr 1
    ext z
    have hz := TauCeti.norm_smul_sphereDirection e₀ z
    dsimp only [φ]
    calc (p : ℝ) * ⟪(TauCeti.sphereDirection e₀ z : E),
            A.toEuclideanLin (TauCeti.sphereDirection e₀ z : E)⟫_ℝ - A.trace
        = (p : ℝ) * ⟪(TauCeti.sphereDirection e₀ z : E),
            A.toEuclideanLin (TauCeti.sphereDirection e₀ z : E)⟫_ℝ -
          ⟪‖z‖ • (TauCeti.sphereDirection e₀ z : E),
            A.toEuclideanLin (‖z‖ • (TauCeti.sphereDirection e₀ z : E))⟫_ℝ +
          (⟪z, A.toEuclideanLin z⟫_ℝ - A.trace) := by rw [hz]; ring
      _ = ⟪(TauCeti.sphereDirection e₀ z : E),
            A.toEuclideanLin (TauCeti.sphereDirection e₀ z : E)⟫_ℝ * ((p : ℝ) - ‖z‖ ^ 2) +
          (⟪z, A.toEuclideanLin z⟫_ℝ - A.trace) := by
          rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  rw [hsph_eq_gauss]
  let term1 : E → ℝ := fun z ↦ φ (TauCeti.sphereDirection e₀ z) * ((p : ℝ) - ‖z‖ ^ 2)
  let term2 : E → ℝ := fun z ↦ ⟪z, A.toEuclideanLin z⟫_ℝ - A.trace
  have ht1_mem : MemLp term1 8 μ := by
    have ht1_meas : Measurable term1 :=
      (hφ_meas.comp (TauCeti.measurable_sphereDirection e₀)).mul
        (measurable_const.sub (measurable_norm.pow_const 2))
    refine memLp_of_integrable_norm_pow (by decide : 0 < 8) ht1_meas.aestronglyMeasurable ?_
    have hdom : Integrable (fun z : E ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 8 *
        |(p : ℝ) - ‖z‖ ^ 2| ^ 8) μ := by
      have hint_sub : Integrable (fun z : E ↦ |(p : ℝ) - ‖z‖ ^ 2| ^ 8) μ := by
        dsimp only [chi] at hchi_sub_int
        rw [← TauCeti.Probability.stdGaussian_map_norm E] at hchi_sub_int
        exact (integrable_map_measure ((continuous_abs.pow 8).comp
          (continuous_const.sub (continuous_pow 2))).aestronglyMeasurable
          measurable_norm.aemeasurable).mp hchi_sub_int
      exact hint_sub.const_mul _
    refine hdom.mono' (((continuous_abs.pow 8).measurable.comp ht1_meas).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    dsimp only [term1]
    rw [abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd _) 8)
      (pow_nonneg (abs_nonneg _) 8)
  have ht2_mem : MemLp term2 8 μ := by
    refine memLp_of_integrable_norm_pow (by decide : 0 < 8)
      ((continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional).sub continuous_const
        |>.aestronglyMeasurable) ?_
    have htri : ∀ z : E, |term2 z| ^ 8 ≤ 2 ^ 8 * (|⟪z, A.toEuclideanLin z⟫_ℝ| ^ 8 +
        |A.trace| ^ 8) := fun z ↦ by
      have h1 : |term2 z| ≤ 2 * max |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace| := by
        dsimp only [term2]
        linarith [abs_sub ⟪z, A.toEuclideanLin z⟫_ℝ A.trace,
          le_max_left |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace|,
          le_max_right |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace|]
      calc |term2 z| ^ 8 ≤ (2 * max |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace|) ^ 8 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 8
        _ = 2 ^ 8 * max |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace| ^ 8 := mul_pow _ _ _
        _ ≤ 2 ^ 8 * (|⟪z, A.toEuclideanLin z⟫_ℝ| ^ 8 + |A.trace| ^ 8) := by
            rcases le_total |⟪z, A.toEuclideanLin z⟫_ℝ| |A.trace| with h | h
            · rw [max_eq_right h]; gcongr
              linarith [pow_nonneg (abs_nonneg ⟪z, A.toEuclideanLin z⟫_ℝ) 8]
            · rw [max_eq_left h]; gcongr
              linarith [pow_nonneg (abs_nonneg A.trace) 8]
    have hint_a8 : Integrable (fun z : E ↦ |⟪z, A.toEuclideanLin z⟫_ℝ| ^ 8) μ :=
      (integrable_inner_toEuclideanLin_pow_stdGaussian A 8).congr
        (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, ← sq_abs, ← pow_mul])
    exact ((hint_a8.add (integrable_const _)).const_mul _).mono'
      ((continuous_abs.pow 8).comp ((continuous_id.inner
        A.toEuclideanLin.continuous_of_finiteDimensional).sub continuous_const)
        |>.aestronglyMeasurable) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]; exact htri z)
  have htri := eLpNorm_add_le (μ := μ) (p := (8 : ℝ≥0∞)) (f := term1) (g := term2) (by norm_num)
  have htri_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ht1_mem.eLpNorm_ne_top, ht2_mem.eLpNorm_ne_top⟩) htri
  rw [ENNReal.toReal_add ht1_mem.eLpNorm_ne_top ht2_mem.eLpNorm_ne_top] at htri_real
  change (eLpNorm (term1 + term2) 8 μ).toReal ≤ _
  calc (eLpNorm (term1 + term2) 8 μ).toReal
      ≤ (eLpNorm term1 8 μ).toReal + (eLpNorm term2 8 μ).toReal := htri_real
    _ ≤ (C₀ ^ 2 + C₀) * √((A * Aᵀ).trace) + C₀ * √((A * Aᵀ).trace) :=
        add_le_add hterm1_le hgauss_A
    _ = (C₀ ^ 2 + 2 * C₀) * √((A * Aᵀ).trace) := by ring

/-- Finite-sample `L^q` (`1 ≤ q ≤ 8`) concentration for elliptical quadratic forms
`x = ξ S^{1/2} u` around `tr(M S)`. -/
theorem eLpNorm_quadForm_ellipticalObs_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, 0 < p → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {S : Matrix (Fin p) (Fin p) ℝ}, S.PosSemidef →
      ∀ {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1},
      HasLaw u (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) P →
      ∀ {ξ : Ω → ℝ}, AEMeasurable ξ P → IndepFun u ξ P → MemLp ξ 16 P →
      ∀ {q : ℝ}, 1 ≤ q → q ≤ 8 → ∀ (M : Matrix (Fin p) (Fin p) ℝ),
      let δ := (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal
      (eLpNorm (fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω),
          M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ - (M * S).trace)
        (ENNReal.ofReal q) P).toReal ≤
        (1 + δ) * C * √((M * S * Mᵀ * S).trace) + δ * |(M * S).trace| := by
  obtain ⟨C, hC, hsphere⟩ := eLpNorm_quadForm_sphere_sub_le
  refine ⟨C, hC, fun {p} hp {Ω} _ {P} _ {S} hS {u} hu {ξ} hξ_meas hind hξ16 {q} hq1 hq8 M ↦ ?_⟩
  dsimp only
  let E := EuclideanSpace ℝ (Fin p)
  let sph := TauCeti.Probability.uniformSphereMeasure E
  have : IsProbabilityMeasure sph := by
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    have : Nontrivial E := inferInstance
    exact TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  let A : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S * M * CFC.sqrt S
  let ψ : Metric.sphere (0 : E) 1 → ℝ := fun v ↦ (p : ℝ) * ⟪(v : E), A.toEuclideanLin v⟫_ℝ - A.trace
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (continuous_subtype_val.inner
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp continuous_subtype_val))).sub
      continuous_const
  have hψ_bdd : ∀ v : Metric.sphere (0 : E) 1,
      |ψ v| ≤ (p : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + |A.trace| := fun v ↦ by
    have hv1 : ‖(v : E)‖ = 1 := by simp
    have hnorm := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (v : E)
    rw [Matrix.toEuclideanCLM_apply, hv1, mul_one] at hnorm
    have h1 : |⟪(v : E), A.toEuclideanLin v⟫_ℝ| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [hv1, one_mul]; exact hnorm)
    dsimp only [ψ]
    calc |(p : ℝ) * ⟪(v : E), A.toEuclideanLin v⟫_ℝ - A.trace|
        ≤ |(p : ℝ) * ⟪(v : E), A.toEuclideanLin v⟫_ℝ| + |A.trace| := abs_sub _ _
      _ = (p : ℝ) * |⟪(v : E), A.toEuclideanLin v⟫_ℝ| + |A.trace| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      _ ≤ (p : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + |A.trace| := by gcongr
  have hψ_int : Integrable (fun v ↦ |ψ v| ^ 8) sph :=
    Integrable.of_bound ((continuous_abs.pow 8).comp hψ_cont).aestronglyMeasurable
      (((p : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + |A.trace|) ^ 8)
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd v) 8)
  have hξ2_mem8 : MemLp (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) 8 P := by
    have h16 : MemLp (fun ω ↦ ξ ω ^ 2) 8 P := by
      have h16_eq : (16 : ℝ≥0∞) = ((16 : ℕ) : ℝ≥0∞) := by norm_num
      have hmem16 : MemLp ξ ((16 : ℕ) : ℝ≥0∞) P := h16_eq ▸ hξ16
      have hint16 : Integrable (fun ω ↦ |ξ ω ^ 2| ^ 8) P := by
        refine (MemLp.integrable_norm_pow hmem16 (by decide)).congr
          (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ξ ω)), show (16 : ℕ) = 2 * 8 by rfl,
          pow_mul, sq_abs]
      exact memLp_of_integrable_norm_pow (by decide : 0 < 8)
        (hξ_meas.pow_const 2).aestronglyMeasurable hint16
    simpa only [div_eq_mul_inv, mul_comm] using h16.const_mul ((p : ℝ)⁻¹)
  have hξ_sub_mem8 : MemLp (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P := hξ2_mem8.sub (memLp_const 1)
  let νξ : Measure ℝ := P.map (fun ω ↦ ξ ω ^ 2 / (p : ℝ))
  have hξ2_meas : AEMeasurable (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) P :=
    ((hξ_meas.pow_const 2).div_const (p : ℝ))
  have hmap_prod : P.map (fun ω ↦ (u ω, ξ ω ^ 2 / (p : ℝ))) = sph.prod νξ := by
    have hind' : IndepFun u (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) P := by
      simpa [Function.comp_def] using hind.comp measurable_id
        ((measurable_id.pow_const 2).div_const (p : ℝ))
    rw [hind'.map_prod_eq_prod_map_map hu.aemeasurable hξ2_meas, hu.map_eq]
  have hνξ_int : Integrable (fun t : ℝ ↦ |t| ^ 8) νξ := by
    have h8 : Integrable (fun ω ↦ |ξ ω ^ 2 / (p : ℝ)| ^ 8) P := by
      simpa only [Real.norm_eq_abs] using hξ2_mem8.integrable_norm_pow (by positivity)
    exact (integrable_map_measure ((continuous_abs.pow 8).aestronglyMeasurable)
      hξ2_meas).mpr h8
  have heLp_νξ : (eLpNorm (fun t : ℝ ↦ t) 8 νξ).toReal =
      (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) 8 P).toReal := by
    change (eLpNorm id 8 νξ).toReal = _
    rw [eLpNorm_map_measure measurable_id.aestronglyMeasurable hξ2_meas]
    rfl
  have heLp_prod1 :
      (eLpNorm (fun ω ↦ ψ (u ω) * (ξ ω ^ 2 / (p : ℝ))) 8 P).toReal =
        (eLpNorm ψ 8 sph).toReal * (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) 8 P).toReal := by
    rw [← heLp_νξ]
    exact eLpNorm_eight_comp_prod_mul hmap_prod (hu.aemeasurable.prodMk hξ2_meas)
      hψ_cont.measurable measurable_id hψ_int hνξ_int
  have hξ2_le : (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) 8 P).toReal ≤
      1 + (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal := by
    have hadd : (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) = (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) + fun _ ↦ 1 := by
      ext ω; dsimp only [Pi.add_apply]; ring
    have htri := eLpNorm_add_le (μ := P) (p := (8 : ℝ≥0∞)) (f := fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1)
      (g := fun _ ↦ (1 : ℝ)) (by norm_num)
    rw [← hadd] at htri
    have htri_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hξ_sub_mem8.eLpNorm_ne_top, (memLp_const 1).eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hξ_sub_mem8.eLpNorm_ne_top (memLp_const 1).eLpNorm_ne_top,
      eLpNorm_const (1 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one,
      ENNReal.toReal_one] at htri_r
    linarith
  have htrA : A.trace = (M * S).trace := trace_sqrt_mul_sqrt hS M
  have hAAt : (A * Aᵀ).trace = (M * S * Mᵀ * S).trace :=
    trace_sqrt_mul_sqrt_mul_transpose hS M M
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hdecomp : (fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω),
      M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ - (M * S).trace) =
      (fun ω ↦ ψ (u ω) * (ξ ω ^ 2 / (p : ℝ))) +
        fun ω ↦ (M * S).trace * (ξ ω ^ 2 / (p : ℝ) - 1) := by
    ext ω
    dsimp only [A, ψ]
    rw [Pi.add_apply, inner_toEuclideanLin_ellipticalObs_eq M S, trace_sqrt_mul_sqrt hS M]
    field_simp [hp_ne]
    ring
  have hterm1_mem : MemLp (fun ω ↦ ψ (u ω) * (ξ ω ^ 2 / (p : ℝ))) 8 P := by
    refine (hξ2_mem8.const_mul ((p : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ + |A.trace|)).mono'
      (((hψ_cont.measurable.comp_aemeasurable hu.aemeasurable).mul hξ2_meas).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    conv_lhs =>
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (sq_nonneg (ξ ω)) (Nat.cast_nonneg p)), mul_comm (|ψ (u ω)|)]
    conv_rhs =>
      rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hψ_bdd (u ω))
      (div_nonneg (sq_nonneg (ξ ω)) (Nat.cast_nonneg p))
  have hterm2_mem : MemLp (fun ω ↦ (M * S).trace * (ξ ω ^ 2 / (p : ℝ) - 1)) 8 P :=
    hξ_sub_mem8.const_mul _
  have h8_le : (eLpNorm (fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω),
      M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ - (M * S).trace) 8 P).toReal ≤
      (1 + (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal) * C * √((M * S * Mᵀ * S).trace) +
        (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal * |(M * S).trace| := by
    rw [hdecomp]
    have htri := eLpNorm_add_le (μ := P) (p := (8 : ℝ≥0∞))
      (f := fun ω ↦ ψ (u ω) * (ξ ω ^ 2 / (p : ℝ)))
      (g := fun ω ↦ (M * S).trace * (ξ ω ^ 2 / (p : ℝ) - 1)) (by norm_num)
    have htri_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hterm1_mem.eLpNorm_ne_top, hterm2_mem.eLpNorm_ne_top⟩) htri
    have hsmul :
        (eLpNorm (fun ω ↦ (M * S).trace * (ξ ω ^ 2 / (p : ℝ) - 1)) 8 P).toReal =
          (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal * |(M * S).trace| := by
      have h1 : eLpNorm (fun ω ↦ (M * S).trace * (ξ ω ^ 2 / (p : ℝ) - 1)) 8 P =
          ‖(M * S).trace‖ₑ * eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P :=
        eLpNorm_const_smul (M * S).trace (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P
      rw [h1, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
    rw [ENNReal.toReal_add hterm1_mem.eLpNorm_ne_top hterm2_mem.eLpNorm_ne_top, heLp_prod1,
      hsmul] at htri_r
    have hs1 : (eLpNorm ψ 8 sph).toReal ≤ C * √((M * S * Mᵀ * S).trace) := by
      simpa only [ψ, hAAt] using hsphere hp A
    have hp1 : (eLpNorm ψ 8 sph).toReal * (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) 8 P).toReal ≤
        (1 + (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal) * C *
          √((M * S * Mᵀ * S).trace) := by
      calc (eLpNorm ψ 8 sph).toReal * (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ)) 8 P).toReal
          ≤ (C * √((M * S * Mᵀ * S).trace)) *
              (1 + (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal) :=
            mul_le_mul hs1 hξ2_le ENNReal.toReal_nonneg (by positivity)
        _ = (1 + (eLpNorm (fun ω ↦ ξ ω ^ 2 / (p : ℝ) - 1) 8 P).toReal) * C *
              √((M * S * Mᵀ * S).trace) := by ring
    linarith
  have hq_le_8 : (ENNReal.ofReal q : ℝ≥0∞) ≤ 8 := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq8
  have hfull_mem8 : MemLp (fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω),
      M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ - (M * S).trace) 8 P := by
    rw [hdecomp]; exact hterm1_mem.add hterm2_mem
  have hlyap := ENNReal.toReal_mono hfull_mem8.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le
    (f := fun ω ↦ ⟪ellipticalObs S (ξ ω) (u ω),
      M.toEuclideanLin (ellipticalObs S (ξ ω) (u ω))⟫_ℝ - (M * S).trace) hq_le_8)
  exact hlyap.trans h8_le

/-- Array `L^q` (`1 ≤ q ≤ 8`) quadratic-form concentration (`lem:8thquadformofu`):
under `IsEllipticalNullArray`, eventually
`‖x_iᵀ M x_i - tr(M S_k)‖_{L^q} ≤ C * √(tr(M S_k Mᵀ S_k)) + η_k * |tr(M S_k)|`
with `p_k^(1/4) * η_k → 0`. -/
theorem exists_bound_eLpNorm_quadForm_obsVec {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ} (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℕ → ℝ, (∀ k, 0 ≤ η k) ∧
      Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) * η k) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ (i : Fin (n k)) {q : ℝ}, 1 ≤ q → q ≤ 8 →
        ∀ M : Matrix (Fin (p k)) (Fin (p k)) ℝ,
          (eLpNorm (fun ω ↦ ⟪obsVec S u ξ k i ω,
              M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ - (M * S k).trace)
            (ENNReal.ofReal q) (P k)).toReal ≤
            C * √((M * S k * Mᵀ * S k).trace) + η k * |(M * S k).trace| := by
  obtain ⟨C₀, hC₀, hbound⟩ := eLpNorm_quadForm_ellipticalObs_sub_le
  let η : ℕ → ℝ := fun k ↦
    (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal
  have hη_nn : ∀ k, 0 ≤ η k := fun _ ↦ ENNReal.toReal_nonneg
  have hpow_eq (k : ℕ) : (p k : ℝ) ^ (1 / 4 : ℝ) * η k = (eLpNorm (fun ω ↦
      (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)) 8 (P k)).toReal /
      (p k : ℝ) ^ (1 / 4 : ℝ) := by
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hfun : (fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)) =
        (√(p k : ℝ)) • (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) := by
      ext ω; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hp_pos.ne']; rw [Real.sq_sqrt hp_pos.le]; ring
    rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
    dsimp only [η]
    have hq_pos : (0 : ℝ) < (p k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    rw [eq_div_iff hq_pos.ne']
    calc (p k : ℝ) ^ (1 / 4 : ℝ) *
          (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal *
          (p k : ℝ) ^ (1 / 4 : ℝ)
        = ((p k : ℝ) ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ)) *
            (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal := by ring
      _ = (p k : ℝ) ^ (1 / 2 : ℝ) *
            (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal := by
          rw [← Real.rpow_add hp_pos]; norm_num
  have hη_lim : Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) * η k) atTop (𝓝 0) := by
    simp_rw [hpow_eq]; exact h.xi_std_eighth_tendsto
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k))
        atTop (𝓝 0) := by
      have hp_inf : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
        obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
        exact tendsto_atTop_mono' atTop
          (hp_ev.mono fun k hk ↦ hk.1)
          ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc₁)
      have hinv_rpow : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          hp_inf)
      simpa only [mul_zero] using hinv_rpow.mul hη_lim
    refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
    have hq_pos : (0 : ℝ) < (p k : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (h.p_pos k)) _
    field_simp [hq_pos.ne']
  refine ⟨2 * C₀, by positivity, η, hη_nn, hη_lim, ?_⟩
  filter_upwards [(hη_zero.eventually (gt_mem_nhds one_pos))] with k hk_lt
  intro i q hq1 hq8 M
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hpair := h.pair_identDistrib k i
  have hu_i :
      HasLaw (u k i) (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p k))))
        (P k) :=
    ⟨measurable_fst.comp_aemeasurable hpair.aemeasurable_fst,
      (hpair.comp measurable_fst).map_eq.trans (h.u_hasLaw k).map_eq⟩
  have hξ_meas_i : AEMeasurable (ξ k i) (P k) :=
    measurable_snd.comp_aemeasurable hpair.aemeasurable_fst
  have hind_i : IndepFun (u k i) (ξ k i) (P k) := by
    have hξ0_meas : AEMeasurable (ξ k ⟨0, h.n_pos k⟩) (P k) :=
      measurable_snd.comp_aemeasurable (h.pair_identDistrib k ⟨0, h.n_pos k⟩).aemeasurable_fst
    have h0 := (indepFun_iff_map_prod_eq_prod_map_map (h.u_hasLaw k).aemeasurable hξ0_meas).mp
      (h.u_indep_xi k)
    have hfst : Measure.map (u k ⟨0, h.n_pos k⟩) (P k) = Measure.map (u k i) (P k) :=
      (hpair.comp measurable_fst).map_eq.symm
    have hsnd : Measure.map (ξ k ⟨0, h.n_pos k⟩) (P k) = Measure.map (ξ k i) (P k) :=
      (hpair.comp measurable_snd).map_eq.symm
    rw [indepFun_iff_map_prod_eq_prod_map_map hu_i.aemeasurable hξ_meas_i, hpair.map_eq,
      h0, hfst, hsnd]
  have hξ16_i : MemLp (ξ k i) 16 (P k) := h.memLp_xi k i
  have hb := hbound (h.p_pos k) (h.sigma_posSemidef k) hu_i hξ_meas_i hind_i hξ16_i hq1 hq8 M
  have hδ_eq : (eLpNorm (fun ω ↦ ξ k i ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal = η k := by
    have hdid : IdentDistrib (fun ω ↦ ξ k i ω ^ 2 / (p k : ℝ) - 1)
        (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) (P k) (P k) :=
      (hpair.comp measurable_snd).comp (u := fun t : ℝ ↦ t ^ 2 / (p k : ℝ) - 1) (by fun_prop)
    exact congrArg ENNReal.toReal (hdid.eLpNorm_eq 8)
  rw [hδ_eq] at hb
  dsimp only at hb
  have hC_le : (1 + η k) * C₀ ≤ 2 * C₀ :=
    mul_le_mul_of_nonneg_right (by linarith) hC₀.le
  have hb' : (eLpNorm (fun ω ↦ ⟪obsVec S u ξ k i ω,
      M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ - (M * S k).trace)
      (ENNReal.ofReal q) (P k)).toReal ≤
      (1 + η k) * C₀ * √((M * S k * Mᵀ * S k).trace) + η k * |(M * S k).trace| := by
    simpa only [obsVec_apply] using hb
  exact hb'.trans (by gcongr)

end EllipticalQuadConcentration

end Papers.arxiv_2408_05514

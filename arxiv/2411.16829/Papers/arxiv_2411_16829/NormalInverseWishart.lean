module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v1),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_16829.ExponentialFamily
public import Papers.arxiv_2411_16829.GammaDigamma
public import Papers.arxiv_2411_16829.MatrixLogDet
public import Papers.arxiv_2411_16829.MvnNIWCalculus
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Wishart.Bartlett
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Normal-Inverse-Wishart Posterior, Bartlett Construction, and Moments

This module formalizes the Normal-Inverse-Wishart (NIW) conjugate posterior measure and its
exponential-family moment and excess log-partition gap integrals from Appendix A.3 of
`arXiv:2411.16829v1` under standard Lean axioms:

1. **Bartlett Decomposition and NIW Measure**: `bartlettLaw`, `bartlettLower`, `niwTransform`,
   `normalInverseWishartMeasure`, almost-everywhere positive definiteness
   `ae_posDef_normalInverseWishartMeasure`, and the marginal Inverse-Wishart law
   `map_snd_normalInverseWishartMeasure_eq_map_inverseWishartMeasure`.
2. **Measurability and NIW Expectation/Gap Identities**: `measurable_mvnSuffStat`,
   `measurable_mvnNatParam`, `measurable_mvnSymmLogPartition`,
   `normalInverseWishart_natParam_integrable_and_mean`, and
   `normalInverseWishart_logPartition_integrable_and_gap`.

## Main declarations

- `Papers.arxiv_2411_16829.bartlettLaw`, `Papers.arxiv_2411_16829.bartlettLower`,
  `Papers.arxiv_2411_16829.niwTransform`,
  `Papers.arxiv_2411_16829.normalInverseWishartMeasure`,
  `Papers.arxiv_2411_16829.isProbabilityMeasure_normalInverseWishartMeasure`,
  `Papers.arxiv_2411_16829.ae_posDef_normalInverseWishartMeasure`,
  `Papers.arxiv_2411_16829.map_bartlettLowerGram_bartlettLaw`,
  `Papers.arxiv_2411_16829.map_snd_normalInverseWishartMeasure_eq_map_inverseWishartMeasure`.
- `Papers.arxiv_2411_16829.measurable_mvnSuffStat`,
  `Papers.arxiv_2411_16829.measurable_mvnNatParam`,
  `Papers.arxiv_2411_16829.measurable_mvnSymmLogPartition`,
  `Papers.arxiv_2411_16829.normalInverseWishart_natParam_integrable_and_mean`,
  `Papers.arxiv_2411_16829.normalInverseWishart_logPartition_integrable_and_gap`.

## Source correspondence

- Appendix A.3, Corollary A.4 proof (`dro_bas.tex`, lines 1230–1266, 1343–1380):
  `normalInverseWishartMeasure`, `map_snd_normalInverseWishartMeasure_eq_map_inverseWishartMeasure`,
  `normalInverseWishart_natParam_integrable_and_mean`,
  `normalInverseWishart_logPartition_integrable_and_gap`.
-/

public section

open Filter Function InnerProductSpace InformationTheory MeasureTheory Matrix ProbabilityTheory
open Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_16829

section NormalInverseWishartMeasure

/-- Bartlett factor distribution on diagonal Gamma variables and off-diagonal standard normals. -/
noncomputable def bartlettLaw (D : ℕ) (ι₀ : ℝ) :
    Measure ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) :=
  (Measure.pi fun i : Fin D ↦ gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹).prod
    (Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
theorem bartlettLaw_def (D : ℕ) (ι₀ : ℝ) :
    bartlettLaw D ι₀ =
      (Measure.pi fun i : Fin D ↦ gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹).prod
        (Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) := by rfl

private lemma isProb_gamma_diag {D : ℕ} {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀) (i : Fin D) :
    IsProbabilityMeasure (gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹) :=
  isProbabilityMeasure_gammaMeasure
    (by have : (i.1 : ℝ) + 1 ≤ D := by exact_mod_cast i.2
        linarith) (by norm_num)

/-- Under `(D : ℝ) - 1 < ι₀`, `bartlettLaw D ι₀` is a probability measure. -/
theorem isProbabilityMeasure_bartlettLaw (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀) :
    IsProbabilityMeasure (bartlettLaw D ι₀) := by
  have := isProb_gamma_diag hι₀; rw [bartlettLaw_def]; infer_instance

/-- Lower-triangular Bartlett Cholesky factor. -/
noncomputable def bartlettLower {D : ℕ} (ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ)) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ if j < i then ω.2 i j else if i = j then √(ω.1 i) else 0
theorem bartlettLower_def {D : ℕ} (ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ)) :
    bartlettLower ω =
      Matrix.of fun i j ↦ if j < i then ω.2 i j else if i = j then √(ω.1 i) else 0 := by rfl
@[simp, grind =] theorem bartlettLower_apply {D : ℕ} (ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ))
    (i j : Fin D) :
    bartlettLower ω i j = if j < i then ω.2 i j else if i = j then √(ω.1 i) else 0 := by rfl

/-- Measurability of `bartlettLower`. -/
theorem measurable_bartlettLower (D : ℕ) :
    Measurable (bartlettLower :
      (Fin D → ℝ) × (Fin D → Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) := by
  rw [Matrix.measurable_iff]; intro i j; simp only [bartlettLower_apply]; split_ifs <;> fun_prop

/-- `bartlettLower ω` is always lower triangular. -/
theorem isLowerTriangular_bartlettLower {D : ℕ}
    (ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ)) : (bartlettLower ω).IsLowerTriangular := by
  intro i j hij; have hlt : i < j := OrderDual.ofDual_lt_ofDual.mp hij
  simp [bartlettLower_apply, not_lt.mpr hlt.le, hlt.ne]

private lemma measurable_matMul {Ω : Type*} [MeasurableSpace Ω] {l m n : ℕ}
    {A : Ω → Matrix (Fin l) (Fin m) ℝ} {B : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable fun ω ↦ A ω * B ω := by
  rw [Matrix.measurable_iff]; intro i j; simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma measurable_matMulVec {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    {A : Ω → Matrix (Fin D) (Fin D) ℝ} {v : Ω → EuclideanSpace ℝ (Fin D)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable fun ω ↦ (A ω).toEuclideanLin (v ω) := by
  have hrew : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i : Fin D ↦ ∑ j : Fin D, A ω i j * (v ω).ofLp j) := by
    ext ω i; rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
  rw [hrew]
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    Finset.measurable_sum _ fun j _ ↦ hA.eval_matrix.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) j).measurable.comp hv))

/-- Measurable Bartlett pushforward map sending `(ω, z)` to `(μ, Σ)` of the NIW posterior. -/
noncomputable def niwTransform {D : ℕ} (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℝ)
    (p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ)) :
    EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ :=
  (μ₀ + (√κ)⁻¹ • (CFC.sqrt Ψ * ((bartlettLower p.1)ᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2),
    CFC.sqrt Ψ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ)⁻¹ * CFC.sqrt Ψ)
theorem niwTransform_def {D : ℕ} (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℝ) (p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ)) :
    niwTransform μ₀ κ Ψ p =
      (μ₀ + (√κ)⁻¹ • (CFC.sqrt Ψ * ((bartlettLower p.1)ᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2),
        CFC.sqrt Ψ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ)⁻¹ * CFC.sqrt Ψ) := by rfl
@[simp, grind =] theorem niwTransform_fst {D : ℕ} (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℝ) (p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ)) :
    (niwTransform μ₀ κ Ψ p).1 =
      μ₀ + (√κ)⁻¹ • (CFC.sqrt Ψ * ((bartlettLower p.1)ᵀ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 p.2) := by rfl
@[simp, grind =] theorem niwTransform_snd {D : ℕ} (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℝ) (p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ)) :
    (niwTransform μ₀ κ Ψ p).2 =
      CFC.sqrt Ψ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ)⁻¹ * CFC.sqrt Ψ := by rfl

/-- Measurability of `niwTransform μ₀ κ Ψ`. -/
theorem measurable_niwTransform {D : ℕ} (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ)
    (Ψ : Matrix (Fin D) (Fin D) ℝ) : Measurable (niwTransform μ₀ κ Ψ) := by
  have hL : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      bartlettLower p.1 := (measurable_bartlettLower D).comp measurable_fst
  have htr : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      (bartlettLower p.1)ᵀ := by rw [Matrix.measurable_iff]; intro i j; exact hL.eval_matrix
  have htr_inv : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      ((bartlettLower p.1)ᵀ)⁻¹ := measurable_inv.comp htr
  have hLLt : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      bartlettLower p.1 * (bartlettLower p.1)ᵀ := measurable_matMul hL htr
  have hSinv : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      (bartlettLower p.1 * (bartlettLower p.1)ᵀ)⁻¹ := measurable_inv.comp hLLt
  have hmat1 : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      CFC.sqrt Ψ * ((bartlettLower p.1)ᵀ)⁻¹ := measurable_matMul measurable_const htr_inv
  have hvec := measurable_matMulVec hmat1 ((WithLp.measurable_toLp 2 _).comp measurable_snd)
  have hmat2 : Measurable fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      CFC.sqrt Ψ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ)⁻¹ * CFC.sqrt Ψ :=
    measurable_matMul (measurable_matMul measurable_const hSinv) measurable_const
  rw [show niwTransform μ₀ κ Ψ = fun p ↦
      (μ₀ + (√κ)⁻¹ • (CFC.sqrt Ψ * ((bartlettLower p.1)ᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2),
        CFC.sqrt Ψ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ)⁻¹ * CFC.sqrt Ψ) from
    funext (niwTransform_def μ₀ κ Ψ)]
  exact (measurable_const.add (hvec.const_smul (√κ)⁻¹)).prodMk hmat2

/-- **Normal-Inverse-Wishart posterior measure** via Bartlett's decomposition. -/
noncomputable def normalInverseWishartMeasure (D : ℕ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (κ ι₀ : ℝ) (Ψ : Matrix (Fin D) (Fin D) ℝ) :
    Measure (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :=
  ((bartlettLaw D ι₀).prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).map
    (niwTransform μ₀ κ Ψ)
theorem normalInverseWishartMeasure_def (D : ℕ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (κ ι₀ : ℝ) (Ψ : Matrix (Fin D) (Fin D) ℝ) :
    normalInverseWishartMeasure D μ₀ κ ι₀ Ψ =
      ((bartlettLaw D ι₀).prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).map
        (niwTransform μ₀ κ Ψ) := by rfl

/-- Under `(D : ℝ) - 1 < ι₀`, `normalInverseWishartMeasure D μ₀ κ ι₀ Ψ` is a probability
measure. -/
theorem isProbabilityMeasure_normalInverseWishartMeasure (D : ℕ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (κ : ℝ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀) (Ψ : Matrix (Fin D) (Fin D) ℝ) :
    IsProbabilityMeasure (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ) := by
  have := isProbabilityMeasure_bartlettLaw D hι₀; rw [normalInverseWishartMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_niwTransform μ₀ κ Ψ).aemeasurable).2
    inferInstance

/-- Almost surely under `bartlettLaw D ι₀`, every diagonal variable `ω.1 i` is positive. -/
theorem ae_pos_bartlettLaw (D : ℕ) (ι₀ : ℝ) :
    ∀ᵐ ω ∂(bartlettLaw D ι₀), ∀ i : Fin D, 0 < ω.1 i := by
  rw [bartlettLaw_def, ae_all_iff]; intro i
  exact Measure.quasiMeasurePreserving_fst.ae ((Measure.quasiMeasurePreserving_eval
    (μ := fun j : Fin D ↦ gammaMeasure ((ι₀ - (j.1 : ℝ)) / 2) 2⁻¹) i).ae
    (ae_pos_gammaMeasure _ _))

/-- If $\Psi \succ 0$, its symmetric square root `CFC.sqrt Ψ` is invertible. -/
theorem isUnit_sqrt_of_posDef {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    IsUnit (CFC.sqrt Ψ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_sq : (CFC.sqrt Ψ).det * (CFC.sqrt Ψ).det = Ψ.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ hΨ.det_pos.ne' (by rw [← hdet_sq, h0, mul_zero])

/-- Almost surely under `normalInverseWishartMeasure D μ₀ κ ι₀ Ψ`, the covariance matrix `θ.2` is
positive definite. -/
theorem ae_posDef_normalInverseWishartMeasure (D : ℕ) (μ₀ : EuclideanSpace ℝ (Fin D))
    (κ : ℝ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀) {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    ∀ᵐ θ ∂(normalInverseWishartMeasure D μ₀ κ ι₀ Ψ), θ.2.PosDef := by
  have := isProbabilityMeasure_bartlettLaw D hι₀; rw [normalInverseWishartMeasure_def]
  change ∀ᵐ θ ∂((bartlettLaw D ι₀).prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)).map
      (niwTransform μ₀ κ Ψ), θ.2 ∈ {A : Matrix (Fin D) (Fin D) ℝ | A.PosDef}
  rw [ae_map_iff (μ := (bartlettLaw D ι₀).prod (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1))
    (measurable_niwTransform μ₀ κ Ψ).aemeasurable
    (TauCeti.measurableSet_setOfPred_posDef.preimage measurable_snd)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_bartlettLaw D ι₀)] with p hp
  set L := bartlettLower p.1
  have hL_det : L.det ≠ 0 :=
    (Matrix.IsLowerTriangular.det_ne_zero_iff (isLowerTriangular_bartlettLower p.1)).mpr
      fun i ↦ by simp [(Real.sqrt_pos.mpr (hp i)).ne']
  have hLLt_pd : (L * Lᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.mul_conjTranspose_self L (Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hL_det)))
  have hR_sym : star (CFC.sqrt Ψ) = CFC.sqrt Ψ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ψ)).isHermitian.eq
  have hcong : (CFC.sqrt Ψ * (L * Lᵀ)⁻¹ * CFC.sqrt Ψ).PosDef := by
    rw [show CFC.sqrt Ψ * (L * Lᵀ)⁻¹ * CFC.sqrt Ψ =
        CFC.sqrt Ψ * (L * Lᵀ)⁻¹ * star (CFC.sqrt Ψ) by rw [hR_sym]]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_sqrt_of_posDef hΨ)).mpr
      hLLt_pd.inv
  simpa [Set.mem_ofPred_eq, niwTransform_snd, L] using hcong

end NormalInverseWishartMeasure

section BartlettMomentsAndMeasurability

private lemma stdNormalPi_coord_moments (D : ℕ) (j : Fin D) :
    Integrable (fun z : Fin D → ℝ ↦ z j) (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) ∧
    ∫ z : Fin D → ℝ, z j ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) = 0 ∧
    Integrable (fun z : Fin D → ℝ ↦ (z j) ^ 2) (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) ∧
    ∫ z : Fin D → ℝ, (z j) ^ 2 ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) = 1 := by
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := Integrable.of_integral_ne_zero
    (by rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num)
  refine ⟨integrable_eval ((memLp_id_gaussianReal 1).integrable le_rfl),
    by rw [integral_eval (μ := fun _ : Fin D ↦ gaussianReal 0 1), integral_id_gaussianReal],
    integrable_comp_eval (μ := fun _ : Fin D ↦ gaussianReal 0 1) (f := fun y : ℝ ↦ y ^ 2) hz2, ?_⟩
  change ∫ z : Fin D → ℝ, (fun y : ℝ ↦ y ^ 2) (z j) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 1
  rw [integral_comp_eval (μ := fun _ : Fin D ↦ gaussianReal 0 1) (f := fun y : ℝ ↦ y ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable,
    TauCeti.Probability.integral_sq_gaussianReal]; simp

private lemma integrable_bartlett_sqrt_diag (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    (i : Fin D) :
    Integrable (fun d : Fin D → ℝ ↦ √(d i))
      (Measure.pi fun j : Fin D ↦ gammaMeasure ((ι₀ - (j.1 : ℝ)) / 2) 2⁻¹) := by
  have := isProb_gamma_diag hι₀
  have hi_pos : 0 < (ι₀ - (i.1 : ℝ)) / 2 := by
    have : (i.1 : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast i.2
    linarith
  have hr : Integrable (fun x : ℝ ↦ x ^ (2⁻¹ : ℝ))
      (gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹) :=
    (integrable_rpow_gammaMeasure_iff hi_pos (by norm_num) (2⁻¹ : ℝ)).mpr (by linarith)
  exact integrable_comp_eval (hr.congr ((ae_pos_gammaMeasure _ _).mono fun x _ ↦ by
    dsimp only; rw [← one_div, ← Real.sqrt_eq_rpow]))

private lemma integrable_bartlett_norm_entry (D : ℕ) (i j : Fin D) :
    Integrable (fun u : Fin D → Fin D → ℝ ↦ u i j)
      (Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) ∧
    Integrable (fun u : Fin D → Fin D → ℝ ↦ (u i j) ^ 2)
      (Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) ∧
    ∫ u : Fin D → Fin D → ℝ, u i j
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) = 0 ∧
    ∫ u : Fin D → Fin D → ℝ, (u i j) ^ 2
      ∂(Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) = 1 := by
  obtain ⟨hr1, hi1, hr2, hi2⟩ := stdNormalPi_coord_moments D j
  refine ⟨integrable_comp_eval (μ := fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
      (f := fun r : Fin D → ℝ ↦ r j) hr1,
    integrable_comp_eval (μ := fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
      (f := fun r : Fin D → ℝ ↦ (r j) ^ 2) hr2, ?_, ?_⟩
  · change ∫ u : Fin D → Fin D → ℝ, (fun r : Fin D → ℝ ↦ r j) (u i) ∂(Measure.pi fun _ ↦ _) = 0
    rw [integral_comp_eval (μ := fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
      (f := fun r : Fin D → ℝ ↦ r j) (measurable_pi_apply j).aestronglyMeasurable, hi1]
  · change ∫ u : Fin D → Fin D → ℝ, (fun r : Fin D → ℝ ↦ (r j) ^ 2) (u i)
        ∂(Measure.pi fun _ ↦ _) = 1
    rw [integral_comp_eval (μ := fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
      (f := fun r : Fin D → ℝ ↦ (r j) ^ 2)
      ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable, hi2]

private lemma bartlett_diag_mul_off_zero (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    (dIdx nIdx₁ nIdx₂ : Fin D) :
    Integrable (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦ √(ω.1 dIdx) * ω.2 nIdx₁ nIdx₂)
        (bartlettLaw D ι₀) ∧
      ∫ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ), √(ω.1 dIdx) * ω.2 nIdx₁ nIdx₂
        ∂(bartlettLaw D ι₀) = 0 := by
  have := isProb_gamma_diag hι₀
  let μD := Measure.pi fun k : Fin D ↦ gammaMeasure ((ι₀ - (k.1 : ℝ)) / 2) 2⁻¹
  let μN := Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  obtain ⟨hn, _, hmean, _⟩ := integrable_bartlett_norm_entry D nIdx₁ nIdx₂
  refine ⟨(integrable_bartlett_sqrt_diag D hι₀ dIdx).mul_prod hn, ?_⟩
  rw [bartlettLaw_def, integral_prod_mul (μ := μD) (ν := μN)
    (fun d : Fin D → ℝ ↦ √(d dIdx)) (fun u : Fin D → Fin D → ℝ ↦ u nIdx₁ nIdx₂), hmean, mul_zero]

private lemma bartlett_L_mul_Lt_integrable_and_integral (D : ℕ) {ι₀ : ℝ}
    (hι₀ : (D : ℝ) - 1 < ι₀) (i j : Fin D) :
    Integrable (fun ω ↦ (bartlettLower ω * (bartlettLower ω)ᵀ) i j) (bartlettLaw D ι₀) ∧
      ∫ ω, (bartlettLower ω * (bartlettLower ω)ᵀ) i j ∂(bartlettLaw D ι₀) =
        if i = j then ι₀ else 0 := by
  have := isProb_gamma_diag hι₀
  let μD := Measure.pi fun k : Fin D ↦ gammaMeasure ((ι₀ - (k.1 : ℝ)) / 2) 2⁻¹
  let μN := Measure.pi fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  have hterm : ∀ k : Fin D,
      Integrable (fun ω ↦ bartlettLower ω i k * bartlettLower ω j k) (bartlettLaw D ι₀) ∧
      ∫ ω, bartlettLower ω i k * bartlettLower ω j k ∂(bartlettLaw D ι₀) =
        if i = j ∧ k ≤ i then if k = i then ι₀ - (i.1 : ℝ) else 1 else 0 := fun k ↦ by
    by_cases hki : k < i <;> by_cases hkj : k < j
    · by_cases hij : i = j
      · subst hij; obtain ⟨_, h2, _, hi2⟩ := integrable_bartlett_norm_entry D i k
        rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i k * bartlettLower ω i k) = fun ω ↦ (ω.2 i k) ^ 2 from
          funext fun ω ↦ by rw [bartlettLower_apply, ite_eq_left hki, sq], bartlettLaw_def]
        refine ⟨h2.comp_snd _, ?_⟩
        change ∫ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ),
          (fun u ↦ (u i k) ^ 2) ω.2 ∂(μD.prod μN) = _
        rw [integral_fun_snd (fun u : Fin D → Fin D → ℝ ↦ (u i k) ^ 2) (μ := μD) (ν := μN),
          probReal_univ, one_smul, hi2]; simp [hki.le, hki.ne]
      · have hind : IndepFun (fun u : Fin D → Fin D → ℝ ↦ u i k)
            (fun u : Fin D → Fin D → ℝ ↦ u j k) μN :=
          ((iIndepFun_pi (μ := fun _ : Fin D ↦ Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
            (X := fun _ r ↦ r) fun _ ↦ aemeasurable_id).indepFun hij).comp
            (measurable_pi_apply k) (measurable_pi_apply k)
        obtain ⟨hu1, _, hi1, _⟩ := integrable_bartlett_norm_entry D i k
        obtain ⟨hv1, _, _, _⟩ := integrable_bartlett_norm_entry D j k
        rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i k * bartlettLower ω j k) = fun ω ↦ ω.2 i k * ω.2 j k from
          funext fun ω ↦ by rw [bartlettLower_apply, ite_eq_left hki,
            bartlettLower_apply, ite_eq_left hkj], bartlettLaw_def]
        refine ⟨(hind.integrable_mul hu1 hv1).comp_snd _, ?_⟩
        change ∫ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ),
            (fun u ↦ u i k * u j k) ω.2 ∂(μD.prod μN) = _
        rw [integral_fun_snd (fun u : Fin D → Fin D → ℝ ↦ u i k * u j k) (μ := μD) (ν := μN),
          probReal_univ, one_smul,
          hind.integral_fun_mul_eq_mul_integral hu1.aestronglyMeasurable hv1.aestronglyMeasurable,
          show ∫ u : Fin D → Fin D → ℝ, u i k ∂μN = 0 from hi1, zero_mul]; simp [hij]
    · by_cases heqj : j = k
      · subst heqj; obtain ⟨hint, heq⟩ := bartlett_diag_mul_off_zero D hι₀ j i j
        rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i j * bartlettLower ω j j) = fun ω ↦ √(ω.1 j) * ω.2 i j from
          funext fun ω ↦ by rw [bartlettLower_apply, ite_eq_left hki, bartlettLower_apply,
            ite_eq_right (lt_irrefl j), ite_eq_left rfl, mul_comm]]
        exact ⟨hint, by rw [heq]; simp [hki.ne']⟩
      · rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i k * bartlettLower ω j k) = 0 from
          funext fun ω ↦ by simp [bartlettLower_apply, hkj, heqj]]
        simp [show ¬ (i = j ∧ k ≤ i) from fun ⟨h, _⟩ ↦ hkj (h ▸ hki)]
    · by_cases heqi : i = k
      · subst heqi; obtain ⟨hint, heq⟩ := bartlett_diag_mul_off_zero D hι₀ i j i
        rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i i * bartlettLower ω j i) = fun ω ↦ √(ω.1 i) * ω.2 j i from
          funext fun ω ↦ by rw [bartlettLower_apply, ite_eq_right (lt_irrefl i),
            ite_eq_left rfl, bartlettLower_apply, ite_eq_left hkj]]
        exact ⟨hint, by rw [heq]; simp [hkj.ne]⟩
      · rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i k * bartlettLower ω j k) = 0 from
          funext fun ω ↦ by simp [bartlettLower_apply, hki, heqi]]
        simp [show ¬ (i = j ∧ k ≤ i) from fun ⟨_, h⟩ ↦
          (lt_of_le_of_ne h (Ne.symm heqi)).not_ge (not_lt.mp hki)]
    · by_cases hijk : i = j ∧ i = k
      · rcases hijk with ⟨rfl, rfl⟩
        have hi_pos : 0 < (ι₀ - (i.1 : ℝ)) / 2 := by
          have : (i.1 : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast i.2
          linarith
        have hid_int : Integrable (fun x : ℝ ↦ x) (gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹) := by
          simpa using integrable_pow_gammaMeasure hi_pos (by norm_num : (0 : ℝ) < 2⁻¹) 1
        have hae : (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i i * bartlettLower ω i i) =ᵐ[bartlettLaw D ι₀]
            fun ω ↦ ω.1 i := (ae_pos_bartlettLaw D ι₀).mono fun ω hω ↦ by
          dsimp only; rw [bartlettLower_apply, ite_eq_right (lt_irrefl i), ite_eq_left rfl,
            Real.mul_self_sqrt (hω i).le]
        refine ⟨((integrable_eval (μ := fun k : Fin D ↦ gammaMeasure ((ι₀ - (k.1 : ℝ)) / 2) 2⁻¹)
          (i := i) hid_int).comp_fst _).congr hae.symm, ?_⟩
        rw [integral_congr_ae hae, bartlettLaw_def, integral_fun_fst (fun d : Fin D → ℝ ↦ d i),
          probReal_univ, one_smul, integral_eval, integral_id_gammaMeasure hi_pos (by norm_num)]
        simp
      · rw [show (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
            bartlettLower ω i k * bartlettLower ω j k) = 0 from funext fun ω ↦ by
          by_cases hik : i = k <;> by_cases hjk : j = k
          · exact False.elim (hijk ⟨hik.trans hjk.symm, hik⟩)
          · simp [bartlettLower_apply, hkj, hik, hjk]
          · simp [bartlettLower_apply, hki, hik, hjk]
          · simp [bartlettLower_apply, hki, hkj, hik, hjk]]
        simp [show ¬ (i = j ∧ k ≤ i) from fun ⟨hij, hle⟩ ↦ by
          subst hij; cases eq_or_lt_of_le hle with
          | inl h => exact hijk ⟨rfl, h.symm⟩ | inr h => exact hki h]
  rw [show (fun ω ↦ (bartlettLower ω * (bartlettLower ω)ᵀ) i j) =
      fun ω ↦ ∑ k : Fin D, bartlettLower ω i k * bartlettLower ω j k from
    funext fun ω ↦ by simp [Matrix.mul_apply]]
  refine ⟨integrable_finsetSum Finset.univ fun k _ ↦ (hterm k).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hterm k).1]; simp_rw [fun k ↦ (hterm k).2]
  by_cases hij : i = j
  · subst hij; simp only [true_and, ite_eq_left]
    have hpart : ∀ k : Fin D,
        (if k ≤ i then if k = i then ι₀ - (i.1 : ℝ) else 1 else 0) =
        (if k = i then ι₀ - (i.1 : ℝ) else 0) + (if k ∈ Finset.Iio i then (1 : ℝ) else 0) :=
      fun k ↦ by
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · simp [hlt.le, hlt.ne, Finset.mem_Iio, hlt]
        · simp [Finset.mem_Iio]
        · simp [not_le.mpr hgt, hgt.ne', Finset.mem_Iio, not_lt.mpr hgt.le]
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul,
      mul_one]; ring
  · simp [hij]

private lemma integrable_and_integral_euclidean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι] {F : Ω → EuclideanSpace ℝ ι}
    (hF : ∀ i, Integrable (fun ω ↦ F ω i) ν) :
    Integrable F ν ∧ ∫ ω, F ω ∂ν = WithLp.toLp 2 fun i ↦ ∫ ω, F ω i ∂ν := by
  classical
  have hrew : F = fun ω ↦ ∑ i : ι, (F ω i) • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  refine ⟨by rw [hrew]; exact integrable_finsetSum _ fun i _ ↦ (hF i).smul_const _, ?_⟩
  conv_lhs => rw [hrew]
  rw [integral_finsetSum _ fun i _ ↦ (hF i).smul_const _]; ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [integral_smul_const, EuclideanSpace.single]
  simp

/-- Measurability of the multivariate normal sufficient statistic `mvnSuffStat`. -/
theorem measurable_mvnSuffStat (D : ℕ) : Measurable (mvnSuffStat (ι := Fin D)) := by
  rw [show mvnSuffStat (ι := Fin D) = fun ξ ↦
      WithLp.toLp 2 (ξ, WithLp.toLp 2 fun q : Fin D × Fin D ↦ ξ.ofLp q.1 * ξ.ofLp q.2) from
    funext fun ξ ↦ by rw [mvnSuffStat_def, matToVec_def, outerVec_def]; rfl]
  exact (WithLp.prod_continuous_toLp (p := 2) (α := EuclideanSpace ℝ (Fin D))
    (β := EuclideanSpace ℝ (Fin D × Fin D))).measurable.comp
    (measurable_id.prodMk ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun q ↦
      (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) q.1).measurable.mul
        (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) q.2).measurable)))

/-- Measurability of the multivariate normal natural-parameter map `(μ, S) ↦ mvnNatParam μ S`. -/
theorem measurable_mvnNatParam (D : ℕ) :
    Measurable fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
      mvnNatParam θ.1 θ.2 := by
  simp_rw [mvnNatParam_def, matToVec_def]
  have hinv : Measurable fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦ θ.2⁻¹ :=
    measurable_inv.comp measurable_snd
  exact (WithLp.prod_continuous_toLp (p := 2) (α := EuclideanSpace ℝ (Fin D))
    (β := EuclideanSpace ℝ (Fin D × Fin D))).measurable.comp
    ((measurable_matMulVec hinv measurable_fst).prodMk
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun q ↦ by
        change Measurable fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
          -2⁻¹ * θ.2⁻¹ q.1 q.2
        exact (hinv.eval_matrix).const_mul _)))

/-- Measurability of the symmetrized multivariate normal log-partition function
`mvnSymmLogPartition`. -/
theorem measurable_mvnSymmLogPartition (D : ℕ) :
    Measurable (mvnSymmLogPartition (ι := Fin D)) := by
  have hη₁ : Measurable fun η : MvnNatSpace (Fin D) ↦ η.ofLp.1 :=
    (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hcomp : Measurable fun η : MvnNatSpace (Fin D) ↦ η.ofLp.2 :=
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable
  have hη₂ : Measurable fun η : MvnNatSpace (Fin D) ↦ symmPart (vecToMat η.ofLp.2) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [symmPart_apply, vecToMat_apply]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin D × Fin D ↦ ℝ) (i, j)).measurable.comp
      hcomp).add ((PiLp.continuous_apply 2 (fun _ : Fin D × Fin D ↦ ℝ) (j, i)).measurable.comp
        hcomp)).const_mul _
  have hdet : Measurable fun η : MvnNatSpace (Fin D) ↦
      ((-2 : ℝ) • symmPart (vecToMat η.ofLp.2)).det := by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun i _ ↦ (hη₂.eval_matrix).const_mul _).const_mul _
  have hη₂_inv : Measurable fun η : MvnNatSpace (Fin D) ↦
      (symmPart (vecToMat η.ofLp.2))⁻¹ := measurable_inv.comp hη₂
  have hquad_vec : Measurable fun η : MvnNatSpace (Fin D) ↦
      (symmPart (vecToMat η.ofLp.2))⁻¹.toEuclideanLin η.ofLp.1 :=
    measurable_matMulVec hη₂_inv hη₁
  have hquad : Measurable fun η : MvnNatSpace (Fin D) ↦
      ⟪η.ofLp.1, (symmPart (vecToMat η.ofLp.2))⁻¹.toEuclideanLin η.ofLp.1⟫ :=
    continuous_inner.measurable.comp (hη₁.prodMk hquad_vec)
  rw [show mvnSymmLogPartition (ι := Fin D) = fun η ↦
      -2⁻¹ * Real.log ((-2 : ℝ) • symmPart (vecToMat η.ofLp.2)).det -
        4⁻¹ * ⟪η.ofLp.1, (symmPart (vecToMat η.ofLp.2))⁻¹.toEuclideanLin η.ofLp.1⟫ from
    funext fun η ↦ by rw [mvnSymmLogPartition_apply, mvnLogPartition_apply]]
  exact (hdet.log.const_mul (-2⁻¹ : ℝ)).sub (hquad.const_mul (4⁻¹ : ℝ))

private lemma bartlett_Rinv_L_and_Sinv_integrable (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (i j : Fin D) :
    let R := CFC.sqrt Ψ
    Integrable (fun ω ↦ (R⁻¹ * bartlettLower ω) i j) (bartlettLaw D ι₀) ∧
    Integrable (fun ω ↦ (R⁻¹ * (bartlettLower ω * (bartlettLower ω)ᵀ) * R⁻¹) i j)
        (bartlettLaw D ι₀) ∧
      ∫ ω, (R⁻¹ * (bartlettLower ω * (bartlettLower ω)ᵀ) * R⁻¹) i j ∂(bartlettLaw D ι₀) =
        ι₀ * Ψ⁻¹ i j := by
  intro R
  have hΨ_inv : Ψ⁻¹ = R⁻¹ * R⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hL_ent : ∀ a b : Fin D, Integrable (fun ω ↦ bartlettLower ω a b) (bartlettLaw D ι₀) :=
    fun a b ↦ by
      have := isProb_gamma_diag hι₀
      by_cases hba : b < a
      · rw [show (fun ω ↦ bartlettLower ω a b) = fun ω ↦ ω.2 a b from funext fun ω ↦ by
          rw [bartlettLower_apply, ite_eq_left hba]]
        exact (integrable_bartlett_norm_entry D a b).1.comp_snd _
      · by_cases hab : a = b
        · subst hab
          rw [show (fun ω ↦ bartlettLower ω a a) = fun ω ↦ √(ω.1 a) from funext fun ω ↦ by
            rw [bartlettLower_apply, ite_eq_right (lt_irrefl a), ite_eq_left rfl]]
          exact (integrable_bartlett_sqrt_diag D hι₀ a).comp_fst _
        · rw [show (fun ω ↦ bartlettLower ω a b) = 0 from funext fun ω ↦ by
            simp [bartlettLower_apply, hba, hab]]
          exact integrable_zero _ _ _
  have hRL : Integrable (fun ω ↦ (R⁻¹ * bartlettLower ω) i j) (bartlettLaw D ι₀) := by
    simp_rw [Matrix.mul_apply]; exact integrable_finsetSum _ fun a _ ↦ (hL_ent a j).const_mul _
  have hsum : (fun ω ↦ (R⁻¹ * (bartlettLower ω * (bartlettLower ω)ᵀ) * R⁻¹) i j) =
      fun ω ↦ ∑ a : Fin D, ∑ b : Fin D,
        (R⁻¹ i a * R⁻¹ b j) * (bartlettLower ω * (bartlettLower ω)ᵀ) a b := by
    ext ω; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hint_ab : ∀ a b : Fin D, Integrable (fun ω ↦
      (R⁻¹ i a * R⁻¹ b j) * (bartlettLower ω * (bartlettLower ω)ᵀ) a b) (bartlettLaw D ι₀) :=
    fun a b ↦ (bartlett_L_mul_Lt_integrable_and_integral D hι₀ a b).1.const_mul _
  refine ⟨hRL,
    hsum ▸ integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b, ?_⟩
  rw [hsum, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
  have hterm : ∀ a : Fin D, ∫ ω, ∑ b : Fin D,
      (R⁻¹ i a * R⁻¹ b j) * (bartlettLower ω * (bartlettLower ω)ᵀ) a b ∂(bartlettLaw D ι₀) =
      ∑ b : Fin D, (R⁻¹ i a * R⁻¹ b j) * (if a = b then ι₀ else 0) := fun a ↦ by
    rw [integral_finsetSum _ fun b _ ↦ hint_ab a b]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, (bartlett_L_mul_Lt_integrable_and_integral D hι₀ a b).2]
  simp_rw [hterm, hΨ_inv, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [Finset.sum_ite_eq, Finset.mem_univ]; ring

private lemma bartlett_Sinv_lin_coord (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (v : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    let μB := bartlettLaw D ι₀
    let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
    let Sinv := fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      (CFC.sqrt Ψ)⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * (CFC.sqrt Ψ)⁻¹
    Integrable (fun p ↦ ((Sinv p).toEuclideanLin v).ofLp i) (μB.prod μZ) ∧
      ∫ p, ((Sinv p).toEuclideanLin v).ofLp i ∂(μB.prod μZ) =
        ι₀ * (Ψ⁻¹.toEuclideanLin v).ofLp i := by
  intro μB μZ Sinv; have := isProbabilityMeasure_bartlettLaw D hι₀
  have hrew : (fun p ↦ ((Sinv p).toEuclideanLin v).ofLp i) =
      fun p ↦ ∑ j : Fin D, Sinv p i j * v.ofLp j := funext fun p ↦ by
    rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
  have hij : ∀ j : Fin D, Integrable (fun p ↦ Sinv p i j * v.ofLp j) (μB.prod μZ) ∧
      ∫ p, Sinv p i j * v.ofLp j ∂(μB.prod μZ) = (ι₀ * Ψ⁻¹ i j) * v.ofLp j := fun j ↦ by
    obtain ⟨_, hi, he⟩ := bartlett_Rinv_L_and_Sinv_integrable D hι₀ hΨ i j
    refine ⟨(hi.comp_fst _).mul_const _, ?_⟩
    rw [integral_mul_const, integral_fun_fst
      (fun ω ↦ ((CFC.sqrt Ψ)⁻¹ * (bartlettLower ω * (bartlettLower ω)ᵀ) * (CFC.sqrt Ψ)⁻¹) i j)
      (μ := μB) (ν := μZ), probReal_univ, one_smul, he]
  rw [hrew]; refine ⟨integrable_finsetSum _ fun j _ ↦ (hij j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (hij j).1, toEuclideanLin_apply_ofLp, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hij j).2]; ring

private lemma bartlett_Rinv_L_mul_z_zero (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) (c : ℝ) :
    let μB := bartlettLaw D ι₀
    let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
    ∀ i : Fin D,
      Integrable (fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
          (c • ((CFC.sqrt Ψ)⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i)
          (μB.prod μZ) ∧
        ∫ p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ),
          (c • ((CFC.sqrt Ψ)⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i
          ∂(μB.prod μZ) = 0 := by
  intro μB μZ i; have := isProbabilityMeasure_bartlettLaw D hι₀
  have hrew : (fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
      (c • ((CFC.sqrt Ψ)⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i) =
      fun p ↦ ∑ j : Fin D, (c * ((CFC.sqrt Ψ)⁻¹ * bartlettLower p.1) i j) * p.2 j :=
    funext fun p ↦ by
      change c * (((CFC.sqrt Ψ)⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i
        = _
      rw [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [WithLp.ofLp_toLp]; ring
  have hint_j : ∀ j : Fin D, Integrable (fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) ×
      (Fin D → ℝ) ↦ (c * ((CFC.sqrt Ψ)⁻¹ * bartlettLower p.1) i j) * p.2 j) (μB.prod μZ) :=
    fun j ↦ ((bartlett_Rinv_L_and_Sinv_integrable D hι₀ hΨ i j).1.const_mul _).mul_prod
      (stdNormalPi_coord_moments D j).1
  rw [hrew]; refine ⟨integrable_finsetSum _ fun j _ ↦ hint_j j, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_prod_mul (μ := μB) (ν := μZ) (fun ω ↦ c * ((CFC.sqrt Ψ)⁻¹ * bartlettLower ω) i j)
    (fun z ↦ z j), (stdNormalPi_coord_moments D j).2.1, mul_zero]

/-- Almost-sure matrix algebra identities for the Bartlett pushforward `niwTransform μ₀ κ Ψ`. -/
theorem bartlett_alg_ae (D : ℕ) (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ι₀ : ℝ}
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    let R := CFC.sqrt Ψ
    let μB := bartlettLaw D ι₀
    let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
    ∀ᵐ p ∂(μB.prod μZ),
      (niwTransform μ₀ κ Ψ p).2.PosDef ∧
      (niwTransform μ₀ κ Ψ p).2⁻¹ = R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹ ∧
      (niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1 =
        (R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹).toEuclideanLin μ₀ +
          (√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2) ∧
      (R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹).det =
        (Ψ⁻¹).det * ∏ i : Fin D, p.1.1 i ∧
      (R * ((bartlettLower p.1)ᵀ)⁻¹)ᵀ * (R⁻¹ * bartlettLower p.1) = 1 ∧
      (R * ((bartlettLower p.1)ᵀ)⁻¹)ᵀ *
          (R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹) =
        (R⁻¹ * bartlettLower p.1)ᵀ := by
  intro R μB μZ
  have hR_sym : Rᵀ = R := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ψ)).isHermitian.eq
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp (isUnit_sqrt_of_posDef hΨ)
  have hR_inv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hΨ_inv : Ψ⁻¹ = R⁻¹ * R⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg, Matrix.mul_inv_rev]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_bartlettLaw D ι₀)] with p hp
  set L := bartlettLower p.1
  have hL_det : L.det = ∏ i : Fin D, √(p.1.1 i) := by
    rw [Matrix.det_of_isLowerTriangular L (isLowerTriangular_bartlettLower p.1)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change bartlettLower p.1 i i = √(p.1.1 i)
    rw [bartlettLower_apply, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr (by
    rw [hL_det, Finset.prod_ne_zero_iff]; exact fun i _ ↦ (Real.sqrt_pos.mpr (hp i)).ne')
  have hLt_unit : IsUnit (Lᵀ).det := by rwa [Matrix.det_transpose]
  have hLLt_unit : IsUnit (L * Lᵀ).det := by rw [Matrix.det_mul]; exact hL_unit.mul hLt_unit
  have hLLt_pd : (L * Lᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.mul_conjTranspose_self L (Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det L).mpr hL_unit))
  have hS_pd : (niwTransform μ₀ κ Ψ p).2.PosDef := by
    rw [niwTransform_snd, show R * (L * Lᵀ)⁻¹ * R = R * (L * Lᵀ)⁻¹ * star R by
      change R * (L * Lᵀ)⁻¹ * R = R * (L * Lᵀ)⁻¹ * Rᵀ; rw [hR_sym]]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_sqrt_of_posDef hΨ)).mpr
      hLLt_pd.inv
  have hSinv : (niwTransform μ₀ κ Ψ p).2⁻¹ = R⁻¹ * (L * Lᵀ) * R⁻¹ := by
    rw [niwTransform_snd, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hLLt_unit, ← Matrix.mul_assoc]
  have hmat_m : (R⁻¹ * (L * Lᵀ) * R⁻¹) * (R * (Lᵀ)⁻¹) = R⁻¹ * L := by
    calc (R⁻¹ * (L * Lᵀ) * R⁻¹) * (R * (Lᵀ)⁻¹)
        = (R⁻¹ * (L * Lᵀ)) * (R⁻¹ * R) * (Lᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (L * (Lᵀ * (Lᵀ)⁻¹)) := by
          rw [hR_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * L := by rw [Matrix.mul_nonsing_inv _ hLt_unit, Matrix.mul_one]
  have hSinv_m : (niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1 =
      (R⁻¹ * (L * Lᵀ) * R⁻¹).toEuclideanLin μ₀ +
        (√κ)⁻¹ • (R⁻¹ * L).toEuclideanLin (WithLp.toLp 2 p.2) := by
    rw [niwTransform_fst, map_add, LinearMap.map_smul, toEuclideanLin_mul_apply, hSinv, hmat_m]
  have hS_det : (R⁻¹ * (L * Lᵀ) * R⁻¹).det = (Ψ⁻¹).det * ∏ i : Fin D, p.1.1 i := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show (R⁻¹).det * (L.det * L.det) * (R⁻¹).det = ((R⁻¹).det * (R⁻¹).det) * (L.det * L.det)
        by ring, ← Matrix.det_mul, ← hΨ_inv, hL_det, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hp i).le
  have hcross : (R * (Lᵀ)⁻¹)ᵀ * (R⁻¹ * L) = 1 := by
    rw [Matrix.transpose_mul, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hR_sym,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R⁻¹ L, hR_mul_inv, Matrix.one_mul,
      Matrix.nonsing_inv_mul L hL_unit]
  have hmat_t : (R * (Lᵀ)⁻¹)ᵀ * (R⁻¹ * (L * Lᵀ) * R⁻¹) = (R⁻¹ * L)ᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hR_sym,
      Matrix.mul_assoc, ← Matrix.mul_assoc R (R⁻¹ * (L * Lᵀ)) R⁻¹,
      ← Matrix.mul_assoc R R⁻¹ (L * Lᵀ), hR_mul_inv, Matrix.one_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL_unit, Matrix.one_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hR_sym]
  exact ⟨hS_pd, hSinv, hSinv_m, hS_det, hcross, hmat_t⟩

/-- Integrability and expected natural parameter $\hat{\eta} = (\iota_0 \Psi^{-1} \mu_0,
-\frac{\iota_0}{2}\Psi^{-1})$ under `normalInverseWishartMeasure`. -/
theorem normalInverseWishart_natParam_integrable_and_mean (D : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
        mvnNatParam θ.1 θ.2) (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ) ∧
      expectedNatParamMap (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
          (fun θ ↦ mvnNatParam θ.1 θ.2) =
        WithLp.toLp 2 (ι₀ • Ψ⁻¹.toEuclideanLin μ₀, matToVec ((-2⁻¹ * ι₀) • Ψ⁻¹)) := by
  have := isProbabilityMeasure_bartlettLaw D hι₀
  let μB := bartlettLaw D ι₀
  let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  set R := CFC.sqrt Ψ
  let Sinv := fun p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) ↦
    R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹
  have hf₁_ae : (fun p ↦ (niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1)
      =ᵐ[μB.prod μZ] fun p ↦ (Sinv p).toEuclideanLin μ₀ +
        (√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2) :=
    (bartlett_alg_ae D μ₀ (κ := κ) (ι₀ := ι₀) hΨ).mono fun _ h ↦ h.2.2.1
  have h1_coord : ∀ i : Fin D, Integrable (fun p ↦ ((Sinv p).toEuclideanLin μ₀).ofLp i +
        ((√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i)
        (μB.prod μZ) ∧
      ∫ p, (((Sinv p).toEuclideanLin μ₀).ofLp i +
        ((√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i)
        ∂(μB.prod μZ) = (ι₀ • Ψ⁻¹.toEuclideanLin μ₀).ofLp i := fun i ↦ by
    obtain ⟨hs_int, hs_eq⟩ := bartlett_Sinv_lin_coord D hι₀ hΨ μ₀ i
    obtain ⟨hz_int, hz_eq⟩ := bartlett_Rinv_L_mul_z_zero D hι₀ hΨ (√κ)⁻¹ i
    refine ⟨hs_int.fun_add hz_int, ?_⟩
    rw [integral_add hs_int hz_int, hs_eq, hz_eq, add_zero]; rfl
  have hf₁_sum := integrable_and_integral_euclidean
    (F := fun p ↦ (Sinv p).toEuclideanLin μ₀ +
      (√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2))
    fun i ↦ (h1_coord i).1
  have hf₁_comp : Integrable (fun p ↦ (niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin
        (niwTransform μ₀ κ Ψ p).1) (μB.prod μZ) ∧
      ∫ p, (niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1 ∂(μB.prod μZ) =
        ι₀ • Ψ⁻¹.toEuclideanLin μ₀ := by
    refine ⟨hf₁_sum.1.congr hf₁_ae.symm, ?_⟩
    rw [integral_congr_ae hf₁_ae, hf₁_sum.2]; ext i; exact (h1_coord i).2
  have hf₂_ae : (fun p ↦ matToVec ((-2⁻¹ : ℝ) • (niwTransform μ₀ κ Ψ p).2⁻¹)) =ᵐ[μB.prod μZ]
      fun p ↦ matToVec ((-2⁻¹ : ℝ) • Sinv p) :=
    (bartlett_alg_ae D μ₀ (κ := κ) (ι₀ := ι₀) hΨ).mono fun p h ↦ by dsimp only [Sinv]; rw [h.2.1]
  have hf₂_sum := integrable_and_integral_euclidean
    (F := fun p ↦ matToVec ((-2⁻¹ : ℝ) • Sinv p))
    fun q ↦ by
      have hrew : (fun p ↦ (matToVec ((-2⁻¹ : ℝ) • Sinv p)).ofLp q) =
          fun p ↦ (-2⁻¹ : ℝ) * Sinv p q.1 q.2 := by
        ext p; simp [matToVec_apply]
      rw [hrew]
      exact (((bartlett_Rinv_L_and_Sinv_integrable D hι₀ hΨ q.1 q.2).2.1).comp_fst
        (ν := μZ)).const_mul _
  have hf₂_comp : Integrable (fun p ↦ matToVec ((-2⁻¹ : ℝ) • (niwTransform μ₀ κ Ψ p).2⁻¹))
        (μB.prod μZ) ∧
      ∫ p, matToVec ((-2⁻¹ : ℝ) • (niwTransform μ₀ κ Ψ p).2⁻¹) ∂(μB.prod μZ) =
        matToVec ((-2⁻¹ * ι₀) • Ψ⁻¹) := by
    refine ⟨hf₂_sum.1.congr hf₂_ae.symm, ?_⟩
    rw [integral_congr_ae hf₂_ae, hf₂_sum.2]; ext ⟨i, j⟩
    rw [WithLp.ofLp_toLp]; simp_rw [matToVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_fun_fst
      (fun ω ↦ ((CFC.sqrt Ψ)⁻¹ * (bartlettLower ω * (bartlettLower ω)ᵀ) * (CFC.sqrt Ψ)⁻¹) i j)
      (μ := μB) (ν := μZ), probReal_univ, one_smul,
      (bartlett_Rinv_L_and_Sinv_integrable D hι₀ hΨ i j).2.2]; ring
  let hclm := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin D))
    (EuclideanSpace ℝ (Fin D × Fin D))
  have hid : (fun p ↦ mvnNatParam (niwTransform μ₀ κ Ψ p).1 (niwTransform μ₀ κ Ψ p).2) =
      fun p ↦ hclm.symm ((niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1,
        matToVec ((-2⁻¹ : ℝ) • (niwTransform μ₀ κ Ψ p).2⁻¹)) :=
    funext fun _ ↦ mvnNatParam_def _ _
  refine ⟨by
      rw [normalInverseWishartMeasure_def]
      refine (integrable_map_measure (measurable_mvnNatParam D).aestronglyMeasurable
        (measurable_niwTransform μ₀ κ Ψ).aemeasurable).mpr ?_
      change Integrable (fun p ↦ mvnNatParam (niwTransform μ₀ κ Ψ p).1 (niwTransform μ₀ κ Ψ p).2)
        (μB.prod μZ)
      rw [hid]
      exact hclm.symm.toContinuousLinearMap.integrable_comp (hf₁_comp.1.prodMk hf₂_comp.1), ?_⟩
  rw [expectedNatParamMap_def, normalInverseWishartMeasure_def,
    integral_map (measurable_niwTransform μ₀ κ Ψ).aemeasurable
      (measurable_mvnNatParam D).aestronglyMeasurable, hid,
    show ∫ p, hclm.symm ((niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1,
      matToVec ((-2⁻¹ : ℝ) • (niwTransform μ₀ κ Ψ p).2⁻¹)) ∂(μB.prod μZ) =
      hclm.symm (∫ p, ((niwTransform μ₀ κ Ψ p).2⁻¹.toEuclideanLin (niwTransform μ₀ κ Ψ p).1,
        matToVec ((-2⁻¹ : ℝ) • (niwTransform μ₀ κ Ψ p).2⁻¹)) ∂(μB.prod μZ)) from
      hclm.symm.toContinuousLinearMap.integral_comp_comm (hf₁_comp.1.prodMk hf₂_comp.1),
    integral_pair hf₁_comp.1 hf₂_comp.1, hf₁_comp.2, hf₂_comp.2]; rfl

/-- Integrability and exact excess log-partition gap
$G(\tau, \nu) = \frac{D}{2}\ln\frac{\iota_0}{2} - \frac{1}{2}\psi_D(\frac{\iota_0}{2}) +
\frac{D}{2\kappa}$ under `normalInverseWishartMeasure`. -/
theorem normalInverseWishart_logPartition_integrable_and_gap {D : ℕ} (hD : 1 ≤ D)
    (μ₀ : EuclideanSpace ℝ (Fin D)) {κ ι₀ : ℝ} (hκ : 0 < κ) (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
        mvnSymmLogPartition (mvnNatParam θ.1 θ.2)) (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ) ∧
      expectedLogPartitionGapMap (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ)
          (fun θ ↦ mvnNatParam θ.1 θ.2) mvnSymmLogPartition =
        ((D : ℝ) / 2) * Real.log (ι₀ / 2) - 2⁻¹ * multivariateDigamma D (ι₀ / 2) +
          (D : ℝ) / (2 * κ) := by
  have := isProbabilityMeasure_bartlettLaw D hι₀; have := isProb_gamma_diag hι₀
  let μB := bartlettLaw D ι₀
  let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  set R := CFC.sqrt Ψ
  have hmeas_symmA : Measurable (fun θ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ ↦
      mvnSymmLogPartition (mvnNatParam θ.1 θ.2)) :=
    (measurable_mvnSymmLogPartition D).comp (measurable_mvnNatParam D)
  have hD_pos : 0 < ι₀ := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  let g₁ : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) → ℝ := fun _ ↦
    -2⁻¹ * Real.log (Ψ⁻¹).det
  let g₂ : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) → ℝ := fun p ↦
    -2⁻¹ * ∑ i : Fin D, Real.log (p.1.1 i)
  let g₃ : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) → ℝ := fun p ↦
    2⁻¹ * ⟪μ₀, (R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹).toEuclideanLin μ₀⟫
  let g₄ : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) → ℝ := fun p ↦
    (√κ)⁻¹ * ⟪μ₀, (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)⟫
  let g₅ : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ) → ℝ := fun p ↦
    (2 * κ)⁻¹ * ∑ j : Fin D, (p.2 j) ^ 2
  have hae_A : (fun p ↦ mvnSymmLogPartition (mvnNatParam (niwTransform μ₀ κ Ψ p).1
      (niwTransform μ₀ κ Ψ p).2)) =ᵐ[μB.prod μZ]
      fun p ↦ (((g₁ p + g₂ p) + g₃ p) + g₄ p) + g₅ p := by
    filter_upwards [bartlett_alg_ae D μ₀ (κ := κ) (ι₀ := ι₀) hΨ,
      Measure.quasiMeasurePreserving_fst.ae (ae_pos_bartlettLaw D ι₀)] with p halg hp
    rcases halg with ⟨hS_pd, hSinv, hSinv_m, hS_det, hcross_mat, hmat_t⟩
    set L := bartlettLower p.1; set m := (niwTransform μ₀ κ Ψ p).1
    set S := (niwTransform μ₀ κ Ψ p).2
    have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
    have hlog_det :
        Real.log (S⁻¹).det = Real.log (Ψ⁻¹).det + ∑ i : Fin D, Real.log (p.1.1 i) := by
      rw [hSinv, hS_det, Real.log_mul hΨ.inv.det_pos.ne'
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i).ne')]
      congr 1; exact Real.log_prod fun i _ ↦ (hp i).ne'
    have hinv_half : ((-2⁻¹ : ℝ) • S⁻¹)⁻¹ = (-2 : ℝ) • S := by
      have h1 : ((-2⁻¹ : ℝ) • S⁻¹)⁻¹ = (-2⁻¹ : ℝ)⁻¹ • (S⁻¹)⁻¹ := by
        simpa [Units.smul_def] using Matrix.inv_smul' S⁻¹ (Units.mk0 (-2⁻¹ : ℝ) (by norm_num))
          hS_pd.inv.det_pos.ne'.isUnit
      rw [h1, Matrix.nonsing_inv_nonsing_inv S hS_unit]; congr 1; norm_num
    have hquad_S :
        ⟪S⁻¹.toEuclideanLin m, ((-2⁻¹ : ℝ) • S⁻¹)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin m)⟫ =
          -2 * ⟪m, S⁻¹.toEuclideanLin m⟫ := by
      rw [hinv_half, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply,
        Matrix.mul_nonsing_inv S hS_unit, toEuclideanLin_one_apply, inner_smul_right,
        real_inner_comm]
    have hsym_cross : ⟪(R * (Lᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2), S⁻¹.toEuclideanLin μ₀⟫ =
        ⟪μ₀, (R⁻¹ * L).toEuclideanLin (WithLp.toLp 2 p.2)⟫ := by
      rw [hSinv, real_inner_comm, inner_toEuclideanLin_left_eq_transpose,
        toEuclideanLin_mul_apply, hmat_t, ← inner_toEuclideanLin_left_eq_transpose]
    have hcross_eq : ⟪(R * (Lᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2),
        (R⁻¹ * L).toEuclideanLin (WithLp.toLp 2 p.2)⟫ = ∑ j : Fin D, (p.2 j) ^ 2 := by
      rw [real_inner_comm, inner_toEuclideanLin_left_eq_transpose, toEuclideanLin_mul_apply,
        hcross_mat, toEuclideanLin_one_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, sq]
    have hquad_split : ⟪m, S⁻¹.toEuclideanLin m⟫ =
        ⟪μ₀, (R⁻¹ * (L * Lᵀ) * R⁻¹).toEuclideanLin μ₀⟫ +
          2 * (√κ)⁻¹ * ⟪μ₀, (R⁻¹ * L).toEuclideanLin (WithLp.toLp 2 p.2)⟫ +
          κ⁻¹ * ∑ j : Fin D, (p.2 j) ^ 2 := by
      have hm_eq : m = μ₀ + (√κ)⁻¹ • (R * (Lᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2) :=
        niwTransform_fst _ _ _ _
      have h1 : ⟪m, S⁻¹.toEuclideanLin m⟫ =
          ⟪μ₀, (R⁻¹ * (L * Lᵀ) * R⁻¹).toEuclideanLin μ₀⟫ +
            (√κ)⁻¹ * ⟪μ₀, (R⁻¹ * L).toEuclideanLin (WithLp.toLp 2 p.2)⟫ +
            ((√κ)⁻¹ * ⟪(R * (Lᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2), S⁻¹.toEuclideanLin μ₀⟫ +
              (√κ)⁻¹ * ((√κ)⁻¹ * ⟪(R * (Lᵀ)⁻¹).toEuclideanLin (WithLp.toLp 2 p.2),
                (R⁻¹ * L).toEuclideanLin (WithLp.toLp 2 p.2)⟫)) := by
        rw [hSinv_m, hm_eq, inner_add_left, inner_add_right, inner_add_right]
        simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; rw [hSinv]
      rw [h1, hsym_cross, hcross_eq, ← mul_assoc (√κ)⁻¹ (√κ)⁻¹, ← mul_inv,
        Real.mul_self_sqrt hκ.le]; ring
    rw [mvnSymmLogPartition_mvnNatParam m hS_pd, mvnLogPartition_def,
      show (-2 : ℝ) • ((-2⁻¹ : ℝ) • S⁻¹) = S⁻¹ by rw [smul_smul]; norm_num,
      hlog_det, hquad_S, hquad_split]; dsimp only [g₁, g₂, g₃, g₄, g₅]; ring
  have hg₁_int : Integrable g₁ (μB.prod μZ) := integrable_const _
  have hg₂_comp : Integrable g₂ (μB.prod μZ) ∧
      ∫ p, g₂ p ∂(μB.prod μZ) =
        -2⁻¹ * (multivariateDigamma D (ι₀ / 2) + (D : ℝ) * Real.log 2) := by
    have hi_int : ∀ i : Fin D, Integrable (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
        Real.log (ω.1 i)) μB ∧
        ∫ ω, Real.log (ω.1 i) ∂μB = Real.digamma ((ι₀ - (i.1 : ℝ)) / 2) + Real.log 2 := fun i ↦ by
      have hi_pos : 0 < (ι₀ - (i.1 : ℝ)) / 2 := by
        have : (i.1 : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast i.2
        linarith
      refine ⟨(integrable_comp_eval (integrable_log_gammaMeasure hi_pos
        (by norm_num : (0 : ℝ) < 2⁻¹))).comp_fst _, ?_⟩
      change ∫ ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ), (fun d : Fin D → ℝ ↦ Real.log (d i)) ω.1
        ∂(bartlettLaw D ι₀) = _
      rw [bartlettLaw_def, integral_fun_fst (fun d : Fin D → ℝ ↦ Real.log (d i)), probReal_univ,
        one_smul, integral_comp_eval
          (μ := fun j : Fin D ↦ gammaMeasure ((ι₀ - (j.1 : ℝ)) / 2) 2⁻¹)
          (f := Real.log) measurable_log.aestronglyMeasurable,
        integral_log_gammaMeasure hi_pos (by norm_num), Real.log_inv]; ring
    refine ⟨(integrable_finsetSum _ fun i _ ↦ (hi_int i).1.comp_fst _).const_mul _, ?_⟩
    change ∫ p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ),
        (-2⁻¹ : ℝ) * ∑ i : Fin D, Real.log (p.1.1 i) ∂(μB.prod μZ) = _
    rw [integral_const_mul]
    change -2⁻¹ * ∫ p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ),
        (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦ ∑ i : Fin D, Real.log (ω.1 i)) p.1
        ∂(μB.prod μZ) = _
    rw [integral_fun_fst (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
        ∑ i : Fin D, Real.log (ω.1 i)) (μ := μB) (ν := μZ), probReal_univ, one_smul,
      integral_finsetSum _ fun i _ ↦ (hi_int i).1]
    simp_rw [fun i ↦ (hi_int i).2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, multivariateDigamma_def]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  have hg₃_comp : Integrable g₃ (μB.prod μZ) ∧
      ∫ p, g₃ p ∂(μB.prod μZ) = 2⁻¹ * ι₀ * ⟪μ₀, Ψ⁻¹.toEuclideanLin μ₀⟫ := by
    have hrew : g₃ = fun p ↦ 2⁻¹ * ∑ i : Fin D, μ₀.ofLp i *
        ((R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹).toEuclideanLin μ₀).ofLp i := by
      ext p; dsimp only [g₃]; rw [PiLp.inner_apply]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hint_i : ∀ i : Fin D, Integrable (fun p ↦ μ₀.ofLp i *
        ((R⁻¹ * (bartlettLower p.1 * (bartlettLower p.1)ᵀ) * R⁻¹).toEuclideanLin μ₀).ofLp i)
        (μB.prod μZ) := fun i ↦ (bartlett_Sinv_lin_coord D hι₀ hΨ μ₀ i).1.const_mul _
    rw [hrew]; refine ⟨(integrable_finsetSum _ fun i _ ↦ hint_i i).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i, PiLp.inner_apply,
      mul_assoc (2⁻¹ : ℝ)]
    simp_rw [Finset.mul_sum]
    have hcoord := fun j ↦ (bartlett_Sinv_lin_coord D hι₀ hΨ μ₀ j).2
    dsimp only at hcoord
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [R]
    rw [integral_const_mul, hcoord i, RCLike.inner_apply, conj_trivial]; ring
  have hg₄_comp : Integrable g₄ (μB.prod μZ) ∧ ∫ p, g₄ p ∂(μB.prod μZ) = 0 := by
    have hrew : g₄ = fun p ↦ ∑ i : Fin D, μ₀.ofLp i *
        ((√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i := by
      ext p; dsimp only [g₄]; rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]; ring
    have hint_i : ∀ i : Fin D, Integrable (fun p ↦ μ₀.ofLp i *
        ((√κ)⁻¹ • (R⁻¹ * bartlettLower p.1).toEuclideanLin (WithLp.toLp 2 p.2)).ofLp i)
        (μB.prod μZ) := fun i ↦ (bartlett_Rinv_L_mul_z_zero D hι₀ hΨ (√κ)⁻¹ i).1.const_mul _
    rw [hrew]; refine ⟨integrable_finsetSum _ fun i _ ↦ hint_i i, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, (bartlett_Rinv_L_mul_z_zero D hι₀ hΨ (√κ)⁻¹ i).2, mul_zero]
  have hg₅_comp : Integrable g₅ (μB.prod μZ) ∧ ∫ p, g₅ p ∂(μB.prod μZ) = (D : ℝ) / (2 * κ) := by
    refine ⟨((integrable_finsetSum _ fun j _ ↦
      (stdNormalPi_coord_moments D j).2.2.1).const_mul _).comp_snd _, ?_⟩
    change ∫ p : ((Fin D → ℝ) × (Fin D → Fin D → ℝ)) × (Fin D → ℝ),
        (fun z : Fin D → ℝ ↦ (2 * κ)⁻¹ * ∑ j : Fin D, (z j) ^ 2) p.2 ∂(μB.prod μZ) = _
    rw [integral_fun_snd (fun z : Fin D → ℝ ↦ (2 * κ)⁻¹ * ∑ j : Fin D, (z j) ^ 2)
        (μ := μB) (ν := μZ), probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (stdNormalPi_coord_moments D j).2.2.1]
    simp_rw [fun j ↦ (stdNormalPi_coord_moments D j).2.2.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hprod_int : Integrable (fun p ↦ mvnSymmLogPartition (mvnNatParam (niwTransform μ₀ κ Ψ p).1
      (niwTransform μ₀ κ Ψ p).2)) (μB.prod μZ) :=
    ((((hg₁_int.fun_add hg₂_comp.1).fun_add hg₃_comp.1).fun_add hg₄_comp.1).fun_add
      hg₅_comp.1).congr hae_A.symm
  refine ⟨by rw [normalInverseWishartMeasure_def]
             exact (integrable_map_measure hmeas_symmA.aestronglyMeasurable
               (measurable_niwTransform μ₀ κ Ψ).aemeasurable).mpr hprod_int, ?_⟩
  rw [expectedLogPartitionGapMap_def, (normalInverseWishart_natParam_integrable_and_mean D μ₀ κ
      hι₀ hΨ).2, normalInverseWishartMeasure_def,
    integral_map (measurable_niwTransform μ₀ κ Ψ).aemeasurable hmeas_symmA.aestronglyMeasurable,
    integral_congr_ae hae_A,
    integral_add (((hg₁_int.fun_add hg₂_comp.1).fun_add hg₃_comp.1).fun_add hg₄_comp.1)
      hg₅_comp.1,
    integral_add ((hg₁_int.fun_add hg₂_comp.1).fun_add hg₃_comp.1) hg₄_comp.1,
    integral_add (hg₁_int.fun_add hg₂_comp.1) hg₃_comp.1,
    integral_add hg₁_int hg₂_comp.1]
  have hi1 : ∫ p, g₁ p ∂(μB.prod μZ) = -2⁻¹ * Real.log (Ψ⁻¹).det := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hAhat : mvnSymmLogPartition (WithLp.toLp 2
      (ι₀ • Ψ⁻¹.toEuclideanLin μ₀, matToVec ((-2⁻¹ * ι₀) • Ψ⁻¹))) =
      -((D : ℝ) / 2) * Real.log ι₀ - 2⁻¹ * Real.log (Ψ⁻¹).det +
        2⁻¹ * ι₀ * ⟪μ₀, Ψ⁻¹.toEuclideanLin μ₀⟫ := by
    rw [mvnSymmLogPartition_apply, WithLp.ofLp_toLp, vecToMat_matToVec,
      symmPart_of_isSymm (hΨ.inv.isHermitian.isSymm.smul (-2⁻¹ * ι₀))]
    exact mvnLogPartition_negHalf_smul_inv (Fintype.card_fin D) hD_pos μ₀ hΨ
  rw [hi1, hg₂_comp.2, hg₃_comp.2, hg₄_comp.2, hg₅_comp.2, hAhat,
    Real.log_div hD_pos.ne' two_ne_zero]; ring

end BartlettMomentsAndMeasurability

section MarginalInverseWishart

private noncomputable def bartlettToCoords (D : ℕ) (ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ)) :
    lowerTriangle D → ℝ :=
  fun ij ↦ if ij.1.1 = ij.1.2 then √(ω.1 ij.1.1) else ω.2 ij.1.1 ij.1.2

private lemma measurable_bartlettToCoords (D : ℕ) : Measurable (bartlettToCoords D) := by
  refine Measurable.of_eval fun ij ↦ ?_
  dsimp only [bartlettToCoords]; split_ifs <;> fun_prop

private lemma lowerTriangleMatrix_bartlettToCoords {D : ℕ}
    (ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ)) :
    lowerTriangleMatrix D (bartlettToCoords D ω) = bartlettLower ω := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [lowerTriangleMatrix_apply_of_lt _ hij, bartlettLower_apply]
    simp [not_lt.mpr hij.le, hij.ne]
  · subst hij
    rw [lowerTriangleMatrix_apply_of_le _ le_rfl, bartlettLower_apply]
    simp [bartlettToCoords]
  · rw [lowerTriangleMatrix_apply_of_le _ hij.le, bartlettLower_apply]
    simp [bartlettToCoords, hij, hij.ne']

private lemma map_sqrt_gammaMeasure_eq_bartlettDiag {D : ℕ} {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    (i : Fin D) :
    (gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹).map Real.sqrt =
      bartlettCoordinateMeasure (p := D) ι₀ ⟨(i, i), le_rfl⟩ := by
  have hk : 0 < ι₀ - (i.1 : ℝ) := by
    have : (i.1 : ℝ) + 1 ≤ D := by exact_mod_cast i.2
    linarith
  rw [bartlettCoordinateMeasure_of_eq ι₀ rfl, ← TauCeti.Probability.map_sqrt_chiSquaredMeasure hk,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk, one_div]

private lemma map_bartlettToCoords_bartlettLaw (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀) :
    (bartlettLaw D ι₀).map (bartlettToCoords D) =
      Measure.pi (bartlettCoordinateMeasure (p := D) ι₀) := by
  have := isProb_gamma_diag hι₀
  have := fun ij ↦ isProbabilityMeasure_bartlettCoordinateMeasure (p := D) hι₀ ij
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_bartlettToCoords D) (MeasurableSet.univ_pi hs)]
  let A : Set (Fin D → ℝ) := Set.pi Set.univ fun i ↦ Real.sqrt ⁻¹' s ⟨(i, i), le_rfl⟩
  let B : Set (Fin D → Fin D → ℝ) := Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦
    if hji : j < i then s ⟨(i, j), hji.le⟩ else Set.univ
  have hpre : bartlettToCoords D ⁻¹' Set.pi Set.univ s = A ×ˢ B := by
    ext ω; constructor
    · intro hω; refine ⟨fun i _ ↦ ?_, fun i _ j _ ↦ ?_⟩
      · simpa [bartlettToCoords] using hω ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
      · change ω.2 i j ∈ if hji : j < i then s ⟨(i, j), hji.le⟩ else Set.univ
        split_ifs with hji
        · have hmem := hω ⟨(i, j), hji.le⟩ (Set.mem_univ _)
          simpa [bartlettToCoords, hji.ne'] using hmem
        · exact Set.mem_univ _
    · rintro ⟨hA, hB⟩ ⟨⟨i, j⟩, hij⟩ _; dsimp only [Set.mem_preimage, bartlettToCoords]
      dsimp only at hij
      rcases eq_or_lt_of_le hij with heq | hji
      · subst heq; simpa using hA _ (Set.mem_univ _)
      · simpa [hji.ne', hji] using hB i (Set.mem_univ _) j (Set.mem_univ _)
  have hA_meas : MeasurableSet A :=
    MeasurableSet.univ_pi fun i ↦ (hs ⟨(i, i), le_rfl⟩).preimage Real.continuous_sqrt.measurable
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun i ↦ MeasurableSet.univ_pi fun j ↦
    by split_ifs with hji
       · exact hs ⟨(i, j), hji.le⟩
       · exact MeasurableSet.univ
  rw [hpre, bartlettLaw_def, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hA_val : ∏ i : Fin D, gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹
        (Real.sqrt ⁻¹' s ⟨(i, i), le_rfl⟩) =
      ∏ ij ∈ Finset.univ.filter (fun ij : lowerTriangle D ↦ ij.1.1 = ij.1.2),
        bartlettCoordinateMeasure (p := D) ι₀ ij (s ij) := by
    calc ∏ i : Fin D, gammaMeasure ((ι₀ - (i.1 : ℝ)) / 2) 2⁻¹
            (Real.sqrt ⁻¹' s ⟨(i, i), le_rfl⟩)
        = ∏ i : Fin D, bartlettCoordinateMeasure (p := D) ι₀ ⟨(i, i), le_rfl⟩
            (s ⟨(i, i), le_rfl⟩) := Finset.prod_congr rfl fun i _ ↦ by
          rw [← map_sqrt_gammaMeasure_eq_bartlettDiag hι₀ i,
            Measure.map_apply Real.continuous_sqrt.measurable (hs ⟨(i, i), le_rfl⟩)]
      _ = ∏ ij ∈ Finset.univ.filter (fun ij : lowerTriangle D ↦ ij.1.1 = ij.1.2),
            bartlettCoordinateMeasure (p := D) ι₀ ij (s ij) := by
          refine Finset.prod_bij (fun i _ ↦ ⟨(i, i), le_rfl⟩) ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i₁ _ i₂ _ h; exact congrArg (fun ij : lowerTriangle D ↦ ij.1.1) h
          · intro ij hij; rcases ij with ⟨⟨i, j⟩, hle⟩
            have heq : i = j := (Finset.mem_filter.mp hij).2
            subst heq; exact ⟨i, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
  have hB_val : ∏ i : Fin D, (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) (Set.pi Set.univ fun j ↦
        if hji : j < i then s ⟨(i, j), hji.le⟩ else Set.univ) =
      ∏ ij ∈ Finset.univ.filter (fun ij : lowerTriangle D ↦ ij.1.1 ≠ ij.1.2),
        bartlettCoordinateMeasure (p := D) ι₀ ij (s ij) := by
    have hinner : ∀ i : Fin D,
        (Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) (Set.pi Set.univ fun j ↦
          if hji : j < i then s ⟨(i, j), hji.le⟩ else Set.univ) =
        ∏ j : Fin D, if hji : j < i then
          bartlettCoordinateMeasure (p := D) ι₀ ⟨(i, j), hji.le⟩ (s ⟨(i, j), hji.le⟩) else 1 :=
      fun i ↦ by
        rw [Measure.pi_pi]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs with hji
        · rw [bartlettCoordinateMeasure_of_ne ι₀ hji.ne']
        · exact measure_univ
    simp_rw [hinner]
    have hprod_eq :
        (∏ x : Fin D, ∏ j : Fin D,
          if hji : j < x then
            bartlettCoordinateMeasure (p := D) ι₀ ⟨(x, j), hji.le⟩ (s ⟨(x, j), hji.le⟩)
          else 1) =
        ∏ p : Fin D × Fin D,
          if hji : p.2 < p.1 then
            bartlettCoordinateMeasure (p := D) ι₀ ⟨p, hji.le⟩ (s ⟨p, hji.le⟩)
          else 1 :=
      (Fintype.prod_prod_type (fun p : Fin D × Fin D ↦
        if hji : p.2 < p.1 then
          bartlettCoordinateMeasure (p := D) ι₀ ⟨p, hji.le⟩ (s ⟨p, hji.le⟩) else 1)).symm
    rw [hprod_eq]
    have hfilt : ∏ p : Fin D × Fin D, (if hji : p.2 < p.1 then
          bartlettCoordinateMeasure (p := D) ι₀ ⟨p, hji.le⟩ (s ⟨p, hji.le⟩) else 1) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin D × Fin D ↦ p.2 < p.1),
          (if hji : p.2 < p.1 then
            bartlettCoordinateMeasure (p := D) ι₀ ⟨p, hji.le⟩ (s ⟨p, hji.le⟩) else 1) := by
      refine (Finset.prod_filter_of_ne fun p _ hp ↦ ?_).symm
      by_contra h; simp [h] at hp
    rw [hfilt]
    refine Finset.prod_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2.le⟩) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.ne'⟩
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro ij hij; refine ⟨ij.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
      exact lt_of_le_of_ne ij.2 (Finset.mem_filter.mp hij).2.symm
    · intro p hp; split_ifs with h
      · rfl
      · exact False.elim (h (Finset.mem_filter.mp hp).2)
  rw [hA_val, hB_val, Finset.prod_filter_mul_prod_filter_not]

/-- Pushing forward `bartlettLaw D ι₀` by the symmetric Bartlett Gram matrix `L * Lᵀ`
equals `nonsingularWishartMeasure ι₀ 1`. -/
theorem map_bartlettLowerGram_bartlettLaw (D : ℕ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀) :
    (bartlettLaw D ι₀).map (fun ω ↦
        (⟨bartlettLower ω * (bartlettLower ω)ᵀ,
          Matrix.isHermitian_iff_isSelfAdjoint.mp (by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.isHermitian_mul_conjTranspose_self (bartlettLower ω))⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ))) =
      nonsingularWishartMeasure ι₀ (1 : Matrix (Fin D) (Fin D) ℝ) := by
  have := isProbabilityMeasure_bartlettLaw D hι₀
  have hm_coords : Measurable (bartlettToCoords D) := measurable_bartlettToCoords D
  have hm_gram : Measurable (lowerTriangleGram D) := TauCeti.measurable_lowerTriangleGram D
  have heq : (fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
        (⟨bartlettLower ω * (bartlettLower ω)ᵀ,
          Matrix.isHermitian_iff_isSelfAdjoint.mp (by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
              Matrix.isHermitian_mul_conjTranspose_self (bartlettLower ω))⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ))) =
      lowerTriangleGram D ∘ bartlettToCoords D := by
    ext ω i j; simp [TauCeti.coe_lowerTriangleGram, lowerTriangleMatrix_bartlettToCoords]
  rw [heq, ← Measure.map_map hm_gram hm_coords, map_bartlettToCoords_bartlettLaw D hι₀,
    ← TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hι₀]

/-- **Marginal Inverse-Wishart law of the NIW posterior**: projecting `normalInverseWishartMeasure`
onto the covariance matrix $\Sigma$ yields the `TauCeti.Probability.inverseWishartMeasure` on the
self-adjoint matrix subspace pushed forward to `Matrix (Fin D) (Fin D) ℝ`. -/
theorem map_snd_normalInverseWishartMeasure_eq_map_inverseWishartMeasure
    {D : ℕ} (μ₀ : EuclideanSpace ℝ (Fin D)) (κ : ℝ) {ι₀ : ℝ} (hι₀ : (D : ℝ) - 1 < ι₀)
    {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : Ψ.PosDef) :
    (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ).map Prod.snd =
      (inverseWishartMeasure ι₀ Ψ).map (Subtype.val :
        selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) → Matrix (Fin D) (Fin D) ℝ) := by
  let μB := bartlettLaw D ι₀
  let μZ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  have := isProbabilityMeasure_bartlettLaw D hι₀
  set R := CFC.sqrt Ψ
  let S_map : (Fin D → ℝ) × (Fin D → Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ := fun ω ↦
    R * (bartlettLower ω * (bartlettLower ω)ᵀ)⁻¹ * R
  have hS_meas : Measurable S_map := by
    have hL := measurable_bartlettLower D
    have htr : Measurable fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦ (bartlettLower ω)ᵀ := by
      rw [Matrix.measurable_iff]; intro i j; exact hL.eval_matrix
    have hinv : Measurable fun ω : (Fin D → ℝ) × (Fin D → Fin D → ℝ) ↦
        (bartlettLower ω * (bartlettLower ω)ᵀ)⁻¹ :=
      measurable_inv.comp (measurable_matMul hL htr)
    exact measurable_matMul (measurable_matMul measurable_const hinv) measurable_const
  have h1 : (normalInverseWishartMeasure D μ₀ κ ι₀ Ψ).map Prod.snd = μB.map S_map := by
    rw [normalInverseWishartMeasure_def, Measure.map_map measurable_snd
      (measurable_niwTransform μ₀ κ Ψ)]
    have hcomp : (Prod.snd ∘ niwTransform μ₀ κ Ψ) = S_map ∘ Prod.fst :=
      funext fun p ↦ niwTransform_snd μ₀ κ Ψ p
    rw [hcomp, ← Measure.map_map hS_meas measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hR_sym : Rᵀ = R := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ψ)).isHermitian.eq
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp (isUnit_sqrt_of_posDef hΨ)
  have hRinv_det : (R⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (isUnit_iff_ne_zero.mp hR_unit)
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hR_sym]
  have hΨ_inv : Ψ⁻¹ = R⁻¹ * R⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg, Matrix.mul_inv_rev]
  have hcong_meas : Measurable (Matrix.symmetricCongruenceLinearMap R⁻¹ :
      selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) →
        selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ)) := by
    refine Measurable.subtype_mk ?_
    have hcoe : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
          (Matrix.symmetricCongruenceLinearMap R⁻¹ A : Matrix (Fin D) (Fin D) ℝ)) =
        fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
          R⁻¹ * (A : Matrix (Fin D) (Fin D) ℝ) * (R⁻¹)ᵀ :=
      funext fun A ↦ Matrix.coe_symmetricCongruenceLinearMap_apply R⁻¹ A
    change Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) ↦
      (Matrix.symmetricCongruenceLinearMap R⁻¹ A : Matrix (Fin D) (Fin D) ℝ)
    rw [hcoe]
    exact measurable_matMul (measurable_matMul measurable_const continuous_subtype_val.measurable)
      measurable_const
  have hm_coords : Measurable (bartlettToCoords D) := measurable_bartlettToCoords D
  have hm_gram : Measurable (lowerTriangleGram D) := TauCeti.measurable_lowerTriangleGram D
  have hm_cong : Measurable (⇑(Matrix.symmetricCongruenceLinearMap R⁻¹)) := hcong_meas
  have hm_inv : Measurable (symmetricInv (p := D)) := TauCeti.measurable_symmetricInv
  have hm_val : Measurable (Subtype.val :
      selfAdjoint.submodule ℝ (Matrix (Fin D) (Fin D) ℝ) → Matrix (Fin D) (Fin D) ℝ) :=
    continuous_subtype_val.measurable
  have hae : S_map =ᵐ[μB]
      (Subtype.val ∘ symmetricInv ∘ ⇑(Matrix.symmetricCongruenceLinearMap R⁻¹) ∘
        lowerTriangleGram D ∘ bartlettToCoords D) := by
    filter_upwards [ae_pos_bartlettLaw D ι₀] with ω hω
    set L := bartlettLower ω
    have hL_det : L.det ≠ 0 :=
      (Matrix.IsLowerTriangular.det_ne_zero_iff (isLowerTriangular_bartlettLower ω)).mpr
        fun i ↦ by simp [(Real.sqrt_pos.mpr (hω i)).ne']
    have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det
    have hLLt_unit : IsUnit (L * Lᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact hL_unit.mul hL_unit
    dsimp only [Function.comp_def, S_map]
    rw [TauCeti.coe_symmetricInv, Matrix.coe_symmetricCongruenceLinearMap_apply,
      TauCeti.coe_lowerTriangleGram, lowerTriangleMatrix_bartlettToCoords, hRinv_sym]
    conv_rhs =>
      rw [Matrix.mul_inv_rev (R⁻¹ * (L * Lᵀ)) R⁻¹, Matrix.mul_inv_rev R⁻¹ (L * Lᵀ),
        Matrix.nonsing_inv_nonsing_inv R hR_unit, ← Matrix.mul_assoc]
  have hpush :
      μB.map (Subtype.val ∘ symmetricInv ∘ ⇑(Matrix.symmetricCongruenceLinearMap R⁻¹) ∘
        lowerTriangleGram D ∘ bartlettToCoords D) =
      ((((μB.map (bartlettToCoords D)).map (lowerTriangleGram D)).map
        (Matrix.symmetricCongruenceLinearMap R⁻¹)).map symmetricInv).map Subtype.val := by
    rw [← Measure.map_map hm_val (hm_inv.comp (hm_cong.comp (hm_gram.comp hm_coords))),
      ← Measure.map_map hm_inv (hm_cong.comp (hm_gram.comp hm_coords)),
      ← Measure.map_map hm_cong (hm_gram.comp hm_coords),
      ← Measure.map_map hm_gram hm_coords]
  rw [h1, Measure.map_congr hae, hpush, map_bartlettToCoords_bartlettLaw D hι₀,
    ← TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hι₀,
    TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
      ι₀ 1 hRinv_det,
    Matrix.mul_one, hRinv_sym, ← hΨ_inv,
    ← show (Ψ⁻¹)⁻¹ = Ψ from Matrix.nonsing_inv_nonsing_inv Ψ
      (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne'),
    ← TauCeti.Probability.inverseWishartMeasure_def]

end MarginalInverseWishart

end Papers.arxiv_2411_16829

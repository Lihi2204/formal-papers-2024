module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_08468.MatrixMetrics
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Noisy ICA Population Model and Contrast Functional Axioms

Probability-theoretic foundations for noisy Independent Component Analysis (`arXiv:2401.08468`),
proved under standard Lean axioms:

- Population noisy ICA model `x = B z + g` (`IsNoisyICAModel`), source variances (`icaSourceVar`),
  second-moment matrix decomposition `S = B diag(a) Bᵀ + V` (`secondMoment_eq`), positive
  definiteness (`posDef_secondMoment`), joint characteristic function factorization
  (`charFun_obs_eq`), and canonical product-space Rademacher instantiation
  (`isNoisyICAModel_rademacher`).
- Univariate and multivariate contrast functionals (`scalarContrast`, `vecContrast`), the four
  desired contrast properties (`HasContrastProperties`), Gaussian noise invariance, and additive
  noisy-ICA and pseudo-Euclidean contrast separation
  (`vecContrast_quasiOrth_inv_eq_sum_scalarContrast`).

## Main declarations
- `Papers.arxiv_2401_08468.IsNoisyICAModel`, `Papers.arxiv_2401_08468.icaSourceVar`,
  `Papers.arxiv_2401_08468.icaSecondMoment`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.secondMoment_eq`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.posDef_secondMoment`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.charFun_obs_eq`.
- `Papers.arxiv_2401_08468.noisyICAMeasure`,
  `Papers.arxiv_2401_08468.isNoisyICAModel_noisyICAMeasure`,
  `Papers.arxiv_2401_08468.isNoisyICAModel_rademacher`.
- `Papers.arxiv_2401_08468.scalarContrast`, `Papers.arxiv_2401_08468.vecContrast`,
  `Papers.arxiv_2401_08468.HasContrastProperties`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.vecContrast_eq_sum_scalarContrast`,
  `Papers.arxiv_2401_08468.IsNoisyICAModel.vecContrast_quasiOrth_inv_eq_sum_scalarContrast`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `\eqref{eq:ICA_noise_model}`: `IsNoisyICAModel`, `icaSourceVar`, `icaSecondMoment`,
    `IsNoisyICAModel.secondMoment_eq`, `IsNoisyICAModel.charFun_obs_eq`.
  - `\label{assump:third}`, `\eqref{eq:powerobj}`: `scalarContrast`, `vecContrast`,
    `HasContrastProperties`, `IsNoisyICAModel.vecContrast_eq_sum_scalarContrast`,
    `IsNoisyICAModel.vecContrast_quasiOrth_inv_eq_sum_scalarContrast`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Matrix RealInnerProductSpace

section NoisyICAModel

/-- Population noisy ICA model `x = B z + g` on `(Ω, P)`: invertible mixing matrix `B`, mutually
independent mean-zero `L²` non-Gaussian sources `z_i`, and independent centered Gaussian noise `g`
with positive semidefinite covariance `V`. -/
def IsNoisyICAModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℝ) (z g x : Ω → Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsUnit B ∧ Measurable z ∧ Measurable g ∧
    iIndepFun (fun i ω ↦ z ω i) P ∧ (∀ i, MemLp (fun ω ↦ z ω i) 2 P) ∧ (∀ i, ∫ ω, z ω i ∂P = 0) ∧
    (∀ i (μ : ℝ) (v : ℝ≥0), P.map (fun ω ↦ z ω i) ≠ gaussianReal μ v) ∧ V.PosSemidef ∧
    P.map (fun ω ↦ WithLp.toLp 2 (g ω)) = multivariateGaussian 0 V ∧ IndepFun z g P ∧
    ∀ ω, x ω = B *ᵥ z ω + g ω

theorem isNoisyICAModel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℝ) (z g x : Ω → Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    IsNoisyICAModel P B z g x V = (IsProbabilityMeasure P ∧ IsUnit B ∧ Measurable z ∧
      Measurable g ∧ iIndepFun (fun i ω ↦ z ω i) P ∧ (∀ i, MemLp (fun ω ↦ z ω i) 2 P) ∧
      (∀ i, ∫ ω, z ω i ∂P = 0) ∧ (∀ i (μ : ℝ) (v : ℝ≥0), P.map (fun ω ↦ z ω i) ≠ gaussianReal μ v) ∧
      V.PosSemidef ∧ P.map (fun ω ↦ WithLp.toLp 2 (g ω)) = multivariateGaussian 0 V ∧
      IndepFun z g P ∧ ∀ ω, x ω = B *ᵥ z ω + g ω) := rfl

@[simp, grind =] theorem isNoisyICAModel_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} :
    IsNoisyICAModel P B z g x V ↔ IsProbabilityMeasure P ∧ IsUnit B ∧ Measurable z ∧
      Measurable g ∧ iIndepFun (fun i ω ↦ z ω i) P ∧ (∀ i, MemLp (fun ω ↦ z ω i) 2 P) ∧
      (∀ i, ∫ ω, z ω i ∂P = 0) ∧ (∀ i (μ : ℝ) (v : ℝ≥0), P.map (fun ω ↦ z ω i) ≠ gaussianReal μ v) ∧
      V.PosSemidef ∧ P.map (fun ω ↦ WithLp.toLp 2 (g ω)) = multivariateGaussian 0 V ∧
      IndepFun z g P ∧ ∀ ω, x ω = B *ᵥ z ω + g ω := Iff.rfl

/-- Source second-moment (variance) vector `a_i = ∫ (z_i)^2 dP`. -/
noncomputable def icaSourceVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (z : Ω → Fin k → ℝ) : Fin k → ℝ := fun i ↦ ∫ ω, (z ω i) ^ 2 ∂P

theorem icaSourceVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (z : Ω → Fin k → ℝ) : icaSourceVar P z = fun i ↦ ∫ ω, (z ω i) ^ 2 ∂P := rfl

@[simp, grind =] theorem icaSourceVar_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (z : Ω → Fin k → ℝ) (i : Fin k) : icaSourceVar P z i = ∫ ω, (z ω i) ^ 2 ∂P := rfl

/-- Observation second-moment matrix `S_{ij} = ∫ x_i x_j dP`. -/
noncomputable def icaSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ∫ ω, x ω i * x ω j ∂P

theorem icaSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k : ℕ}
    (x : Ω → Fin k → ℝ) : icaSecondMoment P x = Matrix.of fun i j ↦ ∫ ω, x ω i * x ω j ∂P := rfl

@[simp, grind =] theorem icaSecondMoment_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (x : Ω → Fin k → ℝ) (i j : Fin k) :
    icaSecondMoment P x i j = ∫ ω, x ω i * x ω j ∂P := rfl

section ModelProjections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}

private lemma map_noise_eval (h : IsNoisyICAModel P B z g x V) (i : Fin k) :
    P.map (fun ω ↦ g ω i) = gaussianReal 0 (V i i).toNNReal := by
  rcases h with ⟨_, _, _, hmg, _, _, _, _, hV, hmap_g, _, _⟩
  have hm_gLp : Measurable (fun ω ↦ WithLp.toLp 2 (g ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hmg
  rw [show (fun ω ↦ g ω i) = (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) ∘
      (fun ω ↦ WithLp.toLp 2 (g ω)) from rfl, ← Measure.map_map (by fun_prop) hm_gLp, hmap_g]
  simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hV (i := i)).map_eq

/-- Every linear projection `v ⬝ᵥ g` has law `gaussianReal 0 (v ⬝ᵥ V *ᵥ v).toNNReal`. -/
theorem IsNoisyICAModel.map_dotProduct_noise (h : IsNoisyICAModel P B z g x V) (v : Fin k → ℝ) :
    P.map (fun ω ↦ v ⬝ᵥ g ω) = gaussianReal 0 (v ⬝ᵥ V *ᵥ v).toNNReal := by
  rcases h with ⟨_, _, _, hmg, _, _, _, _, hV, hmap_g, _, _⟩
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := innerSL ℝ (WithLp.toLp 2 v)
  have hm_gLp : Measurable (fun ω ↦ WithLp.toLp 2 (g ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hmg
  rw [show (fun ω ↦ v ⬝ᵥ g ω) = L ∘ (fun ω ↦ WithLp.toLp 2 (g ω)) by
      ext ω; simp [L, PiLp.inner_apply, dotProduct, mul_comm],
    ← Measure.map_map L.continuous.measurable hm_gLp, hmap_g, IsGaussian.map_eq_gaussianReal L]
  have hmean : (multivariateGaussian 0 V)[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  have hvar : Var[L; multivariateGaussian 0 V] = v ⬝ᵥ V *ᵥ v := by
    change Var[InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin k)) (WithLp.toLp 2 v);
      multivariateGaussian 0 V] = _
    rw [← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
      ← covarianceBilin_eq_covarianceBilinDual, covarianceBilin_multivariateGaussian hV]
  rw [hmean, hvar]

private lemma memLp_noise (h : IsNoisyICAModel P B z g x V) (i : Fin k) :
    MemLp (fun ω ↦ g ω i) 2 P :=
  have hm : AEMeasurable (fun ω ↦ g ω i) P := ((measurable_pi_apply i).comp h.2.2.2.1).aemeasurable
  (memLp_map_measure_iff aestronglyMeasurable_id hm).mp
    (by rw [map_noise_eval h i]; exact IsGaussian.memLp_two_id)

private lemma integral_noise (h : IsNoisyICAModel P B z g x V) (i : Fin k) : ∫ ω, g ω i ∂P = 0 := by
  have hm : AEMeasurable (fun ω ↦ g ω i) P := ((measurable_pi_apply i).comp h.2.2.2.1).aemeasurable
  have hint := integral_map hm (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  rw [map_noise_eval h i, integral_id_gaussianReal] at hint
  exact hint.symm

private lemma secondMoment_noise (h : IsNoisyICAModel P B z g x V) (i j : Fin k) :
    ∫ ω, g ω i * g ω j ∂P = V i j := by
  have := h.1
  have hm_gLp : Measurable (fun ω ↦ WithLp.toLp 2 (g ω)) :=
    (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp h.2.2.2.1
  have hcov : cov[fun ω ↦ g ω i, fun ω ↦ g ω j; P] = V i j := by
    have hmap := covariance_map (X := fun y : EuclideanSpace ℝ (Fin k) ↦ y i)
      (Y := fun y : EuclideanSpace ℝ (Fin k) ↦ y j) (μ := P)
      (by fun_prop) (by fun_prop) hm_gLp.aemeasurable
    rw [h.2.2.2.2.2.2.2.2.2.1, covariance_eval_multivariateGaussian h.2.2.2.2.2.2.2.2.1 i j] at hmap
    exact hmap.symm
  have hsub := covariance_eq_sub (memLp_noise h i) (memLp_noise h j)
  change cov[fun ω ↦ g ω i, fun ω ↦ g ω j; P] =
    (∫ ω, g ω i * g ω j ∂P) - (∫ ω, g ω i ∂P) * (∫ ω, g ω j ∂P) at hsub
  rw [hcov, integral_noise h i, integral_noise h j, mul_zero, sub_zero] at hsub
  exact hsub.symm

/-- In any noisy ICA model, the observed vector `x` is measurable. -/
theorem IsNoisyICAModel.measurable_obs (h : IsNoisyICAModel P B z g x V) : Measurable x := by
  rcases h with ⟨_, _, hmz, hmg, _, _, _, _, _, _, _, hx⟩
  rw [funext hx, measurable_pi_iff]
  intro i
  rw [show (fun ω ↦ (B *ᵥ z ω + g ω) i) = fun ω ↦ (∑ j : Fin k, B i j * z ω j) + g ω i by
    ext ω; simp [Matrix.mulVec, dotProduct]]
  have hzm : ∀ j, Measurable (fun ω ↦ z ω j) := fun j ↦ (measurable_pi_apply j).comp hmz
  have hgm := (measurable_pi_apply i).comp hmg
  fun_prop

/-- Every observed coordinate `x_i` belongs to `L²(P)`. -/
theorem IsNoisyICAModel.memLp_obs (h : IsNoisyICAModel P B z g x V) (i : Fin k) :
    MemLp (fun ω ↦ x ω i) 2 P := by
  rw [show (fun ω ↦ x ω i) = fun ω ↦ (∑ j : Fin k, B i j * z ω j) + g ω i by
    ext ω; simp [h.2.2.2.2.2.2.2.2.2.2.2 ω, Matrix.mulVec, dotProduct]]
  exact (memLp_finsetSum Finset.univ fun j _ ↦ (h.2.2.2.2.2.1 j).const_mul (B i j)).add
    (memLp_noise h i)

/-- Every observed coordinate `x_i` has mean zero under `P`. -/
theorem IsNoisyICAModel.integral_obs (h : IsNoisyICAModel P B z g x V) (i : Fin k) :
    ∫ ω, x ω i ∂P = 0 := by
  have := h.1
  rw [show (fun ω ↦ x ω i) = fun ω ↦ (∑ j : Fin k, B i j * z ω j) + g ω i by
    ext ω; simp [h.2.2.2.2.2.2.2.2.2.2.2 ω, Matrix.mulVec, dotProduct]]
  have hsum_int := integrable_finsetSum Finset.univ fun j _ ↦
    ((h.2.2.2.2.2.1 j).integrable one_le_two).const_mul (B i j)
  rw [integral_add hsum_int ((memLp_noise h i).integrable one_le_two), integral_noise h i,
    add_zero, integral_finsetSum Finset.univ fun j _ ↦
      ((h.2.2.2.2.2.1 j).integrable one_le_two).const_mul (B i j)]
  simp [integral_const_mul, h.2.2.2.2.2.2.1]

/-- Every latent source variance `icaSourceVar P z i = ∫ (z_i)^2 dP` is strictly positive. -/
theorem IsNoisyICAModel.sourceVar_pos (h : IsNoisyICAModel P B z g x V) (i : Fin k) :
    0 < icaSourceVar P z i := by
  rcases h with ⟨hP, _, _, _, _, hmem, _, hng, _, _, _, _⟩
  rw [icaSourceVar_apply]
  refine lt_of_le_of_ne (integral_nonneg fun ω ↦ sq_nonneg (z ω i)) fun hzero ↦ ?_
  have hae_sq : (fun ω ↦ (z ω i) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (z ω i))
      (hmem i).integrable_sq).mp hzero.symm
  have hae : (fun ω ↦ z ω i) =ᵐ[P] fun _ ↦ (0 : ℝ) := hae_sq.mono fun _ hω ↦ sq_eq_zero_iff.mp hω
  exact hng i 0 0 (by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var])

/-- Population covariance decomposition `S = B * diagonal (icaSourceVar P z) * Bᵀ + V`. -/
theorem IsNoisyICAModel.secondMoment_eq (h : IsNoisyICAModel P B z g x V) :
    icaSecondMoment P x = B * Matrix.diagonal (icaSourceVar P z) * Bᵀ + V := by
  have := h.1; ext i j; rw [icaSecondMoment_apply, Matrix.add_apply]
  rcases h with ⟨_, hB, hmz, hmg, hind_z, hmem_z, hmean_z, hng, hV, hmap_g, hind_zg, hx⟩
  have hm : IsNoisyICAModel P B z g x V :=
    ⟨this, hB, hmz, hmg, hind_z, hmem_z, hmean_z, hng, hV, hmap_g, hind_zg, hx⟩
  let bz : Fin k → Ω → ℝ := fun r ω ↦ (B *ᵥ z ω) r
  have hBz : ∀ r : Fin k, MemLp (bz r) 2 P := fun r ↦ by
    rw [show bz r = fun ω ↦ ∑ l : Fin k, B r l * z ω l by
      ext ω; simp [bz, Matrix.mulVec, dotProduct]]
    exact memLp_finsetSum Finset.univ fun l _ ↦ (hmem_z l).const_mul (B r l)
  have hcross : ∀ r c : Fin k, ∫ ω, bz r ω * g ω c ∂P = 0 := fun r c ↦ by
    have hφ : Measurable (fun y : Fin k → ℝ ↦ (B *ᵥ y) r) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hind : IndepFun (bz r) (fun ω ↦ g ω c) P := hind_zg.comp hφ (measurable_pi_apply c)
    rw [hind.integral_fun_mul_eq_mul_integral
      ((hBz r).aestronglyMeasurable) ((memLp_noise hm c).aestronglyMeasurable),
      integral_noise hm c, mul_zero]
  have hcross' : ∫ ω, g ω i * bz j ω ∂P = 0 := by
    rw [show (fun ω ↦ g ω i * bz j ω) = fun ω ↦ bz j ω * g ω i from
      funext fun _ ↦ mul_comm _ _, hcross j i]
  let g' : Fin k → Ω → ℝ := fun r ω ↦ g ω r
  have hint1 : Integrable (fun ω ↦ bz i ω * bz j ω) P := (hBz i).integrable_mul (hBz j)
  have hint2 : Integrable (fun ω ↦ bz i ω * g' j ω) P := (hBz i).integrable_mul (memLp_noise hm j)
  have hint3 : Integrable (fun ω ↦ g' i ω * bz j ω) P := (memLp_noise hm i).integrable_mul (hBz j)
  have hint4 : Integrable (fun ω ↦ g' i ω * g' j ω) P :=
    (memLp_noise hm i).integrable_mul (memLp_noise hm j)
  have hint12 : Integrable (fun ω ↦ bz i ω * bz j ω + bz i ω * g' j ω) P := hint1.add hint2
  have hint34 : Integrable (fun ω ↦ g' i ω * bz j ω + g' i ω * g' j ω) P := hint3.add hint4
  rw [show (fun ω ↦ x ω i * x ω j) =
      fun ω ↦ (bz i ω * bz j ω + bz i ω * g' j ω) + (g' i ω * bz j ω + g' i ω * g' j ω) by
      ext ω; simp only [bz, g', hx ω, Pi.add_apply]; ring,
    integral_add hint12 hint34, integral_add hint1 hint2,
    integral_add hint3 hint4, hcross i j, hcross', secondMoment_noise hm i j, add_zero, zero_add]
  congr 1
  have hz_int : ∀ a b : Fin k, Integrable (fun ω ↦ z ω a * z ω b) P :=
    fun a b ↦ (hmem_z a).integrable_mul (hmem_z b)
  rw [show (fun ω ↦ bz i ω * bz j ω) =
      fun ω ↦ ∑ a : Fin k, ∑ b : Fin k, (B i a * B j b) * (z ω a * z ω b) by
    ext ω; simp only [bz, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring,
    integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hz_int a b).const_mul _]
  have hz_cov : ∀ a b : Fin k,
      ∫ ω, z ω a * z ω b ∂P = if a = b then icaSourceVar P z a else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [icaSourceVar_apply, sq]
    · rw [ite_eq_right hab, (hind_z.indepFun hab).integral_fun_mul_eq_mul_integral
        ((hmem_z a).aestronglyMeasurable) ((hmem_z b).aestronglyMeasurable), hmean_z a, zero_mul]
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ (hz_int a b).const_mul _]
  simp only [integral_const_mul, hz_cov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-- The observation second-moment matrix `icaSecondMoment P x` is strictly positive definite. -/
theorem IsNoisyICAModel.posDef_secondMoment (h : IsNoisyICAModel P B z g x V) :
    (icaSecondMoment P x).PosDef := by
  rw [h.secondMoment_eq]
  have hdiag := Matrix.posDef_diagonal_iff.mpr fun i ↦ h.sourceVar_pos i
  have hB_inj : Function.Injective (fun v ↦ v ᵥ* B) := fun u v huv ↦ by
    have hdet : IsUnit Bᵀ.det := by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det B).mp h.2.1
    have huv' : Bᵀ *ᵥ u = Bᵀ *ᵥ v := by simpa [Matrix.mulVec_transpose] using huv
    calc u = (Bᵀ)⁻¹ *ᵥ (Bᵀ *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hdet, Matrix.one_mulVec]
      _ = (Bᵀ)⁻¹ *ᵥ (Bᵀ *ᵥ v) := by rw [huv']
      _ = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hdet, Matrix.one_mulVec]
  exact (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same hB_inj :
      (B * Matrix.diagonal (icaSourceVar P z) * Bᵀ).PosDef).add_posSemidef h.2.2.2.2.2.2.2.2.1

/-- The observation second-moment matrix `icaSecondMoment P x` is positive semidefinite. -/
theorem IsNoisyICAModel.posSemidef_secondMoment (h : IsNoisyICAModel P B z g x V) :
    (icaSecondMoment P x).PosSemidef := h.posDef_secondMoment.posSemidef

/-- The observation second-moment matrix `icaSecondMoment P x` is symmetric. -/
theorem IsNoisyICAModel.isSymm_secondMoment (h : IsNoisyICAModel P B z g x V) :
    (icaSecondMoment P x).IsSymm := by
  simpa [Matrix.isHermitian_iff_isSymm] using h.posSemidef_secondMoment.isHermitian

/-- Joint characteristic function factorization of `x = B z + g` under `IsNoisyICAModel`. -/
theorem IsNoisyICAModel.charFun_obs_eq (h : IsNoisyICAModel P B z g x V) (v : Fin k → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ↑(v ⬝ᵥ x ω)) ∂P =
      (∏ j : Fin k, ∫ ω, Complex.exp (Complex.I * ↑((Bᵀ *ᵥ v) j * z ω j)) ∂P) *
        Complex.exp (-↑(v ⬝ᵥ V *ᵥ v) / 2) := by
  rcases h with ⟨hP, _, hmz, hmg, hind_z, _, _, _, hV, hmap_g, hind_zg, hx⟩
  let ez : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑((Bᵀ *ᵥ v) ⬝ᵥ z ω))
  let eg : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ g ω))
  have hexp_split : (fun ω ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ x ω))) = fun ω ↦ ez ω * eg ω := by
    ext ω; simp only [ez, eg, hx ω, dotProduct_add, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hφ : Measurable (fun y : Fin k → ℝ ↦ Complex.exp (Complex.I * ↑((Bᵀ *ᵥ v) ⬝ᵥ y))) := by
    simp only [dotProduct]; fun_prop
  have hψ : Measurable (fun y : Fin k → ℝ ↦ Complex.exp (Complex.I * ↑(v ⬝ᵥ y))) := by
    simp only [dotProduct]; fun_prop
  have hind : IndepFun ez eg P := hind_zg.comp hφ hψ
  have hzm : ∀ j, Measurable (fun ω ↦ z ω j) := fun j ↦ (measurable_pi_apply j).comp hmz
  have hm1 : AEStronglyMeasurable ez P := (hφ.comp hmz).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable eg P := (hψ.comp hmg).aestronglyMeasurable
  rw [hexp_split, hind.integral_fun_mul_eq_mul_integral hm1 hm2]; congr 1
  · rw [show ez = fun ω ↦ ∏ j : Fin k, Complex.exp (Complex.I * ↑((Bᵀ *ᵥ v) j * z ω j)) by
      ext ω; simp only [ez, dotProduct, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]]
    exact hind_z.integral_fun_prod_comp (fun j ↦ (hzm j).aemeasurable)
      (fun j ↦ (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (Complex.I * ↑((Bᵀ *ᵥ v) j * s))).aestronglyMeasurable)
  · have hm_gLp : Measurable (fun ω ↦ WithLp.toLp 2 (g ω)) :=
      (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp hmg
    have hcf := charFun_multivariateGaussian (μ := 0) hV (WithLp.toLp 2 v)
    rw [← hmap_g, charFun_apply, integral_map hm_gLp.aemeasurable (by fun_prop)] at hcf
    rw [show eg = fun ω ↦ Complex.exp (↑⟪WithLp.toLp 2 (g ω), WithLp.toLp 2 v⟫ * Complex.I) by
      ext ω; simp [eg, PiLp.inner_apply, dotProduct, mul_comm], hcf]; simp [neg_div]

end ModelProjections

section CanonicalConstructor

variable {k : ℕ}

/-- Product probability measure `(Measure.pi ν).prod (multivariateGaussian 0 V)` on
`(Fin k → ℝ) × EuclideanSpace ℝ (Fin k)`. -/
noncomputable def noisyICAMeasure (ν : Fin k → Measure ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    Measure ((Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) :=
  (Measure.pi ν).prod (multivariateGaussian 0 V)

theorem noisyICAMeasure_def (ν : Fin k → Measure ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    noisyICAMeasure ν V = (Measure.pi ν).prod (multivariateGaussian 0 V) := rfl

/-- Canonical latent source projection `ω ↦ ω.1` on the product ICA sample space. -/
def noisyICASource (ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) : Fin k → ℝ := ω.1

theorem noisyICASource_def : noisyICASource (k := k) = fun ω ↦ ω.1 := rfl

@[simp, grind =] theorem noisyICASource_apply (ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) :
    noisyICASource ω = ω.1 := rfl

/-- Canonical Gaussian noise projection `ω ↦ ω.2.ofLp` on the product ICA sample space. -/
def noisyICANoise (ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) : Fin k → ℝ := ω.2.ofLp

theorem noisyICANoise_def : noisyICANoise (k := k) = fun ω ↦ ω.2.ofLp := rfl

@[simp, grind =] theorem noisyICANoise_apply (ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) :
    noisyICANoise ω = ω.2.ofLp := rfl

/-- Canonical noisy ICA observation random vector `ω ↦ B *ᵥ ω.1 + ω.2.ofLp`. -/
def noisyICAObs (B : Matrix (Fin k) (Fin k) ℝ)
    (ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) : Fin k → ℝ := B *ᵥ ω.1 + ω.2.ofLp

theorem noisyICAObs_def (B : Matrix (Fin k) (Fin k) ℝ) :
    noisyICAObs B = fun ω ↦ B *ᵥ ω.1 + ω.2.ofLp := rfl

@[simp, grind =] theorem noisyICAObs_apply (B : Matrix (Fin k) (Fin k) ℝ)
    (ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k)) : noisyICAObs B ω = B *ᵥ ω.1 + ω.2.ofLp := rfl

/-- The `i`-th coordinate of `noisyICASource` under `noisyICAMeasure ν V` has marginal law `ν i`. -/
theorem map_noisyICASource_eval (ν : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (V : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    (noisyICAMeasure ν V).map (fun ω ↦ noisyICASource ω i) = ν i := by
  have hcomp : (fun ω : (Fin k → ℝ) × EuclideanSpace ℝ (Fin k) ↦ noisyICASource ω i) =
      (fun y : Fin k → ℝ ↦ y i) ∘ Prod.fst := rfl
  rw [noisyICAMeasure_def, hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul, (measurePreserving_eval ν i).map_eq]

/-- Any family `ν : Fin k → Measure ℝ` of mean-zero `L²` non-Gaussian probability measures,
invertible `B`, and positive semidefinite `V` instantiate `IsNoisyICAModel`. -/
theorem isNoisyICAModel_noisyICAMeasure (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    {B V : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (hV : V.PosSemidef)
    (hmem : ∀ i, MemLp id 2 (ν i)) (hmean : ∀ i, ∫ s, s ∂(ν i) = 0)
    (hng : ∀ i (μ : ℝ) (v : ℝ≥0), ν i ≠ gaussianReal μ v) :
    IsNoisyICAModel (noisyICAMeasure ν V) B noisyICASource noisyICANoise (noisyICAObs B) V := by
  have hprob : IsProbabilityMeasure (noisyICAMeasure ν V) := by
    rw [noisyICAMeasure_def]; infer_instance
  have hmeas_z : Measurable (noisyICASource (k := k)) := measurable_fst
  have hmeas_g : Measurable (noisyICANoise (k := k)) :=
    (WithLp.measurable_ofLp 2 (Fin k → ℝ)).comp measurable_snd
  have hzi : ∀ i : Fin k, AEMeasurable (fun ω ↦ noisyICASource ω i) (noisyICAMeasure ν V) :=
    fun i ↦ ((measurable_pi_apply i).comp hmeas_z).aemeasurable
  refine ⟨hprob, hB, hmeas_z, hmeas_g, ?_, ?_, ?_, ?_, hV, ?_, ?_, fun _ ↦ rfl⟩
  · rw [iIndepFun_iff_map_fun_eq_pi_map hzi]; simp_rw [map_noisyICASource_eval]
    rw [noisyICAMeasure_def]; simp [Measure.map_fst_prod, measure_univ]
  · intro i
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hzi i)).mp
      (by rw [map_noisyICASource_eval]; exact hmem i)
  · intro i
    have hint := integral_map (hzi i) (f := fun s : ℝ ↦ s) measurable_id.aestronglyMeasurable
    rw [map_noisyICASource_eval] at hint; rw [← hint]; exact hmean i
  · intro i μ v; rw [map_noisyICASource_eval]; exact hng i μ v
  · rw [noisyICAMeasure_def]; simp [Measure.map_snd_prod, measure_univ]
  · rw [noisyICAMeasure_def, noisyICASource_def, noisyICANoise_def]
    exact indepFun_prod measurable_id (WithLp.measurable_ofLp 2 (Fin k → ℝ))

/-- The Rademacher law is distinct from every univariate Gaussian law `gaussianReal μ v`. -/
theorem rademacherMeasure_ne_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    TauCeti.Probability.rademacherMeasure ≠ gaussianReal μ v := by
  intro heq
  by_cases hv : v = 0
  · subst hv
    have hm1 := TauCeti.Probability.integral_id_rademacherMeasure
    have hm2 : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by simp
    rw [heq, gaussianReal_zero_var, integral_dirac] at hm1 hm2
    rw [hm1] at hm2; norm_num at hm2
  · have h1 : (TauCeti.Probability.rademacherMeasure {(1 : ℝ)}).toReal = 1 / 2 := by
      rw [TauCeti.Probability.rademacherMeasure_singleton]; norm_num
    have := nullSingletonClass_gaussianReal (μ := μ) hv
    rw [heq, measure_singleton] at h1; norm_num at h1

/-- Concrete Rademacher specialization of `IsNoisyICAModel` for any invertible `B` and PSD `V`. -/
theorem isNoisyICAModel_rademacher {B V : Matrix (Fin k) (Fin k) ℝ}
    (hB : IsUnit B) (hV : V.PosSemidef) :
    IsNoisyICAModel (noisyICAMeasure (fun _ ↦ TauCeti.Probability.rademacherMeasure) V) B
      noisyICASource noisyICANoise (noisyICAObs B) V :=
  isNoisyICAModel_noisyICAMeasure _ hB hV
    (fun _ ↦ (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _))
    (fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure)
    (fun _ ↦ rademacherMeasure_ne_gaussianReal)

end CanonicalConstructor

end NoisyICAModel

section ContrastProperties

/-- Population univariate contrast curve `f(u | μ) = Φ(μ.map (u * ·))`. -/
noncomputable def scalarContrast (Φ : Measure ℝ → ℝ) (μ : Measure ℝ) (u : ℝ) : ℝ :=
  Φ (μ.map (fun s ↦ u * s))

theorem scalarContrast_def (Φ : Measure ℝ → ℝ) (μ : Measure ℝ) (u : ℝ) :
    scalarContrast Φ μ u = Φ (μ.map (fun s ↦ u * s)) := rfl

@[simp, grind =] theorem scalarContrast_one (Φ : Measure ℝ → ℝ) (μ : Measure ℝ) :
    scalarContrast Φ μ 1 = Φ μ := by simp [scalarContrast_def]

/-- Scale equivariance `scalarContrast Φ (μ.map (c * ·)) u = scalarContrast Φ μ (u * c)`. -/
@[simp, grind =] theorem scalarContrast_map_mul (Φ : Measure ℝ → ℝ) (μ : Measure ℝ) (c u : ℝ) :
    scalarContrast Φ (μ.map (fun s ↦ c * s)) u = scalarContrast Φ μ (u * c) := by
  rw [scalarContrast_def, scalarContrast_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext s; simp [mul_assoc]

/-- Evaluating `scalarContrast` at `0` on a probability measure `μ` gives `Φ (Measure.dirac 0)`. -/
theorem scalarContrast_zero_of_isProbabilityMeasure (Φ : Measure ℝ → ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : scalarContrast Φ μ 0 = Φ (Measure.dirac 0) := by
  simp [scalarContrast_def]

/-- Population multivariate contrast function `f(u | P) = Φ(P.map (fun ω ↦ u ⬝ᵥ x ω))`. -/
noncomputable def vecContrast (Φ : Measure ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) : ℝ := Φ (P.map (fun ω ↦ u ⬝ᵥ x ω))

theorem vecContrast_def (Φ : Measure ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (x : Ω → Fin k → ℝ) (u : Fin k → ℝ) :
    vecContrast Φ P x u = Φ (P.map (fun ω ↦ u ⬝ᵥ x ω)) := rfl

/-- Population contrast-functional axioms on a univariate law domain `𝓜 : Set (Measure ℝ)`. -/
def HasContrastProperties (Φ : Measure ℝ → ℝ) (𝓜 : Set (Measure ℝ)) : Prop :=
  ((∀ v : ℝ≥0, gaussianReal 0 v ∈ 𝓜) ∧ (∀ μ ∈ 𝓜, ∀ c : ℝ, μ.map (fun s ↦ c * s) ∈ 𝓜)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ},
      IndepFun X Y P → AEMeasurable X P → AEMeasurable Y P → P.map X ∈ 𝓜 → P.map Y ∈ 𝓜 →
        P.map (fun ω ↦ X ω + Y ω) ∈ 𝓜 ∧ ∀ u : ℝ, scalarContrast Φ (P.map (fun ω ↦ X ω + Y ω)) u =
          scalarContrast Φ (P.map X) u + scalarContrast Φ (P.map Y) u) ∧
    (∀ μ ∈ 𝓜, scalarContrast Φ μ 0 = 0 ∧ deriv (scalarContrast Φ μ) 0 = 0 ∧
      iteratedDeriv 2 (scalarContrast Φ μ) 0 = 0) ∧
    (∀ u : ℝ, scalarContrast Φ (gaussianReal 0 1) u = 0) ∧
    ∀ μ ∈ 𝓜, ∀ u : ℝ, scalarContrast Φ μ (-u) = scalarContrast Φ μ u

theorem hasContrastProperties_def (Φ : Measure ℝ → ℝ) (𝓜 : Set (Measure ℝ)) :
    HasContrastProperties Φ 𝓜 = (((∀ v : ℝ≥0, gaussianReal 0 v ∈ 𝓜) ∧
      (∀ μ ∈ 𝓜, ∀ c : ℝ, μ.map (fun s ↦ c * s) ∈ 𝓜)) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ},
        IndepFun X Y P → AEMeasurable X P → AEMeasurable Y P → P.map X ∈ 𝓜 → P.map Y ∈ 𝓜 →
          P.map (fun ω ↦ X ω + Y ω) ∈ 𝓜 ∧ ∀ u : ℝ, scalarContrast Φ (P.map (fun ω ↦ X ω + Y ω)) u =
            scalarContrast Φ (P.map X) u + scalarContrast Φ (P.map Y) u) ∧
      (∀ μ ∈ 𝓜, scalarContrast Φ μ 0 = 0 ∧ deriv (scalarContrast Φ μ) 0 = 0 ∧
        iteratedDeriv 2 (scalarContrast Φ μ) 0 = 0) ∧
      (∀ u : ℝ, scalarContrast Φ (gaussianReal 0 1) u = 0) ∧
      ∀ μ ∈ 𝓜, ∀ u : ℝ, scalarContrast Φ μ (-u) = scalarContrast Φ μ u) := rfl

@[simp, grind =] theorem hasContrastProperties_iff {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)} :
    HasContrastProperties Φ 𝓜 ↔ ((∀ v : ℝ≥0, gaussianReal 0 v ∈ 𝓜) ∧
      (∀ μ ∈ 𝓜, ∀ c : ℝ, μ.map (fun s ↦ c * s) ∈ 𝓜)) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ},
        IndepFun X Y P → AEMeasurable X P → AEMeasurable Y P → P.map X ∈ 𝓜 → P.map Y ∈ 𝓜 →
          P.map (fun ω ↦ X ω + Y ω) ∈ 𝓜 ∧ ∀ u : ℝ, scalarContrast Φ (P.map (fun ω ↦ X ω + Y ω)) u =
            scalarContrast Φ (P.map X) u + scalarContrast Φ (P.map Y) u) ∧
      (∀ μ ∈ 𝓜, scalarContrast Φ μ 0 = 0 ∧ deriv (scalarContrast Φ μ) 0 = 0 ∧
        iteratedDeriv 2 (scalarContrast Φ μ) 0 = 0) ∧
      (∀ u : ℝ, scalarContrast Φ (gaussianReal 0 1) u = 0) ∧
      ∀ μ ∈ 𝓜, ∀ u : ℝ, scalarContrast Φ μ (-u) = scalarContrast Φ μ u := Iff.rfl

section ContrastAPI

variable {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}

private lemma map_add_and_scalarContrast_of_indepFun (hΦ : HasContrastProperties Φ 𝓜)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX𝓜 : P.map X ∈ 𝓜) (hY𝓜 : P.map Y ∈ 𝓜) :
    P.map (fun ω ↦ X ω + Y ω) ∈ 𝓜 ∧ ∀ u : ℝ, scalarContrast Φ (P.map (fun ω ↦ X ω + Y ω)) u =
      scalarContrast Φ (P.map X) u + scalarContrast Φ (P.map Y) u := by
  let P₀ : Measure (ℝ × ℝ) := (P.map X).prod (P.map Y)
  have hfst : P₀.map Prod.fst = P.map X := by simp [P₀, Measure.map_fst_prod, measure_univ]
  have hsnd : P₀.map Prod.snd = P.map Y := by simp [P₀, Measure.map_snd_prod, measure_univ]
  have hind₀ := indepFun_prod (X := id) (Y := id) (μ := P.map X) (ν := P.map Y)
    measurable_id measurable_id
  rw [show P.map (fun ω ↦ X ω + Y ω) = P₀.map (fun p : ℝ × ℝ ↦ p.1 + p.2) by
    rw [show (fun ω ↦ X ω + Y ω) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk hY),
      (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY]]
  simpa [hfst, hsnd] using hΦ.2.1 P₀ hind₀ measurable_fst.aemeasurable
    measurable_snd.aemeasurable (hfst ▸ hX𝓜) (hsnd ▸ hY𝓜)

/-- Universe-polymorphic domain closure of `𝓜` under sums of independent random variables. -/
theorem HasContrastProperties.map_add_mem (hΦ : HasContrastProperties Φ 𝓜)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX𝓜 : P.map X ∈ 𝓜) (hY𝓜 : P.map Y ∈ 𝓜) : P.map (fun ω ↦ X ω + Y ω) ∈ 𝓜 :=
  (map_add_and_scalarContrast_of_indepFun hΦ P hXY hX hY hX𝓜 hY𝓜).1

/-- Universe-polymorphic additivity of `scalarContrast` on independent random variables in `𝓜`. -/
theorem HasContrastProperties.scalarContrast_map_add (hΦ : HasContrastProperties Φ 𝓜)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX𝓜 : P.map X ∈ 𝓜) (hY𝓜 : P.map Y ∈ 𝓜) (u : ℝ) :
    scalarContrast Φ (P.map (fun ω ↦ X ω + Y ω)) u =
      scalarContrast Φ (P.map X) u + scalarContrast Φ (P.map Y) u :=
  (map_add_and_scalarContrast_of_indepFun hΦ P hXY hX hY hX𝓜 hY𝓜).2 u

/-- `scalarContrast Φ (gaussianReal 0 v)` vanishes identically for every variance `v : ℝ≥0`. -/
theorem HasContrastProperties.scalarContrast_gaussianReal (hΦ : HasContrastProperties Φ 𝓜)
    (v : ℝ≥0) (u : ℝ) : scalarContrast Φ (gaussianReal 0 v) u = 0 := by
  have hmap : (gaussianReal 0 1).map (fun s ↦ √(v : ℝ) * s) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; congr 1; · ring
    ext; simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, scalarContrast_map_mul]; exact hΦ.2.2.2.1 (u * √(v : ℝ))

end ContrastAPI

section NoisyICASeparation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
  {B : Matrix (Fin k) (Fin k) ℝ} {z g x : Ω → Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
  {Φ : Measure ℝ → ℝ} {𝓜 : Set (Measure ℝ)}

/-- Noisy-ICA additive contrast separation: `vecContrast Φ P x w =
∑ i, scalarContrast Φ (P.map z_i) ((Bᵀ *ᵥ w) i)`. -/
theorem IsNoisyICAModel.vecContrast_eq_sum_scalarContrast (h : IsNoisyICAModel P B z g x V)
    (hΦ : HasContrastProperties Φ 𝓜) (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) (w : Fin k → ℝ) :
    vecContrast Φ P x w = ∑ i : Fin k, scalarContrast Φ (P.map (fun ω ↦ z ω i)) ((Bᵀ *ᵥ w) i) := by
  have hG_law := h.map_dotProduct_noise w
  rcases h with ⟨hP, _, hmz, hmg, hind_z, _, _, _, _, _, hind_zg, hx⟩
  let α : Fin k → ℝ := Bᵀ *ᵥ w
  have hzm : ∀ i, Measurable (fun ω ↦ z ω i) := fun i ↦ (measurable_pi_apply i).comp hmz
  have hsum_ind : ∀ s : Finset (Fin k), P.map (fun ω ↦ ∑ i ∈ s, α i * z ω i) ∈ 𝓜 ∧
      ∀ u : ℝ, scalarContrast Φ (P.map (fun ω ↦ ∑ i ∈ s, α i * z ω i)) u =
        ∑ i ∈ s, scalarContrast Φ (P.map (fun ω ↦ z ω i)) (u * α i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [show P.map (fun _ : Ω ↦ (0 : ℝ)) = gaussianReal 0 0 by
        rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]]
      exact ⟨hΦ.1.1 0, fun u ↦ hΦ.scalarContrast_gaussianReal 0 u⟩
    | @insert a s has ih =>
      have hind_sub := hind_z.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr has) hzm
      have hind_XY : IndepFun (fun ω ↦ α a * z ω a) (fun ω ↦ ∑ i ∈ s, α i * z ω i) P := by
        rw [show (fun ω ↦ α a * z ω a) =
              (fun f : ({a} : Finset (Fin k)) → ℝ ↦ α a * f ⟨a, Finset.mem_singleton_self a⟩) ∘
                (fun ω (i : ({a} : Finset (Fin k))) ↦ z ω i) from rfl,
          show (fun ω ↦ ∑ i ∈ s, α i * z ω i) =
              (fun f : s → ℝ ↦ ∑ i : s, α i * f i) ∘ (fun ω (i : s) ↦ z ω i) by
            ext ω; simp only [Function.comp_apply, Finset.univ_eq_attach]
            exact (s.sum_attach fun i ↦ α i * z ω i).symm]
        exact hind_sub.comp (by fun_prop) (by fun_prop)
      have hX_map : P.map (fun ω ↦ α a * z ω a) = (P.map (fun ω ↦ z ω a)).map (fun r ↦ α a * r) :=
        (Measure.map_map (by fun_prop) (hzm a)).symm
      have hX_mem : P.map (fun ω ↦ α a * z ω a) ∈ 𝓜 := hX_map ▸ hΦ.1.2 _ (hz𝓜 a) (α a)
      have hX_aem : AEMeasurable (fun ω ↦ α a * z ω a) P := ((hzm a).const_mul (α a)).aemeasurable
      have hY_aem : AEMeasurable (fun ω ↦ ∑ i ∈ s, α i * z ω i) P :=
        (Finset.measurable_sum s fun i _ ↦ (hzm i).const_mul (α i)).aemeasurable
      rw [show (fun ω ↦ ∑ i ∈ insert a s, α i * z ω i) =
          fun ω ↦ α a * z ω a + ∑ i ∈ s, α i * z ω i from funext fun _ ↦ Finset.sum_insert has]
      refine ⟨hΦ.map_add_mem P hind_XY hX_aem hY_aem hX_mem ih.1, fun u ↦ ?_⟩
      rw [hΦ.scalarContrast_map_add P hind_XY hX_aem hY_aem hX_mem ih.1 u,
        hX_map, scalarContrast_map_mul, ih.2 u, Finset.sum_insert has]
  have hobs_dot : (fun ω ↦ w ⬝ᵥ x ω) = fun ω ↦ (∑ i : Fin k, α i * z ω i) + w ⬝ᵥ g ω := by
    ext ω; rw [hx ω, dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
  have hφ : Measurable (fun y : Fin k → ℝ ↦ ∑ i : Fin k, α i * y i) := by fun_prop
  have hψ : Measurable (fun y : Fin k → ℝ ↦ w ⬝ᵥ y) := by simp only [dotProduct]; fun_prop
  have hind_sg : IndepFun (fun ω ↦ ∑ i : Fin k, α i * z ω i) (fun ω ↦ w ⬝ᵥ g ω) P :=
    hind_zg.comp hφ hψ
  have hS_aem : AEMeasurable (fun ω ↦ ∑ i : Fin k, α i * z ω i) P :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hzm i).const_mul (α i)).aemeasurable
  have hG_aem : AEMeasurable (fun ω ↦ w ⬝ᵥ g ω) P := (hψ.comp hmg).aemeasurable
  have hG_mem : P.map (fun ω ↦ w ⬝ᵥ g ω) ∈ 𝓜 := by rw [hG_law]; exact hΦ.1.1 _
  rw [vecContrast_def, ← scalarContrast_one Φ, hobs_dot,
    hΦ.scalarContrast_map_add P hind_sg hS_aem hG_aem (hsum_ind Finset.univ).1 hG_mem 1,
    (hsum_ind Finset.univ).2 1, hG_law, hΦ.scalarContrast_gaussianReal, add_zero]
  simp [α]

/-- Pseudo-Euclidean contrast objective separation for `C = B * diagonal d * Bᵀ` (`d_i ≠ 0`). -/
theorem IsNoisyICAModel.vecContrast_quasiOrth_inv_eq_sum_scalarContrast
    (h : IsNoisyICAModel P B z g x V) (hΦ : HasContrastProperties Φ 𝓜)
    (hz𝓜 : ∀ i, P.map (fun ω ↦ z ω i) ∈ 𝓜) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) (u : Fin k → ℝ) :
    vecContrast Φ P x ((B * Matrix.diagonal d * Bᵀ)⁻¹ *ᵥ u) =
      ∑ i : Fin k, scalarContrast Φ (P.map (fun ω ↦ z ω i)) ((B⁻¹ *ᵥ u) i / d i) := by
  rw [h.vecContrast_eq_sum_scalarContrast hΦ hz𝓜]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_mulVec, transpose_mul_mul_diagonal_mul_transpose_inv h.2.1 hd,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, div_eq_inv_mul]

end NoisyICASeparation

end ContrastProperties

end Papers.arxiv_2401_08468

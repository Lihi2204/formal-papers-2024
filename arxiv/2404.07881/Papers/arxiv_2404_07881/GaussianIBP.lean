module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2404_07881.Hermite

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Gaussian Integration by Parts

Formalizes multivariate Gaussian integration by parts (Stein's lemma for general centered
Gaussian vectors with positive semidefinite covariance) from Section 2 (`prelims.tex`, Lemma
`lem:gaussian-ipp`) of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"*
(`arXiv:2404.07881v2`).

## Main results

- `integral_coord_mul_eq_integral_fderiv_pi_gaussianReal`
- `integral_mulVec_mul_eq_sum_fderiv`
- `gaussian_ibp_differentiable`, `gaussian_ibp_mvPolynomial` (Lemma `lem:gaussian-ipp`)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal Nat Topology BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2404_07881

section GaussianIBP

private lemma hasDerivAt_insertNth_pi {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i s y) (Pi.single i 1) t := by
  have heq : (fun s : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i s y) =
      fun s : ℝ ↦ s • Pi.single i (1 : ℝ) + Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) y := by
    ext s j
    by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
      simp
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).add_const
    (Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) y)

private lemma continuous_insertNth_zero {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun y : Fin n → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) y) := by
  rw [continuous_pi_iff]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [Fin.insertNth_apply_same]
    exact continuous_const
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
    simp only [Fin.insertNth_apply_succAbove]
    exact continuous_apply m

/-- Coordinatewise Gaussian integration by parts on the standard product Gaussian measure
$\gamma_k = \mathcal{N}(0, 1)^{\otimes k}$. -/
theorem integral_coord_mul_eq_integral_fderiv_pi_gaussianReal {k : ℕ} (i : Fin k)
    (F : (Fin k → ℝ) → ℝ) (hF : Differentiable ℝ F)
    (hXF : Integrable (fun z : Fin k → ℝ ↦ z i * F z)
      (Measure.pi fun _ ↦ gaussianReal 0 1))
    (hdF : Integrable (fun z : Fin k → ℝ ↦ fderiv ℝ F z (Pi.single i 1))
      (Measure.pi fun _ ↦ gaussianReal 0 1)) :
    ∫ z : Fin k → ℝ, z i * F z ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ z : Fin k → ℝ, fderiv ℝ F z (Pi.single i 1) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rcases k with _ | n
  · exact Fin.elim0 i
  · let γ₁ : Measure ℝ := gaussianReal 0 1
    let γₙ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let γ : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hmp : MeasurePreserving e.symm (γ₁.prod γₙ) γ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i).symm
    have hXF_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ p.1 * F (Fin.insertNth i p.1 p.2))
        (γ₁.prod γₙ) := by
      have h := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hXF
      refine h.congr (ae_of_all _ fun p ↦ ?_)
      simp [e]
    have hdF_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        fderiv ℝ F (Fin.insertNth i p.1 p.2) (Pi.single i 1)) (γ₁.prod γₙ) := by
      have h := (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hdF
      refine h.congr (ae_of_all _ fun p ↦ ?_)
      simp [e]
    have hae_x : ∀ᵐ y : Fin n → ℝ ∂γₙ,
        Integrable (fun t : ℝ ↦ t * F (Fin.insertNth i t y)) γ₁ :=
      hXF_prod.prod_left_ae
    have hae_d : ∀ᵐ y : Fin n → ℝ ∂γₙ,
        Integrable (fun t : ℝ ↦ fderiv ℝ F (Fin.insertNth i t y) (Pi.single i 1)) γ₁ :=
      hdF_prod.prod_left_ae
    have hlhs : ∫ z : Fin (n + 1) → ℝ, z i * F z ∂γ =
        ∫ y : Fin n → ℝ, ∫ t : ℝ, t * F (Fin.insertNth i t y) ∂γ₁ ∂γₙ := by
      rw [← hmp.integral_comp']
      calc ∫ x : ℝ × (Fin n → ℝ), e.symm x i * F (e.symm x) ∂γ₁.prod γₙ
        _ = ∫ x : ℝ × (Fin n → ℝ), x.1 * F (Fin.insertNth i x.1 x.2) ∂γ₁.prod γₙ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp [e]
        _ = ∫ y : Fin n → ℝ, ∫ t : ℝ, t * F (Fin.insertNth i t y) ∂γ₁ ∂γₙ :=
            MeasureTheory.integral_prod_symm _ hXF_prod
    have hrhs : ∫ z : Fin (n + 1) → ℝ, fderiv ℝ F z (Pi.single i 1) ∂γ =
        ∫ y : Fin n → ℝ,
          ∫ t : ℝ, fderiv ℝ F (Fin.insertNth i t y) (Pi.single i 1) ∂γ₁ ∂γₙ := by
      rw [← hmp.integral_comp']
      calc ∫ x : ℝ × (Fin n → ℝ), fderiv ℝ F (e.symm x) (Pi.single i 1) ∂γ₁.prod γₙ
        _ = ∫ x : ℝ × (Fin n → ℝ),
              fderiv ℝ F (Fin.insertNth i x.1 x.2) (Pi.single i 1) ∂γ₁.prod γₙ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp [e]
        _ = ∫ y : Fin n → ℝ,
              ∫ t : ℝ, fderiv ℝ F (Fin.insertNth i t y) (Pi.single i 1) ∂γ₁ ∂γₙ :=
            MeasureTheory.integral_prod_symm _ hdF_prod
    rw [hlhs, hrhs]
    refine integral_congr_ae ?_
    filter_upwards [hae_x, hae_d] with y hyx hyd
    have hdiff_y : Differentiable ℝ (fun t : ℝ ↦ F (Fin.insertNth i t y)) := fun t ↦
      ((hF (Fin.insertNth i t y)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_insertNth_pi i t y)).differentiableAt
    have hderiv_y : deriv (fun t : ℝ ↦ F (Fin.insertNth i t y)) =
        fun t : ℝ ↦ fderiv ℝ F (Fin.insertNth i t y) (Pi.single i 1) := by
      ext t
      exact ((hF (Fin.insertNth i t y)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_insertNth_pi i t y)).deriv
    have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
      (fun t : ℝ ↦ F (Fin.insertNth i t y)) hdiff_y hyx (by rwa [hderiv_y])
    rwa [hderiv_y] at hstein

/-- Gaussian integration by parts for linear images $Z = B G$ of a standard Gaussian vector
$G \sim \mathcal{N}(0, 1)^{\otimes m}$. -/
theorem integral_mulVec_mul_eq_sum_fderiv {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ)
    (i₀ : Fin k) (f : (Fin k → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hxf : ∀ j : Fin m, Integrable (fun y : Fin m → ℝ ↦ y j * f (B.mulVec y))
      (Measure.pi fun _ ↦ gaussianReal 0 1))
    (hdf : ∀ i : Fin k, Integrable (fun y : Fin m → ℝ ↦
      fderiv ℝ f (B.mulVec y) (Pi.single i 1))
      (Measure.pi fun _ ↦ gaussianReal 0 1)) :
    ∫ y : Fin m → ℝ, (B.mulVec y i₀) * f (B.mulVec y)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∑ i : Fin k, (B * Bᵀ) i₀ i *
        ∫ y : Fin m → ℝ, fderiv ℝ f (B.mulVec y) (Pi.single i 1)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let γₘ : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let B_clm : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) :=
    (Matrix.mulVecLin B).toContinuousLinearMap
  have hB_apply : ∀ y : Fin m → ℝ, B_clm y = B.mulVec y := fun _ ↦ rfl
  let F : (Fin m → ℝ) → ℝ := fun y ↦ f (B.mulVec y)
  have hF_diff : Differentiable ℝ F := fun y ↦
    ((hf (B.mulVec y)).hasFDerivAt.comp y B_clm.hasFDerivAt).differentiableAt
  have hF_fderiv : ∀ (y : Fin m → ℝ) (j : Fin m),
      fderiv ℝ F y (Pi.single j 1) =
        ∑ i : Fin k, B i j * fderiv ℝ f (B.mulVec y) (Pi.single i 1) := by
    intro y j
    have hd : HasFDerivAt F ((fderiv ℝ f (B.mulVec y)).comp B_clm) y :=
      (hf (B.mulVec y)).hasFDerivAt.comp y B_clm.hasFDerivAt
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hB_apply]
    have hvec : B.mulVec (Pi.single j 1 : Fin m → ℝ) =
        ∑ i : Fin k, B i j • (Pi.single i 1 : Fin k → ℝ) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hdF_int : ∀ j : Fin m, Integrable (fun y : Fin m → ℝ ↦
      fderiv ℝ F y (Pi.single j 1)) γₘ := by
    intro j
    simp_rw [hF_fderiv _ j]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hdf i).const_mul (B i j)
  have hmulVec_exp : (fun y : Fin m → ℝ ↦ (B.mulVec y i₀) * f (B.mulVec y)) =
      fun y : Fin m → ℝ ↦ ∑ j : Fin m, B i₀ j * (y j * F y) := by
    ext y
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, F]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmulVec_exp, integral_finsetSum Finset.univ fun j _ ↦ (hxf j).const_mul (B i₀ j)]
  have hstep : ∀ j : Fin m,
      ∫ y : Fin m → ℝ, B i₀ j * (y j * F y) ∂γₘ =
        ∑ i : Fin k, (B i₀ j * B i j) *
          ∫ y : Fin m → ℝ, fderiv ℝ f (B.mulVec y) (Pi.single i 1) ∂γₘ := by
    intro j
    rw [integral_const_mul, integral_coord_mul_eq_integral_fderiv_pi_gaussianReal j F hF_diff
      (hxf j) (hdF_int j)]
    simp_rw [hF_fderiv _ j]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hdf i).const_mul (B i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, Matrix.mul_apply]
  refine congrArg (· * _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.transpose_apply]

private lemma measurable_fderiv_apply_const {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (v : Fin k → ℝ) :
    Measurable (fun z : Fin k → ℝ ↦ fderiv ℝ f z v) := by
  have hlim : ∀ z : Fin k → ℝ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) * (f (z + ((n + 1 : ℝ)⁻¹) • v) - f z))
        atTop (nhds (fderiv ℝ f z v)) := by
    intro z
    have hline : HasDerivAt (fun t : ℝ ↦ f (z + t • v)) (fderiv ℝ f z v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      exact HasFDerivAt.comp_hasDerivAt 0
        (show HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) by
          simpa using (hf z).hasFDerivAt) h1
    have hsl := hline.tendsto_slope_zero
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine (hsl.comp hinv).congr fun n ↦ ?_
    simp [smul_eq_mul, inv_inv]
  refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  exact ((hf.continuous.comp (continuous_id.add continuous_const)).sub
    hf.continuous).const_mul _ |>.measurable

private lemma integrable_eval_of_integrable_coord_mul {k : ℕ} {μ : Measure (Fin k → ℝ)}
    [IsFiniteMeasure μ] (f : (Fin k → ℝ) → ℝ) (hf : Continuous f)
    (hxf : ∀ i : Fin k, Integrable (fun z : Fin k → ℝ ↦ z i * f z) μ) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_closedBall (0 : Fin k → ℝ) 1 |>.exists_bound_of_continuousOn
    hf.continuousOn
  let M₀ : ℝ := max M 0
  have hbound : ∀ z : Fin k → ℝ, ‖f z‖ ≤ M₀ + ∑ i : Fin k, ‖z i * f z‖ := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : Fin k → ℝ) 1
    · exact (hM z hz).trans (le_add_of_le_of_nonneg (le_max_left M 0)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hnorm_le : ‖z‖ ≤ ∑ i : Fin k, ‖z i‖ := by
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        intro i
        exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ i)
      have h1 : (1 : ℝ) ≤ ∑ i : Fin k, ‖z i‖ := hz.le.trans hnorm_le
      calc ‖f z‖
        _ = 1 * ‖f z‖ := (one_mul _).symm
        _ ≤ (∑ i : Fin k, ‖z i‖) * ‖f z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ∑ i : Fin k, ‖z i * f z‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul]
        _ ≤ M₀ + ∑ i : Fin k, ‖z i * f z‖ := le_add_of_nonneg_left (le_max_right M 0)
  have hint_sum : Integrable (fun z : Fin k → ℝ ↦ M₀ + ∑ i : Fin k, ‖z i * f z‖) μ :=
    (integrable_const M₀).add (integrable_finsetSum Finset.univ fun i _ ↦ (hxf i).norm)
  exact hint_sum.mono' hf.aestronglyMeasurable (ae_of_all _ hbound)

/-- **Gaussian integration by parts for differentiable functions** (`prelims.tex`,
Lemma `lem:gaussian-ipp`): if $Z = (Z_1, \dots, Z_k)$ is a centered Gaussian vector with
covariance $S \succeq 0$ and $f : \mathbb{R}^k \to \mathbb{R}$ is differentiable with integrable
derivatives and linear-times-$f$ moments, then
$\mathbb{E}[Z_{i_0} f(Z)] = \sum_{i=1}^k \mathbb{E}[Z_{i_0} Z_i] \, \mathbb{E}[\partial_i f(Z)]$. -/
theorem gaussian_ibp_differentiable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Ω → Fin k → ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosSemidef)
    (hZ : HasLaw (fun ω ↦ WithLp.toLp 2 (Z ω)) (multivariateGaussian 0 S) P)
    (i₀ : Fin k) (f : (Fin k → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hxf : ∀ i : Fin k, Integrable (fun ω ↦ Z ω i * f (Z ω)) P)
    (hdf : ∀ i : Fin k, Integrable (fun ω ↦ fderiv ℝ f (Z ω) (Pi.single i 1)) P) :
    ∫ ω, Z ω i₀ * f (Z ω) ∂P =
      ∑ i : Fin k, (∫ ω, Z ω i₀ * Z ω i ∂P) *
        ∫ ω, fderiv ℝ f (Z ω) (Pi.single i 1) ∂P := by
  let b := hS.isHermitian.eigenvectorBasis
  let ev := hS.isHermitian.eigenvalues
  let d : Fin k → ℝ := fun m ↦ Real.sqrt (ev m)
  let U : Matrix (Fin k) (Fin k) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let B : Matrix (Fin k) (Fin k) ℝ := U * Matrix.diagonal d
  let γₖ : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hBB : B * Bᵀ = S := by
    have hdiag : Matrix.diagonal d * Matrix.diagonal d =
        Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      ext i j
      simp only [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
          d]
        exact Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
      · simp [hij]
    have hU_star : star U = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc B * Bᵀ
      _ = (U * Matrix.diagonal d) * (Matrix.diagonal d * Uᵀ) := by
          simp [B, Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U := by
          rw [hdiag, hU_star]
      _ = S := by
          simpa [U, ev, Unitary.conjStarAlgAut_apply] using hS.isHermitian.spectral_theorem.symm
  have hlaw_Z : Measure.map Z P = γₖ.map (fun y : Fin k → ℝ ↦ B.mulVec y) := by
    have hmap1 : Measure.map (fun ω ↦ WithLp.toLp 2 (Z ω)) P = multivariateGaussian 0 S := hZ.map_eq
    have hpi : stdGaussian (EuclideanSpace ℝ (Fin k)) =
        γₖ.map (fun y : Fin k → ℝ ↦ ∑ m : Fin k, y m • b m) :=
      stdGaussian_eq_map_pi_orthonormalBasis b
    have hmg := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
    have hZ_eq : Z = (WithLp.equiv 2 (Fin k → ℝ)) ∘ (fun ω ↦ WithLp.toLp 2 (Z ω)) := rfl
    have hCFC : CFC.sqrt S = U * Matrix.diagonal d * star U := by
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real (ha := hS.nonneg) _ S,
        hS.1.cfc_eq]
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Real.coe_sqrt,
        Real.coe_toNNReal', U]
      congr 3
      ext m
      simp [d, ev, max_eq_left (hS.eigenvalues_nonneg m)]
    rw [hZ_eq, ← AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : Continuous (WithLp.equiv 2 (Fin k → ℝ))).measurable.aemeasurable
        hZ.aemeasurable,
      hmap1, hmg, hpi,
      Measure.map_map (by fun_prop : Continuous _).measurable
        (by fun_prop : Continuous _).measurable,
      Measure.map_map (by fun_prop : Continuous _).measurable
        (by fun_prop : Continuous _).measurable]
    congr 1
    ext y i
    simp only [Function.comp_apply, WithLp.equiv_apply, Matrix.ofLp_toEuclideanCLM, hCFC,
      WithLp.ofLp_sum, WithLp.ofLp_smul]
    have hstar : (star U).mulVec (∑ m : Fin k, y m • (b m).ofLp) = y := by
      rw [Matrix.mulVec_sum]
      ext m
      simp only [Matrix.mulVec_smul, U, b,
        Matrix.IsHermitian.star_eigenvectorUnitary_mulVec, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have hmul : (U * Matrix.diagonal d * star U).mulVec (∑ m : Fin k, y m • (b m).ofLp) =
        B.mulVec y := by
      rw [← Matrix.mulVec_mulVec, hstar]
    exact congrFun hmul i
  have hZ_meas : AEMeasurable Z P := by
    have hZ_eq : Z = (WithLp.equiv 2 (Fin k → ℝ)) ∘ (fun ω ↦ WithLp.toLp 2 (Z ω)) := rfl
    rw [hZ_eq]
    exact (by fun_prop : Continuous (WithLp.equiv 2 (Fin k → ℝ))).measurable.comp_aemeasurable
      hZ.aemeasurable
  have hB_meas : Measurable (fun y : Fin k → ℝ ↦ B.mulVec y) :=
    (Matrix.mulVecLin B).toContinuousLinearMap.continuous.measurable
  have hcoord_B : ∀ i : Fin k,
      Integrable (fun y : Fin k → ℝ ↦ (B.mulVec y i) * f (B.mulVec y)) γₖ := by
    intro i
    have hint1 : Integrable (fun z : Fin k → ℝ ↦ z i * f z) (Measure.map Z P) :=
      (integrable_map_measure ((continuous_apply i).mul hf.continuous).aestronglyMeasurable
        hZ_meas).mpr (hxf i)
    rw [hlaw_Z] at hint1
    exact (integrable_map_measure
      ((continuous_apply i).mul hf.continuous).aestronglyMeasurable
      hB_meas.aemeasurable).mp hint1
  have hxf_B : ∀ j : Fin k, Integrable (fun y : Fin k → ℝ ↦ y j * f (B.mulVec y)) γₖ := by
    intro j
    by_cases hev : ev j = 0
    · rcases k with _ | n
      · exact Fin.elim0 j
      · have hcol : ∀ i : Fin (n + 1), B i j = 0 := by
          intro i
          simp [B, d, hev, Matrix.mul_diagonal]
        have hB_upd : ∀ (t : ℝ) (y' : Fin n → ℝ),
            B.mulVec (Fin.insertNth (α := fun _ ↦ ℝ) j t y') =
              B.mulVec (Fin.insertNth (α := fun _ ↦ ℝ) j 0 y') := by
          intro t y'
          ext i
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hmj : m = j
          · subst hmj; simp [hcol i]
          · obtain ⟨m', rfl⟩ := Fin.exists_succAbove_eq hmj
            simp only [Fin.insertNth_apply_succAbove]
        let γ₁ : Measure ℝ := gaussianReal 0 1
        let γₙ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
        have hmp : MeasurePreserving e.symm (γ₁.prod γₙ) γₖ :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) j).symm
        have hg_int : Integrable (fun y' : Fin n → ℝ ↦ f (B.mulVec (Fin.insertNth j 0 y'))) γₙ := by
          have hmp_snd : MeasurePreserving (Prod.snd ∘ e) γₖ γₙ :=
            measurePreserving_snd.comp
              (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) j)
          have hcomp_eq : (fun y' : Fin n → ℝ ↦ f (B.mulVec (Fin.insertNth j 0 y'))) ∘
              (Prod.snd ∘ e) = fun y : Fin (n + 1) → ℝ ↦ f (B.mulVec y) := by
            ext y
            simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
            have hins : Fin.insertNth j (y j) (Fin.removeNth j y) = y :=
              Fin.insertNth_self_removeNth j y
            have hrem : (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ ℝ) j).symm y =
                (y j, Fin.removeNth j y) := rfl
            rw [hrem, ← hB_upd (y j) (Fin.removeNth j y), hins]
          have hB_int : Integrable (fun y : Fin (n + 1) → ℝ ↦ f (B.mulVec y)) γₖ := by
            have hint1 : Integrable f (Measure.map Z P) :=
              integrable_eval_of_integrable_coord_mul f hf.continuous fun i ↦
                (integrable_map_measure
                  ((continuous_apply i).mul hf.continuous).aestronglyMeasurable
                  hZ_meas).mpr (hxf i)
            rw [hlaw_Z] at hint1
            exact (integrable_map_measure hf.continuous.aestronglyMeasurable
              hB_meas.aemeasurable).mp hint1
          have hcont_ins : Continuous (fun y' : Fin n → ℝ ↦ f (B.mulVec (Fin.insertNth j 0 y'))) :=
            hf.continuous.comp ((Matrix.mulVecLin B).toContinuousLinearMap.continuous.comp
              (continuous_insertNth_zero j))
          rw [← hcomp_eq] at hB_int
          exact (hmp_snd.integrable_comp hcont_ins.aestronglyMeasurable).mp hB_int
        have hprod_int : Integrable
            (fun p : ℝ × (Fin n → ℝ) ↦ p.1 ^ 1 * f (B.mulVec (Fin.insertNth j 0 p.2)))
            (γ₁.prod γₙ) :=
          (integrable_pow_gaussianReal_var 1 1).mul_prod hg_int
        have hback := (hmp.integrable_comp_emb
          (g := fun y : Fin (n + 1) → ℝ ↦ y j * f (B.mulVec y))
          e.symm.measurableEmbedding).mp
          (hprod_int.congr (ae_of_all _ fun p ↦ by
            change p.1 ^ 1 * f (B.mulVec (Fin.insertNth (α := fun _ ↦ ℝ) j 0 p.2)) =
              (Fin.insertNth (α := fun _ ↦ ℝ) j p.1 p.2 j) *
                f (B.mulVec (Fin.insertNth (α := fun _ ↦ ℝ) j p.1 p.2))
            rw [pow_one, Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j p.1 p.2]
            exact congrArg (fun v ↦ p.1 * f v) (hB_upd p.1 p.2).symm))
        exact hback.congr (ae_of_all _ fun y ↦ rfl)
    · have hpos : 0 < ev j := lt_of_le_of_ne (hS.eigenvalues_nonneg j) (Ne.symm hev)
      have hd_pos : 0 < d j := Real.sqrt_pos.mpr hpos
      have hy_eq : ∀ y : Fin k → ℝ,
          y j * f (B.mulVec y) =
            ∑ i : Fin k, ((d j)⁻¹ * b j i) * ((B.mulVec y i) * f (B.mulVec y)) := by
        intro y
        have horth : ∑ i : Fin k, b j i * B.mulVec y i = d j * y j := by
          have hexp : ∑ i : Fin k, b j i * B.mulVec y i =
              ∑ m : Fin k, d m * y m * inner ℝ (b j) (b m) := by
            simp only [B, Matrix.mulVec, dotProduct, Matrix.mul_diagonal,
              EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
            calc ∑ i : Fin k, (b j).ofLp i * ∑ m : Fin k, U i m * d m * y m
              _ = ∑ i : Fin k, ∑ m : Fin k, d m * y m * ((b m).ofLp i * (b j).ofLp i) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m _ ↦ ?_
                  have hUim : U i m = (b m).ofLp i := rfl
                  rw [hUim]
                  ring
              _ = ∑ m : Fin k, ∑ i : Fin k, d m * y m * ((b m).ofLp i * (b j).ofLp i) :=
                  Finset.sum_comm
              _ = ∑ m : Fin k, d m * y m * ∑ i : Fin k, (b m).ofLp i * (b j).ofLp i := by
                  refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
          rw [hexp, Finset.sum_eq_single j]
          · rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one]
          · intro m _ hmj
            rw [orthonormal_iff_ite.mp b.orthonormal j m, ite_eq_right hmj.symm, mul_zero]
          · intro hj_mem
            exact False.elim (hj_mem (Finset.mem_univ j))
        have hyj : y j = (d j)⁻¹ * ∑ i : Fin k, b j i * B.mulVec y i := by
          rw [horth, inv_mul_cancel_left₀ hd_pos.ne']
        rw [hyj, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hy_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord_B i).const_mul _
  have hdf_B : ∀ i : Fin k, Integrable (fun y : Fin k → ℝ ↦
      fderiv ℝ f (B.mulVec y) (Pi.single i 1)) γₖ := by
    intro i
    have hmeas_fd : Measurable (fun z : Fin k → ℝ ↦ fderiv ℝ f z (Pi.single i 1)) :=
      measurable_fderiv_apply_const f hf (Pi.single i 1)
    have hint1 : Integrable (fun z : Fin k → ℝ ↦ fderiv ℝ f z (Pi.single i 1)) (Measure.map Z P) :=
      (integrable_map_measure hmeas_fd.aestronglyMeasurable hZ_meas).mpr (hdf i)
    rw [hlaw_Z] at hint1
    exact (integrable_map_measure hmeas_fd.aestronglyMeasurable hB_meas.aemeasurable).mp hint1
  have hlhs : ∫ ω, Z ω i₀ * f (Z ω) ∂P =
      ∫ y : Fin k → ℝ, (B.mulVec y i₀) * f (B.mulVec y) ∂γₖ := by
    have h1 := integral_map hZ_meas
      ((continuous_apply i₀).mul hf.continuous).aestronglyMeasurable
    have h2 := integral_map (μ := γₖ) hB_meas.aemeasurable
      ((continuous_apply i₀).mul hf.continuous).aestronglyMeasurable
    change ∫ ω, ((fun p : Fin k → ℝ ↦ p i₀) * f) (Z ω) ∂P =
      ∫ y : Fin k → ℝ, ((fun p : Fin k → ℝ ↦ p i₀) * f) (B.mulVec y) ∂γₖ
    rw [← h1, hlaw_Z, h2]
  have hcov_eq : ∀ i : Fin k, ∫ ω, Z ω i₀ * Z ω i ∂P = (B * Bᵀ) i₀ i := by
    intro i
    have h1 := integral_map hZ_meas
      ((continuous_apply i₀).mul (continuous_apply i)).aestronglyMeasurable
    have h2 := integral_map (μ := γₖ) hB_meas.aemeasurable
      ((continuous_apply i₀).mul (continuous_apply i)).aestronglyMeasurable
    have hZ_B : ∫ ω, Z ω i₀ * Z ω i ∂P =
        ∫ y : Fin k → ℝ, (B.mulVec y i₀) * (B.mulVec y i) ∂γₖ := by
      change ∫ ω, ((fun p : Fin k → ℝ ↦ p i₀) * (fun p : Fin k → ℝ ↦ p i)) (Z ω) ∂P =
        ∫ y : Fin k → ℝ, ((fun p : Fin k → ℝ ↦ p i₀) * (fun p : Fin k → ℝ ↦ p i)) (B.mulVec y) ∂γₖ
      rw [← h1, hlaw_Z, h2]
    rw [hZ_B]
    have hfd_proj : ∀ (z : Fin k → ℝ) (j : Fin k),
        fderiv ℝ (fun x : Fin k → ℝ ↦ x i) z (Pi.single j 1) = if j = i then 1 else 0 := by
      intro z j
      rw [(hasFDerivAt_apply i z).fderiv]
      simp [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
    have hxf_proj : ∀ j : Fin k,
        Integrable (fun y : Fin k → ℝ ↦ y j * B.mulVec y i) γₖ := by
      intro j
      have hlin : (fun y : Fin k → ℝ ↦ y j * B.mulVec y i) =
          fun y : Fin k → ℝ ↦ ∑ m : Fin k, B i m * (y j * y m) := by
        ext y
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hlin]
      refine integrable_finsetSum Finset.univ fun m _ ↦ ?_
      have hint_sq : ∀ r : Fin k, Integrable (fun y : Fin k → ℝ ↦ y r ^ 2) γₖ := by
        intro r
        have hmp := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) r
        have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
        exact (hmp.integrable_comp hcont.aestronglyMeasurable).mpr
          (integrable_pow_gaussianReal_var 2 1)
      have hint_prod : Integrable (fun y : Fin k → ℝ ↦ y j * y m) γₖ := by
        refine ((hint_sq j).add (hint_sq m)).mono'
          ((continuous_apply j).mul (continuous_apply m)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
        nlinarith [sq_nonneg (|y j| - |y m|), sq_abs (y j), sq_abs (y m)]
      exact hint_prod.const_mul _
    have hdf_proj : ∀ j : Fin k,
        Integrable
          (fun y : Fin k → ℝ ↦ fderiv ℝ (fun x : Fin k → ℝ ↦ x i) (B.mulVec y) (Pi.single j 1))
          γₖ := by
      intro j
      simp_rw [hfd_proj]
      exact integrable_const _
    have hdiff_proj : Differentiable ℝ (fun x : Fin k → ℝ ↦ x i) := fun x ↦
      differentiableAt_apply i x
    have hibp_proj := integral_mulVec_mul_eq_sum_fderiv B i₀ (fun x : Fin k → ℝ ↦ x i)
      hdiff_proj hxf_proj hdf_proj
    rw [hibp_proj]
    simp_rw [hfd_proj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  have hdf_eq : ∀ i : Fin k,
      ∫ ω, fderiv ℝ f (Z ω) (Pi.single i 1) ∂P =
        ∫ y : Fin k → ℝ, fderiv ℝ f (B.mulVec y) (Pi.single i 1) ∂γₖ := by
    intro i
    have hmeas_fd : Measurable (fun z : Fin k → ℝ ↦ fderiv ℝ f z (Pi.single i 1)) :=
      measurable_fderiv_apply_const f hf (Pi.single i 1)
    have h1 := integral_map hZ_meas hmeas_fd.aestronglyMeasurable
    have h2 := integral_map (μ := γₖ) hB_meas.aemeasurable hmeas_fd.aestronglyMeasurable
    change ∫ ω, (fun z : Fin k → ℝ ↦ fderiv ℝ f z (Pi.single i 1)) (Z ω) ∂P = _
    rw [← h1, hlaw_Z, h2]
  rw [hlhs, integral_mulVec_mul_eq_sum_fderiv B i₀ f hf hxf_B hdf_B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcov_eq i, hdf_eq i]

private lemma differentiable_eval_mvPolynomial {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Differentiable ℝ (fun z : Fin k → ℝ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hconst : (fun z : Fin k → ℝ ↦ MvPolynomial.eval z (MvPolynomial.C c)) = fun _ ↦ c := by
      ext z; simp
    rw [hconst]
    exact differentiable_const c
  | add p q hp hq =>
    have hadd : (fun z : Fin k → ℝ ↦ MvPolynomial.eval z (p + q)) =
        fun z ↦ MvPolynomial.eval z p + MvPolynomial.eval z q := by
      ext z; simp
    rw [hadd]
    exact hp.add hq
  | mul_X p j hp =>
    have hmul : (fun z : Fin k → ℝ ↦ MvPolynomial.eval z (p * MvPolynomial.X j)) =
        fun z ↦ MvPolynomial.eval z p * z j := by
      ext z; simp
    rw [hmul]
    exact hp.mul (fun z ↦ differentiableAt_apply j z)

private lemma fderiv_eval_mvPolynomial_single {k : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (z : Fin k → ℝ) (i : Fin k) :
    fderiv ℝ (fun x : Fin k → ℝ ↦ MvPolynomial.eval x p) z (Pi.single i 1) =
      MvPolynomial.eval z (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hconst : (fun x : Fin k → ℝ ↦ MvPolynomial.eval x (MvPolynomial.C c)) = fun _ ↦ c := by
      ext x; simp
    rw [hconst, fderiv_const_apply]
    simp
  | add p q hp hq =>
    have hadd : (fun x : Fin k → ℝ ↦ MvPolynomial.eval x (p + q)) =
        (fun x ↦ MvPolynomial.eval x p) + (fun x ↦ MvPolynomial.eval x q) := by
      ext x; simp
    rw [hadd, fderiv_add (differentiable_eval_mvPolynomial p z)
      (differentiable_eval_mvPolynomial q z), FunLike.coe_add, Pi.add_apply, hp, hq,
      map_add, map_add]
  | mul_X p j hp =>
    have hmul : (fun x : Fin k → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X j)) =
        (fun x : Fin k → ℝ ↦ MvPolynomial.eval x p) * (fun x : Fin k → ℝ ↦ x j) := by
      ext x; simp
    have hxj : HasFDerivAt (fun x : Fin k → ℝ ↦ x j) (ContinuousLinearMap.proj (R := ℝ) j) z :=
      hasFDerivAt_apply j z
    have hprod := (differentiable_eval_mvPolynomial p z).hasFDerivAt.mul hxj
    rw [hmul, hprod.fderiv]
    simp only [FunLike.coe_add, smul_apply, Pi.add_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hp, MvPolynomial.pderiv_mul,
      map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X,
      Pi.single_apply, apply_ite (MvPolynomial.eval z), map_one, map_zero]
    ring

private lemma integrable_eval_mvPolynomial_pi_gaussianReal {k : ℕ}
    (p : MvPolynomial (Fin k) ℝ) :
    Integrable (fun y : Fin k → ℝ ↦ MvPolynomial.eval y p)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    have hmon : (fun y : Fin k → ℝ ↦ MvPolynomial.eval y (MvPolynomial.monomial s c)) =
        fun y ↦ c * ∏ i : Fin k, y i ^ s i := by
      ext y; simp [MvPolynomial.eval_monomial]
    rw [hmon]
    have hprod : Integrable (fun y : Fin k → ℝ ↦ ∏ i : Fin k, y i ^ s i)
        (Measure.pi fun _ ↦ gaussianReal 0 1) :=
      MeasureTheory.Integrable.fintype_prod (f := fun i (t : ℝ) ↦ t ^ s i)
        fun i ↦ integrable_pow_gaussianReal_var (s i) 1
    exact hprod.const_mul c
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun y ↦ (map_add _ _ _).symm)

/-- **Gaussian integration by parts for multivariate polynomials** (`prelims.tex`,
Lemma `lem:gaussian-ipp`): if $Z = (Z_1, \dots, Z_k)$ is a centered Gaussian vector with
covariance $S \succeq 0$ and $p \in \mathbb{R}[X_1, \dots, X_k]$, then
$\mathbb{E}[Z_{i_0} p(Z)] = \sum_{i=1}^k \mathbb{E}[Z_{i_0} Z_i] \, \mathbb{E}[\partial_i p(Z)]$. -/
theorem gaussian_ibp_mvPolynomial {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : Ω → Fin k → ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.PosSemidef)
    (hZ : HasLaw (fun ω ↦ WithLp.toLp 2 (Z ω)) (multivariateGaussian 0 S) P)
    (i₀ : Fin k) (p : MvPolynomial (Fin k) ℝ) :
    ∫ ω, Z ω i₀ * MvPolynomial.eval (Z ω) p ∂P =
      ∑ i : Fin k, (∫ ω, Z ω i₀ * Z ω i ∂P) *
        ∫ ω, MvPolynomial.eval (Z ω) (MvPolynomial.pderiv i p) ∂P := by
  let B : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S
  let γₖ : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hlaw_Z : Measure.map Z P = γₖ.map (fun y : Fin k → ℝ ↦ B.mulVec y) := by
    have hmap1 : Measure.map (fun ω ↦ WithLp.toLp 2 (Z ω)) P = multivariateGaussian 0 S := hZ.map_eq
    have hpi : stdGaussian (EuclideanSpace ℝ (Fin k)) =
        γₖ.map (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
      (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin k)).symm
    have hmg := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
    have hZ_eq : Z = (WithLp.equiv 2 (Fin k → ℝ)) ∘ (fun ω ↦ WithLp.toLp 2 (Z ω)) := rfl
    rw [hZ_eq, ← AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : Continuous (WithLp.equiv 2 (Fin k → ℝ))).measurable.aemeasurable
        hZ.aemeasurable,
      hmap1, hmg, hpi,
      Measure.map_map (by fun_prop : Continuous _).measurable
        (by fun_prop : Continuous _).measurable,
      Measure.map_map (by fun_prop : Continuous _).measurable
        (by fun_prop : Continuous _).measurable]
    congr 1
  have hZ_meas : AEMeasurable Z P := by
    have hZ_eq : Z = (WithLp.equiv 2 (Fin k → ℝ)) ∘ (fun ω ↦ WithLp.toLp 2 (Z ω)) := rfl
    rw [hZ_eq]
    exact (by fun_prop : Continuous (WithLp.equiv 2 (Fin k → ℝ))).measurable.comp_aemeasurable
      hZ.aemeasurable
  have hB_meas : Measurable (fun y : Fin k → ℝ ↦ B.mulVec y) :=
    (Matrix.mulVecLin B).toContinuousLinearMap.continuous.measurable
  have hint_poly : ∀ q : MvPolynomial (Fin k) ℝ,
      Integrable (fun ω ↦ MvPolynomial.eval (Z ω) q) P := by
    intro q
    let qB : MvPolynomial (Fin k) ℝ :=
      MvPolynomial.aeval
        (fun i : Fin k ↦ ∑ j : Fin k, MvPolynomial.C (B i j) * MvPolynomial.X j) q
    have hqB_eq : ∀ y : Fin k → ℝ, MvPolynomial.eval (B.mulVec y) q = MvPolynomial.eval y qB := by
      intro y
      induction q using MvPolynomial.induction_on with
      | C c => simp [qB]
      | add p₁ p₂ hp₁ hp₂ => simp [qB, hp₁, hp₂]
      | mul_X p₁ i hp₁ => simp [qB, hp₁, Matrix.mulVec, dotProduct]
    have hcont : Continuous (fun z : Fin k → ℝ ↦ MvPolynomial.eval z q) :=
      (differentiable_eval_mvPolynomial q).continuous
    have hint_B : Integrable (fun z : Fin k → ℝ ↦ MvPolynomial.eval z q)
        (γₖ.map (fun y : Fin k → ℝ ↦ B.mulVec y)) := by
      rw [integrable_map_measure hcont.aestronglyMeasurable hB_meas.aemeasurable]
      exact (integrable_eval_mvPolynomial_pi_gaussianReal qB).congr
        (ae_of_all _ fun y ↦ (hqB_eq y).symm)
    rw [← hlaw_Z] at hint_B
    exact (integrable_map_measure hcont.aestronglyMeasurable hZ_meas).mp hint_B
  have hxf : ∀ i : Fin k, Integrable (fun ω ↦ Z ω i * MvPolynomial.eval (Z ω) p) P := by
    intro i
    exact (hint_poly (MvPolynomial.X i * p)).congr (ae_of_all _ fun ω ↦ by simp)
  have hdf : ∀ i : Fin k, Integrable
      (fun ω ↦ fderiv ℝ (fun z : Fin k → ℝ ↦ MvPolynomial.eval z p) (Z ω) (Pi.single i 1)) P := by
    intro i
    exact (hint_poly (MvPolynomial.pderiv i p)).congr
      (ae_of_all _ fun ω ↦ (fderiv_eval_mvPolynomial_single p (Z ω) i).symm)
  rw [gaussian_ibp_differentiable Z S hS hZ i₀ (fun z ↦ MvPolynomial.eval z p)
    (differentiable_eval_mvPolynomial p) hxf hdf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [fderiv_eval_mvPolynomial_single]

end GaussianIBP

end Papers.arxiv_2404_07881

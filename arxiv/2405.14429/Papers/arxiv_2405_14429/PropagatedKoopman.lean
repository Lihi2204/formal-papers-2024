module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Philipp, Manuel Schaller, Karl
   Worthmann, Sebastian Peitz, Feliks Nüske, "Invariance of Gaussian RKHSs under Koopman
   operators of stochastic differential equations with constant matrix coefficients",
   arXiv:2405.14429, https://arxiv.org/abs/2405.14429. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14429.GaussianKernels
public import Papers.arxiv_2405_14429.OrnsteinUhlenbeck

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Dense $L^2(\mu)$ Embedding and Propagated-Covariance Koopman Action

This module formalizes the injective, dense, continuous embedding of a Gaussian reproducing
kernel Hilbert space $\mathbb{H}_C$ into $L^2(\mu)$ and the bounded action of the
Ornstein–Uhlenbeck Koopman operator $K^t : \mathbb{H}_C \toL[\mathbb{R}] \mathbb{H}_{C_t}$ into
the propagated-covariance Gaussian RKHS $\mathbb{H}_{C_t}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_14429.gaussianToL2CLM`,
  `Papers.arxiv_2405_14429.injective_gaussianToL2CLM`,
  `Papers.arxiv_2405_14429.denseRange_gaussianToL2CLM`: injective, dense, continuous embedding of
  `GaussianRKHS C` into `Lp ℝ 2 (ouStationaryMeasure A B)` of operator norm at most `1`.
* `Papers.arxiv_2405_14429.propagatedCov`, `Papers.arxiv_2405_14429.propagatedNormFactor`,
  `Papers.arxiv_2405_14429.ouKoopmanToPropagatedCLM`: the propagated covariance matrix
  $C_t = [e^{-At}(C^2 + 2\Sigma(t))e^{-A^\top t}]^{1/2}$, scaling factor
  $\tau_t = \det C / \det(C^2 + 2\Sigma(t))^{1/2}$, and bounded Koopman operator
  $K^t : \mathbb{H}_C \toL[\mathbb{R}] \mathbb{H}_{C_t}$ with operator norm at most $\tau_t^{1/2}$.
* `Papers.arxiv_2405_14429.ouKoopmanToPropagatedCLM_gaussianKerFun`,
  `Papers.arxiv_2405_14429.opNorm_ouKoopmanToPropagatedCLM_le`,
  `Papers.arxiv_2405_14429.ouKoopmanToPropagatedCLM_apply_eq`,
  `Papers.arxiv_2405_14429.gaussianToL2CLM_ouKoopmanToPropagatedCLM`: feature-vector formula,
  operator-norm bound, pointwise agreement with `ouKoopmanFun`, and $L^2(\mu)$ intertwining.

## Source correspondence

* Section 3, Lemma 3.1 (`main.tex`, lines 358–371):
  `gaussianToL2CLM`, `injective_gaussianToL2CLM`, `denseRange_gaussianToL2CLM`.
* Section 4, Proposition 4.1 (`\label{p:immer}`, Eq. `\label{e:diss}`, lines 476–504):
  `propagatedCov`, `propagatedNormFactor`, `ouKoopmanToPropagatedCLM`,
  `ouKoopmanToPropagatedCLM_gaussianKerFun`, `opNorm_ouKoopmanToPropagatedCLM_le`,
  `ouKoopmanToPropagatedCLM_apply_eq`, `gaussianToL2CLM_ouKoopmanToPropagatedCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Topology
open scoped ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_14429

/-! ### 1. Dense and Continuous Embedding of `GaussianRKHS C` into $L^2(\mu)$ (Lemma 3.1) -/

section L2Embedding

variable {d m : Type} [Fintype d] [DecidableEq d] [Fintype m]

private lemma memLp_gaussianRKHS (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ)
    (f : GaussianRKHS C) :
    MemLp (⇑f) 2 (ouStationaryMeasure A B) := by
  refine MemLp.of_bound (continuous_coe_gaussianRKHS f).aestronglyMeasurable ‖f‖ ?_
  exact ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm f x

/-- Canonical continuous linear embedding $\iota_C : \mathbb{H}_C \toL[\mathbb{R}] L^2(\mu)$ of
`GaussianRKHS C` into `Lp ℝ 2 (ouStationaryMeasure A B)`. -/
def gaussianToL2CLM (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ) :
    GaussianRKHS C →L[ℝ] Lp ℝ 2 (ouStationaryMeasure A B) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_gaussianRKHS A B C f).toLp (⇑f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_gaussianRKHS A B C (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_gaussianRKHS A B C f).toLp (⇑f))
            ((memLp_gaussianRKHS A B C g).toLp (⇑g)),
          (memLp_gaussianRKHS A B C f).coeFn_toLp,
          (memLp_gaussianRKHS A B C g).coeFn_toLp] with x hfg hsum hf hg
        rw [hfg, hsum, Pi.add_apply, hf, hg, RKHS.coe_add, Pi.add_apply]
      map_smul' := fun r f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_gaussianRKHS A B C (r • f)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_gaussianRKHS A B C f).toLp (⇑f)),
          (memLp_gaussianRKHS A B C f).coeFn_toLp] with x hrf hsmul hf
        rw [hrf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, RKHS.coe_smul, Pi.smul_apply] }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp]
      have hconst : eLpNorm (fun _ : EuclideanSpace ℝ d ↦ ‖f‖) 2 (ouStationaryMeasure A B) ≤
          ENNReal.ofReal ‖f‖ := by
        rw [eLpNorm_const (‖f‖) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (IsProbabilityMeasure.ne_zero (ouStationaryMeasure A B))]
        simp
      have hmono : eLpNorm (⇑f) 2 (ouStationaryMeasure A B) ≤
          eLpNorm (fun _ : EuclideanSpace ℝ d ↦ ‖f‖) 2 (ouStationaryMeasure A B) :=
        eLpNorm_mono_ae (continuous_coe_gaussianRKHS f).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg f)]
          exact abs_apply_le_norm f x)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans hconst)).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg f)))

/-- Almost-everywhere agreement of `gaussianToL2CLM A B C f` with the continuous function `⇑f`. -/
@[simp]
theorem gaussianToL2CLM_coeFn_ae (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ)
    (f : GaussianRKHS C) :
    (gaussianToL2CLM A B C f : EuclideanSpace ℝ d → ℝ) =ᵐ[ouStationaryMeasure A B] ⇑f :=
  (memLp_gaussianRKHS A B C f).coeFn_toLp

/-- Operator norm bound `‖gaussianToL2CLM A B C‖ ≤ 1`. -/
theorem norm_gaussianToL2CLM_le_one (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ) :
    ‖gaussianToL2CLM A B C‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise $L^2(\mu)$ norm bound `‖gaussianToL2CLM A B C f‖ ≤ ‖f‖`. -/
theorem norm_gaussianToL2CLM_apply_le (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ)
    (f : GaussianRKHS C) :
    ‖gaussianToL2CLM A B C f‖ ≤ ‖f‖ :=
  ((gaussianToL2CLM A B C).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_gaussianToL2CLM_le_one A B C))

/-- **Injectivity of the embedding $\mathbb{H}_C \hookrightarrow L^2(\mu)$**: when $A$ is Hurwitz
stable and $(A, B)$ is controllable, $\mu$ has full support on $\mathbb{R}^d$, so continuous
functions in `GaussianRKHS C` are uniquely determined by their $L^2(\mu)$ equivalence classes. -/
theorem injective_gaussianToL2CLM {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) (C : Matrix d d ℝ) :
    Function.Injective (gaussianToL2CLM A B C) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hae : (⇑f : EuclideanSpace ℝ d → ℝ) =ᵐ[ouStationaryMeasure A B] (fun _ ↦ (0 : ℝ)) :=
    (gaussianToL2CLM_coeFn_ae A B C f).symm.trans (by rw [hf]; exact Lp.coeFn_zero _ _ _)
  have : (ouStationaryMeasure A B).IsOpenPosMeasure :=
    isOpenPosMeasure_ouStationaryMeasure hA hctrl
  have hfun : (⇑f : EuclideanSpace ℝ d → ℝ) = fun _ ↦ (0 : ℝ) :=
    (Continuous.ae_eq_iff_eq (ouStationaryMeasure A B)
      (continuous_coe_gaussianRKHS f) continuous_const).mp hae
  exact RKHS.ext fun x ↦ by simp [congrFun hfun x]

private lemma fourierIntegral_gaussianKernel_ne_zero {C : Matrix d d ℝ} (hC : C.PosDef)
    (ξ : EuclideanSpace ℝ d) :
    (∫ z : EuclideanSpace ℝ d,
      Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 z : ℂ)) ≠ 0 := by
  let S : Matrix d d ℝ := (1 / 2 : ℝ) • (1 : Matrix d d ℝ)
  have hS_pd : S.PosDef := Matrix.PosDef.one.smul (by positivity)
  let γ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ d) S
  have hγ_dens : γ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd 0
  have hS_det : S.det = (1 / 2 : ℝ) ^ Fintype.card d := by
    simp [S]
  have hS_inv : S⁻¹ = (2 : ℝ) • (1 : Matrix d d ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [S, smul_smul]
  have hpdf_eq : ∀ u : EuclideanSpace ℝ d,
      (TauCeti.Probability.multivariateGaussianPDF 0 S u).toReal =
        Real.pi ^ (-(Fintype.card d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2) := fun u ↦ by
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.multivariateGaussianPDFReal_def, hS_det, hS_inv]
    have hquad : ⟪u - 0, ((2 : ℝ) • (1 : Matrix d d ℝ)).toEuclideanLin (u - 0)⟫ =
        2 * ‖u‖ ^ 2 := by
      rw [sub_zero, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply,
        LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only
    rw [hquad]
    have hpow : (2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) *
        ((1 / 2 : ℝ) ^ Fintype.card d) ^ (-(1 : ℝ) / 2) =
        Real.pi ^ (-(Fintype.card d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_mul (by positivity),
        show (Fintype.card d : ℝ) * (-(1 : ℝ) / 2) = -(Fintype.card d : ℝ) / 2 by ring,
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring
    rw [hpow, show -(2 * ‖u‖ ^ 2) / 2 = -‖u‖ ^ 2 by ring]
  have hchar_ne : charFun γ ((Cᵀ).toEuclideanLin ξ) ≠ 0 := by
    rw [charFun_multivariateGaussian hS_pd.posSemidef]
    exact Complex.exp_ne_zero _
  have hchar_int : charFun γ ((Cᵀ).toEuclideanLin ξ) =
      ∫ u : EuclideanSpace ℝ d,
        Complex.exp ((⟪u, (Cᵀ).toEuclideanLin ξ⟫ : ℂ) * Complex.I) *
          ((Real.pi ^ (-(Fintype.card d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2) : ℝ) : ℂ) := by
    rw [charFun_apply, hγ_dens, integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (ae_of_all _ fun u ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S u)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [hpdf_eq u, Complex.real_smul, mul_comm]
  let e : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    Matrix.toEuclideanCLE C hC.det_pos.ne'
  have hcont_int : Continuous fun z : EuclideanSpace ℝ d ↦
      Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 z : ℂ) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).mul
      (Complex.continuous_ofReal.comp
        ((continuous_uncurry_gaussianKernel C).comp (continuous_const.prodMk continuous_id)))
  have hmap : Measure.map (e : EuclideanSpace ℝ d → EuclideanSpace ℝ d) volume =
      ENNReal.ofReal |(e : EuclideanSpace ℝ d →ₗ[ℝ] EuclideanSpace ℝ d).det⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero
  have hdet_e : (e : EuclideanSpace ℝ d →ₗ[ℝ] EuclideanSpace ℝ d).det = C.det :=
    Matrix.det_toEuclideanCLE C hC.det_pos.ne'
  have hcov : (∫ z : EuclideanSpace ℝ d,
      Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 z : ℂ)) =
      C.det • (∫ u : EuclideanSpace ℝ d,
        Complex.exp ((⟪e u, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 (e u) : ℂ)) := by
    have hm := integral_map (e.continuous.measurable.aemeasurable (μ := volume))
      hcont_int.aestronglyMeasurable
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), hdet_e,
      abs_inv, abs_of_pos hC.det_pos] at hm
    rw [← hm, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hC.det_pos.ne', one_smul]
  have hker_eu : ∀ u : EuclideanSpace ℝ d, gaussianKernel C 0 (e u) = Real.exp (-‖u‖ ^ 2) := by
    intro u
    rw [gaussianKernel_apply, zero_sub, map_neg, norm_neg]
    have hcancel : C⁻¹.toEuclideanLin (e u) = u := by
      have hinv_mul : C⁻¹ * C = 1 :=
        Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
      rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hinv_mul, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hcancel]
  have hadj : ∀ u : EuclideanSpace ℝ d, ⟪e u, ξ⟫ = ⟪u, (Cᵀ).toEuclideanLin ξ⟫ := fun u ↦ by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) C
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have h1 := LinearMap.adjoint_inner_left C.toEuclideanLin u ξ
    rw [← h] at h1
    simpa [e, Matrix.toEuclideanCLE_apply, real_inner_comm] using h1.symm
  rw [hcov, Complex.real_smul]
  have hscale : (∫ u : EuclideanSpace ℝ d,
      Complex.exp ((⟪e u, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 (e u) : ℂ)) =
      ((Real.pi ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
        charFun γ ((Cᵀ).toEuclideanLin ξ) := by
    rw [hchar_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [hadj u, hker_eu u, Complex.ofReal_mul, Complex.ofReal_exp]
    have hpi : ((Real.pi ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.pi ^ (-(Fintype.card d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
      have hexp0 : (Fintype.card d : ℝ) / 2 + -(Fintype.card d : ℝ) / 2 = 0 := by ring
      rw [hexp0, Real.rpow_zero, Complex.ofReal_one]
    calc Complex.exp ((⟪u, (Cᵀ).toEuclideanLin ξ⟫ : ℂ) * Complex.I) *
          Complex.exp ((-‖u‖ ^ 2 : ℝ) : ℂ)
        = (((Real.pi ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.pi ^ (-(Fintype.card d : ℝ) / 2) : ℝ) : ℂ)) *
            (Complex.exp ((⟪u, (Cᵀ).toEuclideanLin ξ⟫ : ℂ) * Complex.I) *
              Complex.exp ((-‖u‖ ^ 2 : ℝ) : ℂ)) := by rw [hpi, one_mul]
      _ = ((Real.pi ^ ((Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp ((⟪u, (Cᵀ).toEuclideanLin ξ⟫ : ℂ) * Complex.I) *
              (((Real.pi ^ (-(Fintype.card d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp ((-‖u‖ ^ 2 : ℝ) : ℂ))) := by ring
  rw [hscale]
  refine mul_ne_zero (by exact_mod_cast hC.det_pos.ne')
    (mul_ne_zero ?_ hchar_ne)
  exact_mod_cast (Real.rpow_pos_of_pos Real.pi_pos _).ne'

omit [DecidableEq d] in
private lemma ae_eq_zero_of_fourierIntegral_eq_zero {ψ : EuclideanSpace ℝ d → ℝ}
    (hψ_meas : Measurable ψ) (hψ_int : Integrable ψ volume)
    (hfourier : ∀ ξ : EuclideanSpace ℝ d,
      (∫ y : EuclideanSpace ℝ d,
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ y : ℂ)) = 0) :
    ψ =ᵐ[volume] 0 := by
  let ψ_pos : EuclideanSpace ℝ d → ℝ := fun y ↦ max (ψ y) 0
  let ψ_neg : EuclideanSpace ℝ d → ℝ := fun y ↦ max (-ψ y) 0
  have hψ_pos_meas : Measurable ψ_pos := hψ_meas.max measurable_const
  have hψ_neg_meas : Measurable ψ_neg := hψ_meas.neg.max measurable_const
  have hψ_pos_int : Integrable ψ_pos volume := hψ_int.pos_part
  have hψ_neg_int : Integrable ψ_neg volume := hψ_int.neg_part
  let ν_pos : Measure (EuclideanSpace ℝ d) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (ψ_pos y))
  let ν_neg : Measure (EuclideanSpace ℝ d) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (ψ_neg y))
  have : IsFiniteMeasure ν_pos :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ le_max_right _ _)).mp
        hψ_pos_int.hasFiniteIntegral⟩
  have : IsFiniteMeasure ν_neg :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ le_max_right _ _)).mp
        hψ_neg_int.hasFiniteIntegral⟩
  have hchar_eq : ν_pos = ν_neg := by
    apply Measure.ext_of_charFun
    funext ξ
    have hc_pos : charFun ν_pos ξ = ∫ y : EuclideanSpace ℝ d,
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ_pos y : ℂ) := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hψ_pos_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm]
    have hc_neg : charFun ν_neg ξ = ∫ y : EuclideanSpace ℝ d,
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ_neg y : ℂ) := by
      rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hψ_neg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm]
    have hi_pos : Integrable (fun y : EuclideanSpace ℝ d ↦
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ_pos y : ℂ)) volume := by
      refine hψ_pos_int.mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable).mul hψ_pos_int.ofReal.aestronglyMeasurable
      · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact (abs_of_nonneg (le_max_right _ _)).le
    have hi_neg : Integrable (fun y : EuclideanSpace ℝ d ↦
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ_neg y : ℂ)) volume := by
      refine hψ_neg_int.mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable).mul hψ_neg_int.ofReal.aestronglyMeasurable
      · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact (abs_of_nonneg (le_max_right _ _)).le
    rw [hc_pos, hc_neg, ← sub_eq_zero, ← integral_sub hi_pos hi_neg]
    have hsub_eq : (fun y : EuclideanSpace ℝ d ↦
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ_pos y : ℂ) -
          Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ_neg y : ℂ)) =
        fun y ↦ Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ y : ℂ) := by
      ext y
      have hdecomp : ψ_pos y - ψ_neg y = ψ y := max_zero_sub_eq_self (ψ y)
      rw [← mul_sub, ← Complex.ofReal_sub, hdecomp]
    rw [hsub_eq]
    exact hfourier ξ
  have hdens_eq : (fun y ↦ ENNReal.ofReal (ψ_pos y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (ψ_neg y) :=
    (withDensity_eq_iff_of_sigmaFinite
      hψ_pos_meas.ennreal_ofReal.aemeasurable hψ_neg_meas.ennreal_ofReal.aemeasurable).mp hchar_eq
  filter_upwards [hdens_eq] with y hy
  have hreal := congrArg ENNReal.toReal hy
  rw [ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)] at hreal
  rw [Pi.zero_apply, ← max_zero_sub_eq_self (ψ y)]
  exact sub_eq_zero.mpr hreal

/-- **Density of `GaussianRKHS C` in $L^2(\mu)$ (Lemma 3.1)**: for Hurwitz-stable $A$, controllable
$(A, B)$, and positive-definite $C$, the range of `gaussianToL2CLM A B C` is dense in
`Lp ℝ 2 (ouStationaryMeasure A B)`. -/
theorem denseRange_gaussianToL2CLM {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) :
    DenseRange (gaussianToL2CLM A B C) := by
  rw [denseRange_iff_closure_range]
  change closure (LinearMap.range (gaussianToL2CLM A B C).toLinearMap :
    Set (Lp ℝ 2 (ouStationaryMeasure A B))) = Set.univ
  have hcl_top : (LinearMap.range (gaussianToL2CLM A B C).toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg
    let μ := ouStationaryMeasure A B
    let ρ := TauCeti.Probability.multivariateGaussianPDF 0 (ouStationaryCov A B)
    have hμ_dens : μ = volume.withDensity ρ := ouStationaryMeasure_eq_withDensity hA hctrl
    have hker_zero : ∀ x : EuclideanSpace ℝ d,
        (∫ y : EuclideanSpace ℝ d, gaussianKernel C x y * (g y) ∂μ) = 0 := by
      intro x
      have hinner := hg (gaussianToL2CLM A B C (gaussianKerFun C x))
        (subset_closure (s := (LinearMap.range (gaussianToL2CLM A B C).toLinearMap :
          Set (Lp ℝ 2 (ouStationaryMeasure A B)))) ⟨gaussianKerFun C x, rfl⟩)
      rw [L2.inner_def] at hinner
      have hae := gaussianToL2CLM_coeFn_ae A B C (gaussianKerFun C x)
      have hint_eq : (∫ y : EuclideanSpace ℝ d,
          inner ℝ ((gaussianToL2CLM A B C (gaussianKerFun C x) :
            EuclideanSpace ℝ d → ℝ) y) ((g : EuclideanSpace ℝ d → ℝ) y) ∂μ) =
          ∫ y : EuclideanSpace ℝ d, gaussianKernel C x y * (g : EuclideanSpace ℝ d → ℝ) y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        rw [hy, gaussianKerFun_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      rwa [hint_eq] at hinner
    let ψ : EuclideanSpace ℝ d → ℝ := fun y ↦ (g : EuclideanSpace ℝ d → ℝ) y * (ρ y).toReal
    have hρ_meas : Measurable ρ :=
      TauCeti.Probability.measurable_multivariateGaussianPDF 0 (ouStationaryCov A B)
    have hψ_meas : Measurable ψ :=
      (Lp.stronglyMeasurable g).measurable.mul hρ_meas.ennreal_toReal
    have hρ_lt_top : ∀ᵐ y ∂volume, ρ y < ⊤ :=
      ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0
        (ouStationaryCov A B) y
    have hg_int_μ : Integrable (g : EuclideanSpace ℝ d → ℝ) μ := (Lp.memLp g).integrable one_le_two
    have hψ_int : Integrable ψ volume := by
      rw [hμ_dens] at hg_int_μ
      exact ((integrable_withDensity_iff_integrable_smul' hρ_meas hρ_lt_top).mp hg_int_μ).congr
        (ae_of_all _ fun y ↦ by simp [ψ, smul_eq_mul, mul_comm])
    have hconv_zero : ∀ x : EuclideanSpace ℝ d,
        (∫ y : EuclideanSpace ℝ d, gaussianKernel C 0 (x - y) * ψ y) = 0 := by
      intro x
      have hk0 := hker_zero x
      rw [hμ_dens, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt_top] at hk0
      refine Eq.trans ?_ hk0
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hker_shift : gaussianKernel C 0 (x - y) = gaussianKernel C x y := by
        simp [gaussianKernel_apply, norm_sub_rev]
      rw [hker_shift, smul_eq_mul]
      dsimp [ψ]
      ring
    have hfourier_prod_zero : ∀ ξ : EuclideanSpace ℝ d,
        (∫ z : EuclideanSpace ℝ d,
          Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 z : ℂ)) *
          (∫ y : EuclideanSpace ℝ d,
            Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ y : ℂ)) = 0 := by
      intro ξ
      have hφ_int : Integrable (fun z : EuclideanSpace ℝ d ↦ gaussianKernel C 0 z) volume := by
        let eInv : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
          Matrix.toEuclideanCLE C⁻¹ (by
            rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
            exact inv_ne_zero hC.det_pos.ne')
        have hint_std : Integrable (fun u : EuclideanSpace ℝ d ↦ Real.exp (-‖u‖ ^ 2)) volume := by
          simpa [Complex.norm_exp, ← Complex.ofReal_pow, Complex.ofReal_re] using
            (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
              (V := EuclideanSpace ℝ d) (b := 1) (by simp) 0 0).norm
        have hmap : Measure.map (eInv : EuclideanSpace ℝ d → EuclideanSpace ℝ d) volume =
            ENNReal.ofReal |(eInv : EuclideanSpace ℝ d →ₗ[ℝ] EuclideanSpace ℝ d).det⁻¹| • volume :=
          Measure.map_linearMap_addHaar_eq_smul_addHaar volume
            eInv.toLinearEquiv.isUnit_det'.ne_zero
        have hint_smul : Integrable (fun u : EuclideanSpace ℝ d ↦ Real.exp (-‖u‖ ^ 2))
            (Measure.map (eInv : EuclideanSpace ℝ d → EuclideanSpace ℝ d) volume) := by
          rw [hmap]
          exact hint_std.smul_measure ENNReal.ofReal_ne_top
        have hint_e := (integrable_map_measure
          (by fun_prop : AEStronglyMeasurable
            (fun u : EuclideanSpace ℝ d ↦ Real.exp (-‖u‖ ^ 2)) _)
          eInv.continuous.measurable.aemeasurable).mp hint_smul
        refine hint_e.congr (ae_of_all _ fun z ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [gaussianKernel_apply, zero_sub, map_neg, norm_neg, Matrix.toEuclideanCLE_apply]
      have hprod_int : Integrable (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦
          Complex.exp ((⟪p.1 + p.2, ξ⟫ : ℂ) * Complex.I) *
            ((gaussianKernel C 0 p.1 * ψ p.2 : ℝ) : ℂ)) (volume.prod volume) := by
        refine (hφ_int.mul_prod hψ_int.abs).mono' ?_ (ae_of_all _ fun p ↦ ?_)
        · exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              ((continuous_fst.add continuous_snd).inner continuous_const)).mul
              continuous_const)).aestronglyMeasurable).mul
            (hφ_int.mul_prod hψ_int).ofReal.aestronglyMeasurable
        · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (gaussianKernel_pos C 0 p.1), le_refl]
      have hiter1 : (∫ p : EuclideanSpace ℝ d × EuclideanSpace ℝ d,
          Complex.exp ((⟪p.1 + p.2, ξ⟫ : ℂ) * Complex.I) *
            ((gaussianKernel C 0 p.1 * ψ p.2 : ℝ) : ℂ) ∂(volume.prod volume)) =
          (∫ z : EuclideanSpace ℝ d,
            Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 z : ℂ)) *
          (∫ y : EuclideanSpace ℝ d,
            Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ y : ℂ)) := by
        rw [integral_prod _ hprod_int]
        have hrew : (fun z : EuclideanSpace ℝ d ↦ ∫ y : EuclideanSpace ℝ d,
            Complex.exp ((⟪z + y, ξ⟫ : ℂ) * Complex.I) *
              ((gaussianKernel C 0 z * ψ y : ℝ) : ℂ)) =
            fun z ↦ (Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) * (gaussianKernel C 0 z : ℂ)) *
              ∫ y : EuclideanSpace ℝ d,
                Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ y : ℂ) := by
          ext z
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
          ring
        rw [hrew, integral_mul_const]
      have hshift_int : Integrable (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦
          Complex.exp ((⟪p.2, ξ⟫ : ℂ) * Complex.I) *
            ((gaussianKernel C 0 p.1 * ψ (p.2 - p.1) : ℝ) : ℂ)) (volume.prod volume) := by
        let shear : EuclideanSpace ℝ d × EuclideanSpace ℝ d ≃ᵐ
            EuclideanSpace ℝ d × EuclideanSpace ℝ d :=
          { toFun := fun p ↦ (p.1, p.2 - p.1)
            invFun := fun p ↦ (p.1, p.2 + p.1)
            left_inv := fun p ↦ by ext <;> simp
            right_inv := fun p ↦ by ext <;> simp
            measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
            measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
        have hmp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) := by
          refine ⟨shear.measurable, ?_⟩
          refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
          rw [Measure.map_apply shear.measurable (hs.prod ht)]
          have hpre : shear ⁻¹' (s ×ˢ t) =
              {p : EuclideanSpace ℝ d × EuclideanSpace ℝ d | p.1 ∈ s ∧ p.2 - p.1 ∈ t} := by
            ext p; simp [shear]
          rw [hpre, Measure.prod_apply (hpre ▸ shear.measurable (hs.prod ht))]
          have hsec : ∀ x : EuclideanSpace ℝ d,
              volume (Prod.mk x ⁻¹' {p : EuclideanSpace ℝ d × EuclideanSpace ℝ d |
                p.1 ∈ s ∧ p.2 - p.1 ∈ t}) = s.indicator (fun _ ↦ volume t) x := by
            intro x
            by_cases hx : x ∈ s
            · simp only [Set.indicator_of_mem hx]
              have hset : Prod.mk x ⁻¹' {p : EuclideanSpace ℝ d × EuclideanSpace ℝ d |
                  p.1 ∈ s ∧ p.2 - p.1 ∈ t} = (fun z ↦ z + (-x)) ⁻¹' t := by
                ext z; simp [hx, sub_eq_add_neg]
              rw [hset, measure_preimage_add_right]
            · simp only [Set.indicator_of_notMem hx]
              have hset : Prod.mk x ⁻¹' {p : EuclideanSpace ℝ d × EuclideanSpace ℝ d |
                  p.1 ∈ s ∧ p.2 - p.1 ∈ t} = ∅ := by
                ext z; simp [hx]
              rw [hset, measure_empty]
          simp_rw [hsec]
          rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
        have hcomp := (hmp.integrable_comp_emb shear.measurableEmbedding).mpr hprod_int
        refine hcomp.congr (ae_of_all _ fun p ↦ ?_)
        change Complex.exp ((⟪p.1 + (p.2 - p.1), ξ⟫ : ℂ) * Complex.I) *
            ((gaussianKernel C 0 p.1 * ψ (p.2 - p.1) : ℝ) : ℂ) = _
        rw [add_sub_cancel]
      have hiter2 : (∫ p : EuclideanSpace ℝ d × EuclideanSpace ℝ d,
          Complex.exp ((⟪p.1 + p.2, ξ⟫ : ℂ) * Complex.I) *
            ((gaussianKernel C 0 p.1 * ψ p.2 : ℝ) : ℂ) ∂(volume.prod volume)) = 0 := by
        have hstepA : (∫ p : EuclideanSpace ℝ d × EuclideanSpace ℝ d,
            Complex.exp ((⟪p.1 + p.2, ξ⟫ : ℂ) * Complex.I) *
              ((gaussianKernel C 0 p.1 * ψ p.2 : ℝ) : ℂ) ∂(volume.prod volume)) =
            ∫ p : EuclideanSpace ℝ d × EuclideanSpace ℝ d,
              Complex.exp ((⟪p.2, ξ⟫ : ℂ) * Complex.I) *
                ((gaussianKernel C 0 p.1 * ψ (p.2 - p.1) : ℝ) : ℂ) ∂(volume.prod volume) := by
          rw [integral_prod _ hprod_int, integral_prod _ hshift_int]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have htrans := integral_add_right_eq_self (μ := volume)
            (fun y : EuclideanSpace ℝ d ↦
              Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) *
                ((gaussianKernel C 0 x * ψ (y - x) : ℝ) : ℂ)) x
          refine Eq.trans ?_ htrans
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [add_comm x z, add_sub_cancel_right]
        rw [hstepA, integral_prod_symm _ hshift_int]
        have hinner_y : ∀ y : EuclideanSpace ℝ d,
            (∫ x : EuclideanSpace ℝ d,
              Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) *
                ((gaussianKernel C 0 x * ψ (y - x) : ℝ) : ℂ)) = 0 := fun y ↦ by
          have hpull : (∫ x : EuclideanSpace ℝ d,
              Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) *
                ((gaussianKernel C 0 x * ψ (y - x) : ℝ) : ℂ)) =
              Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) *
                ((∫ x : EuclideanSpace ℝ d, gaussianKernel C 0 x * ψ (y - x) : ℝ) : ℂ) := by
            rw [integral_const_mul]
            exact congrArg _ _root_.integral_ofReal
          have hswap : (∫ x : EuclideanSpace ℝ d, gaussianKernel C 0 x * ψ (y - x)) =
              ∫ z : EuclideanSpace ℝ d, gaussianKernel C 0 (y - z) * ψ z := by
            have hinv := integral_sub_left_eq_self
              (fun x : EuclideanSpace ℝ d ↦ gaussianKernel C 0 x * ψ (y - x)) volume y
            refine hinv.symm.trans ?_
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [sub_sub_cancel]
          rw [hpull, hswap, hconv_zero y, Complex.ofReal_zero, mul_zero]
        simp_rw [hinner_y, integral_zero]
      rw [← hiter1, hiter2]
    have hψ_fourier_zero : ∀ ξ : EuclideanSpace ℝ d,
        (∫ y : EuclideanSpace ℝ d,
          Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I) * (ψ y : ℂ)) = 0 := fun ξ ↦
      (mul_eq_zero.mp (hfourier_prod_zero ξ)).resolve_left
        (fourierIntegral_gaussianKernel_ne_zero hC ξ)
    have hψ_ae_zero : ψ =ᵐ[volume] 0 :=
      ae_eq_zero_of_fourierIntegral_eq_zero hψ_meas hψ_int hψ_fourier_zero
    apply Lp.ext
    have h1 : (g : EuclideanSpace ℝ d → ℝ) =ᵐ[μ] 0 := by
      rw [hμ_dens]
      refine (ae_withDensity_iff hρ_meas).mpr ?_
      filter_upwards [hψ_ae_zero] with y hy _
      have hρ_pos : 0 < (ρ y).toReal := by
        dsimp [ρ]
        rw [TauCeti.Probability.toReal_multivariateGaussianPDF]
        exact TauCeti.Probability.multivariateGaussianPDFReal_pos
          (posDef_ouStationaryCov hA hctrl).det_pos 0 y
      have hmul0 : (g : EuclideanSpace ℝ d → ℝ) y * (ρ y).toReal = 0 := hy
      exact (mul_eq_zero.mp hmul0).resolve_right hρ_pos.ne'
    exact h1.trans (Lp.coeFn_zero ℝ 2 (ouStationaryMeasure A B)).symm
  ext f
  simp only [Set.mem_univ, iff_true]
  have hf : f ∈ (LinearMap.range (gaussianToL2CLM A B C).toLinearMap).topologicalClosure :=
    hcl_top ▸ Submodule.mem_top
  exact hf

end L2Embedding

/-! ### 2. Propagated Covariance RKHS and Koopman Action (Proposition 4.1) -/

section PropagatedKoopman

variable {d m : Type} [Fintype d] [DecidableEq d] [Fintype m]

private lemma posDef_sq_aux {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (A ^ 2).PosDef := by
  rw [sq]
  have h1 : (star A * (1 : Matrix n n ℝ) * A).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hA.isUnit).mpr
      (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)
  rw [Matrix.star_eq_conjTranspose, hA.isHermitian.eq, Matrix.mul_one] at h1
  exact h1

private lemma posDef_cfc_sqrt_aux {n : Type} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    (let _ := Classical.decEq n; (CFC.sqrt A).PosDef) := by
  classical
  refine (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).posDef_iff_det_ne_zero.mpr ?_
  rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.det_pos.le]
  exact (Real.sqrt_pos.mpr hA.det_pos).ne'

/-- Propagated covariance matrix
$C_t = \big[e^{-t A}(C^2 + 2\Sigma(t))e^{-t A^\top}\big]^{1/2}$ from Proposition 4.1. -/
@[expose] def propagatedCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ) (t : ℝ) :
    Matrix d d ℝ :=
  CFC.sqrt (NormedSpace.exp ((-t) • A) *
    (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * NormedSpace.exp ((-t) • Aᵀ))

/-- Definitional expansion of `propagatedCov`. -/
theorem propagatedCov_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ) (t : ℝ) :
    propagatedCov A B C t =
      CFC.sqrt (NormedSpace.exp ((-t) • A) *
        (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * NormedSpace.exp ((-t) • Aᵀ)) := rfl

/-- Scaling factor $\tau_t = \frac{\det C}{(\det(C^2 + 2\Sigma(t)))^{1/2}}$ from Proposition 4.1. -/
@[expose] def propagatedNormFactor (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ)
    (t : ℝ) : ℝ :=
  C.det / Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det

/-- Definitional expansion of `propagatedNormFactor`. -/
theorem propagatedNormFactor_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) (C : Matrix d d ℝ)
    (t : ℝ) :
    propagatedNormFactor A B C t =
      C.det / Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det := rfl

private lemma inner_propagatedCov_posDef (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) (t : ℝ) :
    (NormedSpace.exp ((-t) • A) *
      (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * NormedSpace.exp ((-t) • Aᵀ)).PosDef := by
  have hmid : (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).PosDef :=
    (posDef_sq_aux hC).add_posSemidef ((posSemidef_ouFiniteCov A B t).smul (by positivity))
  have hexp_inv : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hexp_inv' : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hunit : IsUnit (NormedSpace.exp ((-t) • A)) :=
    ⟨⟨NormedSpace.exp ((-t) • A), NormedSpace.exp (t • A), hexp_inv, hexp_inv'⟩, rfl⟩
  have hconj := (hunit.posDef_star_right_conjugate_iff).mpr hmid
  have hstar : star (NormedSpace.exp ((-t) • A)) = NormedSpace.exp ((-t) • Aᵀ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.exp_transpose, Matrix.transpose_smul]
  rwa [hstar] at hconj

/-- Positive definiteness of `propagatedCov A B C t` whenever `C.PosDef`. -/
theorem posDef_propagatedCov (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) (t : ℝ) :
    (propagatedCov A B C t).PosDef :=
  posDef_cfc_sqrt_aux (inner_propagatedCov_posDef A B hC t)

/-- Square identity
`(propagatedCov A B C t) ^ 2 = exp (-t • A) * (C ^ 2 + 2 • Σ(t)) * exp (-t • Aᵀ)`
when `C.PosDef`. -/
theorem sq_propagatedCov (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) (t : ℝ) :
    (propagatedCov A B C t) ^ 2 =
      NormedSpace.exp ((-t) • A) *
        (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * NormedSpace.exp ((-t) • Aᵀ) :=
  CFC.sq_sqrt _ (inner_propagatedCov_posDef A B hC t).posSemidef.nonneg

/-- At $t = 0$, `propagatedCov A B C 0 = C` for positive-definite `C`. -/
@[simp]
theorem propagatedCov_zero (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) :
    propagatedCov A B C 0 = C := by
  rw [propagatedCov_def]
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
    ouFiniteCov_zero, smul_zero, add_zero]
  exact CFC.sqrt_sq C hC.posSemidef.nonneg

/-- At $t = 0$, `propagatedNormFactor A B C 0 = 1` for positive-definite `C`. -/
@[simp]
theorem propagatedNormFactor_zero (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) :
    propagatedNormFactor A B C 0 = 1 := by
  rw [propagatedNormFactor_def, ouFiniteCov_zero, smul_zero, add_zero, sq, Matrix.det_mul,
    Real.sqrt_mul_self hC.det_pos.le, div_self hC.det_pos.ne']

/-- Strict positivity `0 < propagatedNormFactor A B C t` when `C.PosDef`. -/
theorem propagatedNormFactor_pos (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) (t : ℝ) :
    0 < propagatedNormFactor A B C t := by
  rw [propagatedNormFactor_def]
  have hmid : (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).PosDef :=
    (posDef_sq_aux hC).add_posSemidef ((posSemidef_ouFiniteCov A B t).smul (by positivity))
  exact div_pos hC.det_pos (Real.sqrt_pos.mpr hmid.det_pos)

private lemma gaussianKernel_propagatedCov_exp_neg (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    {C : Matrix d d ℝ} (hC : C.PosDef) (t : ℝ) (z x : EuclideanSpace ℝ d) :
    gaussianKernel (CFC.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t))
      z ((NormedSpace.exp (t • A)).toEuclideanLin x) =
    gaussianKernel (propagatedCov A B C t)
      ((NormedSpace.exp ((-t) • A)).toEuclideanLin z) x := by
  have hmid_pd : (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).PosDef :=
    (posDef_sq_aux hC).add_posSemidef ((posSemidef_ouFiniteCov A B t).smul (by positivity))
  let M_mid : Matrix d d ℝ := CFC.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)
  have hM_mid_pd : M_mid.PosDef := posDef_cfc_sqrt_aux hmid_pd
  have hM_mid_sq : M_mid ^ 2 = C ^ 2 + (2 : ℝ) • ouFiniteCov A B t :=
    CFC.sq_sqrt _ hmid_pd.posSemidef.nonneg
  rw [gaussianKernel_eq_exp_neg_inner hM_mid_pd.isHermitian.isSymm,
    gaussianKernel_eq_exp_neg_inner (posDef_propagatedCov A B hC t).isHermitian.isSymm,
    hM_mid_sq, sq_propagatedCov A B hC t]
  congr 1; rw [neg_inj]
  have hexp_inv : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hexp_inv' : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hexp_tr_inv : NormedSpace.exp ((-t) • Aᵀ) * NormedSpace.exp (t • Aᵀ) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Aᵀ).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hinv_eq : (NormedSpace.exp ((-t) • A) *
      (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * NormedSpace.exp ((-t) • Aᵀ))⁻¹ =
      NormedSpace.exp (t • Aᵀ) * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ *
        NormedSpace.exp (t • A) := by
    refine Matrix.inv_eq_right_inv ?_
    have hmid_unit : IsUnit (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det :=
      isUnit_iff_ne_zero.mpr hmid_pd.det_pos.ne'
    calc (NormedSpace.exp ((-t) • A) * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) *
          NormedSpace.exp ((-t) • Aᵀ)) *
          (NormedSpace.exp (t • Aᵀ) * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ *
            NormedSpace.exp (t • A))
        = NormedSpace.exp ((-t) • A) * ((C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) *
            ((NormedSpace.exp ((-t) • Aᵀ) * NormedSpace.exp (t • Aᵀ)) *
              (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹)) * NormedSpace.exp (t • A) := by
            simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp ((-t) • A) * ((C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) *
            (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹) * NormedSpace.exp (t • A) := by
            rw [hexp_tr_inv, Matrix.one_mul]
      _ = NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) := by
            rw [Matrix.mul_nonsing_inv _ hmid_unit, Matrix.mul_one]
      _ = 1 := hexp_inv
  have hvec : (NormedSpace.exp ((-t) • A)).toEuclideanLin z - x =
      (NormedSpace.exp ((-t) • A)).toEuclideanLin
        (z - (NormedSpace.exp (t • A)).toEuclideanLin x) := by
    rw [map_sub]
    congr 1
    have hcancel : (NormedSpace.exp ((-t) • A)).toEuclideanLin
        ((NormedSpace.exp (t • A)).toEuclideanLin x) = x := by
      rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        hexp_inv, Matrix.toLpLin_one, LinearMap.id_apply]
    exact hcancel.symm
  rw [hvec, hinv_eq]
  have hin := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    (NormedSpace.exp ((-t) • A))
    (NormedSpace.exp (t • Aᵀ) * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ *
      NormedSpace.exp (t • A))
    (z - (NormedSpace.exp (t • A)).toEuclideanLin x)
  have hconj_eq : (NormedSpace.exp ((-t) • A))ᴴ *
      (NormedSpace.exp (t • Aᵀ) * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ *
        NormedSpace.exp (t • A)) * NormedSpace.exp ((-t) • A) =
      (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ := by
    have hstar : (NormedSpace.exp ((-t) • A))ᴴ = NormedSpace.exp ((-t) • Aᵀ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
        Matrix.transpose_smul]
    rw [hstar]
    calc NormedSpace.exp ((-t) • Aᵀ) *
          (NormedSpace.exp (t • Aᵀ) * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ *
            NormedSpace.exp (t • A)) * NormedSpace.exp ((-t) • A)
        = (NormedSpace.exp ((-t) • Aᵀ) * NormedSpace.exp (t • Aᵀ)) *
            (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ *
            (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) := by
            simp only [Matrix.mul_assoc]
      _ = (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)⁻¹ := by
            rw [hexp_tr_inv, hexp_inv', Matrix.one_mul, Matrix.mul_one]
  rw [hconj_eq] at hin
  exact hin.symm

private lemma ouKoopmanFun_gaussianKerFun_of_pos (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 < t)
    (z x : EuclideanSpace ℝ d) :
    ouKoopmanFun A B t (gaussianKerFun C z) x =
      propagatedNormFactor A B C t *
        gaussianKerFun (propagatedCov A B C t)
          ((NormedSpace.exp ((-t) • A)).toEuclideanLin z) x := by
  have hSig_pd : (ouFiniteCov A B t).PosDef := posDef_ouFiniteCov hctrl ht
  have h2Sig_pd : ((2 : ℝ) • ouFiniteCov A B t).PosDef := hSig_pd.smul (by positivity)
  have hmid_pd : (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).PosDef :=
    (posDef_sq_aux hC).add_posSemidef h2Sig_pd.posSemidef
  let S2 : Matrix d d ℝ := CFC.sqrt ((2 : ℝ) • ouFiniteCov A B t)
  have hS2_sq : S2 ^ 2 = (2 : ℝ) • ouFiniteCov A B t :=
    CFC.sq_sqrt _ h2Sig_pd.posSemidef.nonneg
  have hS2_pd : S2.PosDef := posDef_cfc_sqrt_aux h2Sig_pd
  have hS2_symm : S2.IsSymm := hS2_pd.isHermitian.isSymm
  rw [ouKoopmanFun_def, ouTransitionKernel_eq_withDensity hctrl ht x,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      (ae_of_all _ fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ y)]
  let c₀ : ℝ :=
    (2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) * (ouFiniteCov A B t).det ^ (-(1 : ℝ) / 2)
  have hint_rew : (∫ y : EuclideanSpace ℝ d,
      (TauCeti.Probability.multivariateGaussianPDF
        ((NormedSpace.exp (t • A)).toEuclideanLin x) (ouFiniteCov A B t) y).toReal •
        gaussianKerFun C z y) =
      c₀ * ∫ y : EuclideanSpace ℝ d,
        gaussianKernel C z y *
          gaussianKernel S2 ((NormedSpace.exp (t • A)).toEuclideanLin x) y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [mul_comm (gaussianKernel C z y), TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.multivariateGaussianPDFReal_def, smul_eq_mul, gaussianKerFun_apply,
      gaussianKernel_eq_exp_neg_inner hS2_symm, hS2_sq]
    have hinv2 : ((2 : ℝ) • ouFiniteCov A B t)⁻¹ = (1 / 2 : ℝ) • (ouFiniteCov A B t)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSig_pd.det_pos.ne')]
      norm_num
    have hquad : ⟪(NormedSpace.exp (t • A)).toEuclideanLin x - y,
        ((2 : ℝ) • ouFiniteCov A B t)⁻¹.toEuclideanLin
          ((NormedSpace.exp (t • A)).toEuclideanLin x - y)⟫ =
        ⟪y - (NormedSpace.exp (t • A)).toEuclideanLin x,
          (ouFiniteCov A B t)⁻¹.toEuclideanLin
            (y - (NormedSpace.exp (t • A)).toEuclideanLin x)⟫ / 2 := by
      rw [hinv2, map_smul, LinearMap.smul_apply, real_inner_smul_right,
        ← neg_sub y ((NormedSpace.exp (t • A)).toEuclideanLin x), map_neg,
        inner_neg_left, inner_neg_right, neg_neg]
      ring
    rw [hquad]
    dsimp [c₀]
    rw [neg_div]
    ring
  rw [hint_rew,
    integral_gaussianKernel_mul hC hS2_pd z ((NormedSpace.exp (t • A)).toEuclideanLin x),
    hS2_sq, gaussianKernel_propagatedCov_exp_neg A B hC t z x, ← gaussianKerFun_apply, ← mul_assoc]
  congr 1
  have hC2_unit : IsUnit (C ^ 2).det := isUnit_iff_ne_zero.mpr (posDef_sq_aux hC).det_pos.ne'
  have h2Sig_unit : IsUnit ((2 : ℝ) • ouFiniteCov A B t).det :=
    isUnit_iff_ne_zero.mpr h2Sig_pd.det_pos.ne'
  have hsum_inv : (C ^ 2)⁻¹ + ((2 : ℝ) • ouFiniteCov A B t)⁻¹ =
      (C ^ 2)⁻¹ * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * ((2 : ℝ) • ouFiniteCov A B t)⁻¹ := by
    calc (C ^ 2)⁻¹ + ((2 : ℝ) • ouFiniteCov A B t)⁻¹
        = ((2 : ℝ) • ouFiniteCov A B t)⁻¹ + (C ^ 2)⁻¹ := add_comm _ _
      _ = ((C ^ 2)⁻¹ * C ^ 2) * ((2 : ℝ) • ouFiniteCov A B t)⁻¹ +
            (C ^ 2)⁻¹ * (((2 : ℝ) • ouFiniteCov A B t) * ((2 : ℝ) • ouFiniteCov A B t)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hC2_unit, Matrix.mul_nonsing_inv _ h2Sig_unit,
              Matrix.one_mul, Matrix.mul_one]
      _ = (C ^ 2)⁻¹ * (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t) * ((2 : ℝ) • ouFiniteCov A B t)⁻¹ := by
            rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hdet_C2_inv : (C ^ 2)⁻¹.det = (C.det ^ 2)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Matrix.det_pow, Ring.inverse_eq_inv']
  have hdet_2Sig : ((2 : ℝ) • ouFiniteCov A B t).det =
      (2 : ℝ) ^ Fintype.card d * (ouFiniteCov A B t).det := by
    rw [Matrix.det_smul]
  have hdet_2Sig_inv : ((2 : ℝ) • ouFiniteCov A B t)⁻¹.det =
      ((2 : ℝ) ^ Fintype.card d * (ouFiniteCov A B t).det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, hdet_2Sig, Ring.inverse_eq_inv']
  have hdet_sum : ((C ^ 2)⁻¹ + ((2 : ℝ) • ouFiniteCov A B t)⁻¹).det =
      (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det /
        (C.det ^ 2 * ((2 : ℝ) ^ Fintype.card d * (ouFiniteCov A B t).det)) := by
    rw [hsum_inv, Matrix.det_mul, Matrix.det_mul, hdet_C2_inv, hdet_2Sig_inv]
    field_simp [hC.det_pos.ne', hSig_pd.det_pos.ne']
  have hsqrt_sum : Real.sqrt ((C ^ 2)⁻¹ + ((2 : ℝ) • ouFiniteCov A B t)⁻¹).det =
      Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det /
        (C.det * Real.sqrt ((2 : ℝ) ^ Fintype.card d * (ouFiniteCov A B t).det)) := by
    rw [hdet_sum, Real.sqrt_div hmid_pd.det_pos.le,
      Real.sqrt_mul (sq_nonneg C.det), Real.sqrt_sq hC.det_pos.le]
  have hc₀_eq : c₀ = (Real.pi ^ ((Fintype.card d : ℝ) / 2))⁻¹ *
      (Real.sqrt ((2 : ℝ) ^ Fintype.card d * (ouFiniteCov A B t).det))⁻¹ := by
    dsimp [c₀]
    have hpow2 : Real.sqrt ((2 : ℝ) ^ Fintype.card d) = (2 : ℝ) ^ ((Fintype.card d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [show -(Fintype.card d : ℝ) / 2 = -((Fintype.card d : ℝ) / 2) by ring,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), Real.rpow_neg hSig_pd.det_pos.le,
      ← Real.sqrt_eq_rpow, ← mul_inv, ← mul_inv,
      Real.mul_rpow (by positivity) Real.pi_pos.le,
      Real.sqrt_mul (by positivity), hpow2]
    congr 1
    ring
  rw [propagatedNormFactor_def, hc₀_eq, hsqrt_sum]
  have hpi_ne : Real.pi ^ ((Fintype.card d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2s_ne : Real.sqrt ((2 : ℝ) ^ Fintype.card d * (ouFiniteCov A B t).det) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (pow_pos two_pos _) hSig_pd.det_pos)).ne'
  have hmid_ne : Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det ≠ 0 :=
    (Real.sqrt_pos.mpr hmid_pd.det_pos).ne'
  field_simp [hpi_ne, h2s_ne, hmid_ne, hC.det_pos.ne']

private lemma exists_ouKoopmanToPropagatedCLM_of_pos (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 < t) :
    ∃ T : GaussianRKHS C →L[ℝ] GaussianRKHS (propagatedCov A B C t),
      (∀ z : EuclideanSpace ℝ d,
        T (gaussianKerFun C z) =
          propagatedNormFactor A B C t •
            gaussianKerFun (propagatedCov A B C t)
              ((NormedSpace.exp ((-t) • A)).toEuclideanLin z)) ∧
      ‖T‖ ≤ Real.sqrt (propagatedNormFactor A B C t) := by
  classical
  let C_t := propagatedCov A B C t
  let τ := propagatedNormFactor A B C t
  let E := NormedSpace.exp ((-t) • A)
  let S : Submodule ℝ (GaussianRKHS C) := Submodule.span ℝ (Set.range (gaussianKerFun C))
  have hτ_pos : 0 < τ := propagatedNormFactor_pos A B hC t
  have hcoe_sum : ∀ {M : Matrix d d ℝ} (s : Finset (EuclideanSpace ℝ d))
      (φ : EuclideanSpace ℝ d → GaussianRKHS M) (y : EuclideanSpace ℝ d),
      (∑ i ∈ s, φ i) y = ∑ i ∈ s, φ i y := by
    intro M s φ y
    induction s using Finset.induction_on with
    | empty => simp [RKHS.coe_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, RKHS.coe_add, ih]
  have hmem_span : ∀ u ∈ S, ∃ g : GaussianRKHS C_t,
      (∀ x : EuclideanSpace ℝ d, g x = ouKoopmanFun A B t (⇑u) x) ∧
      ‖g‖ ≤ Real.sqrt τ * ‖u‖ := by
    intro u hu
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨c, hc⟩ := hu
    let g : GaussianRKHS C_t := ∑ i ∈ c.support, (c i * τ) • gaussianKerFun C_t (E.toEuclideanLin i)
    refine ⟨g, fun x ↦ ?_, ?_⟩
    · have hsum_u : ∀ y : EuclideanSpace ℝ d, (u : EuclideanSpace ℝ d → ℝ) y =
          ∑ i ∈ c.support, c i * gaussianKerFun C i y := fun y ↦ by
        rw [← hc, Finsupp.sum, hcoe_sum]
        simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hsum_g : g x = ∑ i ∈ c.support, c i * ouKoopmanFun A B t (gaussianKerFun C i) x := by
        dsimp [g]
        rw [hcoe_sum]
        simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ouTransitionKernel_apply, ← ouKoopmanFun_def,
          ouKoopmanFun_gaussianKerFun_of_pos A hctrl hC ht i x]
        dsimp [τ, C_t, E]
        ring
      have hint_i : ∀ i : EuclideanSpace ℝ d,
          Integrable (fun y : EuclideanSpace ℝ d ↦ c i * gaussianKerFun C i y)
            (ouTransitionKernel A B t x) := fun i ↦
        (integrable_const (|c i| * 1)).mono'
          ((continuous_const.mul
            (continuous_coe_gaussianRKHS (gaussianKerFun C i))).aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, gaussianKerFun_apply]
            exact mul_le_mul_of_nonneg_left
              ((abs_of_pos (gaussianKernel_pos C i y)).le.trans (gaussianKernel_le_one C i y))
              (abs_nonneg _))
      have hint_sum : ∀ s : Finset (EuclideanSpace ℝ d),
          Integrable (fun y : EuclideanSpace ℝ d ↦ ∑ i ∈ s, c i * gaussianKerFun C i y)
            (ouTransitionKernel A B t x) ∧
          (∫ y : EuclideanSpace ℝ d, ∑ i ∈ s, c i * gaussianKerFun C i y
            ∂ouTransitionKernel A B t x) =
            ∑ i ∈ s, ∫ y : EuclideanSpace ℝ d,
              c i * gaussianKerFun C i y ∂ouTransitionKernel A B t x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            refine ⟨(hint_i a).add ih.1, ?_⟩
            rw [integral_add (hint_i a) ih.1, ih.2]
      rw [hsum_g, ouKoopmanFun_def]
      simp_rw [hsum_u, ouKoopmanFun_def]
      rw [(hint_sum c.support).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
    · have hmid_pd : (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).PosDef :=
        (posDef_sq_aux hC).add_posSemidef
          ((posSemidef_ouFiniteCov A B t).smul (by positivity))
      let M_mid : Matrix d d ℝ := CFC.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t)
      have hM_mid_pd : M_mid.PosDef := posDef_cfc_sqrt_aux hmid_pd
      have hM_mid_sq : M_mid ^ 2 = C ^ 2 + (2 : ℝ) • ouFiniteCov A B t :=
        CFC.sq_sqrt _ hmid_pd.posSemidef.nonneg
      have hsq_le : C ^ 2 ≤ M_mid ^ 2 := by
        rw [hM_mid_sq, Matrix.le_iff, add_sub_cancel_left]
        exact (posSemidef_ouFiniteCov A B t).smul (by positivity)
      have hloew := kernelLoewnerLe_gaussianKernel_of_sq_ge hM_mid_pd hC hsq_le
      have hdet_ratio : M_mid.det / C.det = τ⁻¹ := by
        have hdet_M : M_mid.det = Real.sqrt (C ^ 2 + (2 : ℝ) • ouFiniteCov A B t).det := by
          dsimp [M_mid]
          rw [hmid_pd.posSemidef.det_sqrt]
          simp
        rw [hdet_M]
        dsimp [τ]
        rw [propagatedNormFactor_def, inv_div]
      rw [hdet_ratio] at hloew
      have hker_pull : ∀ a b : EuclideanSpace ℝ d,
          gaussianKernel C_t (E.toEuclideanLin a) (E.toEuclideanLin b) =
            gaussianKernel M_mid a b := fun a b ↦ by
        have hexp_inv : NormedSpace.exp (t • A) * E = 1 := by
          dsimp [E]
          rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
            ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
        have hb_eq : (NormedSpace.exp (t • A)).toEuclideanLin (E.toEuclideanLin b) = b := by
          rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            hexp_inv, Matrix.toLpLin_one, LinearMap.id_apply]
        have hsh := gaussianKernel_propagatedCov_exp_neg A B hC t a (E.toEuclideanLin b)
        rw [hb_eq] at hsh
        exact hsh.symm
      have hnorm_g_sq : ‖g‖ ^ 2 =
          τ ^ 2 * ∑ i ∈ c.support, ∑ j ∈ c.support,
            c i * c j * gaussianKernel M_mid i j := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [g]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, inner_gaussianKerFun_gaussianKerFun, hker_pull]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [gaussianKernel_symm M_mid j i]
        ring
      have hnorm_u_sq : ‖u‖ ^ 2 =
          ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel C i j := by
        rw [← real_inner_self_eq_norm_sq, ← hc, Finsupp.sum]
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, inner_gaussianKerFun_gaussianKerFun, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [gaussianKernel_symm C j i]
        ring
      have hsum_ineq : ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel M_mid i j ≤
          τ⁻¹ * ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel C i j := by
        have hloew' : Matrix.PosSemidef ((τ⁻¹ • gaussianKernel C) - gaussianKernel M_mid) :=
          kernelLoewnerLe_iff.mp hloew
        have hpsd := hloew'.2 c
        simp only [Finsupp.sum, star_trivial, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          mul_sub, sub_mul, Finset.sum_sub_distrib, sub_nonneg] at hpsd
        have hreidx (k : EuclideanSpace ℝ d → EuclideanSpace ℝ d → ℝ) :
            (∑ i ∈ c.support, ∑ j ∈ c.support, c i * k i j * c j) =
              ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * k i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hreidx_rhs :
            (∑ i ∈ c.support, ∑ j ∈ c.support, c i * (τ⁻¹ * gaussianKernel C i j) * c j) =
              τ⁻¹ * ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel C i j := by
          rw [← hreidx (gaussianKernel C)]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hreidx (gaussianKernel M_mid), hreidx_rhs] at hpsd
        exact hpsd
      have hsq_bound : ‖g‖ ^ 2 ≤ (Real.sqrt τ * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hτ_pos.le, hnorm_g_sq, hnorm_u_sq]
        calc τ ^ 2 * ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel M_mid i j
            ≤ τ ^ 2 * (τ⁻¹ * ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel C i j) :=
              mul_le_mul_of_nonneg_left hsum_ineq (sq_nonneg τ)
          _ = τ * ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * gaussianKernel C i j := by
              field_simp [hτ_pos.ne']
      nlinarith [norm_nonneg g, Real.sqrt_nonneg τ, norm_nonneg u,
        mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg u)]
  choose L hL_apply hL_norm using hmem_span
  let L₀ : GaussianRKHS C → GaussianRKHS C_t := fun u ↦
    if hu : u ∈ S then L u hu else 0
  have hL₀_apply : ∀ u ∈ S, ∀ x : EuclideanSpace ℝ d,
      L₀ u x = ouKoopmanFun A B t (⇑u) x := fun u hu x ↦ by
    dsimp [L₀]; rw [dite_eq_left hu]; exact hL_apply u hu x
  have hL₀_norm : ∀ u ∈ S, ‖L₀ u‖ ≤ Real.sqrt τ * ‖u‖ := fun u hu ↦ by
    dsimp [L₀]; rw [dite_eq_left hu]; exact hL_norm u hu
  have h_int_add : ∀ (u v : GaussianRKHS C) (x : EuclideanSpace ℝ d),
      ouKoopmanFun A B t (⇑(u + v)) x =
        ouKoopmanFun A B t (⇑u) x + ouKoopmanFun A B t (⇑v) x := fun u v x ↦ by
    rw [ouKoopmanFun_def, ouKoopmanFun_def, ouKoopmanFun_def]
    have hiu : Integrable (⇑u) (ouTransitionKernel A B t x) :=
      (integrable_const ‖u‖).mono' (continuous_coe_gaussianRKHS u).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm u y)
    have hiv : Integrable (⇑v) (ouTransitionKernel A B t x) :=
      (integrable_const ‖v‖).mono' (continuous_coe_gaussianRKHS v).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm v y)
    simpa [RKHS.coe_add] using integral_add hiu hiv
  have h_int_smul : ∀ (r : ℝ) (u : GaussianRKHS C) (x : EuclideanSpace ℝ d),
      ouKoopmanFun A B t (⇑(r • u)) x = r * ouKoopmanFun A B t (⇑u) x := fun r u x ↦ by
    rw [ouKoopmanFun_def, ouKoopmanFun_def]
    simpa [RKHS.coe_smul, smul_eq_mul] using
      integral_const_mul r (⇑u) (μ := ouTransitionKernel A B t x)
  let T₀_lin : S →ₗ[ℝ] GaussianRKHS C_t :=
    { toFun := fun u ↦ L₀ u.1
      map_add' := fun u v ↦ RKHS.ext fun x ↦ by
        rw [Submodule.coe_add, hL₀_apply (u.1 + v.1) (u + v).2 x, h_int_add u.1 v.1 x,
          RKHS.coe_add, Pi.add_apply, hL₀_apply u.1 u.2 x, hL₀_apply v.1 v.2 x]
      map_smul' := fun r u ↦ RKHS.ext fun x ↦ by
        rw [Submodule.coe_smul, hL₀_apply (r • u.1) (r • u).2 x, h_int_smul r u.1 x,
          RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hL₀_apply u.1 u.2 x] }
  let T₀ : S →L[ℝ] GaussianRKHS C_t :=
    T₀_lin.mkContinuous (Real.sqrt τ) fun u ↦ hL₀_norm u.1 u.2
  have hdense : DenseRange S.subtypeL := by
    rw [denseRange_iff_closure_range]
    have hrange : Set.range S.subtypeL = (S : Set (GaussianRKHS C)) := Subtype.range_coe
    rw [hrange]
    have htop := dense_span_range_gaussianKerFun C
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx : x ∈ S.topologicalClosure := htop ▸ Submodule.mem_top
    exact hx
  have h_ind : IsUniformInducing S.subtypeL :=
    isometry_subtype_coe.isUniformInducing
  let T : GaussianRKHS C →L[ℝ] GaussianRKHS C_t := T₀.extend S.subtypeL
  refine ⟨T, fun z ↦ ?_, ?_⟩
  · have hz_mem : gaussianKerFun C z ∈ S := Submodule.subset_span ⟨z, rfl⟩
    have hext := T₀.extend_eq hdense h_ind ⟨gaussianKerFun C z, hz_mem⟩
    change T (gaussianKerFun C z) = _ at hext
    rw [hext]
    refine RKHS.ext fun x ↦ ?_
    change L₀ (gaussianKerFun C z) x = _
    rw [hL₀_apply (gaussianKerFun C z) hz_mem x,
      ouKoopmanFun_gaussianKerFun_of_pos A hctrl hC ht z x, RKHS.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  · have hnorm0 : ‖T₀‖ ≤ Real.sqrt τ :=
      LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg τ) _
    have hnorm_ext := T₀.opNorm_extend_le (N := 1) hdense fun u ↦ by simp
    rw [NNReal.coe_one, one_mul] at hnorm_ext
    exact hnorm_ext.trans hnorm0

private def gaussianRKHSConseq {C₁ C₂ : Matrix d d ℝ} (h : C₁ = C₂) :
    GaussianRKHS C₁ →L[ℝ] GaussianRKHS C₂ :=
  h ▸ ContinuousLinearMap.id ℝ (GaussianRKHS C₁)

private lemma gaussianRKHSConseq_gaussianKerFun {C₁ C₂ : Matrix d d ℝ} (h : C₁ = C₂)
    (z : EuclideanSpace ℝ d) :
    gaussianRKHSConseq h (gaussianKerFun C₁ z) = gaussianKerFun C₂ z := by
  subst h; rfl

private lemma norm_gaussianRKHSConseq_le {C₁ C₂ : Matrix d d ℝ} (h : C₁ = C₂) :
    ‖gaussianRKHSConseq h‖ ≤ 1 := by
  subst h; exact ContinuousLinearMap.norm_id_le

private lemma exists_ouKoopmanToPropagatedCLM (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    ∃ T : GaussianRKHS C →L[ℝ] GaussianRKHS (propagatedCov A B C t),
      (∀ z : EuclideanSpace ℝ d,
        T (gaussianKerFun C z) =
          propagatedNormFactor A B C t •
            gaussianKerFun (propagatedCov A B C t)
              ((NormedSpace.exp ((-t) • A)).toEuclideanLin z)) ∧
      ‖T‖ ≤ Real.sqrt (propagatedNormFactor A B C t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hC0 : C = propagatedCov A B C 0 := (propagatedCov_zero A B hC).symm
    have hτ0 : propagatedNormFactor A B C 0 = 1 := propagatedNormFactor_zero A B hC
    refine ⟨gaussianRKHSConseq hC0, fun z ↦ ?_, ?_⟩
    · rw [hτ0, one_smul, gaussianRKHSConseq_gaussianKerFun hC0 z]
      simp only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply]
    · rw [hτ0, Real.sqrt_one]
      exact norm_gaussianRKHSConseq_le hC0
  · exact exists_ouKoopmanToPropagatedCLM_of_pos A hctrl hC ht_pos

/-- **Propagated-RKHS Koopman operator (Proposition 4.1)**: for $t \ge 0$, controllable $(A, B)$,
and positive-definite $C$, the bounded linear operator
$K^t : \mathbb{H}_C \toL[\mathbb{R}] \mathbb{H}_{C_t}$ with operator norm at most $\tau_t^{1/2}$. -/
def ouKoopmanToPropagatedCLM (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    GaussianRKHS C →L[ℝ] GaussianRKHS (propagatedCov A B C t) :=
  (exists_ouKoopmanToPropagatedCLM A hctrl hC ht).choose

/-- Action of `ouKoopmanToPropagatedCLM` on canonical Gaussian kernel feature vectors:
$K^t k_z^C = \tau_t k_{e^{-t A} z}^{C_t}$. -/
@[simp]
theorem ouKoopmanToPropagatedCLM_gaussianKerFun (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ d) :
    ouKoopmanToPropagatedCLM A hctrl hC ht (gaussianKerFun C z) =
      propagatedNormFactor A B C t •
        gaussianKerFun (propagatedCov A B C t)
          ((NormedSpace.exp ((-t) • A)).toEuclideanLin z) :=
  (exists_ouKoopmanToPropagatedCLM A hctrl hC ht).choose_spec.1 z

/-- Operator-norm bound
`‖ouKoopmanToPropagatedCLM A hctrl hC ht‖ ≤ Real.sqrt (propagatedNormFactor A B C t)`. -/
theorem opNorm_ouKoopmanToPropagatedCLM_le (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    ‖ouKoopmanToPropagatedCLM A hctrl hC ht‖ ≤ Real.sqrt (propagatedNormFactor A B C t) :=
  (exists_ouKoopmanToPropagatedCLM A hctrl hC ht).choose_spec.2

/-- Elementwise norm bound
`‖ouKoopmanToPropagatedCLM A hctrl hC ht f‖ ≤ Real.sqrt (propagatedNormFactor A B C t) * ‖f‖`. -/
theorem norm_ouKoopmanToPropagatedCLM_apply_le (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t)
    (f : GaussianRKHS C) :
    ‖ouKoopmanToPropagatedCLM A hctrl hC ht f‖ ≤
      Real.sqrt (propagatedNormFactor A B C t) * ‖f‖ :=
  ((ouKoopmanToPropagatedCLM A hctrl hC ht).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (opNorm_ouKoopmanToPropagatedCLM_le A hctrl hC ht) (norm_nonneg f))

/-- Pointwise identity `(ouKoopmanToPropagatedCLM A hctrl hC ht f) x = ouKoopmanFun A B t (⇑f) x`
for all $f \in \mathbb{H}_C$ and $x \in \mathbb{R}^d$. -/
theorem ouKoopmanToPropagatedCLM_apply_eq (A : Matrix d d ℝ) {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t)
    (f : GaussianRKHS C) (x : EuclideanSpace ℝ d) :
    ouKoopmanToPropagatedCLM A hctrl hC ht f x = ouKoopmanFun A B t (⇑f) x := by
  let T := ouKoopmanToPropagatedCLM A hctrl hC ht
  let Φ₁ : GaussianRKHS C →L[ℝ] ℝ :=
    (innerSL ℝ (gaussianKerFun (propagatedCov A B C t) x)).comp T
  let Φ₂ : GaussianRKHS C →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ouKoopmanFun A B t (⇑g) x
        map_add' := fun g₁ g₂ ↦ by
          rw [ouKoopmanFun_def, ouKoopmanFun_def, ouKoopmanFun_def]
          have hi₁ : Integrable (⇑g₁) (ouTransitionKernel A B t x) :=
            (integrable_const ‖g₁‖).mono' (continuous_coe_gaussianRKHS g₁).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm g₁ y)
          have hi₂ : Integrable (⇑g₂) (ouTransitionKernel A B t x) :=
            (integrable_const ‖g₂‖).mono' (continuous_coe_gaussianRKHS g₂).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm g₂ y)
          simpa [RKHS.coe_add] using integral_add hi₁ hi₂
        map_smul' := fun r g ↦ by
          rw [ouKoopmanFun_def, ouKoopmanFun_def]
          simpa [RKHS.coe_smul, smul_eq_mul] using
            integral_const_mul r (⇑g) (μ := ouTransitionKernel A B t x) }
      1
      (fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, ouKoopmanFun_def]
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_apply_le_norm g y)).trans_eq (by simp))
  have heq_on_ker : ∀ z : EuclideanSpace ℝ d,
      Φ₁ (gaussianKerFun C z) = Φ₂ (gaussianKerFun C z) := by
    intro z
    have hΦ₁ : Φ₁ (gaussianKerFun C z) = T (gaussianKerFun C z) x := by
      change ⟪gaussianKerFun (propagatedCov A B C t) x, T (gaussianKerFun C z)⟫ = _
      rw [inner_gaussianKerFun]
    rw [hΦ₁]
    change ouKoopmanToPropagatedCLM A hctrl hC ht (gaussianKerFun C z) x =
      ouKoopmanFun A B t (gaussianKerFun C z) x
    rw [ouKoopmanToPropagatedCLM_gaussianKerFun, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [propagatedNormFactor_zero A B hC, one_mul, ouKoopmanFun_zero]
      simp only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply, gaussianKerFun_apply]
      rw [propagatedCov_zero A B hC]
    · exact (ouKoopmanFun_gaussianKerFun_of_pos A hctrl hC ht_pos z x).symm
  let S : Submodule ℝ (GaussianRKHS C) := Submodule.span ℝ (Set.range (gaussianKerFun C))
  have hsub : (S : Set (GaussianRKHS C)) ⊆ {u | Φ₁ u = Φ₂ u} := by
    intro u hu
    rw [Set.mem_ofPred_eq]
    refine Submodule.span_induction (fun _ ⟨z, hz⟩ ↦ hz ▸ heq_on_ker z) (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun r _ _ ha ↦ by simp [ha]) hu
  have hcl := closure_minimal hsub (isClosed_eq Φ₁.continuous Φ₂.continuous)
  have hf_mem : f ∈ closure (S : Set (GaussianRKHS C)) := by
    have htop := dense_span_range_gaussianKerFun C
    have hf' : f ∈ S.topologicalClosure := htop ▸ Submodule.mem_top
    exact hf'
  have hΦ_eq : Φ₁ f = Φ₂ f := hcl hf_mem
  have hΦ₁_f : Φ₁ f = ouKoopmanToPropagatedCLM A hctrl hC ht f x := by
    change ⟪gaussianKerFun (propagatedCov A B C t) x,
      ouKoopmanToPropagatedCLM A hctrl hC ht f⟫ = _
    rw [inner_gaussianKerFun]
  exact hΦ₁_f.symm.trans hΦ_eq

private lemma ouKoopmanFun_congr_ae_aux {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : EuclideanSpace ℝ d → ℝ}
    (hfg : f =ᵐ[ouStationaryMeasure A B] g) :
    ouKoopmanFun A B t f =ᵐ[ouStationaryMeasure A B] ouKoopmanFun A B t g := by
  have hcomp : f =ᵐ[ouTransitionKernel A B t ∘ₘ ouStationaryMeasure A B] g := by
    rwa [ouTransitionKernel_comp_stationary hA B ht]
  filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with x hx
  exact integral_congr_ae hx

/-- Compatibility of `ouKoopmanToPropagatedCLM` with the $L^2(\mu)$ Koopman semigroup
`ouKoopmanCLM` via the canonical embeddings `gaussianToL2CLM`:
$\iota_{C_t}(K^t_{\mathbb{H}} f) = K^t_{L^2(\mu)}(\iota_C f)$. -/
theorem gaussianToL2CLM_ouKoopmanToPropagatedCLM {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix d m ℝ} (hctrl : A.IsControllable B) {C : Matrix d d ℝ} (hC : C.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (f : GaussianRKHS C) :
    gaussianToL2CLM A B (propagatedCov A B C t) (ouKoopmanToPropagatedCLM A hctrl hC ht f) =
      ouKoopmanCLM hA B t (gaussianToL2CLM A B C f) := by
  apply Lp.ext
  have hae_k := ouKoopmanFun_congr_ae_aux hA B ht (gaussianToL2CLM_coeFn_ae A B C f)
  filter_upwards [gaussianToL2CLM_coeFn_ae A B (propagatedCov A B C t)
      (ouKoopmanToPropagatedCLM A hctrl hC ht f),
    ouKoopmanCLM_coeFn_ae hA B ht (gaussianToL2CLM A B C f), hae_k] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ouKoopmanToPropagatedCLM_apply_eq]

end PropagatedKoopman

end Papers.arxiv_2405_14429

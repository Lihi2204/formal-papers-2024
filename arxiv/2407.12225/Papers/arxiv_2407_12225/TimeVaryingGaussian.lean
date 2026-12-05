module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiDriverIto
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2407_12225.ExpectationBound
public import Papers.arxiv_2407_12225.LtiComparison

import PaperLib.Analysis.ODE.LogarithmicNorm
import PaperLib.Probability.LinearQuadraticGaussian.Picard
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Papers.arxiv_2407_12225.SubGaussianAMGF
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Time-Varying Linear Gaussian Tightness System (`arXiv:2407.12225v1`, Section V-E)

Formalizes the time-varying linear Gaussian system from Section V-E of `arXiv:2407.12225v1`:
`dX_t = c_t X_t dt + \sigma_t dW_t`, `\dot{x}_t = c_t x_t` with `X_0 = x_0`, establishing
`HasBoundedSystemRates`, the exact deterministic exponential solution `e^{\psi_t} x_0`, the
exact coordinatewise Itô integral representation of `X_t - x_t`, zero mean deviation, covariance
matrix `\Psi_t I_n`, exact Gaussianity of `X_t - x_t` (and `X_t`), `IsSubgaussianVec` with
variance proxy `\Psi_t`, Gaussian norm concentration matching `stochDevBound` (`\eqref{eq: thm1}`),
and a concrete `MultiWienerSpace` non-vacuity witness via `Picard`.

## Main declarations

* `Papers.arxiv_2407_12225.timeVaryingLinearDrift`,
  `Papers.arxiv_2407_12225.timeVaryingLinearDiffusion`,
  `Papers.arxiv_2407_12225.hasBoundedSystemRates_timeVaryingLinear`.
* `Papers.arxiv_2407_12225.timeVaryingLinear_det_eq`,
  `Papers.arxiv_2407_12225.isDetTrajectory_exp_rateIntegral`.
* `Papers.arxiv_2407_12225.timeVaryingLinear_sub_det_eq_indepMultiIto`,
  `Papers.arxiv_2407_12225.integrable_timeVaryingLinear_traj`,
  `Papers.arxiv_2407_12225.integral_timeVaryingLinear_eq_det`,
  `Papers.arxiv_2407_12225.vecCrossMoment_timeVaryingLinear_sub_det`.
* `Papers.arxiv_2407_12225.isGaussian_map_timeVaryingLinear_sub_det`,
  `Papers.arxiv_2407_12225.isGaussian_map_timeVaryingLinear`,
  `Papers.arxiv_2407_12225.isSubgaussianVec_timeVaryingLinear_sub_det`,
  `Papers.arxiv_2407_12225.prob_timeVaryingLinear_gaussian_tail`.
* `Papers.arxiv_2407_12225.exists_timeVaryingLinear_stochTrajectory`.

## Source correspondence

* `main.tex` (`arXiv:2407.12225v1`, Section V-E):
  * Time-varying linear system `dX_t = c_t X_t dt + \sigma_t dW_t`, `\dot{x}_t = c_t x_t`:
    `timeVaryingLinearDrift`, `timeVaryingLinearDiffusion`,
    `hasBoundedSystemRates_timeVaryingLinear`.
  * Exact Gaussianity, zero mean, covariance `\Psi_t I_n` (`\eqref{eq:Psi}`), and sub-Gaussian
    concentration matching `\eqref{eq: thm1}`: `timeVaryingLinear_det_eq`,
    `integral_timeVaryingLinear_eq_det`, `vecCrossMoment_timeVaryingLinear_sub_det`,
    `isGaussian_map_timeVaryingLinear_sub_det`, `isSubgaussianVec_timeVaryingLinear_sub_det`,
    `prob_timeVaryingLinear_gaussian_tail`.
  * Canonical Wiener-space realization: `exists_timeVaryingLinear_stochTrajectory`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev IocVol (T : ℝ≥0) := nnvolume.restrict (Set.Ioc 0 T)

private lemma isPred_det {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] (z : ℝ≥0 → E) (hz : Continuous z) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ z s) :=
  (show StronglyAdapted ℱ (fun s (_ : Ω) ↦ z s) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦ hz

private lemma bi_cont_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    BrownianIntegrable ℱ P (fun s _ ↦ h s) := by
  have hpred := isPred_det (Ω := Ω) (ℱ := ℱ) h hh; refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (IocVol T) := ⟨by simp [IocVol, nnvolume_Ioc]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.continuousOn (s := Set.Icc 0 T))
  have hm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ h q.1) ((IocVol T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr <|
    (integrable_const ((max M 0) ^ 2)).mono' (hm.pow 2) ?_
  filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioc)] with ⟨s, _⟩ hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |h s| ≤ max M 0 :=
    (by simpa [Real.norm_eq_abs] using hM s ⟨zero_le, hs.2⟩ : |h s| ≤ M).trans (le_max_left M 0)
  exact sq_le_sq' (by linarith [abs_le.mp hle]) (abs_le.mp hle).2

/-- Time-varying linear drift `f(x, u, t) = c_t x` from Section V-E. -/
def timeVaryingLinearDrift (c : ℝ≥0 → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (_ : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin n) :=
  c t • x

/-- Definitional unfolding of `timeVaryingLinearDrift`. -/
theorem timeVaryingLinearDrift_def (c : ℝ≥0 → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    timeVaryingLinearDrift c x u t = c t • x := by rfl

@[simp, grind =]
theorem timeVaryingLinearDrift_apply (c : ℝ≥0 → ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) (i : Fin n) :
    (timeVaryingLinearDrift c x u t).ofLp i = c t * x.ofLp i := by rfl

/-- Time-varying isotropic diffusion `g_t(x) = \sigma_t I_n` from Section V-E. -/
def timeVaryingLinearDiffusion (n : ℕ) (σ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (_ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  σ t • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `timeVaryingLinearDiffusion`. -/
theorem timeVaryingLinearDiffusion_def (n : ℕ) (σ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    timeVaryingLinearDiffusion n σ t x = σ t • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp, grind =]
theorem timeVaryingLinearDiffusion_apply (n : ℕ) (σ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    timeVaryingLinearDiffusion n σ t x i j = if i = j then σ t else 0 := by
  simp [timeVaryingLinearDiffusion_def, Matrix.one_apply]

/-- The time-varying linear system `dX_t = c_t X_t dt + \sigma_t dW_t` satisfies
`HasBoundedSystemRates` with exact rates `c` and `\sigma`. -/
theorem hasBoundedSystemRates_timeVaryingLinear {n : ℕ} [NeZero n] (c σ : ℝ≥0 → ℝ)
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ : ∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    (𝒰 : Set (EuclideanSpace ℝ (Fin 0))) :
    HasBoundedSystemRates (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) 𝒰 c σ := by
  have : Nontrivial (Euc n) := ⟨0, EuclideanSpace.single 0 1,
    fun h ↦ zero_ne_one (congrArg (fun z : Euc n ↦ z.ofLp 0) h)⟩
  have hd (t : ℝ≥0) (u : Euc 0) (x : Euc n) :
      HasFDerivAt (fun z ↦ timeVaryingLinearDrift c z u t)
        (c t • (1 : Euc n →L[ℝ] Euc n)) x := by
    change HasFDerivAt (fun z : Euc n ↦ (c t • (1 : Euc n →L[ℝ] Euc n)) z) _ x
    exact (c t • (1 : Euc n →L[ℝ] Euc n)).hasFDerivAt
  refine ⟨fun x u _ t ↦ (hd t u x).differentiableAt, hc, hσ, hσ_sq, fun t u _ x ↦ ?_,
    fun t _ ↦ ?_⟩
  · rw [matrixMeasure_jacobianMatrix, (hd t u x).fderiv, ContinuousLinearMap.logNorm_smul_one]
  · rw [timeVaryingLinearDiffusion_def, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]

private lemma intervalIntegrable_coe_of_integrableOn_Iic {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, IntegrableOn f (Set.Iic T) nnvolume) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ ↦ f r.toNNReal) volume 0 (t : ℝ) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
    ((integrableOn_Iic_nnvolume_iff_Icc_volume t).mp (hf t))

/-- Exact closed-form solution `x_t = e^{\psi_t} x_0` of `\dot{x}_t = c_t x_t` for any
Carathéodory trajectory `IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x`. -/
theorem timeVaryingLinear_det_eq {n : ℕ} {c : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x) (t : ℝ≥0) :
    x t = Real.exp (rateIntegral c t) • x₀ := by
  have hc_iv := intervalIntegrable_coe_of_integrableOn_Iic hc t
  let K : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, c τ.toNNReal
  have hK_ac : AbsolutelyContinuousOnInterval K 0 (t : ℝ) :=
    hc_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (-K r)) 0 (t : ℝ) :=
    hK_ac.comp_of_contDiffAt fun _ _ ↦ (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  obtain ⟨hx_ac, hx_d⟩ := hx.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  let y : ℝ → Euc n := fun r ↦ Real.exp (-K r) • x r.toNNReal
  have hy_ac : AbsolutelyContinuousOnInterval y 0 (t : ℝ) := hE_ac.smul hx_ac
  have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) (t : ℝ) := left_mem_uIcc
  have ht_mem : (t : ℝ) ∈ uIcc (0 : ℝ) (t : ℝ) := right_mem_uIcc
  have hy_zero : ∀ᵐ r : ℝ, r ∈ uIcc (0 : ℝ) (t : ℝ) → HasDerivAt y 0 r := by
    rw [uIcc_of_le t.coe_nonneg]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_d,
      hc_iv.ae_hasDerivAt_integral] with r hrx hrK hr_mem
    have hK_r : HasDerivAt K (c r.toNNReal) r :=
      hrK (uIcc_of_le t.coe_nonneg ▸ hr_mem) 0 h0_mem
    have hE_r : HasDerivAt (fun s : ℝ ↦ Real.exp (-K s))
        (Real.exp (-K r) * -c r.toNNReal) r := hK_r.neg.exp
    have hx_r : HasDerivAt (fun s : ℝ ↦ x s.toNNReal) (c r.toNNReal • x r.toNNReal) r := by
      simpa [timeVaryingLinearDrift_def] using hrx hr_mem
    refine (hE_r.smul hx_r).congr_deriv ?_
    rw [smul_smul, ← add_smul, mul_neg, mul_comm (Real.exp (-K r)), add_neg_cancel, zero_smul]
  obtain ⟨C, hC⟩ := hy_ac.const_of_ae_hasDerivAt_zero hy_zero
  have hyt : y (t : ℝ) = y 0 := (hC (t : ℝ) ht_mem).trans (hC 0 h0_mem).symm
  have hKt : K (t : ℝ) = rateIntegral c t := by
    rw [rateIntegral_def, setIntegral_Iic_nnvolume_eq_intervalIntegral]
  have hK0 : K 0 = 0 := intervalIntegral.integral_same
  simp only [y, Real.toNNReal_coe, Real.toNNReal_zero, hKt, hK0, neg_zero, Real.exp_zero,
    one_smul, hx.init_eq] at hyt
  calc x t = Real.exp (rateIntegral c t) • (Real.exp (-rateIntegral c t) • x t) := by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (rateIntegral c t) • x₀ := by rw [hyt]

/-- Verification that `t ↦ Real.exp (rateIntegral c t) • x₀` is a deterministic trajectory of
`timeVaryingLinearDrift c`. -/
theorem isDetTrajectory_exp_rateIntegral {n : ℕ} {c : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsDetTrajectory (timeVaryingLinearDrift c) u x₀
      (fun t ↦ Real.exp (rateIntegral c t) • x₀) := by
  have hc_cont : Continuous (fun s : ℝ≥0 ↦ Real.exp (rateIntegral c s)) :=
    Real.continuous_exp.comp (continuous_rateIntegral hc)
  refine isDetTrajectory_iff.mpr ⟨by simp, hc_cont.smul continuous_const, fun T ↦ ?_, fun t ↦ ?_⟩
  · have h_int := integrableOn_mul_continuousOn_Iic (hc T) hc_cont.continuousOn
    rw [IntegrableOn]
    exact (h_int.smul_const x₀).congr (.of_forall fun s ↦ by
      simp [timeVaryingLinearDrift_def, smul_smul])
  · have hc_iv := intervalIntegrable_coe_of_integrableOn_Iic hc t
    let K : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..r, c τ.toNNReal
    have hK_ac : AbsolutelyContinuousOnInterval K 0 (t : ℝ) :=
      hc_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have hE_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (K r)) 0 (t : ℝ) :=
      hK_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
    have hE_d : ∀ᵐ r : ℝ, r ∈ uIoc 0 (t : ℝ) →
        HasDerivAt (fun s : ℝ ↦ Real.exp (K s)) (c r.toNNReal * Real.exp (K r)) r := by
      filter_upwards [hc_iv.ae_hasDerivAt_integral] with r hr hmem
      have hK_r := hr (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
      simpa [mul_comm] using hK_r.exp
    have hftc := hE_ac.integral_eq_sub_of_ae_hasDerivAt hE_d
    have hKt : K (t : ℝ) = rateIntegral c t := by
      rw [rateIntegral_def, setIntegral_Iic_nnvolume_eq_intervalIntegral]
    have hK0 : K 0 = 0 := intervalIntegral.integral_same
    rw [hKt, hK0, Real.exp_zero] at hftc
    have hint_real : (∫ s in Set.Iic t, c s * Real.exp (rateIntegral c s) ∂nnvolume) =
        Real.exp (rateIntegral c t) - 1 := by
      rw [setIntegral_Iic_nnvolume_eq_intervalIntegral]
      refine (intervalIntegral.integral_congr_ae ?_).trans hftc
      filter_upwards with r hr
      rw [uIoc_of_le t.coe_nonneg] at hr
      simp only [K, rateIntegral_def, setIntegral_Iic_nnvolume_eq_intervalIntegral,
        Real.coe_toNNReal r hr.1.le]
    have hint_vec : (∫ s in Set.Iic t, timeVaryingLinearDrift c
        (Real.exp (rateIntegral c s) • x₀) (u s) s ∂nnvolume) =
        (∫ s in Set.Iic t, c s * Real.exp (rateIntegral c s) ∂nnvolume) • x₀ := by
      simp only [timeVaryingLinearDrift_def, smul_smul]
      exact integral_smul_const (fun s ↦ c s * Real.exp (rateIntegral c s)) x₀
    rw [hint_vec, hint_real, sub_smul, one_smul, add_sub_cancel]

private lemma brownianIntegrable_exp_rate_mul_sigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ} {hW : IsFilteredIndepPreBrownian ℱ W P}
    {c σ : ℝ≥0 → ℝ} (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → Euc 0} {x₀ : Euc n} {X : ℝ≥0 → Ω → Euc n}
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (α : ℝ≥0 → ℝ) (hα : Continuous α) (k : Fin n) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ α s * σ s) := by
  have hσ_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ σ s) := by
    have hloc := hX.locallyBrownianIntegrable_diffusion k k
    simpa [timeVaryingLinearDiffusion_apply] using hloc.isStronglyPredictable
  have hpred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ α s * σ s) :=
    (isPred_det α hα).mul hσ_pred
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ α q.1 * σ q.1) ((IocVol T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.continuousOn (s := Set.Icc 0 T))
  have hσ_int : Integrable (fun s : ℝ≥0 ↦ (max M 0) ^ 2 * (σ s) ^ 2) (IocVol T) := by
    have h : IntegrableOn (fun s ↦ (max M 0) ^ 2 * (σ s) ^ 2) (Set.Iic T) nnvolume :=
      (hσ_sq T).const_mul ((max M 0) ^ 2)
    rwa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] at h
  refine (memLp_two_iff_integrable_sq hm).mpr <| (hσ_int.comp_fst P).mono' (hm.pow 2) ?_
  filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioc)] with ⟨s, _⟩ hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  have hα_le : |α s| ≤ max M 0 :=
    (by simpa [Real.norm_eq_abs] using hM s ⟨zero_le, hs.2⟩ : |α s| ≤ M).trans (le_max_left M 0)
  have hα_sq : (α s) ^ 2 ≤ (max M 0) ^ 2 :=
    sq_le_sq' (by linarith [abs_le.mp hα_le]) (abs_le.mp hα_le).2
  exact mul_le_mul_of_nonneg_right hα_sq (sq_nonneg _)

private lemma brownianIntegrable_diag_exp_sigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ} {hW : IsFilteredIndepPreBrownian ℱ W P}
    {c σ : ℝ≥0 → ℝ} (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → Euc 0} {x₀ : Euc n} {X : ℝ≥0 → Ω → Euc n}
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) (k j : Fin n) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦
      if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) := by
  by_cases hkj : k = j
  · subst hkj
    simpa only [↓reduceIte] using brownianIntegrable_exp_rate_mul_sigma hσ_sq hX
      (fun s ↦ Real.exp (rateIntegral c t - rateIntegral c s))
      (Real.continuous_exp.comp (continuous_const.sub (continuous_rateIntegral hc))) k
  · simp only [hkj, ↓reduceIte]
    exact (brownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
      ⟨stronglyMeasurable_zero, memLp_const 0⟩

private lemma multiLocalItoIntegral_sub_det_coord {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) (k : Fin n) :
    (fun ω ↦ (X t ω - x t).ofLp k) =ᵐ[P] multiLocalItoIntegral hW (fun j s _ ↦
      if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) t := by
  have := hW.isProbabilityMeasure
  let proj : StrongDual ℝ (Euc n) := EuclideanSpace.proj (𝕜 := ℝ) k
  let H₀ : Fin n → ℝ≥0 → Ω → ℝ := fun j s _ ↦ if k = j then σ s else 0
  have hX_ad : Adapted ℱ (fun s ω ↦ (X s ω).ofLp k) := fun s ↦
    (proj.continuous.comp_stronglyMeasurable
      (hX.isStronglyPredictable.stronglyAdapted s)).measurable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ (X s ω).ofLp k) :=
    hX.ae_continuous.mono fun _ hω ↦ proj.continuous.comp hω
  have hH₀_loc (j : Fin n) : LocallyBrownianIntegrable ℱ P (H₀ j) := by
    simpa [H₀, timeVaryingLinearDiffusion_apply] using hX.locallyBrownianIntegrable_diffusion k j
  have hb_int (T : ℝ≥0) : ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ c s * (X s ω).ofLp k) (Set.Iic T) nnvolume := by
    filter_upwards [hX.ae_integrableOn_drift T] with ω hω
    rw [IntegrableOn]
    exact (proj.integrable_comp hω.integrable).congr
      (.of_forall fun s ↦ by simp [proj, timeVaryingLinearDrift_apply])
  have hXk_sde : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (X s ω).ofLp k = (X 0 ω).ofLp k +
      multiLocalItoIntegral hW H₀ s ω + ∫ r in Set.Iic s, c r * (X r ω).ofLp k ∂nnvolume := by
    filter_upwards [hX.ae_eq_sde, hX.X_zero_ae_eq] with ω hsde h0 s
    have hs := hsde s k
    simp only [H₀, timeVaryingLinearDiffusion_apply, timeVaryingLinearDrift_apply] at hs ⊢
    rw [h0, hs]
  have hexp := hW.exp_integral_mul_semimartingale_all_time hX.continuous_driver
    (c := fun s ↦ -c s) (fun S ↦ (hc S).neg) hX_ad hX_cont hH₀_loc hb_int hXk_sde
  have hloc_int : ∀ j : Fin n, LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ Real.exp (-rateIntegral c s) * H₀ j s ω) := fun j ↦ by
    have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (-rateIntegral c s)) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_rateIntegral hc))
    exact locallyBrownianIntegrable_mul_continuous hcont (hH₀_loc j)
  have hmul := hW.multiLocalItoIntegral_const_mul_indist hX.continuous_driver
    (Real.exp (rateIntegral c t)) hloc_int
  filter_upwards [hexp, hX.X_zero_ae_eq, hmul.ae_eq_eval t] with ω hω h0 hmc
  have ht := hω t
  have hrate_eq (s : ℝ≥0) : (∫ r in Set.Iic s, -c r ∂nnvolume) = -rateIntegral c s := by
    rw [integral_neg, ← rateIntegral_def]
  simp only [hrate_eq] at ht
  have hdrift0 : (∫ s in Set.Iic t, Real.exp (-rateIntegral c s) *
      (-c s * (X s ω).ofLp k + c s * (X s ω).ofLp k) ∂nnvolume) = 0 := by
    simp [neg_mul]
  rw [hdrift0, add_zero, h0] at ht
  have hscaled := congrArg (Real.exp (rateIntegral c t) * ·) ht
  have hLHS : Real.exp (rateIntegral c t) *
      (Real.exp (-rateIntegral c t) * (X t ω).ofLp k - x₀.ofLp k) =
      (X t ω - x t).ofLp k := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      timeVaryingLinear_det_eq hc hx t]
    simp [PiLp.sub_apply]
  have hRHS : Real.exp (rateIntegral c t) * multiLocalItoIntegral hW
        (fun j s ω' ↦ Real.exp (-rateIntegral c s) * H₀ j s ω') t ω =
      multiLocalItoIntegral hW (fun j s _ ↦
        if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) t ω := by
    rw [← hmc]
    refine congrArg (fun H ↦ multiLocalItoIntegral hW H t ω) ?_
    ext j s _
    by_cases hkj : k = j
    · simp only [H₀, hkj, ↓reduceIte, sub_eq_add_neg, Real.exp_add]; ring
    · simp [H₀, hkj]
  exact hLHS.symm.trans (hscaled.trans hRHS)

/-- Exact representation of every coordinate `(X_t - x_t)_k` as a stochastic integral
`\int_0^t e^{\psi_t - \psi_s} \sigma_s \, dW_s^{(k)}`. -/
theorem timeVaryingLinear_sub_det_eq_indepMultiIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) (k : Fin n) :
    (∀ j : Fin n, BrownianIntegrable ℱ P (fun s _ ↦
      if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0)) ∧
    (fun ω ↦ (X t ω - x t).ofLp k) =ᵐ[P] indepMultiIto hW (fun j s _ ↦
      if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) t := by
  have := hW.isProbabilityMeasure
  have hbi := brownianIntegrable_diag_exp_sigma hc hσ_sq hX t k
  refine ⟨hbi, ?_⟩
  filter_upwards [multiLocalItoIntegral_sub_det_coord hW hc hx hX t k,
    (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hX.continuous_driver hbi).ae_eq_eval t]
    with ω h1 h2
  exact h1.trans h2

private lemma quadVar_diag_eq_varianceFactor {Ω : Type*} {n : ℕ} (c σ : ℝ≥0 → ℝ) (t : ℝ≥0)
    (k : Fin n) (ω : Ω) :
    multiItoQuadVar (fun j s (_ : Ω) ↦
      if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) t ω =
      varianceFactor c σ t := by
  simp only [multiItoQuadVar_apply, itoQuadVar_apply, ← nnvolume_restrict_Iic_eq_Ioc]
  have hsum : (∑ j : Fin n, ∫ s in Set.Iic t, (if k = j then
        Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) ^ 2 ∂nnvolume) =
      ∫ s in Set.Iic t, (Real.exp (rateIntegral c t - rateIntegral c s) * σ s) ^ 2 ∂nnvolume := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hsum, varianceFactor_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * (rateIntegral c t - rateIntegral c s)) =
      Real.exp (2 * rateIntegral c t) * Real.exp (-2 * rateIntegral c s) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Integrability of the time-varying linear state `X t` (`Integrable (X t) P`). -/
theorem integrable_timeVaryingLinear_traj {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) :
    Integrable (X t) P := by
  have := hW.isProbabilityMeasure
  have hmem : MemLp (fun ω ↦ X t ω - x t) 2 P := memLp_two_euclidean_iff.mpr fun k ↦ by
    obtain ⟨hbi, hae⟩ := timeVaryingLinear_sub_det_eq_indepMultiIto hW hc hσ_sq hx hX t k
    exact (hW.memLp_indepMultiIto hX.continuous_driver hbi t).ae_eq hae.symm
  exact ((hmem.integrable one_le_two).add (integrable_const (x t))).congr
    (Eventually.of_forall fun ω ↦ by simp)

/-- Exact zero mean deviation `\mathbb{E}[X_t] = x_t` for the time-varying linear system. -/
theorem integral_timeVaryingLinear_eq_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) :
    ∫ ω, X t ω ∂P = x t := by
  have := hW.isProbabilityMeasure
  have hsub : Integrable (fun ω ↦ X t ω - x t) P :=
    (integrable_timeVaryingLinear_traj hW hc hσ_sq hx hX t).sub (integrable_const _)
  have hint_sub : ∫ ω, (X t ω - x t) ∂P = 0 := by
    ext k
    obtain ⟨hbi, hae⟩ := timeVaryingLinear_sub_det_eq_indepMultiIto hW hc hσ_sq hx hX t k
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hsub
    simp only [EuclideanSpace.coe_proj] at hcomp
    change (∫ ω, (X t ω - x t) ∂P).ofLp k = 0
    rw [← hcomp]
    exact (integral_congr_ae hae).trans
      (hW.integral_indepMultiIto_eq_zero hX.continuous_driver hbi t)
  rw [show (fun ω ↦ X t ω) = fun ω ↦ (X t ω - x t) + x t by ext ω i; simp,
    integral_add hsub (integrable_const (x t)), hint_sub, zero_add, integral_const, probReal_univ,
    one_smul]

/-- Exact diagonal covariance matrix `\mathbb{E}[(X_t - x_t)(X_t - x_t)^\top] = \Psi_t I_n`. -/
theorem vecCrossMoment_timeVaryingLinear_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) :
    vecCrossMoment P (fun ω ↦ X t ω - x t) (fun ω ↦ X t ω - x t) =
      varianceFactor c σ t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have := hW.isProbabilityMeasure
  ext k l
  rw [vecCrossMoment_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let γ : ℝ≥0 → Ω → ℝ := fun s _ ↦ Real.exp (rateIntegral c t - rateIntegral c s) * σ s
  have hbi_γ (a : Fin n) : BrownianIntegrable ℱ P γ := by
    simpa [γ] using brownianIntegrable_diag_exp_sigma hc hσ_sq hX t a a
  have hcoord (a : Fin n) : (fun ω ↦ (X t ω - x t).ofLp a) =ᵐ[P]
      (hW.coord_isFilteredPreBrownianReal a).itoIntegral γ t := by
    obtain ⟨_, hae⟩ := timeVaryingLinear_sub_det_eq_indepMultiIto hW hc hσ_sq hx hX t a
    have hzero (j : Fin n) (hja : j ≠ a) : (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω ↦ if a = j then γ s ω else 0) t =ᵐ[P] 0 := by
      have h0 : (fun s (ω : Ω) ↦ if a = j then γ s ω else 0) = 0 := by
        ext s ω; simp [Ne.symm hja]
      rw [h0]
      exact ((hW.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist
        (hX.continuous_driver j)).ae_eq_eval t
    have hzero_all (j : Fin n) : ∀ᵐ ω ∂P, j ≠ a →
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω ↦ if a = j then γ s ω else 0) t ω = 0 := by
      by_cases hja : j = a
      · exact Eventually.of_forall fun _ h ↦ absurd hja h
      · exact (hzero j hja).mono fun _ h _ ↦ h
    filter_upwards [hae, ae_all_iff.mpr hzero_all] with ω hω h0
    rw [hω, indepMultiIto_apply, Finset.sum_eq_single a]
    · simp [γ]
    · intro j _ hja
      exact h0 j hja
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, mul_one]
    obtain ⟨hbi, hae⟩ := timeVaryingLinear_sub_det_eq_indepMultiIto hW hc hσ_sq hx hX t k
    have hsq_eq : (fun ω ↦ (X t ω - x t).ofLp k * (X t ω - x t).ofLp k) =ᵐ[P]
        fun ω ↦ (indepMultiIto hW (fun j s _ ↦
          if k = j then Real.exp (rateIntegral c t - rateIntegral c s) * σ s else 0) t ω) ^ 2 :=
      hae.mono fun ω hω ↦ by dsimp only at *; rw [hω, sq]
    rw [integral_congr_ae hsq_eq, hW.integral_sq_indepMultiIto hX.continuous_driver hbi t]
    simp_rw [quadVar_diag_eq_varianceFactor]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  · simp only [hkl, ↓reduceIte, mul_zero]
    have hmul_eq : (fun ω ↦ (X t ω - x t).ofLp k * (X t ω - x t).ofLp l) =ᵐ[P]
        fun ω ↦ (hW.coord_isFilteredPreBrownianReal k).itoIntegral γ t ω *
          (hW.coord_isFilteredPreBrownianReal l).itoIntegral γ t ω := by
      filter_upwards [hcoord k, hcoord l] with ω hk hl; rw [hk, hl]
    rw [integral_congr_ae hmul_eq]
    exact hW.integral_itoIntegral_mul_of_ne hkl (hX.continuous_driver k) (hX.continuous_driver l)
      (hbi_γ k) (hbi_γ l) t

private lemma timeVaryingLinear_inner_sub_det_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) (v : Euc n) :
    let h : Fin n → ℝ≥0 → Ω → ℝ :=
      fun j s _ ↦ v.ofLp j * (Real.exp (rateIntegral c t - rateIntegral c s) * σ s)
    (∀ j, LocallyBrownianIntegrable ℱ P (h j)) ∧
    ((fun ω ↦ ⟪v, X t ω - x t⟫_ℝ) =ᵐ[P] multiLocalItoIntegral hW h t) ∧
    (∀ ω, multiItoQuadVar h t ω = ‖v‖ ^ 2 * varianceFactor c σ t) := by
  have := hW.isProbabilityMeasure
  let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (rateIntegral c t - rateIntegral c s)
  have hα_cont : Continuous α :=
    Real.continuous_exp.comp (continuous_const.sub (continuous_rateIntegral hc))
  let h : Fin n → ℝ≥0 → Ω → ℝ := fun j s _ ↦ v.ofLp j * (α s * σ s)
  have hbi_diag (k j : Fin n) := brownianIntegrable_diag_exp_sigma hc hσ_sq hX t k j
  have hloc (j : Fin n) : LocallyBrownianIntegrable ℱ P (h j) := by
    have h1 := (brownianIntegrable_exp_rate_mul_sigma hσ_sq hX α hα_cont j).const_mul (v.ofLp j)
    exact h1.locallyBrownianIntegrable
  refine ⟨hloc, ?_, fun ω ↦ ?_⟩
  · have hsum := multiLocalIto_finset_sum hW hX.continuous_driver Finset.univ
      (H := fun (k j : Fin n) s _ ↦ v.ofLp k * (if k = j then α s * σ s else 0))
      (fun k _ j ↦ (hbi_diag k j).locallyBrownianIntegrable.const_mul (v.ofLp k))
    have hmul (k : Fin n) := hW.multiLocalItoIntegral_const_mul_indist hX.continuous_driver
      (v.ofLp k) (H := fun j s _ ↦ if k = j then α s * σ s else 0)
      (fun j ↦ (hbi_diag k j).locallyBrownianIntegrable)
    filter_upwards [ae_all_iff.mpr fun k ↦ multiLocalItoIntegral_sub_det_coord hW hc hx hX t k,
      ae_all_iff.mpr hmul, hsum] with ω hk hm hsm
    rw [real_inner_comm, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    calc ∑ k : Fin n, v.ofLp k * (X t ω - x t).ofLp k
      _ = ∑ k : Fin n, v.ofLp k * multiLocalItoIntegral hW
            (fun j s _ ↦ if k = j then α s * σ s else 0) t ω :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hk k]
      _ = ∑ k : Fin n, multiLocalItoIntegral hW
            (fun j s _ ↦ v.ofLp k * (if k = j then α s * σ s else 0)) t ω :=
          Finset.sum_congr rfl fun k _ ↦ (hm k t).symm
      _ = multiLocalItoIntegral hW (fun j s ω' ↦
            ∑ k : Fin n, v.ofLp k * (if k = j then α s * σ s else 0)) t ω := (hsm t).symm
      _ = multiLocalItoIntegral hW h t ω := by
          refine congrArg (fun H ↦ multiLocalItoIntegral hW H t ω) ?_
          ext j s _
          rw [Finset.sum_eq_single j]
          · simp [h]
          · intro k _ hkj; simp [hkj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · simp only [multiItoQuadVar_apply, itoQuadVar_apply, ← nnvolume_restrict_Iic_eq_Ioc]
    have hterm (j : Fin n) :
        (∫ s in Set.Iic t,
          (v.ofLp j * (Real.exp (rateIntegral c t - rateIntegral c s) * σ s)) ^ 2 ∂nnvolume) =
        (v.ofLp j) ^ 2 * varianceFactor c σ t := by
      have hsq_eq : (fun s : ℝ≥0 ↦
            (v.ofLp j * (Real.exp (rateIntegral c t - rateIntegral c s) * σ s)) ^ 2) =
          fun s ↦ (v.ofLp j) ^ 2 * (Real.exp (2 * rateIntegral c t) *
            ((σ s) ^ 2 * Real.exp (-2 * rateIntegral c s))) := by
        ext s; rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
        have hexp : Real.exp ((2 : ℕ) * (rateIntegral c t - rateIntegral c s)) =
            Real.exp (2 * rateIntegral c t) * Real.exp (-2 * rateIntegral c s) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hsq_eq, integral_const_mul, integral_const_mul, ← varianceFactor_def]
    simp_rw [hterm, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Exact Gaussianity of the centered deviation `X_t - x_t` (`\mathcal{N}(0, \Psi_t I_n)`). -/
theorem isGaussian_map_timeVaryingLinear_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) :
    IsGaussian (P.map (fun ω ↦ X t ω - x t)) := by
  have := hW.isProbabilityMeasure
  let f₀ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ := varianceFactor c σ t • innerSL ℝ
  refine isGaussian_iff_gaussian_charFun.mpr ⟨0, f₀, ⟨⟨fun u w ↦ ?_⟩, ⟨fun u ↦ ?_⟩⟩, fun v ↦ ?_⟩
  · simp only [f₀, ContinuousLinearMap.toBilinForm_apply, smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · simp only [f₀, ContinuousLinearMap.toBilinForm_apply, smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply]
    exact mul_nonneg (varianceFactor_nonneg c σ t) real_inner_self_nonneg
  · obtain ⟨hloc, hae, hq_const⟩ := timeVaryingLinear_inner_sub_det_eq hW hc hσ_sq hx hX t v
    let h : Fin n → ℝ≥0 → Ω → ℝ :=
      fun j s _ ↦ v.ofLp j * (Real.exp (rateIntegral c t - rateIntegral c s) * σ s)
    let Q : ℝ := ‖v‖ ^ 2 * varianceFactor c σ t
    obtain ⟨_, hcexp⟩ := hW.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one
      hX.continuous_driver hloc t (Eventually.of_forall fun ω ↦ (hq_const ω).le) 1
    have hX_m : Measurable (fun ω ↦ X t ω - x t) :=
      ((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub_const _
    rw [charFun_map_eq_charFun_map_inner_one hX_m.aemeasurable v, charFun_apply_real,
      show (fun ω ↦ ⟪X t ω - x t, v⟫_ℝ) = (innerSL ℝ v) ∘ (fun ω ↦ X t ω - x t) from by
        ext ω; simp [real_inner_comm],
      integral_map ((innerSL ℝ v).continuous.measurable.comp hX_m).aemeasurable (by fun_prop)]
    simp only [Function.comp_apply, Complex.ofReal_one, one_mul, innerSL_apply_apply]
    have hae' : ∀ᵐ ω ∂P, ⟪v, X t ω - x t⟫_ℝ = multiLocalItoIntegral hW h t ω := hae
    have hint_eq : (∫ ω, Complex.exp (↑⟪v, X t ω - x t⟫_ℝ * Complex.I) ∂P) =
        ∫ ω, Complex.exp (-(Q : ℂ) / 2) * Complex.exp
          (Complex.I * ((1 : ℝ) : ℂ) * (multiLocalItoIntegral hW h t ω : ℂ) +
            (((1 : ℝ) : ℂ) ^ 2 / 2) * (multiItoQuadVar h t ω : ℂ)) ∂P :=
      integral_congr_ae (hae'.mono fun ω hω ↦ by
        dsimp only [Q]; rw [hω, hq_const ω, ← Complex.exp_add]; congr 1; simp; ring)
    rw [hint_eq, integral_const_mul, hcexp, mul_one]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, f₀, smul_apply,
      smul_eq_mul, neg_div, Q]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, mul_comm (varianceFactor c σ t)]

/-- Exact Gaussianity of the time-varying linear state `X_t` (`\mathcal{N}(x_t, \Psi_t I_n)`). -/
theorem isGaussian_map_timeVaryingLinear {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) :
    IsGaussian (P.map (fun ω ↦ X t ω)) := by
  have := hW.isProbabilityMeasure
  have hX_m : Measurable (fun ω ↦ X t ω - x t) :=
    ((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable.sub_const _
  have hmap_eq : P.map (fun ω ↦ X t ω) = (P.map (fun ω ↦ X t ω - x t)).map (x t + ·) := by
    rw [Measure.map_map (measurable_const_add (x t)) hX_m]; congr 1; ext ω; simp
  obtain ⟨m, f, hf, hcf⟩ := isGaussian_iff_gaussian_charFun.mp
    (isGaussian_map_timeVaryingLinear_sub_det hW hc hσ_sq hx hX t)
  rw [hmap_eq]; refine isGaussian_iff_gaussian_charFun.mpr ⟨x t + m, f, hf, fun v ↦ ?_⟩
  rw [charFun_map_const_add, hcf v, ← Complex.exp_add]
  congr 1; simp [inner_add_right, real_inner_comm (x t) v, Complex.ofReal_add]; ring

/-- Sub-Gaussian vector property of `X_t - x_t` with exact variance proxy `\Psi_t`. -/
theorem isSubgaussianVec_timeVaryingLinear_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    (t : ℝ≥0) :
    IsSubgaussianVec (fun ω ↦ X t ω - x t)
      ⟨varianceFactor c σ t, varianceFactor_nonneg c σ t⟩ P := by
  have := hW.isProbabilityMeasure
  refine isSubgaussianVec_iff.mpr fun v ↦ ?_
  obtain ⟨hloc, hae, hq_const⟩ := timeVaryingLinear_inner_sub_det_eq hW hc hσ_sq hx hX t v
  let h : Fin n → ℝ≥0 → Ω → ℝ :=
    fun j s _ ↦ v.ofLp j * (Real.exp (rateIntegral c t - rateIntegral c s) * σ s)
  let Q : ℝ := ‖v‖ ^ 2 * varianceFactor c σ t
  let c₀ : ℝ≥0 := ⟨varianceFactor c σ t, varianceFactor_nonneg c σ t⟩
  have hQ_coe : Q = ((‖v‖₊ ^ 2 * c₀ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]; rfl
  have hmgf (r : ℝ) : Integrable (fun ω ↦ Real.exp (r * ⟪v, X t ω - x t⟫_ℝ)) P ∧
      ∫ ω, Real.exp (r * ⟪v, X t ω - x t⟫_ℝ) ∂P ≤ Real.exp
        (((‖v‖₊ ^ 2 * c₀ : ℝ≥0) : ℝ) * r ^ 2 / 2) := by
    obtain ⟨hint, hle⟩ :=
      hW.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hX.continuous_driver hloc r t
    have hae' : ∀ᵐ ω ∂P, ⟪v, X t ω - x t⟫_ℝ = multiLocalItoIntegral hW h t ω := hae
    have hae_eq : (fun ω ↦ Real.exp (r * ⟪v, X t ω - x t⟫_ℝ)) =ᵐ[P] fun ω ↦
        Real.exp (r ^ 2 / 2 * Q) * Real.exp (r * multiLocalItoIntegral hW h t ω -
          r ^ 2 / 2 * multiItoQuadVar h t ω) :=
      hae'.mono fun ω hω ↦ by dsimp only; rw [hω, hq_const ω, ← Real.exp_add]; congr 1; ring
    refine ⟨(hint.const_mul _).congr hae_eq.symm, ?_⟩
    rw [integral_congr_ae hae_eq, integral_const_mul]
    calc Real.exp (r ^ 2 / 2 * Q) * ∫ ω, Real.exp (r * multiLocalItoIntegral hW h t ω -
          r ^ 2 / 2 * multiItoQuadVar h t ω) ∂P
      _ ≤ Real.exp (r ^ 2 / 2 * Q) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = Real.exp (((‖v‖₊ ^ 2 * c₀ : ℝ≥0) : ℝ) * r ^ 2 / 2) := by
          rw [mul_one, hQ_coe]; congr 1; ring
  exact ⟨fun r ↦ (hmgf r).1, fun r ↦ (hmgf r).2⟩

/-- Gaussian norm concentration for `X_t - x_t` matching `stochDevBound c σ n δ ε t`
(`\eqref{eq: thm1}`), showing tightness of the deviation bound on the time-varying linear
Gaussian system from Section V-E. -/
theorem prob_timeVaryingLinear_gaussian_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {c σ : ℝ≥0 → ℝ}
    (hc : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ_sq : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin 0)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory (timeVaryingLinearDrift c) u x₀ x)
    (hX : IsStochTrajectory hW (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) u x₀ X)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ stochDevBound c σ n δ ε t} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  let s : ℝ := Real.sqrt (varianceFactor c σ t)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) =
      ⟨varianceFactor c σ t, varianceFactor_nonneg c σ t⟩ :=
    NNReal.eq (Real.sq_sqrt (varianceFactor_nonneg c σ t))
  have hsubG : IsSubgaussianVec (fun ω ↦ X t ω - x t) ⟨s ^ 2, sq_nonneg s⟩ P := by
    rw [hs_sq]
    exact isSubgaussianVec_timeVaryingLinear_sub_det hW hc hσ_sq hx hX t
  have hconc := lemma_concentration hs_nn hsubG hδ hε
  have hrad : s * Real.sqrt (eps1 ε * (n : ℝ) + eps2 ε * Real.log (1 / δ)) =
      stochDevBound c σ n δ ε t := by
    dsimp only [s]
    rw [← Real.sqrt_mul (varianceFactor_nonneg c σ t), stochDevBound_def]
  simpa only [hrad] using hconc

/-- Non-vacuity witness on canonical finite-dimensional product Wiener space
`MultiWienerSpace (Fin n)`: for continuous `c, \sigma` and any initial state `x₀`, there exists a
strong continuous solution `X` of `dX_t = c_t X_t dt + \sigma_t dW_t`, `X_0 = x₀`. -/
theorem exists_timeVaryingLinear_stochTrajectory {n : ℕ} {c σ : ℝ≥0 → ℝ}
    (hc : Continuous c) (hσ : Continuous σ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n),
      IsStochTrajectory (isFilteredIndepPreBrownian_multiWiener (Fin n))
        (timeVaryingLinearDrift c) (timeVaryingLinearDiffusion n σ) (fun _ ↦ 0) x₀ X := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin n)
  let A : ℝ≥0 → Mat n := fun s ↦ c s • (1 : Mat n)
  let B : ℝ≥0 → Matrix (Fin n) (Fin 0) ℝ := fun _ ↦ 0
  let C : Fin n → ℝ≥0 → Mat n := fun _ _ ↦ 0
  let σ_vec : Fin n → ℝ≥0 → Euc n := fun j s ↦ σ s • EuclideanSpace.single j (1 : ℝ)
  have hW_cont : ∀ k : Fin n, ∀ᵐ ω ∂multiWienerMeasure (Fin n),
      Continuous (fun t ↦ multiWienerCoord k t ω) := fun k ↦
    Eventually.of_forall (continuous_multiWienerCoord k)
  have hA_meas : Measurable A := Matrix.measurable_iff.mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [A] using hc.measurable
    · simp [A, hij]
  have hA_bdd : ∀ T : ℝ≥0, ∀ i j : Fin n,
      BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T) := fun T i j ↦ by
    by_cases hij : i = j
    · subst hij
      simpa [A] using (isCompact_Icc.image (hc.abs)).bddAbove
    · simp only [A, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_zero, abs_zero]
      exact ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl⟩
  have hb : ∀ i : Fin n, BrownianIntegrable (multiWienerFiltration (Fin n))
      (multiWienerMeasure (Fin n)) (fun s _ ↦ (WithLp.toLp 2 (B s *ᵥ (0 : Euc 0).ofLp)).ofLp i) :=
    fun _ ↦ by simpa [B] using bi_cont_det (h := fun _ : ℝ≥0 ↦ (0 : ℝ)) continuous_const
  have hC_meas : ∀ k : Fin n, Measurable (C k) := fun _ ↦ measurable_const
  have hC_bdd : ∀ T : ℝ≥0, ∀ k i j : Fin n,
      BddAbove ((fun s ↦ |C k s i j|) '' Set.Icc 0 T) := fun _ _ _ _ ↦
    ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by simp [C]⟩
  have hσ_bi : ∀ j i : Fin n, BrownianIntegrable (multiWienerFiltration (Fin n))
      (multiWienerMeasure (Fin n)) (fun s _ ↦ (σ_vec j s).ofLp i) := fun j i ↦ by
    have hcont : Continuous (fun s : ℝ≥0 ↦ (σ_vec j s).ofLp i) := by
      dsimp only [σ_vec]; simp only [PiLp.smul_apply, smul_eq_mul]
      exact hσ.mul continuous_const
    exact bi_cont_det hcont
  obtain ⟨X, hsol, -⟩ := exists_isLinearItoSDESolution hW.coord_isFilteredPreBrownianReal hW_cont
    hA_meas hA_bdd hb hC_meas hC_bdd hσ_bi stronglyMeasurable_const (memLp_const x₀)
  have htraj := isStochTrajectory_of_isLinearItoSDESolution hW hW_cont (u := fun _ ↦ 0) hsol
  have hf_eq : (fun x (v : Euc 0) s ↦ WithLp.toLp 2 (A s *ᵥ x.ofLp) +
      WithLp.toLp 2 (B s *ᵥ v.ofLp)) = timeVaryingLinearDrift c := by
    ext x v s i; simp [A, B, timeVaryingLinearDrift_apply, Matrix.smul_mulVec]
  have hg_eq : (fun s x i j ↦ (C j s *ᵥ x.ofLp) i + (σ_vec j s).ofLp i) =
      timeVaryingLinearDiffusion n σ := by
    ext s x i j; simp [C, σ_vec, timeVaryingLinearDiffusion_apply, EuclideanSpace.single]
  rw [hf_eq, hg_eq] at htraj
  exact ⟨X, htraj⟩

end Papers.arxiv_2407_12225
end

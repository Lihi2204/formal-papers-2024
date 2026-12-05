module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2407_09901.Defs
public import Papers.arxiv_2407_09901.LinearPeriodicSDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Section 5 (Part 1): Stochastic Logistic--Ornstein--Uhlenbeck System and Assumption 2.1

Formalizes Section 5 (`(5.1)`--`(5.4)`) and Remark 5.2 of `arXiv:2407.09901`
under standard Lean axioms: `(5.1)` (`logisticDrift`, `hasDerivAt_inv_logistic`), `(5.2)` vs.
`(5.3)` (`whiteNoiseAvgVar`, `hasLaw_whiteNoiseTimeAvg`, `ouMean`, `ouVar`, `ouGrowthProcess`,
`hasLaw_ouGrowthProcess`, `ouAvgVar`, `ouAvgVar_isBigO`), `(5.4)` (`logisticOUStateSpace`,
`logisticOUDrift`, `logisticOUNoise`, `logisticOUXStar`, `logisticOUJac`, `logisticOUFundMat`,
`logisticOUFundMatEqual`, `isContractingInvertible_logisticOUJac`, `logisticOU_pnoaAssumptionOn`),
and Remark 5.2 (`rem5_2_inv_sde`, `rem5_2_reciprocal_not_affine`).

## Formalization Notes
- After `(5.3)` (`L1100`), the paper states `\lim_{t\to 0}\mathbb{E}(r(t)) = \overline{r}`; for
  general `r(0) = r_0`, the limit at `t = 0` is `r_0` (`tendsto_ouMean_zero`), equaling
  `\overline{r}` iff `r_0 = \overline{r}` (`tendsto_ouMean_zero_eq_rbar_iff`), while
  `\lim_{t\to\infty}\mathbb{E}(r(t)) = \overline{r}` for `m_0 > 0` (`tendsto_ouMean_atTop`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology Asymptotics InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2407_09901

/-! ### 1. Deterministic Logistic Model `(5.1)` -/

section DeterministicLogistic

/-- Deterministic logistic drift `x (\overline{r} - b x)` from `(5.1)`. -/
def logisticDrift (rbar b x : ℝ) : ℝ := x * (rbar - b * x)

theorem logisticDrift_def : logisticDrift = fun rbar b x : ℝ ↦ x * (rbar - b * x) := by rfl

@[simp, grind =]
theorem logisticDrift_apply (rbar b x : ℝ) : logisticDrift rbar b x = x * (rbar - b * x) := by rfl

theorem logisticDrift_zero (rbar b : ℝ) : logisticDrift rbar b 0 = 0 := by simp

theorem logisticDrift_div (rbar b : ℝ) (hb : b ≠ 0) : logisticDrift rbar b (rbar / b) = 0 := by
  simp [mul_div_cancel₀ _ hb]

theorem logisticDrift_eq_zero_iff (rbar b x : ℝ) (hb : b ≠ 0) :
    logisticDrift rbar b x = 0 ↔ x = 0 ∨ x = rbar / b := by
  rw [logisticDrift_apply, mul_eq_zero, sub_eq_zero]
  exact ⟨Or.imp_right fun h ↦ eq_div_of_mul_eq hb (mul_comm x b ▸ h.symm),
    Or.imp (fun h ↦ h) fun h ↦ h ▸ (mul_div_cancel₀ _ hb).symm⟩

/-- Reciprocal ODE identity for `(5.1)`: `(1/x)'(t) = b - \overline{r}/x(t)`. -/
theorem hasDerivAt_inv_logistic {x : ℝ → ℝ} {rbar b t : ℝ} (hx_ne : x t ≠ 0)
    (hx : HasDerivAt x (logisticDrift rbar b (x t)) t) :
    HasDerivAt (fun s ↦ (x s)⁻¹) (b - rbar * (x t)⁻¹) t := by
  refine (hx.inv hx_ne).congr_deriv ?_; rw [logisticDrift_apply]; field_simp [hx_ne]; ring

theorem hasDerivWithinAt_inv_logistic {x : ℝ → ℝ} {S : Set ℝ} {rbar b t : ℝ} (hx_ne : x t ≠ 0)
    (hx : HasDerivWithinAt x (logisticDrift rbar b (x t)) S t) :
    HasDerivWithinAt (fun s ↦ (x s)⁻¹) (b - rbar * (x t)⁻¹) S t := by
  refine (hx.inv hx_ne).congr_deriv ?_; rw [logisticDrift_apply]; field_simp [hx_ne]; ring

end DeterministicLogistic

/-! ### 2. White-Noise `(5.2)` vs. Ornstein--Uhlenbeck `(5.3)` Growth Process -/

section WhiteNoiseVsOU

/-- Time-average variance `\sigma_0^2 / T` of the white-noise linear perturbation `(5.2)`. -/
def whiteNoiseAvgVar (σ₀ T : ℝ) : ℝ := σ₀ ^ 2 / T

theorem whiteNoiseAvgVar_def : whiteNoiseAvgVar = fun σ₀ T : ℝ ↦ σ₀ ^ 2 / T := by rfl

@[simp, grind =]
theorem whiteNoiseAvgVar_apply (σ₀ T : ℝ) : whiteNoiseAvgVar σ₀ T = σ₀ ^ 2 / T := by rfl

/-- Time average `\langle r(T)\rangle = \overline{r} + \sigma_0 W(T)/T` of `(5.2)`. -/
theorem hasLaw_whiteNoiseTimeAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsPreBrownianReal W P) (rbar σ₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasLaw (fun ω ↦ rbar + σ₀ * W T.toNNReal ω / T)
      (gaussianReal rbar (whiteNoiseAvgVar σ₀ T).toNNReal) P := by
  have h1 := gaussianReal_const_add (gaussianReal_const_mul (hW.hasLaw_eval T.toNNReal) (σ₀ / T))
    rbar
  have hfn : (fun ω ↦ rbar + (σ₀ / T) * W T.toNNReal ω) =
      fun ω ↦ rbar + σ₀ * W T.toNNReal ω / T := by ext ω; ring
  have hvar : NNReal.mk ((σ₀ / T) ^ 2) (sq_nonneg _) * T.toNNReal =
      (whiteNoiseAvgVar σ₀ T).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, whiteNoiseAvgVar_apply, Real.coe_toNNReal _ hT.le,
      Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ₀) hT.le)]
    field_simp [hT.ne']
  rwa [mul_zero, zero_add, hfn, hvar] at h1

theorem tendsto_whiteNoiseAvgVar_atTop {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    Tendsto (whiteNoiseAvgVar σ₀) (𝓝[>] 0) atTop := by
  simpa only [whiteNoiseAvgVar_def, div_eq_mul_inv] using
    tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_ne_zero hσ₀)

/-- Mean `\mathbb{E}(r(t)) = \overline{r} + (r_0 - \overline{r}) e^{-m_0 t}` of `(5.3)`. -/
def ouMean (r₀ rbar m₀ t : ℝ) : ℝ := rbar + (r₀ - rbar) * Real.exp (-m₀ * t)

theorem ouMean_def :
    ouMean = fun r₀ rbar m₀ t : ℝ ↦ rbar + (r₀ - rbar) * Real.exp (-m₀ * t) := by rfl

@[simp, grind =]
theorem ouMean_apply (r₀ rbar m₀ t : ℝ) :
    ouMean r₀ rbar m₀ t = rbar + (r₀ - rbar) * Real.exp (-m₀ * t) := by rfl

/-- Variance `\mathbb{V}\mathrm{ar}(r(t)) = \frac{\sigma_0^2}{2 m_0}(1 - e^{-2 m_0 t})` of `(5.3)`.
-/
def ouVar (m₀ σ₀ t : ℝ) : ℝ := σ₀ ^ 2 / (2 * m₀) * (1 - Real.exp (-2 * m₀ * t))

theorem ouVar_def :
    ouVar = fun m₀ σ₀ t : ℝ ↦ σ₀ ^ 2 / (2 * m₀) * (1 - Real.exp (-2 * m₀ * t)) := by rfl

@[simp, grind =]
theorem ouVar_apply (m₀ σ₀ t : ℝ) :
    ouVar m₀ σ₀ t = σ₀ ^ 2 / (2 * m₀) * (1 - Real.exp (-2 * m₀ * t)) := by rfl

theorem ouMean_zero (r₀ rbar m₀ : ℝ) : ouMean r₀ rbar m₀ 0 = r₀ := by simp

theorem tendsto_ouMean_zero (r₀ rbar m₀ : ℝ) : Tendsto (ouMean r₀ rbar m₀) (𝓝 0) (𝓝 r₀) := by
  have hc : Continuous (ouMean r₀ rbar m₀) := by rw [ouMean_def]; fun_prop
  simpa only [ouMean_zero] using hc.tendsto 0

theorem tendsto_ouMean_zero_eq_rbar_iff (r₀ rbar m₀ : ℝ) :
    Tendsto (ouMean r₀ rbar m₀) (𝓝 0) (𝓝 rbar) ↔ r₀ = rbar :=
  ⟨fun h ↦ tendsto_nhds_unique (tendsto_ouMean_zero r₀ rbar m₀) h,
   fun h ↦ h ▸ tendsto_ouMean_zero r₀ r₀ m₀⟩

theorem tendsto_ouMean_atTop (r₀ rbar : ℝ) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    Tendsto (ouMean r₀ rbar m₀) atTop (𝓝 rbar) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-m₀ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hm₀))
  simpa [ouMean_def] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)

theorem ouVar_zero (m₀ σ₀ : ℝ) : ouVar m₀ σ₀ 0 = 0 := by simp

theorem tendsto_ouVar_zero (m₀ σ₀ : ℝ) : Tendsto (ouVar m₀ σ₀) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (ouVar m₀ σ₀) := by rw [ouVar_def]; fun_prop
  simpa only [ouVar_zero] using hc.tendsto 0

theorem ouVar_nonneg {m₀ : ℝ} (hm₀ : 0 < m₀) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ouVar m₀ σ₀ t := by
  rw [ouVar_apply]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))

/-- Concrete OU growth process `(5.3)` realized on `(ℱ, W, P)` via `linearPeriodicSDESol`. -/
def ouGrowthProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (r₀ rbar m₀ σ₀ t : ℝ) (ω : Ω) : ℝ :=
  rbar + linearPeriodicSDESol hW (fun _ ↦ (-m₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ ↦ σ₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ r₀ - rbar) 1 t ω 0

theorem ouGrowthProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (r₀ rbar m₀ σ₀ t : ℝ) :
    ouGrowthProcess hW r₀ rbar m₀ σ₀ t = fun ω ↦
      rbar + linearPeriodicSDESol hW (fun _ ↦ (-m₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ σ₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ r₀ - rbar) 1 t ω 0 := by rfl

@[simp, grind =]
theorem ouGrowthProcess_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (r₀ rbar m₀ σ₀ t : ℝ) (ω : Ω) :
    ouGrowthProcess hW r₀ rbar m₀ σ₀ t ω =
      rbar + linearPeriodicSDESol hW (fun _ ↦ (-m₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ σ₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ r₀ - rbar) 1 t ω 0 := by rfl

private lemma exp_smul_smul_one_fin_one (c t : ℝ) :
    NormedSpace.exp (t • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      Matrix.diagonal fun _ : Fin 1 ↦ Real.exp (c * t) := by
  rw [show t • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = Matrix.diagonal fun _ : Fin 1 ↦ c * t by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_comm], Matrix.exp_diagonal]
  ext i j; simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]

/-- Gaussian law `r(t) \sim \mathbb{N}(\mathbb{E}(r(t)), \mathbb{V}\mathrm{ar}(r(t)))`. -/
theorem hasLaw_ouGrowthProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω)) (r₀ rbar : ℝ) {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (σ₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (ouGrowthProcess hW r₀ rbar m₀ σ₀ t)
      (gaussianReal (ouMean r₀ rbar m₀ t) (ouVar m₀ σ₀ t).toNNReal) P := by
  have := hW.isProbabilityMeasure
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (-m₀) • 1
  let Γ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ σ₀ • 1
  let μ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ r₀ - rbar
  have hZ₀_law : HasLaw (fun _ : Ω ↦ μ₀) (multivariateGaussian μ₀ 0) P :=
    ⟨measurable_const.aemeasurable, by
      have hdir : multivariateGaussian μ₀ (0 : Matrix (Fin 1) (Fin 1) ℝ) = Measure.dirac μ₀ :=
        Measure.ext_of_charFun <| funext fun x ↦ by
          rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
          simp [real_inner_comm]
      rw [hdir, Measure.map_const]; simp⟩
  have hvec := hasLaw_const_add_linearPeriodicSDESol (C := C) (Γ := Γ) hW hc continuous_const
    continuous_const (measurable_const : Measurable[ℱ 0] fun _ _ ↦ r₀ - rbar)
    Matrix.PosSemidef.zero hZ₀_law (fun _ ↦ rbar) zero_le_one ht
  let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hlin_law : HasLaw (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪q, x⟫_ℝ)
      ((multivariateGaussian (WithLp.toLp 2 ((fun _ ↦ rbar) + fundamentalMatrix C t *ᵥ μ₀.ofLp))
        (periodicCovariance C Γ 0 1 t)).map (fun x ↦ ⟪q, x⟫_ℝ))
      (multivariateGaussian (WithLp.toLp 2 ((fun _ ↦ rbar) + fundamentalMatrix C t *ᵥ μ₀.ofLp))
        (periodicCovariance C Γ 0 1 t)) :=
    ⟨(continuous_const.inner continuous_id).measurable.aemeasurable, rfl⟩
  have hproj := hlin_law.comp hvec
  rw [map_inner_multivariateGaussian _ q (posSemidef_periodicCovariance continuous_const
    continuous_const Matrix.PosSemidef.zero zero_le_one ht)] at hproj
  have hinner : (fun ω ↦ ⟪q, WithLp.toLp 2 ((fun _ ↦ rbar) +
      linearPeriodicSDESol hW C Γ (fun _ _ ↦ r₀ - rbar) 1 t ω)⟫_ℝ) =
      ouGrowthProcess hW r₀ rbar m₀ σ₀ t := by
    ext ω
    simp [q, EuclideanSpace.single, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, C, Γ]
  have hmean : ⟪q, WithLp.toLp 2 ((fun _ ↦ rbar) + fundamentalMatrix C t *ᵥ μ₀.ofLp)⟫_ℝ =
      ouMean r₀ rbar m₀ t := by
    simp only [q, EuclideanSpace.single, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_one, Fin.isValue, Pi.add_apply, Matrix.mulVec, μ₀,
      fundamentalMatrix_const, C]
    rw [exp_smul_smul_one_fin_one (-m₀) t]; simp [ouMean_apply, mul_comm]
  have hvar : ⟪q, (periodicCovariance C Γ 0 1 t).toEuclideanLin q⟫_ℝ = ouVar m₀ σ₀ t := by
    have hG : diffusionGramian C Γ t 0 0 = ∫ s in (0 : ℝ)..t, σ₀ ^ 2 * Real.exp (2 * m₀ * s) := by
      rw [diffusionGramian_entry continuous_const continuous_const t 0 0]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [fundamentalMatrixInv_const,
        show (-s) • (-m₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = s • (m₀ • 1) by
          simp [smul_smul], exp_smul_smul_one_fin_one m₀ s]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_one, Fin.isValue, ↓reduceIte,
        mul_one]
      rw [show Real.exp (m₀ * s) * σ₀ * (Real.exp (m₀ * s) * σ₀) =
          σ₀ ^ 2 * (Real.exp (m₀ * s) * Real.exp (m₀ * s)) by ring, ← Real.exp_add,
        ← two_mul, mul_assoc]
    have hftc : ∫ s in (0 : ℝ)..t, σ₀ ^ 2 * Real.exp (2 * m₀ * s) =
        σ₀ ^ 2 / (2 * m₀) * (Real.exp (2 * m₀ * t) - 1) := by
      have hF : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun u ↦ σ₀ ^ 2 / (2 * m₀) * Real.exp (2 * m₀ * u))
          (σ₀ ^ 2 * Real.exp (2 * m₀ * s)) s := fun s _ ↦ by
        refine ((((hasDerivAt_id s).const_mul (2 * m₀)).exp).const_mul
          (σ₀ ^ 2 / (2 * m₀))).congr_deriv ?_
        dsimp only [id]; field_simp [hm₀]
      simpa [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
    have hC_fund : fundamentalMatrix C t = Matrix.diagonal fun _ : Fin 1 ↦ Real.exp (-m₀ * t) := by
      rw [show C = fun _ ↦ (-m₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
        fundamentalMatrix_const, exp_smul_smul_one_fin_one (-m₀) t]
    have hq0 : q.ofLp 0 = 1 := by simp [q]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
      periodicCovariance_apply, zero_add, one_smul, hq0, mul_one]
    rw [hC_fund]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Fin.isValue, ↓reduceIte, hG, hftc, ouVar_apply]
    rw [show Real.exp (-m₀ * t) * (σ₀ ^ 2 / (2 * m₀) * (Real.exp (2 * m₀ * t) - 1)) *
        Real.exp (-m₀ * t) = σ₀ ^ 2 / (2 * m₀) * (Real.exp (-m₀ * t) * Real.exp (-m₀ * t) *
        Real.exp (2 * m₀ * t) - Real.exp (-m₀ * t) * Real.exp (-m₀ * t)) by ring,
      ← Real.exp_add, ← Real.exp_add, show -m₀ * t + -m₀ * t + 2 * m₀ * t = 0 by ring,
      Real.exp_zero, show -m₀ * t + -m₀ * t = -2 * m₀ * t by ring]
  dsimp only [Function.comp_def] at hproj
  rwa [hinner, hmean, hvar] at hproj

/-- Exact time-average variance `\mathbb{V}\mathrm{ar}(\langle r(T)\rangle)` of `(5.3)`. -/
def ouAvgVar (m₀ σ₀ T : ℝ) : ℝ := (σ₀ ^ 2 / (m₀ ^ 2 * T ^ 2)) *
  (T - 2 * (1 - Real.exp (-m₀ * T)) / m₀ + (1 - Real.exp (-2 * m₀ * T)) / (2 * m₀))

theorem ouAvgVar_def : ouAvgVar = fun m₀ σ₀ T : ℝ ↦ (σ₀ ^ 2 / (m₀ ^ 2 * T ^ 2)) *
    (T - 2 * (1 - Real.exp (-m₀ * T)) / m₀ + (1 - Real.exp (-2 * m₀ * T)) / (2 * m₀)) := by rfl

@[simp, grind =]
theorem ouAvgVar_apply (m₀ σ₀ T : ℝ) : ouAvgVar m₀ σ₀ T = (σ₀ ^ 2 / (m₀ ^ 2 * T ^ 2)) *
    (T - 2 * (1 - Real.exp (-m₀ * T)) / m₀ + (1 - Real.exp (-2 * m₀ * T)) / (2 * m₀)) := by rfl

private lemma exp_bound_four {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 * (5 / 96) := by
  have hb := Real.exp_bound hx (n := 4) (by norm_num)
  have hs : ∑ m ∈ Finset.range 4, x ^ m / m.factorial = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hf : ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * ((4 : ℕ) : ℝ))) = 5 / 96 := by
    norm_num [Nat.factorial]
  rwa [hs, hf] at hb

/-- Small-time asymptotic `(5.3)`: `\mathbb{V}\mathrm{ar}(\langle r(T)\rangle) =
\frac{\sigma_0^2}{3} T + O(T^2)` as `T \to 0`. -/
theorem ouAvgVar_isBigO {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (σ₀ : ℝ) :
    (fun T : ℝ ↦ ouAvgVar m₀ σ₀ T - (σ₀ ^ 2 / 3) * T) =O[𝓝 0] (fun T : ℝ ↦ T ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (σ₀ ^ 2 * |m₀| * (25 / 48 : ℝ)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * |m₀| + 1))] with T hT
  have hTabs : |T| < 1 / (2 * |m₀| + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hT
  by_cases hT0 : T = 0
  · subst hT0; simp
  · have hmul : |m₀| * |T| ≤ 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * |m₀| + 1)).mp hTabs
      nlinarith [abs_nonneg m₀, abs_nonneg T]
    set R1 := Real.exp (-m₀ * T) - (1 + -m₀ * T + (-m₀ * T) ^ 2 / 2 + (-m₀ * T) ^ 3 / 6)
    set R2 := Real.exp (-2 * m₀ * T) -
      (1 + -2 * m₀ * T + (-2 * m₀ * T) ^ 2 / 2 + (-2 * m₀ * T) ^ 3 / 6)
    have hdiff : ouAvgVar m₀ σ₀ T - (σ₀ ^ 2 / 3) * T =
        (σ₀ ^ 2 / (m₀ ^ 2 * T ^ 2)) * (2 * R1 / m₀ - R2 / (2 * m₀)) := by
      rw [ouAvgVar_apply, show Real.exp (-m₀ * T) =
          1 - m₀ * T + m₀ ^ 2 * T ^ 2 / 2 - m₀ ^ 3 * T ^ 3 / 6 + R1 by dsimp [R1]; ring,
        show Real.exp (-2 * m₀ * T) =
          1 - 2 * m₀ * T + 2 * m₀ ^ 2 * T ^ 2 - 4 * m₀ ^ 3 * T ^ 3 / 3 + R2 by dsimp [R2]; ring]
      field_simp [hm₀, hT0]; ring
    have hR1 : |R1| ≤ |m₀| ^ 4 * |T| ^ 4 * (5 / 96) := by
      simpa [R1, abs_mul, abs_neg, mul_pow] using
        exp_bound_four (x := -m₀ * T) (by rw [abs_mul, abs_neg]; linarith)
    have hR2 : |R2| ≤ 16 * |m₀| ^ 4 * |T| ^ 4 * (5 / 96) := by
      have h2 := exp_bound_four (x := -2 * m₀ * T)
        (by rw [abs_mul, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; linarith)
      rw [show |-2 * m₀ * T| ^ 4 = 16 * |m₀| ^ 4 * |T| ^ 4 by
        rw [abs_mul, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num]; ring] at h2
      exact h2
    have hm_abs : 0 < |m₀| := abs_pos.mpr hm₀
    have hT_abs : 0 < |T| := abs_pos.mpr hT0
    have htri : |2 * R1 / m₀ - R2 / (2 * m₀)| ≤ |m₀| ^ 3 * (25 / 48 : ℝ) * |T| ^ 4 := by
      calc |2 * R1 / m₀ - R2 / (2 * m₀)| ≤ |2 * R1 / m₀| + |R2 / (2 * m₀)| := abs_sub _ _
        _ = 2 / |m₀| * |R1| + 1 / (2 * |m₀|) * |R2| := by
          simp only [abs_div, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
        _ ≤ 2 / |m₀| * (|m₀| ^ 4 * |T| ^ 4 * (5 / 96)) +
            1 / (2 * |m₀|) * (16 * |m₀| ^ 4 * |T| ^ 4 * (5 / 96)) :=
          add_le_add (mul_le_mul_of_nonneg_left hR1 (by positivity))
            (mul_le_mul_of_nonneg_left hR2 (by positivity))
        _ = |m₀| ^ 3 * (25 / 48 : ℝ) * |T| ^ 4 := by field_simp [hm_abs.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hdiff, abs_mul, abs_div,
      abs_of_nonneg (sq_nonneg σ₀), abs_mul, abs_pow, abs_pow]
    calc σ₀ ^ 2 / (|m₀| ^ 2 * |T| ^ 2) * |2 * R1 / m₀ - R2 / (2 * m₀)|
        ≤ σ₀ ^ 2 / (|m₀| ^ 2 * |T| ^ 2) * (|m₀| ^ 3 * (25 / 48 : ℝ) * |T| ^ 4) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = σ₀ ^ 2 * |m₀| * (25 / 48 : ℝ) * |T| ^ 2 := by field_simp [hm_abs.ne', hT_abs.ne']

end WhiteNoiseVsOU

/-! ### 3. Stochastic Logistic--OU System `(5.4)` and Linearization -/

section LogisticOUSystem

/-- Invariant state space `\mathbb{R}_+ \times \mathbb{R}` for system `(5.4)`. -/
def logisticOUStateSpace : Set (Fin 2 → ℝ) := {x | 0 < x 0}

theorem logisticOUStateSpace_def : logisticOUStateSpace = {x : Fin 2 → ℝ | 0 < x 0} := by rfl

@[simp, grind =]
theorem mem_logisticOUStateSpace_iff {x : Fin 2 → ℝ} : x ∈ logisticOUStateSpace ↔ 0 < x 0 := by
  rfl

/-- Deterministic drift vector field `(x(r - bx), m_0(\overline{r} - r))` of `(5.4)`. -/
def logisticOUDrift (rbar m₀ b _t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 0 * (x 1 - b * x 0) else m₀ * (rbar - x 1)

theorem logisticOUDrift_def (rbar m₀ b : ℝ) : logisticOUDrift rbar m₀ b =
    fun (_ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) ↦
      if i = 0 then x 0 * (x 1 - b * x 0) else m₀ * (rbar - x 1) := by rfl

@[simp, grind =]
theorem logisticOUDrift_apply (rbar m₀ b t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    logisticOUDrift rbar m₀ b t x i =
      if i = 0 then x 0 * (x 1 - b * x 0) else m₀ * (rbar - x 1) := by rfl

/-- Diffusion matrix `\mathrm{diag}(0, \sigma(t))` of `(5.4)`. -/
def logisticOUNoise (σ : ℝ → ℝ) (t : ℝ) (_x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else σ t

theorem logisticOUNoise_def (σ : ℝ → ℝ) : logisticOUNoise σ = fun (t : ℝ) (_ : Fin 2 → ℝ) ↦
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else σ t := by rfl

@[simp, grind =]
theorem logisticOUNoise_apply (σ : ℝ → ℝ) (t : ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    logisticOUNoise σ t x i j = if i = j then (if i = 0 then 0 else σ t) else 0 := by
  simp [logisticOUNoise, Matrix.diagonal_apply]

/-- Constant equilibrium trajectory `\mathbf{X}^\star(t) = (\overline{r}/b, \overline{r})^\top`.
-/
def logisticOUXStar (rbar b _t : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then rbar / b else rbar

theorem logisticOUXStar_def (rbar b : ℝ) : logisticOUXStar rbar b =
    fun (_ : ℝ) (i : Fin 2) ↦ if i = 0 then rbar / b else rbar := by rfl

@[simp, grind =]
theorem logisticOUXStar_apply (rbar b t : ℝ) (i : Fin 2) :
    logisticOUXStar rbar b t i = if i = 0 then rbar / b else rbar := by rfl

/-- Constant linearized Jacobian `C^*` of `(5.4)`. -/
def logisticOUJac (rbar m₀ b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
  if i = 0 then (if j = 0 then -rbar else rbar / b) else (if j = 0 then 0 else -m₀)

theorem logisticOUJac_def (rbar m₀ b : ℝ) : logisticOUJac rbar m₀ b = Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -rbar else rbar / b) else (if j = 0 then 0 else -m₀) := by rfl

@[simp, grind =]
theorem logisticOUJac_apply (rbar m₀ b : ℝ) (i j : Fin 2) : logisticOUJac rbar m₀ b i j =
    if i = 0 then (if j = 0 then -rbar else rbar / b) else (if j = 0 then 0 else -m₀) := by rfl

theorem pnoaDriftJacobian_logisticOU (rbar m₀ : ℝ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    pnoaDriftJacobian (logisticOUDrift rbar m₀ b) (logisticOUXStar rbar b) t =
      logisticOUJac rbar m₀ b := by
  ext i j; rw [pnoaDriftJacobian_apply, spatialJacobian_apply, logisticOUJac_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceEq, ↓reduceIte, logisticOUXStar_apply]
  · have h00 : HasDerivAt (fun s : ℝ ↦ s * (rbar - b * s)) (-rbar) (rbar / b) := by
      refine ((((hasDerivAt_id (rbar / b)).const_mul rbar).sub
        ((hasDerivAt_pow 2 (rbar / b)).const_mul b)).congr_of_eventuallyEq
        (.of_forall fun s ↦ by dsimp only [Pi.sub_apply, id]; ring)).congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      rw [← mul_assoc, mul_comm b 2, mul_assoc, mul_div_cancel₀ _ hb]; ring
    rw [show (fun s : ℝ ↦ logisticOUDrift rbar m₀ b t
        (Function.update (logisticOUXStar rbar b t) 0 s) 0) =
        fun s : ℝ ↦ s * (rbar - b * s) by ext s; simp, h00.deriv]
  · have h01 : HasDerivAt (fun s : ℝ ↦ (rbar / b) * (s - b * (rbar / b))) (rbar / b) rbar := by
      simpa using ((hasDerivAt_id rbar).sub_const (b * (rbar / b))).const_mul (rbar / b)
    rw [show (fun s : ℝ ↦ logisticOUDrift rbar m₀ b t
        (Function.update (logisticOUXStar rbar b t) 1 s) 0) =
        fun s : ℝ ↦ (rbar / b) * (s - b * (rbar / b)) by ext s; simp, h01.deriv]
  · rw [show (fun s : ℝ ↦ logisticOUDrift rbar m₀ b t
        (Function.update (logisticOUXStar rbar b t) 0 s) 1) = fun _ ↦ 0 by ext s; simp, deriv_const]
  · have h11 : HasDerivAt (fun s : ℝ ↦ m₀ * (rbar - s)) (-m₀) rbar := by
      simpa using ((hasDerivAt_id rbar).const_sub rbar).const_mul m₀
    rw [show (fun s : ℝ ↦ logisticOUDrift rbar m₀ b t
        (Function.update (logisticOUXStar rbar b t) 1 s) 1) =
        fun s : ℝ ↦ m₀ * (rbar - s) by ext s; simp, h11.deriv]

theorem pnoaNoiseMatrix_logisticOU (σ : ℝ → ℝ) (rbar b t : ℝ) :
    pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) t = logisticOUNoise σ t 0 := by
  rw [pnoaNoiseMatrix_def]; rfl

end LogisticOUSystem

/-! ### 4. Explicit Fundamental Matrices (`m_0 \neq \overline{r}` and `m_0 = \overline{r}`) -/

section FundamentalMatrices

open scoped Matrix.Norms.Operator

/-- Explicit fundamental matrix `\boldsymbol{\Phi}_{C^\star}(t)` for `m_0 \neq \overline{r}`. -/
def logisticOUFundMat (rbar m₀ b t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then Real.exp (-rbar * t)
    else rbar * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) / (b * (rbar - m₀)))
    else (if j = 0 then 0 else Real.exp (-m₀ * t))

theorem logisticOUFundMat_def (rbar m₀ b t : ℝ) : logisticOUFundMat rbar m₀ b t =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then Real.exp (-rbar * t)
      else rbar * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) / (b * (rbar - m₀)))
      else (if j = 0 then 0 else Real.exp (-m₀ * t)) := by rfl

@[simp, grind =]
theorem logisticOUFundMat_apply (rbar m₀ b t : ℝ) (i j : Fin 2) :
    logisticOUFundMat rbar m₀ b t i j = if i = 0 then (if j = 0 then Real.exp (-rbar * t)
      else rbar * (Real.exp (-m₀ * t) - Real.exp (-rbar * t)) / (b * (rbar - m₀)))
      else (if j = 0 then 0 else Real.exp (-m₀ * t)) := by rfl

/-- Explicit fundamental matrix `\boldsymbol{\Phi}_{C^\star}(t)` for `m_0 = \overline{r}`. -/
def logisticOUFundMatEqual (rbar b t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then Real.exp (-rbar * t)
    else rbar * t * Real.exp (-rbar * t) / b) else (if j = 0 then 0 else Real.exp (-rbar * t))

theorem logisticOUFundMatEqual_def (rbar b t : ℝ) : logisticOUFundMatEqual rbar b t =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then Real.exp (-rbar * t)
      else rbar * t * Real.exp (-rbar * t) / b) else (if j = 0 then 0 else Real.exp (-rbar * t)) :=
  by rfl

@[simp, grind =]
theorem logisticOUFundMatEqual_apply (rbar b t : ℝ) (i j : Fin 2) :
    logisticOUFundMatEqual rbar b t i j = if i = 0 then (if j = 0 then Real.exp (-rbar * t)
      else rbar * t * Real.exp (-rbar * t) / b) else (if j = 0 then 0 else Real.exp (-rbar * t)) :=
  by rfl

private lemma hasDerivAt_upperFinTwo {f00 f01 f11 : ℝ → ℝ} {f00' f01' f11' t : ℝ}
    (h00 : HasDerivAt f00 f00' t) (h01 : HasDerivAt f01 f01' t) (h11 : HasDerivAt f11 f11' t) :
    HasDerivAt (fun s ↦ f00 s • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        f01 s • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) +
        f11 s • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ))
      (f00' • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        f01' • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) +
        f11' • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ)) t :=
  ((h00.smul_const _).add (h01.smul_const _)).add (h11.smul_const _)

private lemma fundamentalMatrix_const_eq_of_hasDerivAt {A : Matrix (Fin 2) (Fin 2) ℝ}
    {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h0 : Φ 0 = 1)
    (hd : ∀ u : ℝ, HasDerivAt Φ (A * Φ u) u) (t : ℝ) :
    fundamentalMatrix (fun _ ↦ A) t = Φ t ∧ fundamentalMatrixInv (fun _ ↦ A) t = Φ (-t) := by
  have hmain : ∀ s : ℝ, fundamentalMatrix (fun _ ↦ A) s = Φ s := fun s ↦ by
    have heq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hd s
    rw [h0, Matrix.mul_one, ← fundamentalMatrix_def] at heq; exact heq.symm
  exact ⟨hmain t, by rw [fundamentalMatrixInv_const, ← fundamentalMatrix_const, hmain (-t)]⟩

theorem logisticOUFundMat_eq (rbar m₀ : ℝ) {b : ℝ} (hb : b ≠ 0) (hm : m₀ ≠ rbar) (t : ℝ) :
    fundamentalMatrix (fun _ ↦ logisticOUJac rbar m₀ b) t = logisticOUFundMat rbar m₀ b t ∧
      fundamentalMatrixInv (fun _ ↦ logisticOUJac rbar m₀ b) t =
        logisticOUFundMat rbar m₀ b (-t) := by
  have hrm : rbar - m₀ ≠ 0 := sub_ne_zero.mpr hm.symm
  let f00 : ℝ → ℝ := fun u ↦ Real.exp (-rbar * u)
  let f01 : ℝ → ℝ := fun u ↦
    rbar * (Real.exp (-m₀ * u) - Real.exp (-rbar * u)) / (b * (rbar - m₀))
  let f11 : ℝ → ℝ := fun u ↦ Real.exp (-m₀ * u)
  have hΦ : ∀ s : ℝ, f00 s • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
      f01 s • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) +
      f11 s • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) = logisticOUFundMat rbar m₀ b s :=
    fun s ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [f00, f01, f11]
  refine fundamentalMatrix_const_eq_of_hasDerivAt
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun u ↦ ?_) t
  have hd00 : HasDerivAt f00 (-rbar * Real.exp (-rbar * u)) u := by
    simpa [f00, mul_comm] using ((hasDerivAt_id u).const_mul (-rbar)).exp
  have hd11 : HasDerivAt f11 (-m₀ * Real.exp (-m₀ * u)) u := by
    simpa [f11, mul_comm] using ((hasDerivAt_id u).const_mul (-m₀)).exp
  have hd01 : HasDerivAt f01 (rbar * (-m₀ * Real.exp (-m₀ * u) - -rbar * Real.exp (-rbar * u)) /
      (b * (rbar - m₀))) u := by
    simpa [f01, mul_comm, mul_div_assoc] using (((((hasDerivAt_id u).const_mul (-m₀)).exp).sub
      (((hasDerivAt_id u).const_mul (-rbar)).exp)).const_mul rbar).div_const (b * (rbar - m₀))
  refine ((hasDerivAt_upperFinTwo hd00 hd01 hd11).congr_of_eventuallyEq
    (.of_forall fun s ↦ (hΦ s).symm)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hb, hrm]; ring

theorem logisticOUFundMatEqual_eq (rbar m₀ : ℝ) {b : ℝ} (hb : b ≠ 0) (hm : m₀ = rbar) (t : ℝ) :
    fundamentalMatrix (fun _ ↦ logisticOUJac rbar m₀ b) t = logisticOUFundMatEqual rbar b t ∧
      fundamentalMatrixInv (fun _ ↦ logisticOUJac rbar m₀ b) t =
        logisticOUFundMatEqual rbar b (-t) := by
  rcases hm with rfl
  let f00 : ℝ → ℝ := fun u ↦ Real.exp (-m₀ * u)
  let f01 : ℝ → ℝ := fun u ↦ m₀ * u * Real.exp (-m₀ * u) / b
  have hΦ : ∀ s : ℝ, f00 s • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
      f01 s • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) +
      f00 s • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) = logisticOUFundMatEqual m₀ b s :=
    fun s ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [f00, f01]
  refine fundamentalMatrix_const_eq_of_hasDerivAt
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun u ↦ ?_) t
  have hd00 : HasDerivAt f00 (-m₀ * Real.exp (-m₀ * u)) u := by
    simpa [f00, mul_comm] using ((hasDerivAt_id u).const_mul (-m₀)).exp
  have hd01 : HasDerivAt f01
      ((m₀ * Real.exp (-m₀ * u) + m₀ * u * (-m₀ * Real.exp (-m₀ * u))) / b) u := by
    simpa [f01, mul_comm] using
      (((hasDerivAt_id u).const_mul m₀).mul (((hasDerivAt_id u).const_mul (-m₀)).exp)).div_const b
  refine ((hasDerivAt_upperFinTwo hd00 hd01 hd00).congr_of_eventuallyEq
    (.of_forall fun s ↦ (hΦ s).symm)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hb]; ring

/-- Unconditional `\overline{\mathbf{CM}}(2)` contraction of `\Phi_{C^\star}(\theta)`. -/
theorem isContractingInvertible_logisticOUJac {rbar m₀ : ℝ} (hrbar : 0 < rbar) (hm₀ : 0 < m₀)
    (b : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsContractingInvertible (fundamentalMatrix (fun _ ↦ logisticOUJac rbar m₀ b) θ) := by
  let M := fundamentalMatrix (fun _ ↦ logisticOUJac rbar m₀ b) θ
  have htri : M 1 0 = 0 ∧ M 0 0 = Real.exp (-rbar * θ) ∧ M 1 1 = Real.exp (-m₀ * θ) := by
    by_cases hb : b = 0
    · have hdiag : θ • logisticOUJac rbar m₀ b =
          Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then θ * (-rbar) else θ * (-m₀) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb]
      have hexp : M = Matrix.diagonal fun i : Fin 2 ↦
          Real.exp (if i = 0 then θ * (-rbar) else θ * (-m₀)) := by
        rw [show M = NormedSpace.exp (θ • logisticOUJac rbar m₀ b) from
          fundamentalMatrix_const _ _, hdiag, Matrix.exp_diagonal]
        ext i j; simp [Matrix.diagonal_apply, Real.exp_eq_exp_ℝ]
      simp [hexp, mul_comm]
    · by_cases hm : m₀ = rbar
      · rw [show M = logisticOUFundMatEqual rbar b θ from
          (logisticOUFundMatEqual_eq rbar m₀ hb hm θ).1]; simp [hm]
      · rw [show M = logisticOUFundMat rbar m₀ b θ from
          (logisticOUFundMat_eq rbar m₀ hb hm θ).1]; simp
  have hchar : M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, htri.1, mul_zero,
      sub_zero]
    simp only [map_add, map_mul]; ring
  rw [isContractingInvertible_iff]
  intro μ hμ
  rw [show fundamentalMatrix (fun _ ↦ logisticOUJac rbar m₀ b) θ = M from rfl, hchar] at hμ
  simp only [map_mul, map_sub, mul_eq_zero, sub_eq_zero, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap] at hμ
  rcases hμ with rfl | rfl
  · rw [htri.2.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  · rw [htri.2.2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

end FundamentalMatrices

/-! ### 5. Unconditional Assumption 2.1 Satisfaction and Remark 5.2 -/

section PNOASatisfactionAndRemark5_2

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (t : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂nnvolume = ∫ u in (0 : ℝ)..(t : ℝ), g u := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc (0 : ℝ≥0) t := by
    ext s; simp [Set.mem_Ioc]
  have hinter : Set.Ioc (0 : ℝ) (t : ℝ) ∩ Set.Ici 0 = Set.Ioc 0 (t : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ le_of_lt hx.1
  have haes : AEStronglyMeasurable g (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [TauCeti.map_coe_nnvolume]; exact hg.aestronglyMeasurable measurableSet_Ici
  have hmap : ∫ s in Set.Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂nnvolume =
      ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), g u ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [← hpre, setIntegral_map measurableSet_Ioc haes
      NNReal.continuous_coe.measurable.aemeasurable]
  rw [hmap, TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

private lemma integral_Ioc_toNNReal_eq {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ} (hu : 0 ≤ u) :
    ∫ s in Set.Ioc (0 : ℝ≥0) u.toNNReal, g (s : ℝ) ∂nnvolume = ∫ s in (0 : ℝ)..u, g s := by
  rw [integral_Ioc_nnvolume_eq_intervalIntegral hg.continuousOn u.toNNReal, Real.coe_toNNReal u hu]

private lemma multiWienerLocalItoIntegral_zero :
    ∀ᵐ ω ∂multiWienerMeasure (Fin 2), ∀ t : ℝ≥0,
      multiWienerLocalItoIntegral (fun (_ : Fin 2) _ _ ↦ (0 : ℝ)) t ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun k : Fin 2 ↦
    (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k).localItoIntegral_zero_indist
      (.of_forall (continuous_multiWienerCoord k))] with ω hω t
  exact Finset.sum_eq_zero fun k _ ↦ hω k t

private lemma eq_zero_of_exp_neg_mul_eq {c θ x : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (h : Real.exp (-c * θ) * x = x) : x = 0 := by
  by_contra hne
  exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc hθ))).ne
    (mul_right_cancel₀ hne (by simpa using h))

private lemma inv_logistic_hasDerivWithinAt_of_integral {φ y : ℝ → ℝ} {b y₀ : ℝ}
    (hφ : Continuous φ) (hy : Continuous y) (hy_ne : ∀ u ∈ Set.Ici (0 : ℝ), y u ≠ 0)
    (hy_int : ∀ u ∈ Set.Ici (0 : ℝ), y u = y₀ + ∫ s in (0 : ℝ)..u, y s * (φ s - b * y s))
    {u : ℝ} (hu : u ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (y s)⁻¹) (b - φ u * (y u)⁻¹) (Set.Ici 0) u := by
  have hc : Continuous fun s : ℝ ↦ y s * (φ s - b * y s) := by fun_prop
  have hd : HasDerivWithinAt y (logisticDrift (φ u) b (y u)) (Set.Ici 0) u := by
    simpa [logisticDrift_apply] using
      ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add y₀).hasDerivWithinAt.congr hy_int
        (hy_int u hu)
  exact hasDerivWithinAt_inv_logistic (hy_ne u hu) hd

private lemma logisticOU_orbit_unique {rbar m₀ b θ : ℝ} (hrbar : 0 < rbar) (hm₀ : 0 < m₀)
    (hθ : 0 < θ) {Y : ℝ → Fin 2 → ℝ}
    (hY : IsPeriodicODESolOn (logisticOUDrift rbar m₀ b) logisticOUStateSpace θ Y)
    {t : ℝ} (ht : 0 ≤ t) : Y t = logisticOUXStar rbar b t := by
  let z : ℝ → ℝ := fun u ↦ Y u 1 - rbar
  have hz_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (-m₀ * z u) (Set.Ici 0) u := fun u hu ↦ by
    have h1 : HasDerivWithinAt (fun s ↦ Y s 1) (m₀ * (rbar - Y u 1)) (Set.Ici 0) u := by
      simpa [logisticOUDrift_apply] using hasDerivWithinAt_pi.mp (hY.hasDerivWithinAt u hu) 1
    refine (h1.sub_const rbar).congr_deriv ?_; dsimp [z]; ring
  have hz_eq : ∀ u ∈ Set.Ici (0 : ℝ), z u = Real.exp (-m₀ * u) * z 0 := fun u hu ↦ by
    simpa [smul_eq_mul, mul_comm] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      ordConnected_Ici continuousOn_const hz_d (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu
  have hz0 : z 0 = 0 := eq_zero_of_exp_neg_mul_eq hm₀ hθ <| by
    have h := hY.periodic 0; simp only [zero_add] at h
    exact (hz_eq θ hθ.le).symm.trans (by dsimp [z]; rw [h])
  have hr_eq : ∀ u ∈ Set.Ici (0 : ℝ), Y u 1 = rbar := fun u hu ↦
    sub_eq_zero.mp ((hz_eq u hu).trans (by rw [hz0, mul_zero]))
  let w : ℝ → ℝ := fun u ↦ (Y u 0)⁻¹ - b / rbar
  have hw_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (-rbar * w u) (Set.Ici 0) u := fun u hu ↦ by
    have hx0 : HasDerivWithinAt (fun s ↦ Y s 0) (logisticDrift rbar b (Y u 0)) (Set.Ici 0) u := by
      simpa [logisticOUDrift_apply, hr_eq u hu, logisticDrift_apply] using
        hasDerivWithinAt_pi.mp (hY.hasDerivWithinAt u hu) 0
    have hinv := hasDerivWithinAt_inv_logistic
      (mem_logisticOUStateSpace_iff.mp (hY.mem_domain u)).ne' hx0
    refine (hinv.sub_const (b / rbar)).congr_deriv ?_; dsimp [w]; field_simp [hrbar.ne']; ring
  have hw_eq : ∀ u ∈ Set.Ici (0 : ℝ), w u = Real.exp (-rbar * u) * w 0 := fun u hu ↦ by
    simpa [smul_eq_mul, mul_comm] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      ordConnected_Ici continuousOn_const hw_d (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu
  have hw0 : w 0 = 0 := eq_zero_of_exp_neg_mul_eq hrbar hθ <| by
    have h := hY.periodic 0; simp only [zero_add] at h
    exact (hw_eq θ hθ.le).symm.trans (by dsimp [w]; rw [h])
  have hx_eq : Y t 0 = rbar / b := by
    have hinv : (Y t 0)⁻¹ = b / rbar := sub_eq_zero.mp ((hw_eq t ht).trans (by rw [hw0, mul_zero]))
    rw [← inv_inv (Y t 0), hinv, inv_div]
  ext i; fin_cases i <;> simp [hx_eq, hr_eq t ht]

private lemma isStronglyPredictable_logisticOUNoise (ε : ℝ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (X : ℝ≥0 → MultiWienerSpace (Fin 2) → Fin 2 → ℝ) (i j : Fin 2) :
    IsStronglyPredictable (multiWienerFiltration (Fin 2))
      (fun (t : ℝ≥0) ω ↦ Real.sqrt ε * logisticOUNoise σ (t : ℝ) (X t ω) i j) := by
  fin_cases i <;> fin_cases j <;> simp only [logisticOUNoise_apply, Fin.zero_eta, Fin.isValue,
    Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero]
  · exact stronglyMeasurable_const
  · exact stronglyMeasurable_const
  · exact stronglyMeasurable_const
  · exact StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const.mul (hσ.comp NNReal.continuous_coe))

private def logisticOURSol (rbar m₀ ε r₀ : ℝ) (σ : ℝ → ℝ) :
    ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
  let H : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    fun s _ ↦ Real.exp (m₀ * (s : ℝ)) * (Real.sqrt ε * σ (s : ℝ))
  let I := (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) 1).localItoIntegral H
  fun t ω ↦ rbar + Real.exp (-m₀ * (t : ℝ)) * ((r₀ - rbar) + I t ω)

private lemma logisticOURSol_isMultiLocalItoProcess {rbar m₀ ε : ℝ} (r₀ : ℝ)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) :
    IsMultiLocalItoProcess (κ := Fin 2) (logisticOURSol rbar m₀ ε r₀ σ) (fun _ ↦ r₀)
      (fun t ω ↦ m₀ * (rbar - logisticOURSol rbar m₀ ε r₀ σ t ω))
      (fun j t _ ↦ Real.sqrt ε * logisticOUNoise σ (t : ℝ) (fun _ ↦ 0) 1 j) := by
  let P := multiWienerMeasure (Fin 2); let ℱ := multiWienerFiltration (Fin 2)
  let hW (j : Fin 2) := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hcW (j : Fin 2) : ∀ᵐ ω ∂P, Continuous (multiWienerCoord (κ := Fin 2) j · ω) :=
    .of_forall (continuous_multiWienerCoord j)
  let H : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    fun s _ ↦ Real.exp (m₀ * (s : ℝ)) * (Real.sqrt ε * σ (s : ℝ))
  have hH_cont : Continuous fun s : ℝ≥0 ↦ Real.exp (m₀ * (s : ℝ)) * (Real.sqrt ε * σ (s : ℝ)) :=
    by fun_prop
  have hH_loc : LocallyBrownianIntegrable ℱ P H := by
    refine ⟨StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hH_cont), .of_forall fun _ T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hH_cont.continuousOn (s := Set.Icc (0 : ℝ≥0) T))
    exact MemLp.of_bound hH_cont.measurable.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hM s (Set.Ioc_subset_Icc_self hs))
  let I := (hW 1).localItoIntegral H
  have hZ : IsMultiLocalItoProcess (κ := Fin 2) (fun t ω ↦ (r₀ - rbar) + I t ω)
      (fun _ ↦ r₀ - rbar) (fun _ _ ↦ 0) (fun j t ω ↦ if j = 1 then H t ω else 0) := by
    refine ⟨stronglyMeasurable_const.add ((hW 1).isStronglyPredictable_localItoIntegral H),
      ((hW 1).ae_continuous_localItoIntegral (hcW 1) hH_loc).mono fun _ h ↦ continuous_const.add h,
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = 1
      · subst hj; simpa using hH_loc
      · simpa [hj] using (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
    · filter_upwards [(hW 0).localItoIntegral_zero_indist (hcW 0)] with ω h0 t
      have hmi : multiWienerLocalItoIntegral (fun (j : Fin 2) t ω ↦ if j = 1 then H t ω else 0)
          t ω = I t ω := by
        simp only [multiWienerLocalItoIntegral_apply, Fin.sum_univ_two, Fin.isValue,
          Fin.reduceEq, ↓reduceIte]
        exact (congr_arg (· + I t ω) (h0 t)).trans (zero_add _)
      rw [hmi, integral_zero, add_zero]
  have hbase := (IsMultiLocalItoProcess.const (κ := Fin 2)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ ↦ rbar))).add (hZ.exp_mul (-m₀))
  refine hbase.congr_ae hbase.isStronglyPredictable_X
    ((stronglyMeasurable_const.sub hbase.isStronglyPredictable_X).const_mul m₀)
    (isStronglyPredictable_logisticOUNoise ε hσ_cont _ 1) (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ ↦ by dsimp [Pi.add_apply]; ring) (fun _ ↦ .of_forall fun _ ↦ .of_forall
      fun t ↦ by dsimp [Pi.add_apply, logisticOURSol]; ring)
    (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun t ↦ by
      fin_cases j <;> simp [H, logisticOUNoise_apply, ← mul_assoc, ← Real.exp_add])

private def logisticOUXSol (rbar m₀ b ε : ℝ) (x₀ : Fin 2 → ℝ) (σ : ℝ → ℝ) :
    ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
  let E : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    fun t ω ↦ Real.exp (∫ s in Set.Ioc 0 t, logisticOURSol rbar m₀ ε (x₀ 1) σ s ω ∂nnvolume)
  fun t ω ↦ x₀ 0 * E t ω / (1 + b * x₀ 0 * ∫ s in Set.Ioc 0 t, E s ω ∂nnvolume)

private lemma logisticOUXSol_pos {rbar m₀ b ε : ℝ} (hb : 0 < b) {x₀ : Fin 2 → ℝ}
    (hx₀ : 0 < x₀ 0) (σ : ℝ → ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    0 < logisticOUXSol rbar m₀ b ε x₀ σ t ω := by
  dsimp only [logisticOUXSol]
  have hJ_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      Real.exp (∫ u in Set.Ioc 0 s, logisticOURSol rbar m₀ ε (x₀ 1) σ u ω ∂nnvolume) ∂nnvolume :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact div_pos (mul_pos hx₀ (Real.exp_pos _)) (by positivity)

private lemma logisticOUXSol_isMultiLocalItoProcess {rbar m₀ b ε : ℝ} (hb : 0 < b)
    {x₀ : Fin 2 → ℝ} (hx₀ : 0 < x₀ 0) {σ : ℝ → ℝ} (hσ_cont : Continuous σ) :
    let rSol := logisticOURSol rbar m₀ ε (x₀ 1) σ
    let xSol := logisticOUXSol rbar m₀ b ε x₀ σ
    IsMultiLocalItoProcess (κ := Fin 2) xSol (fun _ ↦ x₀ 0)
      (fun t ω ↦ xSol t ω * (rSol t ω - b * xSol t ω)) (fun _ _ _ ↦ 0) := by
  dsimp only
  let P := multiWienerMeasure (Fin 2); let ℱ := multiWienerFiltration (Fin 2)
  let rSol := logisticOURSol rbar m₀ ε (x₀ 1) σ; let xSol := logisticOUXSol rbar m₀ b ε x₀ σ
  have hrIto := logisticOURSol_isMultiLocalItoProcess (rbar := rbar) (m₀ := m₀) (ε := ε)
    (x₀ 1) hσ_cont
  have hE_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ Real.exp (∫ s in Set.Ioc 0 t, rSol s ω ∂nnvolume)) :=
    (Real.continuous_exp.measurable.comp
      (isStronglyPredictable_integral_Ioc hrIto.isStronglyPredictable_X).measurable
      ).stronglyMeasurable
  have hx_pred : IsStronglyPredictable ℱ xSol := (hE_pred.const_mul (x₀ 0)).div
    (stronglyMeasurable_const.add
      ((isStronglyPredictable_integral_Ioc hE_pred).const_mul (b * x₀ 0)))
  have hx_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ xSol t ω) := by
    filter_upwards [hrIto.ae_continuous_X] with ω hc
    have hE_cont := Real.continuous_exp.comp <| continuous_integral_Ioc_of_forall_integrable fun T ↦
      (hc.continuousOn (s := Set.Icc 0 T)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hJ_cont := continuous_integral_Ioc_of_forall_integrable fun T ↦
      (hE_cont.continuousOn (s := Set.Icc 0 T)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (continuous_const.mul hE_cont).div (continuous_const.add (continuous_const.mul hJ_cont))
      fun t ↦ ?_
    have : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t,
        Real.exp (∫ u in Set.Ioc 0 s, rSol u ω ∂nnvolume) ∂nnvolume :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    positivity
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ xSol s ω * (rSol s ω - b * xSol s ω)) (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hx_cont, hrIto.ae_continuous_X] with ω hcx hcr T
    exact ((hcx.mul (hcr.sub (continuous_const.mul hcx))).continuousOn (s := Set.Icc 0 T)
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine ⟨hx_pred, hx_cont, hx_pred.mul (hrIto.isStronglyPredictable_X.sub (hx_pred.const_mul b)),
    hdrift_int, fun _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
    ?_⟩
  filter_upwards [hrIto.ae_continuous_X, multiWienerLocalItoIntegral_zero] with ω hcr h0 t
  rw [h0 t, add_zero]
  let φ : ℝ → ℝ := fun u ↦ rSol u.toNNReal ω
  have hφ_cont : Continuous φ := hcr.comp continuous_real_toNNReal
  let Rr : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, φ s
  let Er : ℝ → ℝ := fun u ↦ Real.exp (Rr u)
  let Jr : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, Er s
  let xr : ℝ → ℝ := fun u ↦ x₀ 0 * Er u / (1 + b * x₀ 0 * Jr u)
  have hEr_cont : Continuous Er := Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun a b ↦ hφ_cont.intervalIntegrable a b) 0)
  have hR_eq : ∀ s : ℝ≥0, (∫ u in Set.Ioc 0 s, rSol u ω ∂nnvolume) = Rr (s : ℝ) := fun s ↦ by
    simpa [Rr, φ] using integral_Ioc_toNNReal_eq hφ_cont s.2
  have hJ_eq : ∀ s : ℝ≥0, (∫ u in Set.Ioc 0 s,
      Real.exp (∫ v in Set.Ioc 0 u, rSol v ω ∂nnvolume) ∂nnvolume) = Jr (s : ℝ) := fun s ↦ by
    rw [show (fun u : ℝ≥0 ↦ Real.exp (∫ v in Set.Ioc 0 u, rSol v ω ∂nnvolume)) =
        fun u : ℝ≥0 ↦ Er (u : ℝ) by ext u; simp [Er, hR_eq u],
      integral_Ioc_nnvolume_eq_intervalIntegral hEr_cont.continuousOn s]
  have hx_eq : ∀ s : ℝ≥0, xSol s ω = xr (s : ℝ) := fun s ↦ by
    dsimp [xSol, logisticOUXSol, xr, Er]; rw [hR_eq s, hJ_eq s]
  have hJr_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Jr u := fun u hu ↦
    intervalIntegral.integral_nonneg hu fun _ _ ↦ (Real.exp_pos _).le
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), HasDerivAt xr (xr u * (φ u - b * xr u)) u :=
    fun u hu ↦ by
      have hRr_d : HasDerivAt Rr (φ u) u := (hφ_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
      have hEr_d : HasDerivAt Er (Er u * φ u) u := hRr_d.exp
      have hJr_d : HasDerivAt Jr (Er u) u := (hEr_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
      have hden : 0 < 1 + b * x₀ 0 * Jr u :=
        add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hb.le hx₀.le) (hJr_nn u hu.1))
      have hden' : 1 + x₀ 0 * b * Jr u ≠ 0 := by linarith
      refine ((hEr_d.const_mul (x₀ 0)).div ((hJr_d.const_mul (b * x₀ 0)).const_add 1)
        hden.ne').congr_deriv ?_
      dsimp only [xr]; field_simp [hden.ne', hden']
  have hJr_cont : Continuous Jr :=
    intervalIntegral.continuous_primitive (fun a b ↦ hEr_cont.intervalIntegrable a b) 0
  have hxr_cont : ContinuousOn xr (Set.Ici 0) := fun u hu ↦
    ((continuous_const.mul hEr_cont).continuousAt.div
      (continuous_const.add (continuous_const.mul hJr_cont)).continuousAt
      (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (mul_nonneg hb.le hx₀.le) (hJr_nn u hu))).ne').continuousWithinAt
  have hg_cont : ContinuousOn (fun u ↦ xr u * (φ u - b * xr u)) (Set.Ici 0) :=
    hxr_cont.mul (hφ_cont.continuousOn.sub (continuousOn_const.mul hxr_cont))
  have hint_eq : ∫ s in Set.Ioc 0 t, xSol s ω * (rSol s ω - b * xSol s ω) ∂nnvolume =
      xr (t : ℝ) - xr 0 := by
    rw [show (fun s : ℝ≥0 ↦ xSol s ω * (rSol s ω - b * xSol s ω)) =
        fun s : ℝ≥0 ↦ xr (s : ℝ) * (φ (s : ℝ) - b * xr (s : ℝ)) by ext s; simp [hx_eq s, φ],
      integral_Ioc_nnvolume_eq_intervalIntegral hg_cont t]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (NNReal.coe_nonneg t)
      (hxr_cont.mono Set.Icc_subset_Ici_self) (fun u hu ↦ hderiv u (Set.Ioo_subset_Icc_self hu))
      ((hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (NNReal.coe_nonneg t))
  change xSol t ω = x₀ 0 + ∫ s in Set.Ioc 0 t, xSol s ω * (rSol s ω - b * xSol s ω) ∂nnvolume
  rw [hint_eq, show xr 0 = x₀ 0 by simp [xr, Er, Rr, Jr], hx_eq t]; ring

private lemma logisticOU_sde_unique {rbar m₀ b ε : ℝ} (hb : 0 < b) {x₀ : Fin 2 → ℝ}
    (hx₀ : 0 < x₀ 0) {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ))
    (hY : IsWienerSDESol (logisticOUDrift rbar m₀ b) (logisticOUNoise σ) ε x₀ Y)
    (hYU : ∀ᵐ ω ∂multiWienerMeasure (Fin 2), ∀ t : ℝ≥0, Y t ω ∈ logisticOUStateSpace) :
    ∀ i : Fin 2, (fun t ω ↦ Y t ω i) ≡ᵐ[multiWienerMeasure (Fin 2)]
      (fun t ω ↦ if i = 0 then logisticOUXSol rbar m₀ b ε x₀ σ t ω
        else logisticOURSol rbar m₀ ε (x₀ 1) σ t ω) := by
  let P := multiWienerMeasure (Fin 2)
  let rSol := logisticOURSol rbar m₀ ε (x₀ 1) σ; let xSol := logisticOUXSol rbar m₀ b ε x₀ σ
  have hrIto := logisticOURSol_isMultiLocalItoProcess (rbar := rbar) (m₀ := m₀) (ε := ε)
    (x₀ 1) hσ_cont
  have hxIto := logisticOUXSol_isMultiLocalItoProcess (rbar := rbar) (m₀ := m₀) (ε := ε) hb hx₀
    hσ_cont
  have hY0 := isWienerSDESol_iff.mp hY 0; have hY1 := isWienerSDESol_iff.mp hY 1
  have hD := hY1.sub hrIto
  have hdiff_zero : (fun j (t : ℝ≥0) ω ↦ Real.sqrt ε * logisticOUNoise σ (t : ℝ) (Y t ω) 1 j -
      Real.sqrt ε * logisticOUNoise σ (t : ℝ) (fun _ ↦ 0) 1 j) = fun _ _ _ ↦ 0 := by
    ext j t ω; simp [logisticOUNoise_apply]
  have hr_indist : (fun t ω ↦ Y t ω 1) ≡ᵐ[P] rSol := by
    filter_upwards [hD.ae_continuous_X, hD.eq_indist, multiWienerLocalItoIntegral_zero]
      with ω hcD heqD h0 t
    rw [hdiff_zero] at heqD
    let g : ℝ → ℝ := fun u ↦ Y u.toNNReal ω 1 - rSol u.toNNReal ω
    have hg_cont : Continuous g := hcD.comp continuous_real_toNNReal
    have hc_g : Continuous fun s : ℝ ↦ -m₀ * g s := by fun_prop
    have hg_eq : ∀ u ∈ Set.Ici (0 : ℝ), g u = ∫ s in (0 : ℝ)..u, (-m₀ * g s) := fun u hu ↦ by
      have hspec := heqD u.toNNReal; rw [h0 u.toNNReal, add_zero] at hspec
      have hcongr : (fun s : ℝ≥0 ↦ (logisticOUDrift rbar m₀ b (s : ℝ) (Y s ω) 1 -
          m₀ * (rbar - rSol s ω))) = fun s : ℝ≥0 ↦ -m₀ * g (s : ℝ) := by
        ext s; simp [g, logisticOUDrift_apply]; ring
      simp only [Pi.sub_apply, sub_self, zero_add] at hspec
      rw [hcongr, integral_Ioc_toNNReal_eq hc_g hu] at hspec
      simpa [g, Real.coe_toNNReal u hu] using hspec
    have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (-m₀ * g u) (Set.Ici 0) u :=
      fun u hu ↦ ((hc_g.integral_hasStrictDerivAt 0 u).hasDerivAt.hasDerivWithinAt).congr hg_eq
        (hg_eq u hu)
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      continuousOn_const hg_deriv (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (NNReal.coe_nonneg t)
    have hg0 : g 0 = 0 := by simpa using hg_eq 0 le_rfl
    exact sub_eq_zero.mp (by simpa [g, smul_eq_mul, hg0] using hsol)
  have hzero_Y0 : (fun j (t : ℝ≥0) ω ↦ Real.sqrt ε * logisticOUNoise σ (t : ℝ) (Y t ω) 0 j) =
      fun _ _ _ ↦ 0 := by ext j t ω; simp [logisticOUNoise_apply]
  have hx_indist : (fun t ω ↦ Y t ω 0) ≡ᵐ[P] xSol := by
    filter_upwards [hY0.ae_continuous_X, hY0.eq_indist, hYU, hrIto.ae_continuous_X, hr_indist,
      hxIto.ae_continuous_X, hxIto.eq_indist, multiWienerLocalItoIntegral_zero]
      with ω hcY0 hY0_eq hposω hcr hrω hcx hx_eq h0 t
    rw [hzero_Y0] at hY0_eq
    let φ : ℝ → ℝ := fun u ↦ rSol u.toNNReal ω
    let y : ℝ → ℝ := fun u ↦ Y u.toNNReal ω 0; let x : ℝ → ℝ := fun u ↦ xSol u.toNNReal ω
    have hφ_cont := hcr.comp continuous_real_toNNReal
    have hy_cont := hcY0.comp continuous_real_toNNReal
    have hx_cont : Continuous x := hcx.comp continuous_real_toNNReal
    have hy_eq : ∀ u ∈ Set.Ici (0 : ℝ), y u = x₀ 0 + ∫ s in (0 : ℝ)..u, y s * (φ s - b * y s) :=
      fun u hu ↦ by
        have hspec := hY0_eq u.toNNReal; rw [h0 u.toNNReal, add_zero] at hspec
        have hcongr : (fun s : ℝ≥0 ↦ logisticOUDrift rbar m₀ b (s : ℝ) (Y s ω) 0) =
            fun s : ℝ≥0 ↦ y (s : ℝ) * (φ (s : ℝ) - b * y (s : ℝ)) := by
          ext s; simp [y, φ, logisticOUDrift_apply, hrω s]
        rw [hcongr, integral_Ioc_toNNReal_eq (g := fun s : ℝ ↦ y s * (φ s - b * y s))
          (by fun_prop) hu] at hspec
        simpa [y, Real.coe_toNNReal u hu] using hspec
    have hx_int : ∀ u ∈ Set.Ici (0 : ℝ), x u = x₀ 0 + ∫ s in (0 : ℝ)..u, x s * (φ s - b * x s) :=
      fun u hu ↦ by
        have hspec := hx_eq u.toNNReal; rw [h0 u.toNNReal, add_zero] at hspec
        have hcongr : (fun s : ℝ≥0 ↦ xSol s ω * (rSol s ω - b * xSol s ω)) =
            fun s : ℝ≥0 ↦ x (s : ℝ) * (φ (s : ℝ) - b * x (s : ℝ)) := by ext s; simp [x, φ]
        rw [hcongr, integral_Ioc_toNNReal_eq (g := fun s : ℝ ↦ x s * (φ s - b * x s))
          (by fun_prop) hu] at hspec
        simpa [x, Real.coe_toNNReal u hu] using hspec
    let d : ℝ → ℝ := fun u ↦ (y u)⁻¹ - (x u)⁻¹
    have hd_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt d (-φ u * d u) (Set.Ici 0) u :=
      fun u hu ↦ by
        have hy_inv := inv_logistic_hasDerivWithinAt_of_integral hφ_cont hy_cont
          (fun s _ ↦ (mem_logisticOUStateSpace_iff.mp (hposω s.toNNReal)).ne') hy_eq hu
        have hx_inv := inv_logistic_hasDerivWithinAt_of_integral hφ_cont hx_cont
          (fun s _ ↦ (logisticOUXSol_pos hb hx₀ σ s.toNNReal ω).ne') hx_int hu
        refine (hy_inv.sub hx_inv).congr_deriv ?_; dsimp [d]; ring
    have hd_sol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      hφ_cont.neg.continuousOn hd_d (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (NNReal.coe_nonneg t)
    have hd0 : d 0 = 0 := by simp [d, hy_eq 0 le_rfl, hx_int 0 le_rfl]
    exact inv_injective (sub_eq_zero.mp (by simpa [y, x, d, smul_eq_mul, hd0] using hd_sol))
  intro i; fin_cases i <;> [exact hx_indist; exact hr_indist]

/-- Unconditional Assumption 2.1 for the stochastic Logistic--OU system `(5.4)`. -/
theorem logisticOU_pnoaAssumptionOn {rbar m₀ b θ : ℝ} (hrbar : 0 < rbar) (hm₀ : 0 < m₀)
    (hb : 0 < b) (hθ : 0 < θ) {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (hσ_per : Function.Periodic σ θ) :
    PNOAAssumptionOn logisticOUStateSpace (logisticOUDrift rbar m₀ b) (logisticOUNoise σ) θ
      (logisticOUXStar rbar b) where
  period_pos := hθ
  drift_periodic _ _ := rfl
  noise_periodic t _ := by ext i j; simp [logisticOUNoise_apply, hσ_per t]
  orbit_sol := ⟨fun _ ↦ by simp [div_pos hrbar hb], fun _ ↦ rfl, fun t _ ↦ by
    have h0 : logisticOUDrift rbar m₀ b t (logisticOUXStar rbar b t) = 0 := by
      ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb.ne']
    rw [h0, show logisticOUXStar rbar b = fun _ i ↦ if i = 0 then rbar / b else rbar from rfl]
    exact hasDerivWithinAt_const t (Set.Ici 0) _⟩
  orbit_unique _ hY _ ht := logisticOU_orbit_unique hrbar hm₀ hθ hY ht
  global_sde_sol ε _ x₀ hx₀ := by
    have hx₀0 : 0 < x₀ 0 := mem_logisticOUStateSpace_iff.mp hx₀
    let xSol := logisticOUXSol rbar m₀ b ε x₀ σ; let rSol := logisticOURSol rbar m₀ ε (x₀ 1) σ
    let X : ℝ≥0 → MultiWienerSpace (Fin 2) → Fin 2 → ℝ :=
      fun t ω i ↦ if i = 0 then xSol t ω else rSol t ω
    have hxIto := logisticOUXSol_isMultiLocalItoProcess (rbar := rbar) (m₀ := m₀) (ε := ε) hb hx₀0
      hσ_cont
    have hrIto := logisticOURSol_isMultiLocalItoProcess (rbar := rbar) (m₀ := m₀) (ε := ε)
      (x₀ 1) hσ_cont
    refine ⟨X, isWienerSDESol_iff.mpr fun i ↦ ?_,
      .of_forall fun ω t ↦ logisticOUXSol_pos hb hx₀0 σ t ω,
      logisticOU_sde_unique hb hx₀0 hσ_cont⟩
    fin_cases i
    · exact hxIto.congr_ae hxIto.isStronglyPredictable_X hxIto.isStronglyPredictable_drift
        (isStronglyPredictable_logisticOUNoise ε hσ_cont X 0) (.of_forall fun _ _ ↦ rfl)
        (.of_forall fun _ ↦ rfl)
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [X, xSol, rSol])
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [logisticOUNoise_apply])
    · exact hrIto.congr_ae hrIto.isStronglyPredictable_X hrIto.isStronglyPredictable_drift
        (isStronglyPredictable_logisticOUNoise ε hσ_cont X 1) (.of_forall fun _ _ ↦ rfl)
        (.of_forall fun _ ↦ rfl) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [X, rSol])
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [logisticOUNoise_apply])
  continuous_jacobian := by
    rw [show pnoaDriftJacobian (logisticOUDrift rbar m₀ b) (logisticOUXStar rbar b) =
        fun _ ↦ logisticOUJac rbar m₀ b from funext (pnoaDriftJacobian_logisticOU rbar m₀ hb.ne')]
    exact continuous_const
  continuous_noise := by
    rw [show pnoaNoiseMatrix (logisticOUNoise σ) (logisticOUXStar rbar b) =
        fun t ↦ logisticOUNoise σ t 0 from funext (pnoaNoiseMatrix_logisticOU σ rbar b)]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [logisticOUNoise_apply, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact hσ_cont
  monodromy_contracting := by
    rw [show pnoaDriftJacobian (logisticOUDrift rbar m₀ b) (logisticOUXStar rbar b) =
        fun _ ↦ logisticOUJac rbar m₀ b from funext (pnoaDriftJacobian_logisticOU rbar m₀ hb.ne')]
    exact isContractingInvertible_logisticOUJac hrbar hm₀ b hθ

/-- Remark 5.2: for any positive solution `X = (x_\epsilon, r_\epsilon)` of `(5.4)`,
`1/x_\epsilon(t)` solves `d(1/x_\epsilon(t)) = (b - r_\epsilon(t) / x_\epsilon(t)) dt`. -/
theorem rem5_2_inv_sde {rbar m₀ b ε : ℝ} {x₀ : Fin 2 → ℝ} {σ : ℝ → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin 2) → (Fin 2 → ℝ)}
    (hX : IsWienerSDESol (logisticOUDrift rbar m₀ b) (logisticOUNoise σ) ε x₀ X)
    (hX_pos : ∀ᵐ ω ∂multiWienerMeasure (Fin 2), ∀ t : ℝ≥0, X t ω ∈ logisticOUStateSpace) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω 0)⁻¹) (fun _ ↦ (x₀ 0)⁻¹)
      (fun t ω ↦ b - X t ω 1 * (X t ω 0)⁻¹) (fun _ _ _ ↦ 0) := by
  have hX0 := isWienerSDESol_iff.mp hX 0; have hX1 := isWienerSDESol_iff.mp hX 1
  have hinv := hX0.comp_contDiffOn isOpen_Ioi
    ((contDiffOn_inv (𝕜 := ℝ) (n := 2)).mono fun _ (hx : 0 < _) ↦ hx.ne') measurable_inv hX_pos
  have hinv_pred : IsStronglyPredictable (multiWienerFiltration (Fin 2)) (fun t ω ↦ (X t ω 0)⁻¹) :=
    (measurable_inv.comp hX0.isStronglyPredictable_X.measurable).stronglyMeasurable
  refine hinv.congr_ae hinv_pred
    (stronglyMeasurable_const.sub (hX1.isStronglyPredictable_X.mul hinv_pred))
    (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ ?_) (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [logisticOUNoise_apply])
  filter_upwards [hX_pos] with ω hω
  refine .of_forall fun s ↦ ?_
  have hs : X s ω 0 ≠ 0 := (mem_logisticOUStateSpace_iff.mp (hω s)).ne'
  rw [(hasDerivAt_inv hs).deriv]
  simp only [logisticOUDrift_apply, logisticOUNoise_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, mul_zero, zero_ne_one]
  field_simp [hs]; ring

/-- Remark 5.2: `(u, r) \mapsto b - r \cdot u` is bilinear rather than affine. -/
theorem rem5_2_reciprocal_not_affine (b : ℝ) :
    ¬ ∃ a₀ a₁ a₂ : ℝ, ∀ u r : ℝ, b - r * u = a₀ + a₁ * u + a₂ * r := by
  rintro ⟨a₀, a₁, a₂, h⟩
  have h00 := h 0 0; have h10 := h 1 0; have h01 := h 0 1; have h11 := h 1 1; linarith

end PNOASatisfactionAndRemark5_2

end Papers.arxiv_2407_09901

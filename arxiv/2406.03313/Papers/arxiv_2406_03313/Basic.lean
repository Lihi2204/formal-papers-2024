module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Esser, Claire Launay, Laurent
   Loosveldt, Béatrice Vedel, "Weighted tensorized fractional Brownian textures",
   arXiv:2406.03313v2, https://arxiv.org/abs/2406.03313v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2406_03313.SpectralIntegral
public import Papers.arxiv_2406_03313.Simulation

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Weighted Tensorized Fractional Brownian Fields: Basic Properties and Operator Scaling

Formalization of the weighted tensorized fractional Brownian field (WTFBF), its self-similarity,
stationary rectangular increments, anisotropic operator-scaling extension, and concrete spectral
simulation weight specialization from `WTFBT_Gretsi.tex` (`arXiv:2406.03313`).

## Main declarations

* Unitary $L^2(\mathbb{R}^2; \mathbb{C})$ operators: diagonal dilation `diagScaleLp` and
  frequency phase modulation `phaseModLp`.
* Finite-dimensional distribution equivalence `EqInFDD`, rectangular increment operator
  `rectIncrement`, and stationarity predicate `HasStationaryRectIncrements`.
* Isotropic WTFBF `wtfbf` (and unconditional canonical realization `canonicalWtfbf`):
  centered Gaussianity, mean, covariance, variance, second moment, axis vanishing, non-degeneracy,
  uniqueness in law across realizations, self-similarity (`map_wtfbf_smul_eq`,
  `eqInFDD_canonicalWtfbf_smul`), characteristic-function identity for rectangular increments
  (`charFun_rectIncrement_wtfbf_eq`), and stationarity of rectangular increments
  (`hasStationaryRectIncrements_wtfbf`, `hasStationaryRectIncrements_canonicalWtfbf`).
* Anisotropic operator-scaling extension: matrix exponential bridge (`diagMatrixPower`,
  `exp_log_smul_diagonal_eq`, `mulVec_exp_log_smul_diagonal`), `anisoWtfbf`,
  `canonicalAnisoWtfbf`, recovery of `wtfbf` at $\beta_1 = \beta_2 = 1$, stationary rectangular
  increments, operator scaling (`map_anisoWtfbf_diagMatrixPower_eq`,
  `eqInFDD_canonicalAnisoWtfbf_diagMatrixPower`), and parameter-regime non-degeneracy witnesses.
* Concrete simulation weight bridge: `wtfbfSimWeight`, `anisoWtfbfSimWeight`, `wtfbfSimField`,
  `anisoWtfbfSimField`, non-degeneracy at $(\pi, \pi)$ (`variance_wtfbfSimField_pos_of_one`,
  `variance_wtfbfSimField_benchmark_512`), Gaussianity, zero skewness, and discrete increment
  stationarity.

## Source correspondence

* `WTFBT_Gretsi.tex`:
  * Section 2 (`eqn:defchamp`): `wtfbf`, `canonicalWtfbf`, moments, covariance, axis vanishing, and
    uniqueness in law.
  * Section 3 (`prop:selfsimilar`, `def:rectangular`, `prop:stat`): `EqInFDD`, `rectIncrement`,
    `HasStationaryRectIncrements`, self-similarity, characteristic-function identity (normalized to
    $c_0 = 1/2$ via `gaussianCharFunConst_eq_half`), and stationarity of rectangular increments.
  * Section 5 (`eqn:OpScalingExtension`): `diagMatrixPower`, `anisoWtfbf`, `canonicalAnisoWtfbf`,
    operator scaling, and parameter-regime non-degeneracy witnesses.
  * Section 6: `wtfbfSimWeight`, `anisoWtfbfSimWeight`, `wtfbfSimField`, `anisoWtfbfSimField`, and
    strict positivity of variance on the $(512 + 1) \times (512 + 1)$ grid at $H = 0.3$,
    $\alpha = 0.5$.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology Matrix

namespace Papers.arxiv_2406_03313

/-! ### 1. Unitary $L^2(\mathbb{R}^2; \mathbb{C})$ operators -/

section UnitaryOperators

private def diagScaleMeasEquiv (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun ξ := (c₁ * ξ.1, c₂ * ξ.2)
  invFun ξ := (c₁⁻¹ * ξ.1, c₂⁻¹ * ξ.2)
  left_inv ξ := by
    ext <;> [exact inv_mul_cancel_left₀ hc₁.ne' _; exact inv_mul_cancel_left₀ hc₂.ne' _]
  right_inv ξ := by
    ext <;> [exact mul_inv_cancel_left₀ hc₁.ne' _; exact mul_inv_cancel_left₀ hc₂.ne' _]
  measurable_toFun :=
    (measurable_const_mul c₁).comp measurable_fst |>.prodMk
      ((measurable_const_mul c₂).comp measurable_snd)
  measurable_invFun :=
    (measurable_const_mul c₁⁻¹).comp measurable_fst |>.prodMk
      ((measurable_const_mul c₂⁻¹).comp measurable_snd)

private lemma map_diagScaleMeasEquiv (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Measure.map (diagScaleMeasEquiv c₁ c₂ hc₁ hc₂) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (c₁ * c₂)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  have h1 : Measure.map (fun x : ℝ ↦ c₁ * x) volume = ENNReal.ofReal c₁⁻¹ • volume := by
    change Measure.map (fun x : ℝ ↦ c₁ • x) volume = _
    rw [Measure.map_addHaar_smul volume hc₁.ne', Module.finrank_self, pow_one, abs_inv,
      abs_of_pos hc₁]
  have h2 : Measure.map (fun y : ℝ ↦ c₂ * y) volume = ENNReal.ofReal c₂⁻¹ • volume := by
    change Measure.map (fun y : ℝ ↦ c₂ • y) volume = _
    rw [Measure.map_addHaar_smul volume hc₂.ne', Module.finrank_self, pow_one, abs_inv,
      abs_of_pos hc₂]
  have hfn : (diagScaleMeasEquiv c₁ c₂ hc₁ hc₂ : ℝ × ℝ → ℝ × ℝ) =
      Prod.map (fun x : ℝ ↦ c₁ * x) (fun y : ℝ ↦ c₂ * y) := by ext ξ <;> rfl
  rw [hfn, Measure.volume_eq_prod, ← Measure.map_prod_map volume volume
      (measurable_const_mul c₁) (measurable_const_mul c₂), h1, h2, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le), mul_inv]

private lemma quasiMeasurePreserving_diagScale (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    QuasiMeasurePreserving (fun ξ : ℝ × ℝ ↦ (c₁ * ξ.1, c₂ * ξ.2))
      (volume : Measure (ℝ × ℝ)) volume := by
  refine ⟨(diagScaleMeasEquiv c₁ c₂ hc₁ hc₂).measurable.aemeasurable, ?_⟩
  change Measure.map (diagScaleMeasEquiv c₁ c₂ hc₁ hc₂) volume ≪ volume
  rw [map_diagScaleMeasEquiv]
  exact Measure.smul_absolutelyContinuous

private lemma eLpNorm_diagScale (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (g : ℝ × ℝ → ℂ) :
    eLpNorm (fun ξ : ℝ × ℝ ↦ (Real.sqrt (c₁ * c₂) : ℝ) • g (c₁ * ξ.1, c₂ * ξ.2)) 2
        (volume : Measure (ℝ × ℝ)) =
      eLpNorm g 2 volume := by
  have hscale : (fun ξ : ℝ × ℝ ↦ (Real.sqrt (c₁ * c₂) : ℝ) • g (c₁ * ξ.1, c₂ * ξ.2)) =
      (Real.sqrt (c₁ * c₂) : ℝ) • (g ∘ diagScaleMeasEquiv c₁ c₂ hc₁ hc₂) := rfl
  have hsqrt_pos : 0 < Real.sqrt (c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have he : eLpNorm (g ∘ diagScaleMeasEquiv c₁ c₂ hc₁ hc₂) 2 volume =
      ENNReal.ofReal (Real.sqrt (c₁ * c₂))⁻¹ * eLpNorm g 2 volume := by
    rw [← (diagScaleMeasEquiv c₁ c₂ hc₁ hc₂).measurableEmbedding.eLpNorm_map_measure,
      map_diagScaleMeasEquiv, eLpNorm_smul_measure_of_ne_zero]
    · simp only [smul_eq_mul, hexp]
      rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (mul_pos hc₁ hc₂).le) (by norm_num),
        Real.inv_rpow (mul_pos hc₁ hc₂).le, ← Real.sqrt_eq_rpow]
    · exact ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (mul_pos hc₁ hc₂))
  rw [hscale, eLpNorm_const_smul, he, ← mul_assoc, Real.eNorm_eq_ofReal hsqrt_pos.le,
    ← ENNReal.ofReal_mul hsqrt_pos.le, mul_inv_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Diagonal coordinate rescaling preserves `MemLp _ 2` on `ℝ × ℝ`. -/
theorem memLp_diagScale (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (fun ξ : ℝ × ℝ ↦ (Real.sqrt (c₁ * c₂) : ℝ) • f (c₁ * ξ.1, c₂ * ξ.2)) 2
      (volume : Measure (ℝ × ℝ)) := by
  rw [memLp_iff, eLpNorm_diagScale c₁ c₂ hc₁ hc₂ f]
  exact (Lp.memLp f).eLpNorm_lt_top

/-- Unitary `ℂ`-linear isometry on `L²(ℝ²; ℂ)` induced by diagonal coordinate rescaling
`f(ξ₁, ξ₂) ↦ √(c₁ c₂) • f(c₁ ξ₁, c₂ ξ₂)` for `0 < c₁, c₂`. -/
def diagScaleLp (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun f := (memLp_diagScale c₁ c₂ hc₁ hc₂ f).toLp _
  map_add' f g := by
    apply Lp.ext_iff.mpr
    have hqmp := quasiMeasurePreserving_diagScale c₁ c₂ hc₁ hc₂
    filter_upwards [(memLp_diagScale c₁ c₂ hc₁ hc₂ (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_diagScale c₁ c₂ hc₁ hc₂ f).toLp _)
        ((memLp_diagScale c₁ c₂ hc₁ hc₂ g).toLp _),
      (memLp_diagScale c₁ c₂ hc₁ hc₂ f).coeFn_toLp,
      (memLp_diagScale c₁ c₂ hc₁ hc₂ g).coeFn_toLp,
      hqmp.ae_eq_comp (Lp.coeFn_add f g)] with ξ hξ1 hξ2 hξ3 hξ4 hξfg
    simp only [Pi.add_apply, Function.comp_apply] at hξ2 hξfg ⊢
    rw [hξ1, hξ2, hξ3, hξ4, hξfg, smul_add]
  map_smul' z f := by
    apply Lp.ext_iff.mpr
    have hqmp := quasiMeasurePreserving_diagScale c₁ c₂ hc₁ hc₂
    filter_upwards [(memLp_diagScale c₁ c₂ hc₁ hc₂ (z • f)).coeFn_toLp,
      Lp.coeFn_smul z ((memLp_diagScale c₁ c₂ hc₁ hc₂ f).toLp _),
      (memLp_diagScale c₁ c₂ hc₁ hc₂ f).coeFn_toLp,
      hqmp.ae_eq_comp (Lp.coeFn_smul z f)] with ξ hξ1 hξ2 hξ3 hξzf
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at hξ2 hξzf ⊢
    rw [hξ1, hξ2, hξ3, hξzf, smul_comm]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (memLp_diagScale c₁ c₂ hc₁ hc₂ f).coeFn_toLp,
      eLpNorm_diagScale c₁ c₂ hc₁ hc₂ f]

/-- Almost-everywhere evaluation formula for `diagScaleLp`. -/
theorem coeFn_diagScaleLp (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (⇑(diagScaleLp c₁ c₂ hc₁ hc₂ f) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (Real.sqrt (c₁ * c₂) : ℝ) • f (c₁ * ξ.1, c₂ * ξ.2) :=
  (memLp_diagScale c₁ c₂ hc₁ hc₂ f).coeFn_toLp

private lemma diagScaleLp_kernelLp {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {a : ℝ} (ha : 0 < a) (x : ℝ × ℝ) :
    diagScaleLp a⁻¹ a⁻¹ (inv_pos.mpr ha) (inv_pos.mpr ha) (kernelLp hα hH (a • x)) =
      (a ^ (2 * H) : ℝ) • kernelLp hα hH x := by
  apply Lp.ext_iff.mpr
  have hqmp := quasiMeasurePreserving_diagScale a⁻¹ a⁻¹ (inv_pos.mpr ha) (inv_pos.mpr ha)
  filter_upwards [coeFn_diagScaleLp a⁻¹ a⁻¹ (inv_pos.mpr ha) (inv_pos.mpr ha)
      (kernelLp hα hH (a • x)),
    hqmp.ae_eq_comp (coeFn_kernelLp hα hH (a • x)),
    Lp.coeFn_smul (a ^ (2 * H) : ℝ) (kernelLp hα hH x),
    coeFn_kernelLp hα hH x] with ξ hξ1 hξ2 hξ3 hξ4
  simp only [Function.comp_apply, Pi.smul_apply] at hξ2 hξ3 ⊢
  rw [hξ1, hξ2, hξ3, hξ4, Real.sqrt_mul_self (inv_nonneg.mpr ha.le)]
  exact inv_smul_kernel_smul_inv_smul α H ha x ξ

private lemma diagScaleLp_kernelAnisoLp {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    {a : ℝ} (ha : 0 < a) (x : ℝ × ℝ) :
    diagScaleLp (a ^ (-β₁)) (a ^ (-β₂)) (Real.rpow_pos_of_pos ha _)
        (Real.rpow_pos_of_pos ha _)
        (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (a ^ β₁ * x.1, a ^ β₂ * x.2)) =
      (a ^ (2 * H) : ℝ) • kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x := by
  apply Lp.ext_iff.mpr
  have ha₁ : 0 < a ^ (-β₁) := Real.rpow_pos_of_pos ha _
  have ha₂ : 0 < a ^ (-β₂) := Real.rpow_pos_of_pos ha _
  have hqmp := quasiMeasurePreserving_diagScale (a ^ (-β₁)) (a ^ (-β₂)) ha₁ ha₂
  have hsqrt : Real.sqrt (a ^ (-β₁) * a ^ (-β₂)) = a⁻¹ := by
    rw [← Real.rpow_add ha, show -β₁ + -β₂ = -(2 : ℝ) by linarith,
      Real.rpow_neg ha.le, Real.rpow_two, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  filter_upwards [coeFn_diagScaleLp (a ^ (-β₁)) (a ^ (-β₂)) ha₁ ha₂
      (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (a ^ β₁ * x.1, a ^ β₂ * x.2)),
    hqmp.ae_eq_comp
      (coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (a ^ β₁ * x.1, a ^ β₂ * x.2)),
    Lp.coeFn_smul (a ^ (2 * H) : ℝ) (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x),
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x] with ξ hξ1 hξ2 hξ3 hξ4
  simp only [Function.comp_apply, Pi.smul_apply] at hξ2 hξ3 ⊢
  rw [hξ1, hξ2, hξ3, hξ4, hsqrt]
  exact inv_smul_kernelAniso_scale α H ha hβ₁.1 hβ₂.1 x ξ

private lemma norm_exp_I_mul_dot (y ξ : ℝ × ℝ) :
    ‖Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2))‖ = 1 := by
  have harg : Complex.I * ((y.1 : ℂ) * (ξ.1 : ℂ) + (y.2 : ℂ) * (ξ.2 : ℂ)) =
      ((y.1 * ξ.1 + y.2 * ξ.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Multiplication by the planar Fourier character `ξ ↦ exp(i (y₁ ξ₁ + y₂ ξ₂))` preserves
`MemLp _ 2`. -/
theorem memLp_phaseMod (y : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (fun ξ : ℝ × ℝ ↦ Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * f ξ) 2
      (volume : Measure (ℝ × ℝ)) := by
  have hcont : Continuous fun ξ : ℝ × ℝ ↦ Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) := by
    fun_prop
  refine (Lp.memLp f).congr_norm
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_exp_I_mul_dot, one_mul]

/-- Unitary `ℂ`-linear isometry on `L²(ℝ²; ℂ)` multiplying pointwise by `e^{i (y₁ ξ₁ + y₂ ξ₂)}`.
-/
def phaseModLp (y : ℝ × ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toFun f := (memLp_phaseMod y f).toLp _
  map_add' f g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_phaseMod y (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_phaseMod y f).toLp _) ((memLp_phaseMod y g).toLp _),
      (memLp_phaseMod y f).coeFn_toLp, (memLp_phaseMod y g).coeFn_toLp,
      Lp.coeFn_add f g] with ξ hξ1 hξ2 hξ3 hξ4 hfg
    simp only [Pi.add_apply] at hξ2 hfg ⊢
    rw [hξ1, hξ2, hξ3, hξ4, hfg, mul_add]
  map_smul' z f := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_phaseMod y (z • f)).coeFn_toLp,
      Lp.coeFn_smul z ((memLp_phaseMod y f).toLp _),
      (memLp_phaseMod y f).coeFn_toLp, Lp.coeFn_smul z f] with ξ hξ1 hξ2 hξ3 hzf
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hξ2 hzf ⊢
    rw [hξ1, hξ2, hξ3, hzf, mul_left_comm]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_phaseMod y f).coeFn_toLp]
    congr 1
    have hcont : Continuous fun ξ : ℝ × ℝ ↦
        Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) := by fun_prop
    have hm : AEStronglyMeasurable
        (fun ξ : ℝ × ℝ ↦ Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * f ξ) volume :=
      hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    refine eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable f) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_exp_I_mul_dot, one_mul]

/-- Almost-everywhere evaluation formula for `phaseModLp`. -/
theorem coeFn_phaseModLp (y : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (⇑(phaseModLp y f) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * f ξ :=
  (memLp_phaseMod y f).coeFn_toLp

end UnitaryOperators

/-! ### 2. Finite-dimensional distributions and rectangular increments -/

section FDDAndIncrements

/-- Equality of finite-dimensional distributions (`=^(d)`) between two real-valued processes. -/
def EqInFDD {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (X : T → Ω₁ → ℝ) (P₁ : Measure Ω₁) (Y : T → Ω₂ → ℝ) (P₂ : Measure Ω₂) : Prop :=
  ∀ F : Finset T, P₁.map (fun ω (x : F) ↦ X x ω) = P₂.map (fun ω (x : F) ↦ Y x ω)

theorem eqInFDD_def {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (X : T → Ω₁ → ℝ) (P₁ : Measure Ω₁) (Y : T → Ω₂ → ℝ) (P₂ : Measure Ω₂) :
    EqInFDD X P₁ Y P₂ =
      ∀ F : Finset T, P₁.map (fun ω (x : F) ↦ X x ω) = P₂.map (fun ω (x : F) ↦ Y x ω) := rfl

@[simp, grind =]
theorem eqInFDD_iff {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (X : T → Ω₁ → ℝ) (P₁ : Measure Ω₁) (Y : T → Ω₂ → ℝ) (P₂ : Measure Ω₂) :
    EqInFDD X P₁ Y P₂ ↔
      ∀ F : Finset T, P₁.map (fun ω (x : F) ↦ X x ω) = P₂.map (fun ω (x : F) ↦ Y x ω) := Iff.rfl

theorem EqInFDD.refl {T Ω : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ) (P : Measure Ω) :
    EqInFDD X P X P := fun _ ↦ rfl

theorem EqInFDD.symm {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {X : T → Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y : T → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (h : EqInFDD X P₁ Y P₂) : EqInFDD Y P₂ X P₁ := fun F ↦ (h F).symm

theorem EqInFDD.trans {T Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {X : T → Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y : T → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    {Z : T → Ω₃ → ℝ} {P₃ : Measure Ω₃} (h₁ : EqInFDD X P₁ Y P₂) (h₂ : EqInFDD Y P₂ Z P₃) :
    EqInFDD X P₁ Z P₃ := fun F ↦ (h₁ F).trans (h₂ F)

/-- Path-space law equality on `T → ℝ` implies equality of all finite-dimensional distributions. -/
theorem EqInFDD.of_map_eq {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {X : T → Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y : T → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hmap : P₁.map (fun ω t ↦ X t ω) = P₂.map (fun ω t ↦ Y t ω)) :
    EqInFDD X P₁ Y P₂ := by
  intro F
  have hmX : Measurable (fun ω t ↦ X t ω) := measurable_pi_iff.mpr hX
  have hmY : Measurable (fun ω t ↦ Y t ω) := measurable_pi_iff.mpr hY
  have hmF : Measurable (F.restrict : (T → ℝ) → (F → ℝ)) := Finset.measurable_restrict F
  change P₁.map (F.restrict ∘ (fun ω t ↦ X t ω)) = P₂.map (F.restrict ∘ (fun ω t ↦ Y t ω))
  rw [← Measure.map_map hmF hmX, ← Measure.map_map hmF hmY, hmap]

/-- Planar rectangular increment `Δ X_{x; y}`:
`X(x₁ + y₁, x₂ + y₂) - X(y₁, x₂ + y₂) - X(x₁ + y₁, y₂) + X(y₁, y₂)`. -/
def rectIncrement {Ω : Type*} (X : ℝ × ℝ → Ω → ℝ) (x y : ℝ × ℝ) (ω : Ω) : ℝ :=
  X (x.1 + y.1, x.2 + y.2) ω - X (y.1, x.2 + y.2) ω - X (x.1 + y.1, y.2) ω + X y ω

theorem rectIncrement_def {Ω : Type*} (X : ℝ × ℝ → Ω → ℝ) :
    rectIncrement X = fun x y ω ↦
      X (x.1 + y.1, x.2 + y.2) ω - X (y.1, x.2 + y.2) ω - X (x.1 + y.1, y.2) ω + X y ω := rfl

@[simp, grind =]
theorem rectIncrement_apply {Ω : Type*} (X : ℝ × ℝ → Ω → ℝ) (x y : ℝ × ℝ) (ω : Ω) :
    rectIncrement X x y ω =
      X (x.1 + y.1, x.2 + y.2) ω - X (y.1, x.2 + y.2) ω - X (x.1 + y.1, y.2) ω + X y ω := rfl

theorem measurable_rectIncrement {Ω : Type*} [MeasurableSpace Ω] {X : ℝ × ℝ → Ω → ℝ}
    (hX : ∀ p, Measurable (X p)) (x y : ℝ × ℝ) : Measurable (rectIncrement X x y) := by
  change Measurable fun ω ↦ rectIncrement X x y ω
  simp_rw [rectIncrement_apply]
  exact (((hX _).sub (hX _)).sub (hX _)).add (hX _)

theorem isGaussianProcess_rectIncrement {Ω : Type*} [MeasurableSpace Ω] {X : ℝ × ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsGaussianProcess X P) (y : ℝ × ℝ) :
    IsGaussianProcess (fun x ω ↦ rectIncrement X x y ω) P := by
  classical
  refine hX.of_isGaussianProcess fun x ↦ ?_
  let J : Finset (ℝ × ℝ) := {(x.1 + y.1, x.2 + y.2), (y.1, x.2 + y.2), (x.1 + y.1, y.2), y}
  let L : (J → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦
        v ⟨(x.1 + y.1, x.2 + y.2), by simp [J]⟩ - v ⟨(y.1, x.2 + y.2), by simp [J]⟩ -
          v ⟨(x.1 + y.1, y.2), by simp [J]⟩ + v ⟨y, by simp [J]⟩
      map_add' := fun u v ↦ by dsimp; ring
      map_smul' := fun c u ↦ by dsimp; ring }
  exact ⟨J, L, fun ω ↦ rfl⟩

/-- Stationarity of rectangular increments: `∀ y ∈ ℝ², Δ X_{·; y} =^(d) X`. -/
def HasStationaryRectIncrements {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ y : ℝ × ℝ, EqInFDD (fun x ω ↦ rectIncrement X x y ω) P X P

theorem hasStationaryRectIncrements_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℝ) (P : Measure Ω) :
    HasStationaryRectIncrements X P =
      ∀ y : ℝ × ℝ, EqInFDD (fun x ω ↦ rectIncrement X x y ω) P X P := rfl

@[simp, grind =]
theorem hasStationaryRectIncrements_iff {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℝ) (P : Measure Ω) :
    HasStationaryRectIncrements X P ↔
      ∀ y : ℝ × ℝ, EqInFDD (fun x ω ↦ rectIncrement X x y ω) P X P := Iff.rfl

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Y₁ Y₂ : Ω → ℝ}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  rw [covariance_eq_sub hX₁ hY₁, covariance_eq_sub hX₂ hY₂, integral_congr_ae hX,
    integral_congr_ae hY, integral_congr_ae (hX.mul hY)]

private lemma map_spectral_scale_eq {Ω : Type*} [MeasurableSpace Ω]
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P)
    (F : ℝ × ℝ → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (T : ℝ × ℝ → ℝ × ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (c : ℝ) (hU : ∀ x, U (F (T x)) = c • F x) :
    P.map (fun ω x ↦ I (F (T x)) ω) = P.map (fun ω x ↦ c * I (F x) ω) := by
  let X₁ : ℝ × ℝ → Ω → ℝ := fun x ω ↦ I (F (T x)) ω
  let X₂ : ℝ × ℝ → Ω → ℝ := fun x ω ↦ c * I (F x) ω
  let K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y ↦ c * c * (inner ℂ (F x) (F y)).re
  have hcov₁ : ∀ x y, cov[X₁ x, X₁ y; P] = K x y := fun x y ↦ by
    dsimp only [X₁]
    rw [hI.covariance_eq, ← U.inner_map_map, hU x, hU y]
    have hsm : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), c • f = (c : ℂ) • f := fun _ ↦ rfl
    rw [hsm, hsm, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have hcov₂ : ∀ x y, cov[X₂ x, X₂ y; P] = K x y := fun x y ↦ by
    dsimp only [X₂]
    rw [covariance_const_mul_left, covariance_const_mul_right, hI.covariance_eq]; ring
  have hm₂ : ∀ x, ∫ ω, X₂ x ω ∂P = 0 := fun x ↦ by
    dsimp only [X₂]
    rw [integral_const_mul, hI.integral_eq_zero, mul_zero]
  have hX₂ : X₂ = fun x ω ↦ c • I (F x) ω := by ext x ω; exact (smul_eq_mul _ _).symm
  have hgp₂ : IsGaussianProcess X₂ P := by
    rw [hX₂]
    exact (hI.isGaussianProcess.comp_right F).smul (fun _ ↦ c)
  obtain ⟨_, hlaw₁⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ hI.measurable (F (T x))) (hI.isGaussianProcess.comp_right (F ∘ T))
    (fun x ↦ hI.integral_eq_zero (F (T x))) hcov₁
  obtain ⟨_, hlaw₂⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ measurable_const.mul (hI.measurable (F x))) hgp₂ hm₂ hcov₂
  exact hlaw₁.trans hlaw₂.symm

private lemma map_spectral_rectIncrement_eq {Ω : Type*} [MeasurableSpace Ω]
    {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}
    (hI : IsHermitianSpectralGaussianIntegral I P)
    (F : ℝ × ℝ → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (y : ℝ × ℝ)
    (hrec : ∀ x, rectIncrement (fun p ω ↦ I (F p) ω) x y =ᵐ[P] I (phaseModLp y (F x))) :
    P.map (fun ω x ↦ rectIncrement (fun p ω ↦ I (F p) ω) x y ω) =
      P.map (fun ω x ↦ I (F x) ω) := by
  have _ := hI.isProbabilityMeasure
  let X₁ : ℝ × ℝ → Ω → ℝ := fun x ω ↦ rectIncrement (fun p ω ↦ I (F p) ω) x y ω
  have hgp₁ : IsGaussianProcess X₁ P :=
    isGaussianProcess_rectIncrement (hI.isGaussianProcess.comp_right F) y
  have hmem₁ : ∀ x, MemLp (X₁ x) 2 P := fun x ↦ (hgp₁.hasGaussianLaw_eval x).memLp_two
  have hm₁ : ∀ x, ∫ ω, X₁ x ω ∂P = 0 := fun x ↦ by
    rw [integral_congr_ae (hrec x), hI.integral_eq_zero]
  have hcov₁ : ∀ x z, cov[X₁ x, X₁ z; P] = (inner ℂ (F x) (F z)).re := fun x z ↦ by
    rw [covariance_congr_ae (hmem₁ x) (hI.memLp_two _) (hmem₁ z) (hI.memLp_two _)
      (hrec x) (hrec z), hI.covariance_eq, (phaseModLp y).inner_map_map]
  obtain ⟨_, hlaw₁⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ measurable_rectIncrement (fun p ↦ hI.measurable (F p)) x y) hgp₁ hm₁ hcov₁
  obtain ⟨_, hlaw₂⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (fun x ↦ hI.measurable (F x)) (hI.isGaussianProcess.comp_right F)
    (fun x ↦ hI.integral_eq_zero (F x)) (fun x z ↦ hI.covariance_eq _ _)
  exact hlaw₁.trans hlaw₂.symm

end FDDAndIncrements

/-! ### 3. Weighted tensorized fractional Brownian fields (`WTFBT`) -/

section IsotropicWTFBF

/-- **Weighted tensorized fractional Brownian field** (WTFBF) realized via a Hermitian spectral
Gaussian integral `I`: `X^{α,H}_x = I(K^{α,H}_x)`. -/
def wtfbf {Ω : Type*} {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (x : ℝ × ℝ) (ω : Ω) : ℝ :=
  I (kernelLp hα hH x) ω

theorem wtfbf_def {Ω : Type*} {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) :
    wtfbf hα hH I = fun x ω ↦ I (kernelLp hα hH x) ω := rfl

@[simp, grind =]
theorem wtfbf_apply {Ω : Type*} {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (x : ℝ × ℝ) (ω : Ω) :
    wtfbf hα hH I x ω = I (kernelLp hα hH x) ω := rfl

/-- Canonical path-space realization of the WTFBF on `(SpectralSampleSpace, canonicalSpectralLaw)`.
-/
def canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) (ω : SpectralSampleSpace) : ℝ :=
  wtfbf hα hH canonicalSpectralIntegral x ω

theorem canonicalWtfbf_def {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    canonicalWtfbf hα hH = wtfbf hα hH canonicalSpectralIntegral := rfl

@[simp, grind =]
theorem canonicalWtfbf_apply {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) (ω : SpectralSampleSpace) :
    canonicalWtfbf hα hH x ω = wtfbf hα hH canonicalSpectralIntegral x ω := rfl

section BasicProperties

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}

theorem isGaussianProcess_wtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) : IsGaussianProcess (wtfbf hα hH I) P :=
  hI.isGaussianProcess.comp_right (kernelLp hα hH)

theorem isGaussianProcess_canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    IsGaussianProcess (canonicalWtfbf hα hH) canonicalSpectralLaw :=
  isGaussianProcess_wtfbf hα hH isHermitianSpectralGaussianIntegral_canonical

theorem measurable_wtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    Measurable (wtfbf hα hH I x) := hI.measurable (kernelLp hα hH x)

theorem measurable_canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) : Measurable (canonicalWtfbf hα hH x) :=
  measurable_wtfbf hα hH isHermitianSpectralGaussianIntegral_canonical x

theorem integral_wtfbf_eq_zero {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    ∫ ω, wtfbf hα hH I x ω ∂P = 0 := hI.integral_eq_zero (kernelLp hα hH x)

theorem integral_canonicalWtfbf_eq_zero {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) : ∫ ω, canonicalWtfbf hα hH x ω ∂canonicalSpectralLaw = 0 :=
  integral_wtfbf_eq_zero hα hH isHermitianSpectralGaussianIntegral_canonical x

private lemma re_inner_complex_eq_mul_conj_re (z w : ℂ) :
    (inner ℂ z w).re = (z * starRingEnd ℂ w).re := by
  rw [RCLike.inner_apply]
  simp [Complex.mul_re]
  ring

theorem covariance_wtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x y : ℝ × ℝ) :
    cov[wtfbf hα hH I x, wtfbf hα hH I y; P] =
      ∫ ξ : ℝ × ℝ, (kernel α H x ξ * starRingEnd ℂ (kernel α H y ξ)).re := by
  change cov[I (kernelLp hα hH x), I (kernelLp hα hH y); P] = _
  rw [hI.covariance_eq, re_inner_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelLp hα hH x, coeFn_kernelLp hα hH y] with ξ hξ1 hξ2
  rw [hξ1, hξ2, re_inner_complex_eq_mul_conj_re]

theorem covariance_canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x y : ℝ × ℝ) :
    cov[canonicalWtfbf hα hH x, canonicalWtfbf hα hH y; canonicalSpectralLaw] =
      ∫ ξ : ℝ × ℝ, (kernel α H x ξ * starRingEnd ℂ (kernel α H y ξ)).re :=
  covariance_wtfbf hα hH isHermitianSpectralGaussianIntegral_canonical x y

private lemma norm_sq_kernelLp_eq_integral {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) : ‖kernelLp hα hH x‖ ^ 2 = ∫ ξ : ℝ × ℝ, ‖kernel α H x ξ‖ ^ 2 := by
  rw [← re_inner_Lp_self (kernelLp hα hH x), re_inner_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelLp hα hH x] with ξ hξ
  rw [hξ, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

theorem variance_wtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    Var[wtfbf hα hH I x; P] = ∫ ξ : ℝ × ℝ, ‖kernel α H x ξ‖ ^ 2 := by
  change Var[I (kernelLp hα hH x); P] = _
  rw [hI.variance_eq, norm_sq_kernelLp_eq_integral]

theorem variance_canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) :
    Var[canonicalWtfbf hα hH x; canonicalSpectralLaw] = ∫ ξ : ℝ × ℝ, ‖kernel α H x ξ‖ ^ 2 :=
  variance_wtfbf hα hH isHermitianSpectralGaussianIntegral_canonical x

theorem integral_wtfbf_sq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    ∫ ω, (wtfbf hα hH I x ω) ^ 2 ∂P = ∫ ξ : ℝ × ℝ, ‖kernel α H x ξ‖ ^ 2 := by
  change ∫ ω, (I (kernelLp hα hH x) ω) ^ 2 ∂P = _
  rw [hI.integral_sq, norm_sq_kernelLp_eq_integral]

theorem integral_canonicalWtfbf_sq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) :
    ∫ ω, (canonicalWtfbf hα hH x ω) ^ 2 ∂canonicalSpectralLaw =
      ∫ ξ : ℝ × ℝ, ‖kernel α H x ξ‖ ^ 2 :=
  integral_wtfbf_sq hα hH isHermitianSpectralGaussianIntegral_canonical x

private lemma kernelLp_eq_zero_of_fst_zero {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {x : ℝ × ℝ} (hx : x.1 = 0) : kernelLp hα hH x = 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_kernelLp hα hH x,
    Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with ξ h1 h2
  simp only [Pi.zero_apply] at h2
  rw [h1, h2, kernel_fst_zero α H hx ξ]

private lemma kernelLp_eq_zero_of_snd_zero {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {x : ℝ × ℝ} (hx : x.2 = 0) : kernelLp hα hH x = 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_kernelLp hα hH x,
    Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with ξ h1 h2
  simp only [Pi.zero_apply] at h2
  rw [h1, h2, kernel_snd_zero α H hx ξ]

theorem wtfbf_fst_zero_ae {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {x : ℝ × ℝ} (hx : x.1 = 0) :
    wtfbf hα hH I x =ᵐ[P] 0 := by
  have h : wtfbf hα hH I x = fun ω ↦ I (kernelLp hα hH x) ω := rfl
  rw [h, kernelLp_eq_zero_of_fst_zero hα hH hx]
  exact hI.ae_zero

theorem wtfbf_snd_zero_ae {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {x : ℝ × ℝ} (hx : x.2 = 0) :
    wtfbf hα hH I x =ᵐ[P] 0 := by
  have h : wtfbf hα hH I x = fun ω ↦ I (kernelLp hα hH x) ω := rfl
  rw [h, kernelLp_eq_zero_of_snd_zero hα hH hx]
  exact hI.ae_zero

theorem canonicalWtfbf_fst_zero_ae {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {x : ℝ × ℝ} (hx : x.1 = 0) : canonicalWtfbf hα hH x =ᵐ[canonicalSpectralLaw] 0 :=
  wtfbf_fst_zero_ae hα hH isHermitianSpectralGaussianIntegral_canonical hx

theorem canonicalWtfbf_snd_zero_ae {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {x : ℝ × ℝ} (hx : x.2 = 0) : canonicalWtfbf hα hH x =ᵐ[canonicalSpectralLaw] 0 :=
  wtfbf_snd_zero_ae hα hH isHermitianSpectralGaussianIntegral_canonical hx

theorem variance_wtfbf_pos {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {x : ℝ × ℝ} (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    0 < Var[wtfbf hα hH I x; P] := by
  change 0 < Var[I (kernelLp hα hH x); P]
  rw [hI.variance_eq]
  exact pow_pos (norm_pos_iff.mpr (kernelLp_ne_zero hα hH hx1 hx2)) 2

theorem variance_canonicalWtfbf_pos {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {x : ℝ × ℝ} (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    0 < Var[canonicalWtfbf hα hH x; canonicalSpectralLaw] :=
  variance_wtfbf_pos hα hH isHermitianSpectralGaussianIntegral_canonical hx1 hx2

/-- **Uniqueness in law across spectral realizations**: any two Hermitian spectral Gaussian
integral realizations of the WTFBF induce the same path-space law on `(ℝ × ℝ) → ℝ`. -/
theorem map_wtfbf_eq_map_wtfbf {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {I₁ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {I₂ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI₁ : IsHermitianSpectralGaussianIntegral I₁ P₁)
    (hI₂ : IsHermitianSpectralGaussianIntegral I₂ P₂) :
    P₁.map (fun ω x ↦ wtfbf hα hH I₁ x ω) = P₂.map (fun ω x ↦ wtfbf hα hH I₂ x ω) := by
  obtain ⟨_, hlaw₁⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (measurable_wtfbf hα hH hI₁) (isGaussianProcess_wtfbf hα hH hI₁)
    (integral_wtfbf_eq_zero hα hH hI₁) (fun x y ↦ hI₁.covariance_eq _ _)
  obtain ⟨_, hlaw₂⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (measurable_wtfbf hα hH hI₂) (isGaussianProcess_wtfbf hα hH hI₂)
    (integral_wtfbf_eq_zero hα hH hI₂) (fun x y ↦ hI₂.covariance_eq _ _)
  exact hlaw₁.trans hlaw₂.symm

theorem map_wtfbf_eq_map_canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) :
    P.map (fun ω x ↦ wtfbf hα hH I x ω) =
      canonicalSpectralLaw.map (fun ω x ↦ canonicalWtfbf hα hH x ω) :=
  map_wtfbf_eq_map_wtfbf hα hH hI isHermitianSpectralGaussianIntegral_canonical

theorem eqInFDD_wtfbf_wtfbf {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {I₁ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    {I₂ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI₁ : IsHermitianSpectralGaussianIntegral I₁ P₁)
    (hI₂ : IsHermitianSpectralGaussianIntegral I₂ P₂) :
    EqInFDD (wtfbf hα hH I₁) P₁ (wtfbf hα hH I₂) P₂ :=
  EqInFDD.of_map_eq (measurable_wtfbf hα hH hI₁) (measurable_wtfbf hα hH hI₂)
    (map_wtfbf_eq_map_wtfbf hα hH hI₁ hI₂)

end BasicProperties

section SelfSimilarity

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}

/-- **Self-similarity in path-space law**: for `α ∈ [0, 1]`, `H ∈ (0, 1)`, and `0 < a`,
`{X^{α,H}_{a x}}` and `{a^{2H} X^{α,H}_x}` have the same law on `ℝ² → ℝ`. -/
theorem map_wtfbf_smul_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {a : ℝ} (ha : 0 < a) :
    P.map (fun ω (x : ℝ × ℝ) ↦ wtfbf hα hH I (a • x) ω) =
      P.map (fun ω (x : ℝ × ℝ) ↦ a ^ (2 * H) * wtfbf hα hH I x ω) :=
  map_spectral_scale_eq hI (kernelLp hα hH) (a • ·)
    (diagScaleLp a⁻¹ a⁻¹ (inv_pos.mpr ha) (inv_pos.mpr ha))
    (a ^ (2 * H)) (diagScaleLp_kernelLp hα hH ha)

theorem map_wtfbf_smul_pair_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {a : ℝ} (ha : 0 < a) :
    P.map (fun ω (x : ℝ × ℝ) ↦ wtfbf hα hH I (a * x.1, a * x.2) ω) =
      P.map (fun ω (x : ℝ × ℝ) ↦ a ^ (2 * H) * wtfbf hα hH I x ω) :=
  map_wtfbf_smul_eq hα hH hI ha

theorem map_canonicalWtfbf_smul_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {a : ℝ} (ha : 0 < a) :
    canonicalSpectralLaw.map (fun ω (x : ℝ × ℝ) ↦ canonicalWtfbf hα hH (a • x) ω) =
      canonicalSpectralLaw.map
        (fun ω (x : ℝ × ℝ) ↦ a ^ (2 * H) * canonicalWtfbf hα hH x ω) :=
  map_wtfbf_smul_eq hα hH isHermitianSpectralGaussianIntegral_canonical ha

theorem map_canonicalWtfbf_smul_pair_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {a : ℝ} (ha : 0 < a) :
    canonicalSpectralLaw.map (fun ω (x : ℝ × ℝ) ↦ canonicalWtfbf hα hH (a * x.1, a * x.2) ω) =
      canonicalSpectralLaw.map
        (fun ω (x : ℝ × ℝ) ↦ a ^ (2 * H) * canonicalWtfbf hα hH x ω) :=
  map_canonicalWtfbf_smul_eq hα hH ha

theorem eqInFDD_wtfbf_smul {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {a : ℝ} (ha : 0 < a) :
    EqInFDD (fun x ω ↦ wtfbf hα hH I (a • x) ω) P
      (fun x ω ↦ a ^ (2 * H) * wtfbf hα hH I x ω) P :=
  EqInFDD.of_map_eq (fun x ↦ measurable_wtfbf hα hH hI (a • x))
    (fun x ↦ measurable_const.mul (measurable_wtfbf hα hH hI x))
    (map_wtfbf_smul_eq hα hH hI ha)

theorem eqInFDD_wtfbf_smul_pair {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {a : ℝ} (ha : 0 < a) :
    EqInFDD (fun x ω ↦ wtfbf hα hH I (a * x.1, a * x.2) ω) P
      (fun x ω ↦ a ^ (2 * H) * wtfbf hα hH I x ω) P :=
  eqInFDD_wtfbf_smul hα hH hI ha

/-- **Self-similarity of `canonicalWtfbf`**: `{X^{α,H}_{a x}} =^(d) {a^{2H} X^{α,H}_x}`. -/
theorem eqInFDD_canonicalWtfbf_smul {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {a : ℝ} (ha : 0 < a) :
    EqInFDD (fun x ω ↦ canonicalWtfbf hα hH (a • x) ω) canonicalSpectralLaw
      (fun x ω ↦ a ^ (2 * H) * canonicalWtfbf hα hH x ω) canonicalSpectralLaw :=
  eqInFDD_wtfbf_smul hα hH isHermitianSpectralGaussianIntegral_canonical ha

/-- Explicit pair-coordinate self-similarity of `canonicalWtfbf`. -/
theorem eqInFDD_canonicalWtfbf_smul_pair {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {a : ℝ} (ha : 0 < a) :
    EqInFDD (fun x ω ↦ canonicalWtfbf hα hH (a * x.1, a * x.2) ω) canonicalSpectralLaw
      (fun x ω ↦ a ^ (2 * H) * canonicalWtfbf hα hH x ω) canonicalSpectralLaw :=
  eqInFDD_canonicalWtfbf_smul hα hH ha

end SelfSimilarity

section RectangularIncrements

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}

theorem phaseModLp_kernelLp_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x y : ℝ × ℝ) :
    phaseModLp y (kernelLp hα hH x) =
      kernelLp hα hH (x.1 + y.1, x.2 + y.2) - kernelLp hα hH (y.1, x.2 + y.2) -
        kernelLp hα hH (x.1 + y.1, y.2) + kernelLp hα hH y := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_phaseModLp y (kernelLp hα hH x), coeFn_kernelLp hα hH x,
    kernelLp_rect_increment hα hH x y] with ξ h1 h2 h3
  rw [h1, h2, h3]

/-- **Spectral representation of WTFBF rectangular increments**. -/
theorem rectIncrement_wtfbf_ae_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x y : ℝ × ℝ) :
    rectIncrement (wtfbf hα hH I) x y =ᵐ[P] I (phaseModLp y (kernelLp hα hH x)) := by
  rw [phaseModLp_kernelLp_eq hα hH x y]
  let f₁ := kernelLp hα hH (x.1 + y.1, x.2 + y.2)
  let f₂ := kernelLp hα hH (y.1, x.2 + y.2)
  let f₃ := kernelLp hα hH (x.1 + y.1, y.2)
  let f₄ := kernelLp hα hH y
  filter_upwards [hI.ae_add (f₁ - f₂ - f₃) f₄, hI.ae_sub (f₁ - f₂) f₃, hI.ae_sub f₁ f₂] with
    ω h1 h2 h3
  simp only [rectIncrement_apply, wtfbf_apply, Pi.add_apply, Pi.sub_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

theorem rectIncrement_canonicalWtfbf_ae_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x y : ℝ × ℝ) :
    rectIncrement (canonicalWtfbf hα hH) x y =ᵐ[canonicalSpectralLaw]
      canonicalSpectralIntegral (phaseModLp y (kernelLp hα hH x)) :=
  rectIncrement_wtfbf_ae_eq hα hH isHermitianSpectralGaussianIntegral_canonical x y

/-- **Characteristic function of WTFBF rectangular increments**. -/
theorem charFun_rectIncrement_wtfbf_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {n : ℕ} (pts : Fin n → ℝ × ℝ)
    (y : ℝ × ℝ) (t : Fin n → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * rectIncrement (wtfbf hα hH I) (pts j) y ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-(1 / 2 : ℂ) * ((∫ ξ : ℝ × ℝ, ‖∑ j : Fin n, (t j : ℂ) *
        Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) *
          kernel α H (pts j) ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have hae_rect : ∀ᵐ ω ∂P, ∀ j : Fin n,
      rectIncrement (wtfbf hα hH I) (pts j) y ω = I (phaseModLp y (kernelLp hα hH (pts j))) ω :=
    ae_all_iff.mpr fun j ↦ rectIncrement_wtfbf_ae_eq hα hH hI (pts j) y
  have hint_lhs :
      (∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * rectIncrement (wtfbf hα hH I) (pts j) y ω : ℝ) : ℂ)) ∂P) =
        ∫ ω, Complex.exp (Complex.I *
          ((∑ j : Fin n, t j * I (phaseModLp y (kernelLp hα hH (pts j))) ω : ℝ) : ℂ)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae_rect] with ω hω
    congr 3
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  rw [hint_lhs,
    hI.integral_exp_sum_mul_eq_integral (fun j ↦ phaseModLp y (kernelLp hα hH (pts j))) t]
  congr 3
  have hae_ker : ∀ᵐ ξ ∂(volume : Measure (ℝ × ℝ)), ∀ j : Fin n,
      (phaseModLp y (kernelLp hα hH (pts j))) ξ =
        Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * kernel α H (pts j) ξ :=
    ae_all_iff.mpr fun j ↦ by
      filter_upwards [coeFn_phaseModLp y (kernelLp hα hH (pts j)),
        coeFn_kernelLp hα hH (pts j)] with ξ h1 h2
      rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hae_ker] with ξ hξ
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hξ j, mul_assoc]

/-- The joint characteristic function of `Δ X^{α,H}_{·; y}` equals that of `X^{α,H}_·`. -/
theorem charFun_rectIncrement_wtfbf_eq_wtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {n : ℕ} (pts : Fin n → ℝ × ℝ)
    (y : ℝ × ℝ) (t : Fin n → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * rectIncrement (wtfbf hα hH I) (pts j) y ω : ℝ) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * wtfbf hα hH I (pts j) ω : ℝ) : ℂ)) ∂P := by
  rw [charFun_rectIncrement_wtfbf_eq hα hH hI pts y t]
  have hrhs :
      (∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * wtfbf hα hH I (pts j) ω : ℝ) : ℂ)) ∂P) =
        Complex.exp (-(1 / 2 : ℂ) *
          ((∫ ξ : ℝ × ℝ, ‖∑ j : Fin n, (t j : ℂ) * kernel α H (pts j) ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [wtfbf_def, hI.integral_exp_sum_mul_eq_integral (fun j ↦ kernelLp hα hH (pts j)) t]
    congr 3
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_kernelLp hα hH (pts j)] with ξ hξ
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hξ j]
  rw [hrhs]
  congr 3
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hfac :
      (∑ j : Fin n, (t j : ℂ) *
          Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * kernel α H (pts j) ξ) =
        Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) *
          ∑ j : Fin n, (t j : ℂ) * kernel α H (pts j) ξ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only
  rw [hfac, norm_mul, norm_exp_I_mul_dot, one_mul]

theorem charFun_rectIncrement_canonicalWtfbf_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    {n : ℕ} (pts : Fin n → ℝ × ℝ) (y : ℝ × ℝ) (t : Fin n → ℝ) :
    ∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * rectIncrement (canonicalWtfbf hα hH) (pts j) y ω : ℝ) : ℂ))
        ∂canonicalSpectralLaw =
      ∫ ω, Complex.exp (Complex.I *
        ((∑ j : Fin n, t j * canonicalWtfbf hα hH (pts j) ω : ℝ) : ℂ))
        ∂canonicalSpectralLaw :=
  charFun_rectIncrement_wtfbf_eq_wtfbf hα hH isHermitianSpectralGaussianIntegral_canonical
    pts y t

/-- **Stationarity of rectangular increments in path-space law** for any WTFBF realization. -/
theorem map_rectIncrement_wtfbf_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (y : ℝ × ℝ) :
    P.map (fun ω x ↦ rectIncrement (wtfbf hα hH I) x y ω) =
      P.map (fun ω x ↦ wtfbf hα hH I x ω) :=
  map_spectral_rectIncrement_eq hI (kernelLp hα hH) y
    (fun x ↦ rectIncrement_wtfbf_ae_eq hα hH hI x y)

theorem map_rectIncrement_canonicalWtfbf_eq {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (y : ℝ × ℝ) :
    canonicalSpectralLaw.map (fun ω x ↦ rectIncrement (canonicalWtfbf hα hH) x y ω) =
      canonicalSpectralLaw.map (fun ω x ↦ canonicalWtfbf hα hH x ω) :=
  map_rectIncrement_wtfbf_eq hα hH isHermitianSpectralGaussianIntegral_canonical y

/-- **Stationary rectangular increments** for any WTFBF realization. -/
theorem hasStationaryRectIncrements_wtfbf {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) :
    HasStationaryRectIncrements (wtfbf hα hH I) P := fun y ↦
  EqInFDD.of_map_eq (fun x ↦ measurable_rectIncrement (measurable_wtfbf hα hH hI) x y)
    (measurable_wtfbf hα hH hI) (map_rectIncrement_wtfbf_eq hα hH hI y)

/-- **Stationary rectangular increments of `canonicalWtfbf`** under `canonicalSpectralLaw`. -/
theorem hasStationaryRectIncrements_canonicalWtfbf {α H : ℝ} (hα : α ∈ Icc 0 1)
    (hH : H ∈ Ioo 0 1) :
    HasStationaryRectIncrements (canonicalWtfbf hα hH) canonicalSpectralLaw :=
  hasStationaryRectIncrements_wtfbf hα hH isHermitianSpectralGaussianIntegral_canonical

end RectangularIncrements

end IsotropicWTFBF

/-! ### 4. Anisotropic operator-scaling extension -/

section AnisotropicWTFBF

/-- Diagonal matrix power action `a^D x = (a^{β₁} x₁, a^{β₂} x₂)` for `D = diag(β₁, β₂)`. -/
def diagMatrixPower (β₁ β₂ a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (a ^ β₁ * x.1, a ^ β₂ * x.2)

theorem diagMatrixPower_def (β₁ β₂ a : ℝ) :
    diagMatrixPower β₁ β₂ a = fun x : ℝ × ℝ ↦ (a ^ β₁ * x.1, a ^ β₂ * x.2) := rfl

@[simp, grind =]
theorem diagMatrixPower_apply (β₁ β₂ a : ℝ) (x : ℝ × ℝ) :
    diagMatrixPower β₁ β₂ a x = (a ^ β₁ * x.1, a ^ β₂ * x.2) := rfl

/-- Unit scaling identity `diagMatrixPower β₁ β₂ 1 x = x`. -/
@[grind =]
theorem diagMatrixPower_one (β₁ β₂ : ℝ) (x : ℝ × ℝ) : diagMatrixPower β₁ β₂ 1 x = x := by
  simp [diagMatrixPower_apply]

theorem diagMatrixPower_mul (β₁ β₂ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ × ℝ) :
    diagMatrixPower β₁ β₂ (a * b) x = diagMatrixPower β₁ β₂ a (diagMatrixPower β₁ β₂ b x) := by
  simp only [diagMatrixPower_apply, Real.mul_rpow ha.le hb.le]
  ext <;> ring

theorem diagMatrixPower_one_one (a : ℝ) (x : ℝ × ℝ) : diagMatrixPower 1 1 a x = a • x := by
  simp only [diagMatrixPower_apply, Real.rpow_one]
  rfl

/-- Matrix exponential formula for `D = diag(β₁, β₂)` and `0 < a`:
`a^D = exp((ln a) D) = diag(a^{β₁}, a^{β₂})`. -/
theorem exp_log_smul_diagonal_eq (β₁ β₂ : ℝ) {a : ℝ} (ha : 0 < a) :
    NormedSpace.exp (Real.log a • Matrix.diagonal ![β₁, β₂]) =
      Matrix.diagonal ![a ^ β₁, a ^ β₂] := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  have hpi : ∀ (v : Fin 2 → ℝ) (i : Fin 2), (NormedSpace.exp v) i = Real.exp (v i) := fun v i ↦ by
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hs : Summable (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • v ^ k) :=
      Pi.summable.mpr fun j ↦ by
        simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using
          Real.summable_pow_div_factorial (v j)
    dsimp only
    rw [Pi.tsum_apply hs, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    rfl
  ext i
  fin_cases i <;>
    simp [hpi, smul_eq_mul, Real.exp_mul, Real.exp_log ha]

/-- Power-series expansion `a^D = ∑' k, ((ln a)^k / k!) • D^k` for `D = diag(β₁, β₂)`. -/
theorem exp_log_smul_diagonal_eq_tsum (β₁ β₂ : ℝ) (a : ℝ) :
    NormedSpace.exp (Real.log a • Matrix.diagonal ![β₁, β₂]) =
      ∑' k : ℕ, (Real.log a ^ k / (Nat.factorial k : ℝ)) • (Matrix.diagonal ![β₁, β₂]) ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- Matrix-vector action of `exp((ln a) diag(β₁, β₂))` agrees with `diagMatrixPower β₁ β₂ a`. -/
theorem mulVec_exp_log_smul_diagonal (β₁ β₂ : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ × ℝ) :
    Matrix.mulVec (NormedSpace.exp (Real.log a • Matrix.diagonal ![β₁, β₂])) ![x.1, x.2] =
      ![(diagMatrixPower β₁ β₂ a x).1, (diagMatrixPower β₁ β₂ a x).2] := by
  rw [exp_log_smul_diagonal_eq β₁ β₂ ha]
  ext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [diagMatrixPower_apply]

/-- **Anisotropic weighted tensorized fractional Brownian field** realized via `I`. -/
def anisoWtfbf {Ω : Type*} {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (x : ℝ × ℝ) (ω : Ω) : ℝ :=
  I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x) ω

theorem anisoWtfbf_def {Ω : Type*} {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) :
    anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I =
      fun x ω ↦ I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x) ω := rfl

@[simp, grind =]
theorem anisoWtfbf_apply {Ω : Type*} {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (x : ℝ × ℝ) (ω : Ω) :
    anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x ω =
      I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x) ω := rfl

/-- Canonical path-space realization of the anisotropic WTFBF. -/
def canonicalAnisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (x : ℝ × ℝ) (ω : SpectralSampleSpace) : ℝ :=
  anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi canonicalSpectralIntegral x ω

theorem canonicalAnisoWtfbf_def {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) :
    canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi =
      anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi canonicalSpectralIntegral := rfl

@[simp, grind =]
theorem canonicalAnisoWtfbf_apply {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (x : ℝ × ℝ) (ω : SpectralSampleSpace) :
    canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x ω =
      anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi canonicalSpectralIntegral x ω := rfl

/-- Recovery of the isotropic field `wtfbf` when `β₁ = 1` and `β₂ = 1`. -/
theorem anisoWtfbf_one_one {Ω : Type*} {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (h1 : (1 : ℝ) ∈ Ioo 0 2) (hsum : (1 : ℝ) + 1 = 2)
    (hlo : max (1 : ℝ) 1 - 1 < 2 * H) (hhi : 2 * H < 3 * min (1 : ℝ) 1 - 1)
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (x : ℝ × ℝ) (ω : Ω) :
    anisoWtfbf hα h1 h1 hsum hlo hhi I x ω = wtfbf hα hH I x ω := by
  have hker : kernelAnisoLp hα h1 h1 hsum hlo hhi x = kernelLp hα hH x := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_kernelAnisoLp hα h1 h1 hsum hlo hhi x, coeFn_kernelLp hα hH x] with
      ξ hξ1 hξ2
    rw [hξ1, hξ2, kernelAniso_one_one]
  rw [anisoWtfbf_apply, wtfbf_apply, hker]

theorem canonicalAnisoWtfbf_one_one {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (h1 : (1 : ℝ) ∈ Ioo 0 2) (hsum : (1 : ℝ) + 1 = 2)
    (hlo : max (1 : ℝ) 1 - 1 < 2 * H) (hhi : 2 * H < 3 * min (1 : ℝ) 1 - 1)
    (x : ℝ × ℝ) (ω : SpectralSampleSpace) :
    canonicalAnisoWtfbf hα h1 h1 hsum hlo hhi x ω = canonicalWtfbf hα hH x ω :=
  anisoWtfbf_one_one hα hH h1 hsum hlo hhi canonicalSpectralIntegral x ω

section AnisoProperties

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}

theorem isGaussianProcess_anisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) :
    IsGaussianProcess (anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I) P :=
  hI.isGaussianProcess.comp_right (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi)

theorem isGaussianProcess_canonicalAnisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) :
    IsGaussianProcess (canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi) canonicalSpectralLaw :=
  isGaussianProcess_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical

theorem measurable_anisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    Measurable (anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x) :=
  hI.measurable (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x)

theorem measurable_canonicalAnisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    Measurable (canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x) :=
  measurable_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical x

theorem integral_anisoWtfbf_eq_zero {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    ∫ ω, anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x ω ∂P = 0 :=
  hI.integral_eq_zero (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x)

theorem integral_canonicalAnisoWtfbf_eq_zero {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    ∫ ω, canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x ω ∂canonicalSpectralLaw = 0 :=
  integral_anisoWtfbf_eq_zero hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical x

theorem covariance_anisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x y : ℝ × ℝ) :
    cov[anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x,
        anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I y; P] =
      ∫ ξ : ℝ × ℝ,
        (kernelAniso α H β₁ β₂ x ξ * starRingEnd ℂ (kernelAniso α H β₁ β₂ y ξ)).re := by
  change cov[I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x),
    I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi y); P] = _
  rw [hI.covariance_eq, re_inner_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x,
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi y] with ξ hξ1 hξ2
  rw [hξ1, hξ2, re_inner_complex_eq_mul_conj_re]

theorem covariance_canonicalAnisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x y : ℝ × ℝ) :
    cov[canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x,
        canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi y; canonicalSpectralLaw] =
      ∫ ξ : ℝ × ℝ,
        (kernelAniso α H β₁ β₂ x ξ * starRingEnd ℂ (kernelAniso α H β₁ β₂ y ξ)).re :=
  covariance_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical x y

private lemma norm_sq_kernelAnisoLp_eq_integral {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    ‖kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x‖ ^ 2 =
      ∫ ξ : ℝ × ℝ, ‖kernelAniso α H β₁ β₂ x ξ‖ ^ 2 := by
  rw [← re_inner_Lp_self (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x),
    re_inner_Lp_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x] with ξ hξ
  rw [hξ, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

theorem variance_anisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x : ℝ × ℝ) :
    Var[anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x; P] =
      ∫ ξ : ℝ × ℝ, ‖kernelAniso α H β₁ β₂ x ξ‖ ^ 2 := by
  change Var[I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x); P] = _
  rw [hI.variance_eq, norm_sq_kernelAnisoLp_eq_integral]

theorem variance_canonicalAnisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    Var[canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x; canonicalSpectralLaw] =
      ∫ ξ : ℝ × ℝ, ‖kernelAniso α H β₁ β₂ x ξ‖ ^ 2 :=
  variance_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical x

theorem variance_anisoWtfbf_pos {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {x : ℝ × ℝ} (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    0 < Var[anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x; P] := by
  change 0 < Var[I (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x); P]
  rw [hI.variance_eq]
  exact pow_pos (norm_pos_iff.mpr
    (kernelAnisoLp_ne_zero hα hβ₁ hβ₂ hβsum hH_lo hH_hi hx1 hx2)) 2

theorem variance_canonicalAnisoWtfbf_pos {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    {x : ℝ × ℝ} (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    0 < Var[canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x; canonicalSpectralLaw] :=
  variance_anisoWtfbf_pos hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical hx1 hx2

private lemma kernelAniso_rect_increment (α H β₁ β₂ : ℝ) (x y ξ : ℝ × ℝ) :
    kernelAniso α H β₁ β₂ (x.1 + y.1, x.2 + y.2) ξ -
        kernelAniso α H β₁ β₂ (y.1, x.2 + y.2) ξ -
        kernelAniso α H β₁ β₂ (x.1 + y.1, y.2) ξ + kernelAniso α H β₁ β₂ y ξ =
      Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * kernelAniso α H β₁ β₂ x ξ := by
  simp only [kernelAniso_apply]
  have he1 : Complex.exp (Complex.I * ((x.1 + y.1 : ℝ) : ℂ) * (ξ.1 : ℂ)) =
      Complex.exp (Complex.I * (x.1 : ℂ) * (ξ.1 : ℂ)) *
        Complex.exp (Complex.I * (y.1 : ℂ) * (ξ.1 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (Complex.I * ((x.2 + y.2 : ℝ) : ℂ) * (ξ.2 : ℂ)) =
      Complex.exp (Complex.I * (x.2 : ℂ) * (ξ.2 : ℂ)) *
        Complex.exp (Complex.I * (y.2 : ℂ) * (ξ.2 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he12 : Complex.exp (Complex.I * ((y.1 : ℂ) * (ξ.1 : ℂ) + (y.2 : ℂ) * (ξ.2 : ℂ))) =
      Complex.exp (Complex.I * (y.1 : ℂ) * (ξ.1 : ℂ)) *
        Complex.exp (Complex.I * (y.2 : ℂ) * (ξ.2 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [he1, he2, he12]; ring

private lemma phaseModLp_kernelAnisoLp_eq {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x y : ℝ × ℝ) :
    phaseModLp y (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x) =
      kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, x.2 + y.2) -
        kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (y.1, x.2 + y.2) -
        kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, y.2) +
        kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi y := by
  apply Lp.ext_iff.mpr
  let f₁ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, x.2 + y.2)
  let f₂ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (y.1, x.2 + y.2)
  let f₃ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, y.2)
  let f₄ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi y
  filter_upwards [coeFn_phaseModLp y (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x),
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x,
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, x.2 + y.2),
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (y.1, x.2 + y.2),
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, y.2),
    coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi y,
    Lp.coeFn_add (f₁ - f₂ - f₃) f₄, Lp.coeFn_sub (f₁ - f₂) f₃, Lp.coeFn_sub f₁ f₂] with
    ξ hp hx h1 h2 h3 h4 ha hs1 hs2
  simp only [Pi.add_apply, Pi.sub_apply] at ha hs1 hs2
  rw [hp, hx, ha, hs1, hs2, h1, h2, h3, h4]
  exact (kernelAniso_rect_increment α H β₁ β₂ x y ξ).symm

theorem rectIncrement_anisoWtfbf_ae_eq {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (x y : ℝ × ℝ) :
    rectIncrement (anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I) x y =ᵐ[P]
      I (phaseModLp y (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x)) := by
  rw [phaseModLp_kernelAnisoLp_eq hα hβ₁ hβ₂ hβsum hH_lo hH_hi x y]
  let f₁ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, x.2 + y.2)
  let f₂ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (y.1, x.2 + y.2)
  let f₃ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi (x.1 + y.1, y.2)
  let f₄ := kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi y
  filter_upwards [hI.ae_add (f₁ - f₂ - f₃) f₄, hI.ae_sub (f₁ - f₂) f₃, hI.ae_sub f₁ f₂] with
    ω h1 h2 h3
  simp only [rectIncrement_apply, anisoWtfbf_apply, Pi.add_apply, Pi.sub_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

theorem map_rectIncrement_anisoWtfbf_eq {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) (y : ℝ × ℝ) :
    P.map (fun ω x ↦ rectIncrement (anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I) x y ω) =
      P.map (fun ω x ↦ anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x ω) :=
  map_spectral_rectIncrement_eq hI (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi) y
    (fun x ↦ rectIncrement_anisoWtfbf_ae_eq hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI x y)

theorem hasStationaryRectIncrements_anisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) :
    HasStationaryRectIncrements (anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I) P := fun y ↦
  EqInFDD.of_map_eq
    (fun x ↦ measurable_rectIncrement
      (measurable_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI) x y)
    (measurable_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI)
    (map_rectIncrement_anisoWtfbf_eq hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI y)

theorem hasStationaryRectIncrements_canonicalAnisoWtfbf {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) :
    HasStationaryRectIncrements
      (canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi) canonicalSpectralLaw :=
  hasStationaryRectIncrements_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical

/-- **Operator scaling in path-space law**: for `0 < a`,
`{X^{α,H,β₁,β₂}_{a^D x}}` and `{a^{2H} X^{α,H,β₁,β₂}_x}` have the same law on `ℝ² → ℝ`. -/
theorem map_anisoWtfbf_diagMatrixPower_eq {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {a : ℝ} (ha : 0 < a) :
    P.map (fun ω (x : ℝ × ℝ) ↦
        anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I (diagMatrixPower β₁ β₂ a x) ω) =
      P.map (fun ω (x : ℝ × ℝ) ↦
        a ^ (2 * H) * anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x ω) :=
  map_spectral_scale_eq hI (kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi)
    (diagMatrixPower β₁ β₂ a)
    (diagScaleLp (a ^ (-β₁)) (a ^ (-β₂))
      (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos ha _))
    (a ^ (2 * H)) (diagScaleLp_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi ha)

theorem map_canonicalAnisoWtfbf_diagMatrixPower_eq {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    {a : ℝ} (ha : 0 < a) :
    canonicalSpectralLaw.map (fun ω (x : ℝ × ℝ) ↦
        canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi (diagMatrixPower β₁ β₂ a x) ω) =
      canonicalSpectralLaw.map (fun ω (x : ℝ × ℝ) ↦
        a ^ (2 * H) * canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x ω) :=
  map_anisoWtfbf_diagMatrixPower_eq hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical ha

theorem eqInFDD_anisoWtfbf_diagMatrixPower {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    (hI : IsHermitianSpectralGaussianIntegral I P) {a : ℝ} (ha : 0 < a) :
    EqInFDD
      (fun x ω ↦ anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I (diagMatrixPower β₁ β₂ a x) ω) P
      (fun x ω ↦ a ^ (2 * H) * anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi I x ω) P :=
  EqInFDD.of_map_eq
    (fun x ↦ measurable_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI (diagMatrixPower β₁ β₂ a x))
    (fun x ↦ measurable_const.mul (measurable_anisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI x))
    (map_anisoWtfbf_diagMatrixPower_eq hα hβ₁ hβ₂ hβsum hH_lo hH_hi hI ha)

/-- **Operator scaling of `canonicalAnisoWtfbf`**:
`{X^{α,H,β₁,β₂}_{a^D x}} =^(d) {a^{2H} X^{α,H,β₁,β₂}_x}` for `0 < a` and `D = diag(β₁, β₂)`. -/
theorem eqInFDD_canonicalAnisoWtfbf_diagMatrixPower {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    {a : ℝ} (ha : 0 < a) :
    EqInFDD
      (fun x ω ↦
        canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi (diagMatrixPower β₁ β₂ a x) ω)
      canonicalSpectralLaw
      (fun x ω ↦ a ^ (2 * H) * canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi x ω)
      canonicalSpectralLaw :=
  eqInFDD_anisoWtfbf_diagMatrixPower hα hβ₁ hβ₂ hβsum hH_lo hH_hi
    isHermitianSpectralGaussianIntegral_canonical ha

/-- Anisotropic parameter-regime non-vacuity witness at `H = 2/5, β₁ = 7/10, β₂ = 13/10`. -/
theorem canonicalAnisoWtfbf_benchmark_low_nondegenerate {α : ℝ} (hα : α ∈ Icc 0 1) :
    ∃ (hβ₁ : (7 / 10 : ℝ) ∈ Ioo 0 2) (hβ₂ : (13 / 10 : ℝ) ∈ Ioo 0 2)
      (hβsum : (7 / 10 : ℝ) + 13 / 10 = 2)
      (hH_lo : max (7 / 10 : ℝ) (13 / 10) - 1 < 2 * (2 / 5))
      (hH_hi : 2 * (2 / 5 : ℝ) < 3 * min (7 / 10) (13 / 10) - 1),
      0 < Var[canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi (1, 1); canonicalSpectralLaw] :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    variance_canonicalAnisoWtfbf_pos hα _ _ _ _ _ one_ne_zero one_ne_zero⟩

/-- Anisotropic parameter-regime non-vacuity witness at `H = 3/5, β₁ = 17/20, β₂ = 23/20`. -/
theorem canonicalAnisoWtfbf_benchmark_high_nondegenerate {α : ℝ} (hα : α ∈ Icc 0 1) :
    ∃ (hβ₁ : (17 / 20 : ℝ) ∈ Ioo 0 2) (hβ₂ : (23 / 20 : ℝ) ∈ Ioo 0 2)
      (hβsum : (17 / 20 : ℝ) + 23 / 20 = 2)
      (hH_lo : max (17 / 20 : ℝ) (23 / 20) - 1 < 2 * (3 / 5))
      (hH_hi : 2 * (3 / 5 : ℝ) < 3 * min (17 / 20) (23 / 20) - 1),
      0 < Var[canonicalAnisoWtfbf hα hβ₁ hβ₂ hβsum hH_lo hH_hi (1, 1); canonicalSpectralLaw] :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    variance_canonicalAnisoWtfbf_pos hα _ _ _ _ _ one_ne_zero one_ne_zero⟩

end AnisoProperties

end AnisotropicWTFBF

/-! ### 5. Concrete simulation weight bridge -/

section SimulationBridge

/-- Concrete isotropic simulation spectral weight `(φ_{α,H}(x, y))⁻¹ · 1_{x ≠ 0, y ≠ 0}`. -/
def wtfbfSimWeight (α H : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then (phi α H p)⁻¹ else 0

theorem wtfbfSimWeight_def (α H : ℝ) :
    wtfbfSimWeight α H = fun p : ℝ × ℝ ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then (phi α H p)⁻¹ else 0 := rfl

@[simp, grind =]
theorem wtfbfSimWeight_apply (α H : ℝ) (p : ℝ × ℝ) :
    wtfbfSimWeight α H p = if p.1 ≠ 0 ∧ p.2 ≠ 0 then (phi α H p)⁻¹ else 0 := rfl

/-- Concrete anisotropic simulation spectral weight
`(φ_{α,H,β₁,β₂}(x, y))⁻¹ · 1_{x ≠ 0, y ≠ 0}`. -/
def anisoWtfbfSimWeight (α H β₁ β₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then (phiAniso α H β₁ β₂ p)⁻¹ else 0

theorem anisoWtfbfSimWeight_def (α H β₁ β₂ : ℝ) :
    anisoWtfbfSimWeight α H β₁ β₂ =
      fun p : ℝ × ℝ ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then (phiAniso α H β₁ β₂ p)⁻¹ else 0 := rfl

@[simp, grind =]
theorem anisoWtfbfSimWeight_apply (α H β₁ β₂ : ℝ) (p : ℝ × ℝ) :
    anisoWtfbfSimWeight α H β₁ β₂ p =
      if p.1 ≠ 0 ∧ p.2 ≠ 0 then (phiAniso α H β₁ β₂ p)⁻¹ else 0 := rfl

theorem wtfbfSimWeight_eq_inv_phi {α H : ℝ} (hα : α ≤ 1) (hH : 0 ≤ H) (p : ℝ × ℝ) :
    wtfbfSimWeight α H p = (phi α H p)⁻¹ := by
  rw [wtfbfSimWeight_apply]
  split_ifs with hp
  · rfl
  · rcases not_and_or.mp hp with hp1 | hp2
    · rw [phi_eq_zero_of_fst_eq_zero hα hH (not_ne_iff.mp hp1), inv_zero]
    · rw [phi_eq_zero_of_snd_eq_zero hα hH (not_ne_iff.mp hp2), inv_zero]

theorem anisoWtfbfSimWeight_one_one (α H : ℝ) (p : ℝ × ℝ) :
    anisoWtfbfSimWeight α H 1 1 p = wtfbfSimWeight α H p := by
  simp [anisoWtfbfSimWeight_apply, wtfbfSimWeight_apply]

/-- Discrete simulated isotropic WTFBF on the `(M + 1) × (M + 1)` grid. -/
def wtfbfSimField (M : ℕ) (W : ℤ × ℤ → ℂ) (α H : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  simField M W (wtfbfSimWeight α H) k₁ k₂

theorem wtfbfSimField_def (M : ℕ) (W : ℤ × ℤ → ℂ) (α H : ℝ) :
    wtfbfSimField M W α H = fun k₁ k₂ ↦ simField M W (wtfbfSimWeight α H) k₁ k₂ := rfl

@[simp, grind =]
theorem wtfbfSimField_apply (M : ℕ) (W : ℤ × ℤ → ℂ) (α H : ℝ) (k₁ k₂ : ℕ) :
    wtfbfSimField M W α H k₁ k₂ = simField M W (wtfbfSimWeight α H) k₁ k₂ := rfl

/-- Discrete simulated anisotropic WTFBF on the `(M + 1) × (M + 1)` grid. -/
def anisoWtfbfSimField (M : ℕ) (W : ℤ × ℤ → ℂ) (α H β₁ β₂ : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  simField M W (anisoWtfbfSimWeight α H β₁ β₂) k₁ k₂

theorem anisoWtfbfSimField_def (M : ℕ) (W : ℤ × ℤ → ℂ) (α H β₁ β₂ : ℝ) :
    anisoWtfbfSimField M W α H β₁ β₂ =
      fun k₁ k₂ ↦ simField M W (anisoWtfbfSimWeight α H β₁ β₂) k₁ k₂ := rfl

@[simp, grind =]
theorem anisoWtfbfSimField_apply (M : ℕ) (W : ℤ × ℤ → ℂ) (α H β₁ β₂ : ℝ) (k₁ k₂ : ℕ) :
    anisoWtfbfSimField M W α H β₁ β₂ k₁ k₂ =
      simField M W (anisoWtfbfSimWeight α H β₁ β₂) k₁ k₂ := rfl

theorem anisoWtfbfSimField_one_one (M : ℕ) (W : ℤ × ℤ → ℂ) (α H : ℝ) (k₁ k₂ : ℕ) :
    anisoWtfbfSimField M W α H 1 1 k₁ k₂ = wtfbfSimField M W α H k₁ k₂ := by
  rw [anisoWtfbfSimField_apply, wtfbfSimField_apply]
  exact simField_congr_weight_off_axes W k₁ k₂ fun p _ _ _ ↦ anisoWtfbfSimWeight_one_one α H _

theorem wtfbfSimWeight_pi_one_ne_zero (α H : ℝ) :
    wtfbfSimWeight α H (Real.pi, Real.pi) ≠ 0 := by
  rw [wtfbfSimWeight_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Real.pi_ne_zero, Real.pi_ne_zero⟩ h)]
  exact inv_ne_zero (phi_pos α H Real.pi_ne_zero Real.pi_ne_zero).ne'

theorem anisoWtfbfSimWeight_pi_one_ne_zero (α H β₁ β₂ : ℝ) :
    anisoWtfbfSimWeight α H β₁ β₂ (Real.pi, Real.pi) ≠ 0 := by
  rw [anisoWtfbfSimWeight_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Real.pi_ne_zero, Real.pi_ne_zero⟩ h)]
  exact inv_ne_zero (phiAniso_pos α H β₁ β₂ Real.pi_ne_zero Real.pi_ne_zero).ne'

theorem isGaussianProcess_wtfbfSimField (M : ℕ) (σ : ℝ≥0) (α H : ℝ) :
    IsGaussianProcess
      (fun (k : ℕ × ℕ) (ω : simFreqBox M → ℂ) ↦
        wtfbfSimField M (simNoiseExtend M ω) α H k.1 k.2)
      (simGaussianLaw M σ) :=
  isGaussianProcess_simField M σ (wtfbfSimWeight α H)

theorem integral_wtfbfSimField_eq_zero (M : ℕ) (σ : ℝ≥0) (α H : ℝ) (k₁ k₂ : ℕ) :
    ∫ ω : simFreqBox M → ℂ,
      wtfbfSimField M (simNoiseExtend M ω) α H k₁ k₂ ∂(simGaussianLaw M σ) = 0 :=
  integral_simField_eq_zero M σ (wtfbfSimWeight α H) k₁ k₂

theorem simSkewness_wtfbfSimField (M : ℕ) (σ : ℝ≥0) (α H : ℝ) (k₁ k₂ : ℕ) :
    simSkewness
      (fun ω : simFreqBox M → ℂ ↦ wtfbfSimField M (simNoiseExtend M ω) α H k₁ k₂)
      (simGaussianLaw M σ) = 0 :=
  simSkewness_simField M σ (wtfbfSimWeight α H) k₁ k₂

theorem identDistrib_rectIncrement_wtfbfSimField (M : ℕ) (σ : ℝ≥0) (α H : ℝ) (k₁ k₂ : ℕ) :
    IdentDistrib
      (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
        simRectIncrement M (simNoiseExtend M ω) (wtfbfSimWeight α H) h.1 h.2 k₁ k₂)
      (fun (ω : simFreqBox M → ℂ) (h : ℕ × ℕ) ↦
        wtfbfSimField M (simNoiseExtend M ω) α H h.1 h.2)
      (simGaussianLaw M σ) (simGaussianLaw M σ) :=
  identDistrib_simRectIncrement_simField M σ (wtfbfSimWeight α H) k₁ k₂

/-- Strict positivity of the variance of `wtfbfSimField` at `(1, 1)` for `1 ≤ M` and `0 < σ`. -/
theorem variance_wtfbfSimField_pos_of_one {M : ℕ} (hM : 1 ≤ M) {σ : ℝ≥0} (hσ : 0 < σ)
    (α H : ℝ) :
    0 < Var[fun ω : simFreqBox M → ℂ ↦ wtfbfSimField M (simNoiseExtend M ω) α H 1 1;
        simGaussianLaw M σ] := by
  simpa only [wtfbfSimField_apply] using
    variance_simField_pos_of_one hM hσ (wtfbfSimWeight_pi_one_ne_zero α H)

theorem variance_anisoWtfbfSimField_pos_of_one {M : ℕ} (hM : 1 ≤ M) {σ : ℝ≥0} (hσ : 0 < σ)
    (α H β₁ β₂ : ℝ) :
    0 < Var[fun ω : simFreqBox M → ℂ ↦
        anisoWtfbfSimField M (simNoiseExtend M ω) α H β₁ β₂ 1 1;
        simGaussianLaw M σ] := by
  simpa only [anisoWtfbfSimField_apply] using
    variance_simField_pos_of_one hM hσ (anisoWtfbfSimWeight_pi_one_ne_zero α H β₁ β₂)

/-- Non-degeneracy benchmark at grid size `M = 512`, `H = 3 / 10`, and `α = 1 / 2` with unit
complex variance `σ = 1 / √2`. -/
theorem variance_wtfbfSimField_benchmark_512 :
    0 < Var[fun ω : simFreqBox 512 → ℂ ↦
        wtfbfSimField 512 (simNoiseExtend 512 ω) (1 / 2) (3 / 10) 1 1;
        simGaussianLaw 512 (Real.toNNReal (Real.sqrt (1 / 2)))] := by
  refine variance_wtfbfSimField_pos_of_one (by norm_num) ?_ (1 / 2) (3 / 10)
  exact Real.toNNReal_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

end SimulationBridge

end Papers.arxiv_2406_03313

end

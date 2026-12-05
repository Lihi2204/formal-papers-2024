module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v1), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Truncated Inverse-Gamma and Truncated Exponential Distributions

This module formalizes the truncated inverse-gamma distribution
$\mathrm{TInvGamma}(\alpha, \beta, L, U)$ on $(L, U)$ (extending to $\alpha \le 0$, including
$\alpha = 0$) and the left-truncated exponential distribution $\mathrm{TExp}(\lambda, L, \infty)$ on
$(L, \infty)$ used in Appendix B.3 (Section 4 in the authors' appendix roadmap) of Peña and Jauch
(`arXiv:2401.00749v1`), working under standard Lean axioms.

## Main declarations

* `tInvGammaKernel`, `tInvGammaNormConst`, `tInvGammaNormConst_zero_eq`,
  `tInvGammaNormConst_pos_eq`, `tInvGammaNormConst_pos`: unnormalized inverse-gamma kernel and
  upper-incomplete-gamma normalizing constants on $(0, U)$ and $(L, U)$.
* `tInvGammaPDFReal`, `tInvGammaPDF`, `tInvGammaMeasure`,
  `isProbabilityMeasure_tInvGammaMeasure`, `tInvGammaMeasure_eq_cond_inverseGammaMeasure`:
  densities, probability measure, and conditioning characterization for $0 < \alpha$.
* `tExpPDFReal`, `tExpPDF`, `tExpMeasure`, `tExpMeasure_eq_map_add`,
  `isProbabilityMeasure_tExpMeasure`, `tExpMeasure_eq_cond_expMeasure`, `tExpMeasure_Ioi`:
  densities, shifted-exponential pushforward, conditioning characterization, and tail formula.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v1`), Appendix B.3 (Section 4 in the authors' appendix roadmap,
  lines 826--880).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2401_00749

/-! ### Appendix B.3 (roadmap Section 4): Truncated inverse-gamma and truncated exponential
distributions -/

/-- Unnormalized inverse-gamma kernel `x ^ (-α - 1) * exp (-β / x)` supported on `(0, ∞)`. -/
def tInvGammaKernel (α β x : ℝ) : ℝ :=
  if 0 < x then x ^ (-α - 1) * Real.exp (-β / x) else 0

/-- Unfolds `tInvGammaKernel`. -/
theorem tInvGammaKernel_def (α β x : ℝ) :
    tInvGammaKernel α β x = if 0 < x then x ^ (-α - 1) * Real.exp (-β / x) else 0 := by rfl

/-- Evaluation of `tInvGammaKernel` on `0 < x`. -/
@[simp]
theorem tInvGammaKernel_of_pos (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    tInvGammaKernel α β x = x ^ (-α - 1) * Real.exp (-β / x) := by
  rw [tInvGammaKernel_def, ite_eq_left hx]

/-- Vanishing of `tInvGammaKernel` on `x ≤ 0`. -/
@[simp]
theorem tInvGammaKernel_of_nonpos (α β : ℝ) {x : ℝ} (hx : x ≤ 0) :
    tInvGammaKernel α β x = 0 := by
  rw [tInvGammaKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- Nonnegativity of `tInvGammaKernel`. -/
theorem tInvGammaKernel_nonneg (α β x : ℝ) : 0 ≤ tInvGammaKernel α β x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [tInvGammaKernel_of_nonpos α β hx]
  · rw [tInvGammaKernel_of_pos α β hx]; positivity

/-- Measurability of `tInvGammaKernel α β`. -/
@[fun_prop]
theorem measurable_tInvGammaKernel (α β : ℝ) : Measurable (tInvGammaKernel α β) := by
  simp_rw [funext (tInvGammaKernel_def α β)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Normalizing constant `∫ x in Ioo L U, tInvGammaKernel α β x` on `(L, U)`. -/
def tInvGammaNormConst (α β L U : ℝ) : ℝ := ∫ x in Ioo L U, tInvGammaKernel α β x

/-- Unfolds `tInvGammaNormConst`. -/
theorem tInvGammaNormConst_def (α β L U : ℝ) :
    tInvGammaNormConst α β L U = ∫ x in Ioo L U, tInvGammaKernel α β x := by rfl

private lemma inv_mul_img_Ioi (β U : ℝ) (hβ : 0 < β) (hU : 0 < U) :
    (fun t : ℝ ↦ β / t) '' Ioi (β / U) = Ioo 0 U := by
  ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := (div_pos hβ hU).trans ht
    refine ⟨div_pos hβ ht0, (div_lt_iff₀ ht0).mpr ?_⟩
    have h1 : β / U * U = β := div_mul_cancel₀ β hU.ne'
    nlinarith
  · intro hx
    refine ⟨β / x, div_lt_div_of_pos_left hβ hx.1 hx.2, by field_simp [hβ.ne', hx.1.ne']⟩

private lemma abs_deriv_inv_mul_tInvGammaKernel (α : ℝ) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    |-(β / t ^ 2)| • tInvGammaKernel α β (β / t) = β ^ (-α) * (t ^ (α - 1) * Real.exp (-t)) := by
  rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hβ (sq_pos_of_pos ht)),
    tInvGammaKernel_of_pos α β (div_pos hβ ht), Real.div_rpow hβ.le ht.le,
    show -β / (β / t) = -t by field_simp [hβ.ne', ht.ne']]
  have hβp : β * β ^ (-α - 1) = β ^ (-α) := by
    nth_rw 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
  have htp : (t ^ 2)⁻¹ * (t ^ (-α - 1))⁻¹ = t ^ (α - 1) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_add ht]
    congr 1; norm_num; ring
  calc
    β / t ^ 2 * (β ^ (-α - 1) / t ^ (-α - 1) * Real.exp (-t))
      = (β * β ^ (-α - 1)) * ((t ^ 2)⁻¹ * (t ^ (-α - 1))⁻¹) * Real.exp (-t) := by ring
    _ = β ^ (-α) * (t ^ (α - 1) * Real.exp (-t)) := by rw [hβp, htp]; ring

private lemma tInvGammaKernel_sub_setup {β U : ℝ} (hβ : 0 < β) (hU : 0 < U) :
    (∀ t ∈ Ioi (β / U), HasDerivWithinAt (fun u : ℝ ↦ β / u) (-(β / t ^ 2)) (Ioi (β / U)) t) ∧
      InjOn (fun u : ℝ ↦ β / u) (Ioi (β / U)) := by
  have hc : 0 < β / U := div_pos hβ hU
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_⟩
  · have hfun : (fun u : ℝ ↦ β * u⁻¹) = fun u ↦ β / u := funext fun u ↦ by ring
    have hd := (hasDerivAt_inv (hc.trans ht).ne').const_mul β
    rw [hfun] at hd
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  · field_simp [hβ.ne', (hc.trans ht₁).ne', (hc.trans ht₂).ne'] at hEq
    exact hEq.symm

/-- Integrability of `tInvGammaKernel α β` on `(0, U)` for every `α : ℝ`, `0 < β`, `0 < U`. -/
theorem integrableOn_tInvGammaKernel_Ioo_zero (α : ℝ) {β U : ℝ} (hβ : 0 < β) (hU : 0 < U) :
    IntegrableOn (tInvGammaKernel α β) (Ioo 0 U) := by
  have hc : 0 < β / U := div_pos hβ hU
  obtain ⟨hd, hi⟩ := tInvGammaKernel_sub_setup hβ hU
  rw [← inv_mul_img_Ioi β U hβ hU,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi]
  have h0 : IntegrableOn (fun t : ℝ ↦ β ^ (-α) * (t ^ (α - 1) * Real.exp (-t))) (Ioi (β / U)) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := α) hc).const_mul (β ^ (-α))
  exact h0.congr_fun
    (fun t ht ↦ (abs_deriv_inv_mul_tInvGammaKernel α hβ (hc.trans ht)).symm) measurableSet_Ioi

/-- Integrability of `tInvGammaKernel α β` on `(L, U)` for every `α : ℝ`, `0 < β`, `0 ≤ L < U`.
-/
theorem integrableOn_tInvGammaKernel_Ioo (α : ℝ) {β L U : ℝ}
    (hβ : 0 < β) (hL : 0 ≤ L) (hLU : L < U) :
    IntegrableOn (tInvGammaKernel α β) (Ioo L U) :=
  (integrableOn_tInvGammaKernel_Ioo_zero α hβ (hL.trans_lt hLU)).mono_set
    (Ioo_subset_Ioo_left hL)

/-- Closed-form normalizing constant on `(0, U)` via `Real.upperIncompleteGamma`. -/
theorem tInvGammaNormConst_zero_eq (α : ℝ) {β U : ℝ} (hβ : 0 < β) (hU : 0 < U) :
    tInvGammaNormConst α β 0 U = β ^ (-α) * Real.upperIncompleteGamma α (β / U) := by
  have hc : 0 < β / U := div_pos hβ hU
  obtain ⟨hd, hi⟩ := tInvGammaKernel_sub_setup hβ hU
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (tInvGammaKernel α β)
  rw [inv_mul_img_Ioi β U hβ hU] at hsub
  rw [tInvGammaNormConst_def, hsub, setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    abs_deriv_inv_mul_tInvGammaKernel α hβ (hc.trans ht),
    integral_const_mul, ← Real.upperIncompleteGamma_eq_integral hc.le]

/-- Closed-form normalizing constant on `(L, U)` (`0 < L < U`) as a difference of upper
incomplete gamma values. -/
theorem tInvGammaNormConst_pos_eq (α : ℝ) {β L U : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hLU : L < U) :
    tInvGammaNormConst α β L U =
      β ^ (-α) * (Real.upperIncompleteGamma α (β / U) - Real.upperIncompleteGamma α (β / L)) := by
  have hdisj : Disjoint (Ioc 0 L) (Ioc L U) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
  have hsplit : ∫ x in Ioo 0 U, tInvGammaKernel α β x =
      (∫ x in Ioo 0 L, tInvGammaKernel α β x) + ∫ x in Ioo L U, tInvGammaKernel α β x := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioc_eq_Ioc hL.le hLU.le]
    exact setIntegral_union hdisj measurableSet_Ioc
      ((integrableOn_tInvGammaKernel_Ioo_zero α hβ hL).congr_set_ae Ioo_ae_eq_Ioc.symm)
      ((integrableOn_tInvGammaKernel_Ioo α hβ hL.le hLU).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have h0U := tInvGammaNormConst_zero_eq α hβ (hL.trans hLU)
  have h0L := tInvGammaNormConst_zero_eq α hβ hL
  rw [tInvGammaNormConst_def] at h0U h0L ⊢; linarith

/-- Strict positivity of `tInvGammaNormConst α β L U` for `α : ℝ`, `0 < β`, `0 ≤ L < U`. -/
theorem tInvGammaNormConst_pos (α : ℝ) {β L U : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) (hLU : L < U) :
    0 < tInvGammaNormConst α β L U := by
  rw [tInvGammaNormConst_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (tInvGammaKernel_nonneg α β)) (integrableOn_tInvGammaKernel_Ioo α hβ hL hLU)]
  have hsup : Function.support (tInvGammaKernel α β) ∩ Ioo L U = Ioo L U := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioo]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨by
        rw [tInvGammaKernel_of_pos α β (hL.trans_lt h.1)]
        exact (mul_pos (Real.rpow_pos_of_pos (hL.trans_lt h.1) _) (Real.exp_pos _)).ne', h⟩⟩
  rw [hsup, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hLU)

/-- Real-valued density of the truncated inverse-gamma distribution `TInvGamma(α, β, L, U)`. -/
def tInvGammaPDFReal (α β L U x : ℝ) : ℝ :=
  if 0 ≤ L ∧ L < U ∧ 0 < β ∧ x ∈ Ioo L U then
    tInvGammaKernel α β x / tInvGammaNormConst α β L U
  else 0

/-- Unfolds `tInvGammaPDFReal`. -/
theorem tInvGammaPDFReal_def (α β L U x : ℝ) :
    tInvGammaPDFReal α β L U x =
      if 0 ≤ L ∧ L < U ∧ 0 < β ∧ x ∈ Ioo L U then
        tInvGammaKernel α β x / tInvGammaNormConst α β L U
      else 0 := by rfl

/-- Evaluation of `tInvGammaPDFReal` inside `(L, U)`. -/
@[simp]
theorem tInvGammaPDFReal_of_mem {α β L U x : ℝ}
    (hL : 0 ≤ L) (hLU : L < U) (hβ : 0 < β) (hx : x ∈ Ioo L U) :
    tInvGammaPDFReal α β L U x = tInvGammaKernel α β x / tInvGammaNormConst α β L U := by
  rw [tInvGammaPDFReal_def, ite_eq_left ⟨hL, hLU, hβ, hx⟩]

/-- Vanishing of `tInvGammaPDFReal` outside `(L, U)`. -/
@[simp]
theorem tInvGammaPDFReal_of_notMem (α β L U : ℝ) {x : ℝ} (hx : x ∉ Ioo L U) :
    tInvGammaPDFReal α β L U x = 0 := by
  rw [tInvGammaPDFReal_def, ite_eq_right fun h ↦ hx h.2.2.2]

/-- Nonnegativity of `tInvGammaPDFReal`. -/
theorem tInvGammaPDFReal_nonneg (α β L U x : ℝ) : 0 ≤ tInvGammaPDFReal α β L U x := by
  rw [tInvGammaPDFReal_def]; split_ifs with h
  · exact div_nonneg (tInvGammaKernel_nonneg α β x)
      (tInvGammaNormConst_pos α h.2.2.1 h.1 h.2.1).le
  · exact le_rfl

/-- Measurability of `tInvGammaPDFReal α β L U`. -/
@[fun_prop]
theorem measurable_tInvGammaPDFReal (α β L U : ℝ) : Measurable (tInvGammaPDFReal α β L U) := by
  simp_rw [funext (tInvGammaPDFReal_def α β L U)]
  refine Measurable.ite ?_ ((measurable_tInvGammaKernel α β).div_const _) measurable_const
  by_cases h : 0 ≤ L ∧ L < U ∧ 0 < β
  · convert measurableSet_Ioo (a := L) (b := U) using 1; ext x; simp [h]
  · convert MeasurableSet.empty using 1
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- `ℝ≥0∞`-valued density of `TInvGamma(α, β, L, U)`. -/
def tInvGammaPDF (α β L U x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (tInvGammaPDFReal α β L U x)

/-- Unfolds `tInvGammaPDF`. -/
theorem tInvGammaPDF_eq_ofReal (α β L U x : ℝ) :
    tInvGammaPDF α β L U x = ENNReal.ofReal (tInvGammaPDFReal α β L U x) := by rfl

/-- Measurability of `tInvGammaPDF α β L U`. -/
@[fun_prop]
theorem measurable_tInvGammaPDF (α β L U : ℝ) : Measurable (tInvGammaPDF α β L U) :=
  (measurable_tInvGammaPDFReal α β L U).ennreal_ofReal

/-- Truncated inverse-gamma measure `TInvGamma(α, β, L, U)` on `ℝ`. -/
def tInvGammaMeasure (α β L U : ℝ) : Measure ℝ := volume.withDensity (tInvGammaPDF α β L U)

/-- Unfolds `tInvGammaMeasure`. -/
theorem tInvGammaMeasure_eq_withDensity (α β L U : ℝ) :
    tInvGammaMeasure α β L U = volume.withDensity (tInvGammaPDF α β L U) := by rfl

/-- Total `lintegral` of `tInvGammaPDF α β L U` equals `1` for `0 ≤ L < U` and `0 < β`. -/
@[simp]
theorem lintegral_tInvGammaPDF_eq_one (α : ℝ) {β L U : ℝ}
    (hβ : 0 < β) (hL : 0 ≤ L) (hLU : L < U) :
    ∫⁻ x, tInvGammaPDF α β L U x = 1 := by
  have hint : Integrable (tInvGammaPDFReal α β L U) := by
    have h0 : Integrable ((Ioo L U).indicator
        (fun x ↦ tInvGammaKernel α β x / tInvGammaNormConst α β L U)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        ((integrableOn_tInvGammaKernel_Ioo α hβ hL hLU).div_const _)
    refine h0.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioo L U
    · rw [indicator_of_mem hx, tInvGammaPDFReal_of_mem hL hLU hβ hx]
    · rw [indicator_of_notMem hx, tInvGammaPDFReal_of_notMem α β L U hx]
  have hi : ∫ x, tInvGammaPDFReal α β L U x = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo L U)
        fun x hx ↦ tInvGammaPDFReal_of_notMem α β L U hx,
      setIntegral_congr_fun measurableSet_Ioo
        fun x hx ↦ tInvGammaPDFReal_of_mem hL hLU hβ hx,
      integral_div, ← tInvGammaNormConst_def,
      div_self (tInvGammaNormConst_pos α hβ hL hLU).ne']
  simp_rw [tInvGammaPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (tInvGammaPDFReal_nonneg α β L U)),
    hi, ENNReal.ofReal_one]

/-- For `0 ≤ L < U` and `0 < β`, `tInvGammaMeasure α β L U` is a probability measure for every
`α : ℝ` (including `α = 0`). -/
theorem isProbabilityMeasure_tInvGammaMeasure (α : ℝ) {β L U : ℝ}
    (hβ : 0 < β) (hL : 0 ≤ L) (hLU : L < U) :
    IsProbabilityMeasure (tInvGammaMeasure α β L U) :=
  ⟨by rw [tInvGammaMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_tInvGammaPDF_eq_one α hβ hL hLU]⟩

/-- Conditioning characterization: for `0 < α`, `0 < β`, and `0 ≤ L < U`,
`tInvGammaMeasure α β L U` equals `(inverseGammaMeasure α β)[| Ioo L U]`. -/
theorem tInvGammaMeasure_eq_cond_inverseGammaMeasure {α β L U : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 ≤ L) (hLU : L < U) :
    tInvGammaMeasure α β L U = (inverseGammaMeasure α β)[| Ioo L U] := by
  let c : ℝ := β ^ α / Real.Gamma α
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hβ α) (Real.Gamma_pos_of_pos hα)
  let Z : ℝ := tInvGammaNormConst α β L U
  have hZ : 0 < Z := tInvGammaNormConst_pos α hβ hL hLU
  have hpdf : ∀ x ∈ Ioo L U,
      inverseGammaPDF α β x = ENNReal.ofReal (c * tInvGammaKernel α β x) := fun x hx ↦ by
    have hx0 : 0 < x := hL.trans_lt hx.1
    rw [inverseGammaPDF_of_pos hα hβ hx0, tInvGammaKernel_of_pos α β hx0, mul_assoc]
  have hmeas : inverseGammaMeasure α β (Ioo L U) = ENNReal.ofReal (c * Z) := by
    rw [inverseGammaMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo hpdf,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_tInvGammaKernel_Ioo α hβ hL hLU).const_mul c)
        (ae_of_all _ fun x ↦ mul_nonneg hc.le (tInvGammaKernel_nonneg α β x)),
      integral_const_mul, ← tInvGammaNormConst_def]
  ext s hs
  rw [tInvGammaMeasure_eq_withDensity, withDensity_apply _ hs,
    ProbabilityTheory.cond_apply measurableSet_Ioo, hmeas,
    inverseGammaMeasure_eq_withDensity, withDensity_apply _ (measurableSet_Ioo.inter hs),
    ← ENNReal.ofReal_inv_of_pos (mul_pos hc hZ), ← lintegral_indicator hs,
    ← lintegral_indicator (measurableSet_Ioo.inter hs),
    ← lintegral_const_mul _
      ((measurable_inverseGammaPDF α β).indicator (measurableSet_Ioo.inter hs))]
  congr 1; funext x
  by_cases hx : x ∈ Ioo L U <;> by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, indicator_of_mem (s := Ioo L U ∩ s) ⟨hx, hxs⟩, hpdf x hx,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hc hZ).le),
      tInvGammaPDF_eq_ofReal, tInvGammaPDFReal_of_mem hL hLU hβ hx]
    congr 1; dsimp only [Z]; field_simp [hc.ne', hZ.ne']
  · simp [hxs]
  · simp [hx, tInvGammaPDF_eq_ofReal]
  · simp [hx, hxs]

/-- Real-valued density of the truncated exponential distribution `TExp(lam, L, ∞)`. -/
def tExpPDFReal (lam L x : ℝ) : ℝ :=
  if 0 < lam ∧ L < x then lam * Real.exp (-(lam * (x - L))) else 0

/-- Unfolds `tExpPDFReal`. -/
theorem tExpPDFReal_def (lam L x : ℝ) :
    tExpPDFReal lam L x =
      if 0 < lam ∧ L < x then lam * Real.exp (-(lam * (x - L))) else 0 := by rfl

/-- Closed form of `tExpPDFReal` on `(L, ∞)`. -/
@[simp]
theorem tExpPDFReal_of_pos {lam : ℝ} (hlam : 0 < lam) {L x : ℝ} (hx : L < x) :
    tExpPDFReal lam L x = lam * Real.exp (-(lam * (x - L))) := by
  rw [tExpPDFReal_def, ite_eq_left ⟨hlam, hx⟩]

/-- Vanishing of `tExpPDFReal` on `(-∞, L]`. -/
@[simp]
theorem tExpPDFReal_of_le (lam : ℝ) {L x : ℝ} (hx : x ≤ L) : tExpPDFReal lam L x = 0 := by
  rw [tExpPDFReal_def, ite_eq_right fun h ↦ (not_lt.mpr hx) h.2]

/-- `ℝ≥0∞`-valued density of `TExp(lam, L, ∞)`. -/
def tExpPDF (lam L x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (tExpPDFReal lam L x)

/-- Unfolds `tExpPDF`. -/
theorem tExpPDF_eq_ofReal (lam L x : ℝ) :
    tExpPDF lam L x = ENNReal.ofReal (tExpPDFReal lam L x) := by rfl

/-- Measurability of `tExpPDF lam L`. -/
@[fun_prop]
theorem measurable_tExpPDF (lam L : ℝ) : Measurable (tExpPDF lam L) := by
  have hfun : tExpPDF lam L = fun x ↦
      ENNReal.ofReal (if 0 < lam ∧ L < x then lam * Real.exp (-(lam * (x - L))) else 0) :=
    funext fun x ↦ by rw [tExpPDF_eq_ofReal, tExpPDFReal_def]
  rw [hfun]
  refine Measurable.ennreal_ofReal (Measurable.ite ?_ (by fun_prop) measurable_const)
  by_cases h : 0 < lam
  · convert measurableSet_Ioi (a := L) using 1; ext x; simp [h]
  · convert MeasurableSet.empty using 1
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun hx ↦ h hx.1

/-- Truncated exponential measure `TExp(lam, L, ∞)` on `ℝ`. -/
def tExpMeasure (lam L : ℝ) : Measure ℝ := volume.withDensity (tExpPDF lam L)

/-- Unfolds `tExpMeasure`. -/
theorem tExpMeasure_eq_withDensity (lam L : ℝ) :
    tExpMeasure lam L = volume.withDensity (tExpPDF lam L) := by rfl

/-- Translation characterization: `tExpMeasure lam L` is the pushforward of `expMeasure lam`
under `e ↦ L + e` for `0 < lam`. -/
theorem tExpMeasure_eq_map_add {lam : ℝ} (hlam : 0 < lam) (L : ℝ) :
    tExpMeasure lam L = (expMeasure lam).map (fun e ↦ L + e) := by
  have hfun : (fun e : ℝ ↦ L + e) = fun e ↦ e + L := funext fun e ↦ add_comm L e
  rw [tExpMeasure_eq_withDensity, expMeasure_eq_withDensity, hfun,
    Measure.map_add_right_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne L] with x hx
  rw [tExpPDF_eq_ofReal, exponentialPDF_eq]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [tExpPDFReal_of_le lam hlt.le, ite_eq_right (not_le.mpr (sub_neg.mpr hlt))]
  · rw [tExpPDFReal_of_pos hlam hgt, ite_eq_left (sub_nonneg.mpr hgt.le)]

/-- For `0 < lam` and every `L : ℝ`, `tExpMeasure lam L` is a probability measure. -/
theorem isProbabilityMeasure_tExpMeasure {lam : ℝ} (hlam : 0 < lam) (L : ℝ) :
    IsProbabilityMeasure (tExpMeasure lam L) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  exact ⟨by rw [tExpMeasure_eq_map_add hlam L,
    Measure.map_apply (measurable_const_add L) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Total `lintegral` of `tExpPDF lam L` equals `1` for `0 < lam`. -/
@[simp]
theorem lintegral_tExpPDF_eq_one {lam : ℝ} (hlam : 0 < lam) (L : ℝ) :
    ∫⁻ x, tExpPDF lam L x = 1 := by
  have h := (isProbabilityMeasure_tExpMeasure hlam L).measure_univ
  rwa [tExpMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- Conditioning characterization: for `0 < lam` and `0 ≤ L`, `tExpMeasure lam L` equals
`(expMeasure lam)[| Ioi L]`. -/
theorem tExpMeasure_eq_cond_expMeasure {lam L : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) :
    tExpMeasure lam L = (expMeasure lam)[| Ioi L] := by
  have hmeas : expMeasure lam (Ioi L) = ENNReal.ofReal (Real.exp (-(lam * L))) := by
    rw [measure_Ioi_expMeasure hlam L, ite_eq_left hL]
  have hexp_meas : Measurable (exponentialPDF lam) := by
    have hfun : exponentialPDF lam = fun x ↦
        ENNReal.ofReal (if 0 ≤ x then lam * Real.exp (-(lam * x)) else 0) :=
      funext (exponentialPDF_eq lam)
    rw [hfun]
    exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal
  ext s hs
  rw [tExpMeasure_eq_withDensity, withDensity_apply _ hs,
    ProbabilityTheory.cond_apply measurableSet_Ioi, hmeas,
    expMeasure_eq_withDensity, withDensity_apply _ (measurableSet_Ioi.inter hs),
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← lintegral_indicator hs,
    ← lintegral_indicator (measurableSet_Ioi.inter hs),
    ← lintegral_const_mul _ (hexp_meas.indicator (measurableSet_Ioi.inter hs))]
  congr 1; funext x
  by_cases hx : L < x <;> by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, indicator_of_mem (s := Ioi L ∩ s) ⟨hx, hxs⟩,
      exponentialPDF_of_nonneg (hL.trans hx.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
      tExpPDF_eq_ofReal, tExpPDFReal_of_pos hlam hx]
    congr 1; rw [inv_mul_eq_div, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  · simp [hxs]
  · simp [hx, tExpPDF_eq_ofReal, tExpPDFReal_of_le lam (not_lt.mp hx)]
  · simp [hx, hxs]

/-- Upper-tail probability of `tExpMeasure lam L` on `(u, ∞)` for `L ≤ u`. -/
theorem tExpMeasure_Ioi {lam : ℝ} (hlam : 0 < lam) {L u : ℝ} (hLu : L ≤ u) :
    tExpMeasure lam L (Ioi u) = ENNReal.ofReal (Real.exp (-(lam * (u - L)))) := by
  have hpre : (fun e : ℝ ↦ L + e) ⁻¹' Ioi u = Ioi (u - L) := by
    ext e; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  rw [tExpMeasure_eq_map_add hlam L,
    Measure.map_apply (measurable_const_add L) measurableSet_Ioi, hpre,
    measure_Ioi_expMeasure hlam (u - L), ite_eq_left (sub_nonneg.mpr hLu)]

end Papers.arxiv_2401_00749

end

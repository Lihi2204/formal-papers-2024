module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2408_16799.Setup

/-!
# Single-Body Effective Estimators and Knockoff Symmetry for Derandomized Knockoffs

Formalizes the single-body effective description, Barber–Candès null knockoff exchangeability, and
asymptotic selection-rate formulas in Section 4.2 (`main.tex`,
`arXiv:2408.16799v1`, lines 556–652 and 709) together with the vanilla knockoff performance
formulas in Section 5 (lines 733–753) of Takashi Takahashi, *Replica Analysis for Ensemble
Techniques in Variable Selection*.

## Main declarations

- **Single-body effective dKO estimators**: `dkoLocalField`, `dkoKnockoffField`, `dkoEffectiveW`,
  `dkoEffectiveWtilde`, `continuous_dkoLocalField`, `continuous_dkoKnockoffField`,
  `continuous_dkoEffectiveW`, `continuous_dkoEffectiveWtilde`, `odd_dkoEffectiveWtilde`,
  `dkoEffectiveW_le_forall_iff`, `isMinOn_dkoEffectiveW`, `dkoEffectiveWtilde_le_forall_iff`,
  `isMinOn_dkoEffectiveWtilde`, `integral_dkoEffectiveWtilde_eq_zero`,
  `variance_dkoEffectiveWtilde_eq_integral_sq`.
- **Null marginal equidistribution and knockoff LCD symmetry**:
  `map_gaussianReal_prod_const_add_linear`, `map_dkoLocalField_null`, `map_dkoKnockoffField`,
  `map_dkoLocalField_null_eq_map_dkoKnockoffField`, `map_abs_dkoEffectiveW_pair_null_swap`,
  `measureReal_dkoNullLCD_gt_eq_lt_neg`, `measureReal_dkoNullLCD_gt_le_half`.
- **Selection probability, TPR, FPR, FDR, and vanilla KO bounds**: `dkoSelectionProb`,
  `stronglyMeasurable_dkoSelectionProb`, `dkoSelectionProb_eq_selectionProb`,
  `dkoSelectionProb_eq_measureReal`, `dkoSelectionProb_mem_Icc`, `dkoSelectionProb_anti_Zth`,
  `dkoTPR`, `dkoFPR`, `dkoFDR`, `vanillaKOTPR`, `vanillaKOFPR`, `vanillaKOFDR`,
  `dkoFDR_eq_mixture`, `vanillaKOFDR_eq_mixture`, `mul_dkoTPR_le_vanillaKOTPR`,
  `mul_dkoFPR_le_vanillaKOFPR`, `vanillaKOFPR_eq_measureReal`, `vanillaKOFPR_le_half`,
  `mul_dkoFPR_le_half`.

## Source correspondence

`main.tex` (`arXiv:2408.16799v1`):
- Eqs. `\eqref{eq: effective estimator dKO w}`–`\eqref{eq: effective estimator dKO wtilde}`
  (lines 559–568): `dkoLocalField`, `dkoKnockoffField`, `dkoEffectiveW`, `dkoEffectiveWtilde`,
  `dkoEffectiveW_le_forall_iff`, `isMinOn_dkoEffectiveW`, `dkoEffectiveWtilde_le_forall_iff`,
  `isMinOn_dkoEffectiveWtilde`.
- Eqs. `\eqref{eq: selection probability dKO}`–`\eqref{eq: FDR dKO}` (lines 623–651):
  `dkoSelectionProb`, `dkoTPR`, `dkoFPR`, `dkoFDR`, `dkoFDR_eq_mixture`.
- Line 709 (`\E_{\tilde{X}}[\hat{\tilde{\bm{w}}}_{\mathrm{dKO}}] = \bm{0}`):
  `integral_dkoEffectiveWtilde_eq_zero`, `variance_dkoEffectiveWtilde_eq_integral_sq`.
- Lines 738–752 (`\mathrm{TPR}_{\mathrm{KO}}`, `\mathrm{FDR}_{\mathrm{KO}}`):
  `vanillaKOTPR`, `vanillaKOFPR`, `vanillaKOFDR`, `vanillaKOFDR_eq_mixture`,
  `mul_dkoTPR_le_vanillaKOTPR`, `mul_dkoFPR_le_vanillaKOFPR`, `vanillaKOFPR_le_half`,
  `mul_dkoFPR_le_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16799

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ## Section 4.2: Single-Body Effective dKO Estimators -/

section EffectiveEstimators

/-- Effective single-body local field for the true variable in derandomized knockoffs:
$h_{\mathrm{dKO}} = \hat{m}_{\mathrm{dKO}} w_0 + \sqrt{\hat{\chi}_{\mathrm{dKO}}}\,\xi +
\sqrt{\hat{v}_{\mathrm{dKO}}}\,\eta$. -/
noncomputable def dkoLocalField (mHat chiHat vHat ξ w₀ η : ℝ) : ℝ :=
  mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η

/-- Defining formula for `Papers.arxiv_2408_16799.dkoLocalField`. -/
lemma dkoLocalField_def (mHat chiHat vHat ξ w₀ η : ℝ) :
    dkoLocalField mHat chiHat vHat ξ w₀ η =
      mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η := rfl

/-- Effective single-body local field for the knockoff variable in derandomized knockoffs:
$\tilde{h}_{\mathrm{dKO}} = \sqrt{\hat{\tilde{v}}_{\mathrm{dKO}}}\,\tilde{\eta}$. -/
noncomputable def dkoKnockoffField (vTildeHat ηTilde : ℝ) : ℝ :=
  Real.sqrt vTildeHat * ηTilde

/-- Defining formula for `Papers.arxiv_2408_16799.dkoKnockoffField`. -/
lemma dkoKnockoffField_def (vTildeHat ηTilde : ℝ) :
    dkoKnockoffField vTildeHat ηTilde = Real.sqrt vTildeHat * ηTilde := rfl

/-- Single-body effective dKO estimator for the true regression coefficient:
$\hat{w}_{\mathrm{dKO}}(\xi, w_0, \eta) = \hat{Q}_{\mathrm{dKO}}^{-1}\,
S_\lambda(h_{\mathrm{dKO}})$. -/
noncomputable def dkoEffectiveW (qHat mHat chiHat vHat lam ξ w₀ η : ℝ) : ℝ :=
  (1 / qHat) * Real.softThreshold lam (dkoLocalField mHat chiHat vHat ξ w₀ η)

/-- Defining formula for `Papers.arxiv_2408_16799.dkoEffectiveW`. -/
lemma dkoEffectiveW_def (qHat mHat chiHat vHat lam ξ w₀ η : ℝ) :
    dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η =
      (1 / qHat) * Real.softThreshold lam (dkoLocalField mHat chiHat vHat ξ w₀ η) := rfl

/-- Single-body effective dKO estimator for the knockoff coefficient:
$\hat{\tilde{w}}_{\mathrm{dKO}}(\tilde{\eta}) = \hat{\tilde{Q}}_{\mathrm{dKO}}^{-1}\,
S_\lambda(\tilde{h}_{\mathrm{dKO}})$. -/
noncomputable def dkoEffectiveWtilde (qTildeHat vTildeHat lam ηTilde : ℝ) : ℝ :=
  (1 / qTildeHat) * Real.softThreshold lam (dkoKnockoffField vTildeHat ηTilde)

/-- Defining formula for `Papers.arxiv_2408_16799.dkoEffectiveWtilde`. -/
lemma dkoEffectiveWtilde_def (qTildeHat vTildeHat lam ηTilde : ℝ) :
    dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde =
      (1 / qTildeHat) * Real.softThreshold lam (dkoKnockoffField vTildeHat ηTilde) := rfl

/-- Continuity of `dkoLocalField` composed with continuous maps in $(\xi, w_0, \eta)$. -/
@[continuity, fun_prop]
theorem continuous_dkoLocalField {X : Type*} [TopologicalSpace X] (mHat chiHat vHat : ℝ)
    {ξ w₀ η : X → ℝ} (hξ : Continuous ξ) (hw₀ : Continuous w₀) (hη : Continuous η) :
    Continuous (fun x ↦ dkoLocalField mHat chiHat vHat (ξ x) (w₀ x) (η x)) := by
  simp only [dkoLocalField_def]; fun_prop

/-- Continuity of `Papers.arxiv_2408_16799.dkoKnockoffField` in $\tilde{\eta}$. -/
@[continuity, fun_prop]
theorem continuous_dkoKnockoffField (vTildeHat : ℝ) :
    Continuous (dkoKnockoffField vTildeHat) := by
  rw [show dkoKnockoffField vTildeHat = _ from funext (dkoKnockoffField_def vTildeHat)]; fun_prop

/-- Continuity of `dkoEffectiveW` composed with continuous maps in $(\xi, w_0, \eta)$. -/
@[continuity, fun_prop]
theorem continuous_dkoEffectiveW {X : Type*} [TopologicalSpace X]
    (qHat mHat chiHat vHat lam : ℝ) {ξ w₀ η : X → ℝ}
    (hξ : Continuous ξ) (hw₀ : Continuous w₀) (hη : Continuous η) :
    Continuous (fun x ↦ dkoEffectiveW qHat mHat chiHat vHat lam (ξ x) (w₀ x) (η x)) := by
  simp only [dkoEffectiveW_def]; fun_prop

/-- Continuity of `Papers.arxiv_2408_16799.dkoEffectiveWtilde` in $\tilde{\eta}$. -/
@[continuity, fun_prop]
theorem continuous_dkoEffectiveWtilde (qTildeHat vTildeHat lam : ℝ) :
    Continuous (dkoEffectiveWtilde qTildeHat vTildeHat lam) := by
  rw [show dkoEffectiveWtilde qTildeHat vTildeHat lam = _ from
    funext (dkoEffectiveWtilde_def qTildeHat vTildeHat lam)]; fun_prop

/-- Negation symmetry of `Papers.arxiv_2408_16799.dkoKnockoffField` in $\tilde{\eta}$. -/
@[simp, grind =]
lemma dkoKnockoffField_neg (vTildeHat ηTilde : ℝ) :
    dkoKnockoffField vTildeHat (-ηTilde) = -dkoKnockoffField vTildeHat ηTilde := by
  simp [dkoKnockoffField_def]

/-- Oddness of `Papers.arxiv_2408_16799.dkoEffectiveWtilde` in $\tilde{\eta}$. -/
@[simp, grind =]
lemma dkoEffectiveWtilde_neg (qTildeHat vTildeHat lam ηTilde : ℝ) :
    dkoEffectiveWtilde qTildeHat vTildeHat lam (-ηTilde) =
      -dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde := by
  simp [dkoEffectiveWtilde_def]

/-- `Papers.arxiv_2408_16799.dkoEffectiveWtilde` is an odd function of $\tilde{\eta}$. -/
theorem odd_dkoEffectiveWtilde (qTildeHat vTildeHat lam : ℝ) :
    Function.Odd (dkoEffectiveWtilde qTildeHat vTildeHat lam) :=
  fun ηTilde ↦ dkoEffectiveWtilde_neg qTildeHat vTildeHat lam ηTilde

/-- At $\lambda = 0$, `dkoEffectiveW` equals $h_{\mathrm{dKO}} / \hat{Q}_{\mathrm{dKO}}$. -/
@[simp, grind =]
lemma dkoEffectiveW_zero_lam (qHat mHat chiHat vHat ξ w₀ η : ℝ) :
    dkoEffectiveW qHat mHat chiHat vHat 0 ξ w₀ η =
      (1 / qHat) * dkoLocalField mHat chiHat vHat ξ w₀ η := by
  simp [dkoEffectiveW_def]

/-- At $\lambda = 0$, `dkoEffectiveWtilde` equals
$\tilde{h}_{\mathrm{dKO}} / \hat{\tilde{Q}}_{\mathrm{dKO}}$. -/
@[simp, grind =]
lemma dkoEffectiveWtilde_zero_lam (qTildeHat vTildeHat ηTilde : ℝ) :
    dkoEffectiveWtilde qTildeHat vTildeHat 0 ηTilde =
      (1 / qTildeHat) * dkoKnockoffField vTildeHat ηTilde := by
  simp [dkoEffectiveWtilde_def]

private lemma quadratic_l1_le_forall_iff_eq_softThreshold {q lam : ℝ} (hq : 0 < q) (hlam : 0 ≤ lam)
    (h w : ℝ) :
    (∀ w' : ℝ,
        (q / 2) * w ^ 2 - h * w + lam * |w| ≤ (q / 2) * w' ^ 2 - h * w' + lam * |w'|) ↔
      w = (1 / q) * Real.softThreshold lam h := by
  have hid : ∀ u : ℝ, (1 / 2) * (h - q * u) ^ 2 + lam * |q * u| =
      q * ((q / 2) * u ^ 2 - h * u + lam * |u|) + (1 / 2) * h ^ 2 := fun u ↦ by
    rw [abs_mul, abs_of_pos hq]; ring
  have hiff :
      (∀ w' : ℝ,
          (q / 2) * w ^ 2 - h * w + lam * |w| ≤ (q / 2) * w' ^ 2 - h * w' + lam * |w'|) ↔
        (∀ θ' : ℝ,
          (1 / 2) * (h - q * w) ^ 2 + lam * |q * w| ≤ (1 / 2) * (h - θ') ^ 2 + lam * |θ'|) := by
    refine ⟨fun hmin θ' ↦ ?_, fun hmin w' ↦ ?_⟩
    · have hle := mul_le_mul_of_nonneg_left (hmin (θ' / q)) hq.le
      have h2 := hid (θ' / q); rw [mul_div_cancel₀ θ' hq.ne'] at h2; linarith [hid w]
    · have hle := hmin (q * w'); rw [hid w, hid w'] at hle
      exact le_of_mul_le_mul_left (by linarith) hq
  rw [hiff, Real.proximal_le_forall_iff_eq_softThreshold hlam h (q * w)]
  exact ⟨fun heq ↦ by simpa [hq.ne'] using congrArg ((1 / q) * ·) heq,
    fun heq ↦ by rw [heq, one_div, mul_inv_cancel_left₀ hq.ne']⟩

/-- Unique global optimality of `Papers.arxiv_2408_16799.dkoEffectiveW` for the scalar dKO
objective when $\hat{Q}_{\mathrm{dKO}} > 0$ and $\lambda \ge 0$. -/
theorem dkoEffectiveW_le_forall_iff {qHat lam : ℝ} (hq : 0 < qHat) (hlam : 0 ≤ lam)
    (mHat chiHat vHat ξ w₀ η w : ℝ) :
    (∀ w' : ℝ,
        (qHat / 2) * w ^ 2 - dkoLocalField mHat chiHat vHat ξ w₀ η * w + lam * |w| ≤
          (qHat / 2) * w' ^ 2 - dkoLocalField mHat chiHat vHat ξ w₀ η * w' + lam * |w'|) ↔
      w = dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η :=
  quadratic_l1_le_forall_iff_eq_softThreshold hq hlam _ w

/-- `Papers.arxiv_2408_16799.dkoEffectiveW` minimizes the scalar dKO objective on `Set.univ`
when $\hat{Q}_{\mathrm{dKO}} > 0$ and $\lambda \ge 0$. -/
theorem isMinOn_dkoEffectiveW {qHat lam : ℝ} (hq : 0 < qHat) (hlam : 0 ≤ lam)
    (mHat chiHat vHat ξ w₀ η : ℝ) :
    IsMinOn (fun w : ℝ ↦
        (qHat / 2) * w ^ 2 - dkoLocalField mHat chiHat vHat ξ w₀ η * w + lam * |w|)
      Set.univ (dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η) :=
  isMinOn_univ_iff.mpr ((dkoEffectiveW_le_forall_iff hq hlam mHat chiHat vHat ξ w₀ η _).mpr rfl)

/-- Unique global optimality of `Papers.arxiv_2408_16799.dkoEffectiveWtilde` for the scalar
knockoff objective when $\hat{\tilde{Q}}_{\mathrm{dKO}} > 0$ and $\lambda \ge 0$. -/
theorem dkoEffectiveWtilde_le_forall_iff {qTildeHat lam : ℝ} (hq : 0 < qTildeHat) (hlam : 0 ≤ lam)
    (vTildeHat ηTilde wtilde : ℝ) :
    (∀ w' : ℝ,
        (qTildeHat / 2) * wtilde ^ 2 - dkoKnockoffField vTildeHat ηTilde * wtilde +
            lam * |wtilde| ≤
          (qTildeHat / 2) * w' ^ 2 - dkoKnockoffField vTildeHat ηTilde * w' + lam * |w'|) ↔
      wtilde = dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde :=
  quadratic_l1_le_forall_iff_eq_softThreshold hq hlam _ wtilde

/-- `Papers.arxiv_2408_16799.dkoEffectiveWtilde` minimizes the scalar knockoff objective on
`Set.univ` when $\hat{\tilde{Q}}_{\mathrm{dKO}} > 0$ and $\lambda \ge 0$. -/
theorem isMinOn_dkoEffectiveWtilde {qTildeHat lam : ℝ} (hq : 0 < qTildeHat) (hlam : 0 ≤ lam)
    (vTildeHat ηTilde : ℝ) :
    IsMinOn (fun w : ℝ ↦
        (qTildeHat / 2) * w ^ 2 - dkoKnockoffField vTildeHat ηTilde * w + lam * |w|)
      Set.univ (dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde) :=
  isMinOn_univ_iff.mpr ((dkoEffectiveWtilde_le_forall_iff hq hlam vTildeHat ηTilde _).mpr rfl)

/-- Exact zero mean of the single-body effective knockoff coefficient under
$\tilde{\eta} \sim \mathcal{N}(0, 1)$, proving $\mathbb{E}[\hat{\tilde{w}}_{\mathrm{dKO}}] = 0$. -/
theorem integral_dkoEffectiveWtilde_eq_zero (qTildeHat vTildeHat lam : ℝ) :
    ∫ ηTilde : ℝ, dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde ∂(gaussianReal 0 1) = 0 := by
  let f := dkoEffectiveWtilde qTildeHat vTildeHat lam
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hself : ∫ x : ℝ, f x ∂(gaussianReal 0 1) = -(∫ x : ℝ, f x ∂(gaussianReal 0 1)) := by
    calc ∫ x : ℝ, f x ∂(gaussianReal 0 1)
        = ∫ x : ℝ, f x ∂((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rw [hmap]
      _ = ∫ x : ℝ, f (-x) ∂(gaussianReal 0 1) :=
          integral_map measurable_neg.aemeasurable
            (continuous_dkoEffectiveWtilde qTildeHat vTildeHat lam).aestronglyMeasurable
      _ = ∫ x : ℝ, -f x ∂(gaussianReal 0 1) := by simp only [f, dkoEffectiveWtilde_neg]
      _ = -(∫ x : ℝ, f x ∂(gaussianReal 0 1)) := integral_neg _
  linarith

/-- Because $\mathbb{E}[\hat{\tilde{w}}_{\mathrm{dKO}}] = 0$, the second moment of
`dkoEffectiveWtilde` equals its variance under $\mathcal{N}(0, 1)$. -/
theorem variance_dkoEffectiveWtilde_eq_integral_sq (qTildeHat vTildeHat lam : ℝ) :
    Var[dkoEffectiveWtilde qTildeHat vTildeHat lam; gaussianReal 0 1] =
      ∫ ηTilde : ℝ, dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde ^ 2
        ∂(gaussianReal 0 1) := by
  have hm : AEMeasurable (dkoEffectiveWtilde qTildeHat vTildeHat lam) (gaussianReal 0 1) :=
    (continuous_dkoEffectiveWtilde qTildeHat vTildeHat lam).measurable.aemeasurable
  rw [variance_eq_integral hm, integral_dkoEffectiveWtilde_eq_zero]; simp

end EffectiveEstimators

/-! ## Section 4.2 (continued): Null Marginal Equidistribution and Knockoff LCD Symmetry -/

section NullKnockoffSymmetry

/-- Under the standard planar Gaussian law $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, the
affine functional $(x, y) \mapsto c + a x + b y$ has law $\mathcal{N}(c, a^2 + b^2)$. -/
theorem map_gaussianReal_prod_const_add_linear (c a b : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ c + a * p.1 + b * p.2) =
      gaussianReal c (NNReal.mk (a ^ 2 + b ^ 2) (by positivity)) := by
  have hlin :
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
        ((gaussianReal 0 1).map (fun x ↦ a * x)) ∗ ((gaussianReal 0 1).map (fun y ↦ b * y)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have h0 :
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
        gaussianReal 0 (NNReal.mk (a ^ 2 + b ^ 2) (by positivity)) := by
    rw [hlin, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one, gaussianReal_conv_gaussianReal, zero_add]; congr 1
  have hcomp : (fun p : ℝ × ℝ ↦ c + a * p.1 + b * p.2) =
      (fun z : ℝ ↦ c + z) ∘ (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) := by ext p; simp [add_assoc]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h0, gaussianReal_map_const_add,
    zero_add]

/-- At $w_0 = 0$ with $\hat{\chi}_{\mathrm{dKO}} \ge 0$ and $\hat{v}_{\mathrm{dKO}} \ge 0$,
$h_{\mathrm{dKO}}(\xi, 0, \eta)$ under $\mathcal{N}(0, 1)^{\otimes 2}$ has law
$\mathcal{N}(0, \hat{\chi}_{\mathrm{dKO}} + \hat{v}_{\mathrm{dKO}})$. -/
theorem map_dkoLocalField_null (mHat : ℝ) {chiHat vHat : ℝ} (hchi : 0 ≤ chiHat)
    (hv : 0 ≤ vHat) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ dkoLocalField mHat chiHat vHat p.1 0 p.2) =
      gaussianReal 0 (NNReal.mk (chiHat + vHat) (add_nonneg hchi hv)) := by
  have hfun : (fun p : ℝ × ℝ ↦ dkoLocalField mHat chiHat vHat p.1 0 p.2) =
      fun p : ℝ × ℝ ↦ 0 + Real.sqrt chiHat * p.1 + Real.sqrt vHat * p.2 := by
    ext p; simp [dkoLocalField_def]
  rw [hfun, map_gaussianReal_prod_const_add_linear]; congr 1
  exact NNReal.eq (by simp [NNReal.coe_mk, Real.sq_sqrt hchi, Real.sq_sqrt hv])

/-- Under $\tilde{\eta} \sim \mathcal{N}(0, 1)$ with $\hat{\tilde{v}}_{\mathrm{dKO}} \ge 0$,
$\tilde{h}_{\mathrm{dKO}}(\tilde{\eta})$ has law
$\mathcal{N}(0, \hat{\tilde{v}}_{\mathrm{dKO}})$. -/
theorem map_dkoKnockoffField {vTildeHat : ℝ} (hvTilde : 0 ≤ vTildeHat) :
    (gaussianReal 0 1).map (dkoKnockoffField vTildeHat) =
      gaussianReal 0 (NNReal.mk vTildeHat hvTilde) := by
  have hfun : dkoKnockoffField vTildeHat = fun ηTilde : ℝ ↦ Real.sqrt vTildeHat * ηTilde :=
    funext (dkoKnockoffField_def vTildeHat)
  rw [hfun, gaussianReal_map_const_mul]; simp only [mul_zero, mul_one]; congr 1
  exact NNReal.eq (by simp [NNReal.coe_mk, Real.sq_sqrt hvTilde])

/-- Exact null marginal equidistribution from $\hat{\tilde{v}}_{\mathrm{dKO}} =
\hat{\chi}_{\mathrm{dKO}} + \hat{v}_{\mathrm{dKO}}$: $h_{\mathrm{dKO}}(\xi, 0, \eta)$ and
$\tilde{h}_{\mathrm{dKO}}(\tilde{\eta})$ have identical laws. -/
theorem map_dkoLocalField_null_eq_map_dkoKnockoffField (mHat : ℝ) {chiHat vHat vTildeHat : ℝ}
    (hchi : 0 ≤ chiHat) (hv : 0 ≤ vHat) (hvTilde : vTildeHat = chiHat + vHat) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ dkoLocalField mHat chiHat vHat p.1 0 p.2) =
      (gaussianReal 0 1).map (dkoKnockoffField vTildeHat) := by
  have hnn : 0 ≤ vTildeHat := hvTilde.symm ▸ add_nonneg hchi hv
  rw [map_dkoLocalField_null mHat hchi hv, map_dkoKnockoffField hnn]; congr 1
  exact NNReal.eq hvTilde.symm

private lemma measurable_dkoLCDPair (qHat qTildeHat mHat chiHat vHat vTildeHat lam : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦
      (|dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|,
       |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|)) :=
  Continuous.measurable (by fun_prop)

/-- Exact Barber–Candès null exchangeability: when $\hat{Q}_{\mathrm{dKO}} =
\hat{\tilde{Q}}_{\mathrm{dKO}}$ and $\hat{\tilde{v}}_{\mathrm{dKO}} = \hat{\chi}_{\mathrm{dKO}} +
\hat{v}_{\mathrm{dKO}}$ ($\hat{\chi}_{\mathrm{dKO}}, \hat{v}_{\mathrm{dKO}} \ge 0$),
$(|\hat{w}_{\mathrm{dKO}}(\xi, 0, \eta)|, |\hat{\tilde{w}}_{\mathrm{dKO}}(\tilde{\eta})|)$
is exchangeable under $\mathcal{N}(0, 1)^{\otimes 3}$. -/
theorem map_abs_dkoEffectiveW_pair_null_swap {qHat qTildeHat mHat chiHat vHat vTildeHat : ℝ}
    (hq_eq : qHat = qTildeHat) (hchi : 0 ≤ chiHat) (hv : 0 ≤ vHat)
    (hvTilde : vTildeHat = chiHat + vHat) (lam : ℝ) :
    ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).map
        (fun q : ℝ × ℝ × ℝ ↦
          (|dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|,
           |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|)) =
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).map
        (fun q : ℝ × ℝ × ℝ ↦
          (|dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|,
           |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|)) := by
  subst hq_eq
  let μ := gaussianReal 0 1
  let φ : ℝ → ℝ := fun x ↦ |(1 / qHat) * Real.softThreshold lam x|
  let h₁ : ℝ × ℝ → ℝ := fun p ↦ dkoLocalField mHat chiHat vHat p.1 0 p.2
  let h₂ : ℝ → ℝ := dkoKnockoffField vTildeHat
  let pairL : (ℝ × ℝ) × ℝ → ℝ × ℝ := Prod.map h₁ h₂
  have hmφ : Measurable φ := Continuous.measurable (by unfold φ; fun_prop)
  have hmh₁ : Measurable h₁ := Continuous.measurable (by unfold h₁; fun_prop)
  have hmh₂ : Measurable h₂ := (continuous_dkoKnockoffField vTildeHat).measurable
  have hswapL : ((μ.prod μ).prod μ).map (Prod.swap ∘ pairL) = ((μ.prod μ).prod μ).map pairL := by
    rw [← Measure.map_map measurable_swap (hmh₁.prodMap hmh₂),
      ← Measure.map_prod_map (μ.prod μ) μ hmh₁ hmh₂,
      map_dkoLocalField_null_eq_map_dkoKnockoffField mHat hchi hv hvTilde, Measure.prod_swap]
  have hm₁ := measurable_dkoLCDPair qHat qHat mHat chiHat vHat vTildeHat lam
  have hm₂ : Measurable (fun q : ℝ × ℝ × ℝ ↦
      (|dkoEffectiveWtilde qHat vTildeHat lam q.2.2|,
       |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|)) := measurable_swap.comp hm₁
  have hcomp₁ : (fun q : ℝ × ℝ × ℝ ↦
      (|dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|,
       |dkoEffectiveWtilde qHat vTildeHat lam q.2.2|)) ∘
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) = Prod.map φ φ ∘ pairL := by
    ext ⟨⟨ξ, η⟩, ηTilde⟩ <;> rfl
  have hcomp₂ : (fun q : ℝ × ℝ × ℝ ↦
      (|dkoEffectiveWtilde qHat vTildeHat lam q.2.2|,
       |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|)) ∘
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) =
      Prod.map φ φ ∘ (Prod.swap ∘ pairL) := by
    ext ⟨⟨ξ, η⟩, ηTilde⟩ <;> rfl
  have hassoc : ((μ.prod μ).prod μ).map MeasurableEquiv.prodAssoc = μ.prod (μ.prod μ) :=
    Measure.prodAssoc_prod
  calc (μ.prod (μ.prod μ)).map _
      = ((μ.prod μ).prod μ).map (_ ∘ MeasurableEquiv.prodAssoc) := by
        rw [← hassoc, Measure.map_map hm₁ MeasurableEquiv.prodAssoc.measurable]
    _ = (((μ.prod μ).prod μ).map pairL).map (Prod.map φ φ) := by
        rw [hcomp₁, Measure.map_map (hmφ.prodMap hmφ) (hmh₁.prodMap hmh₂)]
    _ = (((μ.prod μ).prod μ).map (Prod.swap ∘ pairL)).map (Prod.map φ φ) := by rw [hswapL]
    _ = ((μ.prod μ).prod μ).map (_ ∘ MeasurableEquiv.prodAssoc) := by
        rw [Measure.map_map (hmφ.prodMap hmφ) (measurable_swap.comp (hmh₁.prodMap hmh₂)), ← hcomp₂]
    _ = (μ.prod (μ.prod μ)).map _ := by
        rw [← hassoc, Measure.map_map hm₂ MeasurableEquiv.prodAssoc.measurable]

/-- Symmetry of the null LCD statistic $Z_0 = |\hat{w}_{\mathrm{dKO}}(\xi, 0, \eta)| -
|\hat{\tilde{w}}_{\mathrm{dKO}}(\tilde{\eta})|$ about $0$:
$\mathbb{P}(Z_0 > z) = \mathbb{P}(Z_0 < -z)$ for every $z \in \mathbb{R}$. -/
theorem measureReal_dkoNullLCD_gt_eq_lt_neg {qHat qTildeHat mHat chiHat vHat vTildeHat : ℝ}
    (hq_eq : qHat = qTildeHat) (hchi : 0 ≤ chiHat) (hv : 0 ≤ vHat)
    (hvTilde : vTildeHat = chiHat + vHat) (lam z : ℝ) :
    ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).real
        {q : ℝ × ℝ × ℝ | z <
          |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
            |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|} =
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).real
        {q : ℝ × ℝ × ℝ |
          |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
            |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2| < -z} := by
  let pair₁ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦
    (|dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|,
     |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|)
  let pair₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦
    (|dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|,
     |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1|)
  let diffSet : Set (ℝ × ℝ) := {p : ℝ × ℝ | z < p.1 - p.2}
  have hm₁ := measurable_dkoLCDPair qHat qTildeHat mHat chiHat vHat vTildeHat lam
  have hm₂ : Measurable pair₂ := measurable_swap.comp hm₁
  have hdiff : MeasurableSet diffSet := measurableSet_lt measurable_const (by fun_prop)
  have h1 : pair₁ ⁻¹' diffSet = {q : ℝ × ℝ × ℝ | z <
      |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
        |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|} := rfl
  have h2 : pair₂ ⁻¹' diffSet = {q : ℝ × ℝ × ℝ |
      |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
        |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2| < -z} := by
    ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq, diffSet, pair₂]
    constructor <;> intro h <;> linarith
  rw [← h1, ← h2, ← map_measureReal_apply hm₁ hdiff, ← map_measureReal_apply hm₂ hdiff,
    map_abs_dkoEffectiveW_pair_null_swap hq_eq hchi hv hvTilde lam]

/-- Null LCD tail bound: $\mathbb{P}(Z_0 > z) \le 1 / 2$ for every $z \ge 0$ when
$\hat{Q}_{\mathrm{dKO}} = \hat{\tilde{Q}}_{\mathrm{dKO}}$ and $\hat{\tilde{v}}_{\mathrm{dKO}} =
\hat{\chi}_{\mathrm{dKO}} + \hat{v}_{\mathrm{dKO}}$ ($\hat{\chi}_{\mathrm{dKO}},
\hat{v}_{\mathrm{dKO}} \ge 0$). -/
theorem measureReal_dkoNullLCD_gt_le_half {qHat qTildeHat mHat chiHat vHat vTildeHat : ℝ}
    (hq_eq : qHat = qTildeHat) (hchi : 0 ≤ chiHat) (hv : 0 ≤ vHat)
    (hvTilde : vTildeHat = chiHat + vHat) (lam : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).real
        {q : ℝ × ℝ × ℝ | z <
          |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
            |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|} ≤ 1 / 2 := by
  let μ₃ := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
  let S₁ : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ | z <
    |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
      |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|}
  let S₂ : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ |
    |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
      |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2| < -z}
  have hm := measurable_dkoLCDPair qHat qTildeHat mHat chiHat vHat vTildeHat lam
  have hm₂ : MeasurableSet S₂ := measurableSet_lt (hm.fst.sub hm.snd) measurable_const
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq, S₁, S₂] at h1 h2; linarith
  have hunion : μ₃.real S₁ + μ₃.real S₂ = μ₃.real (S₁ ∪ S₂) :=
    (measureReal_union hdisj hm₂).symm
  have hle1 : μ₃.real (S₁ ∪ S₂) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  have heq : μ₃.real S₁ = μ₃.real S₂ :=
    measureReal_dkoNullLCD_gt_eq_lt_neg hq_eq hchi hv hvTilde lam z
  linarith

end NullKnockoffSymmetry

/-! ## Sections 4.2 & 5: dKO Selection Probability, TPR, FDR, and Vanilla KO -/

section SelectionProbAndRates

/-- Asymptotic dKO selection probability
$\Pi_{\mathrm{dKO}}(\xi, w_0) = \mathbb{E}_{\eta, \tilde{\eta}}\bigl[
\mathbf{1}(|\hat{w}_{\mathrm{dKO}}(\xi, w_0, \eta)| -
|\hat{\tilde{w}}_{\mathrm{dKO}}(\tilde{\eta})| > Z_{\mathrm{th}})\bigr]$. -/
noncomputable def dkoSelectionProb
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (if Zth < |dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ p.1| -
        |dkoEffectiveWtilde qTildeHat vTildeHat lam p.2| then (1 : ℝ) else 0)
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Defining formula for `Papers.arxiv_2408_16799.dkoSelectionProb`. -/
lemma dkoSelectionProb_def (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) :
    dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ =
      ∫ p : ℝ × ℝ,
        (if Zth < |dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ p.1| -
            |dkoEffectiveWtilde qTildeHat vTildeHat lam p.2| then (1 : ℝ) else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-- Joint strong measurability of `Papers.arxiv_2408_16799.dkoSelectionProb` in $(\xi, w_0)$. -/
theorem stronglyMeasurable_dkoSelectionProb
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦
      dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      if Zth < |dkoEffectiveW qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2.1| -
          |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (Continuous.measurable (by fun_prop)))
      measurable_const measurable_const
  exact hm.stronglyMeasurable.integral_prod_right

/-- Identification of `Papers.arxiv_2408_16799.dkoSelectionProb` with
`Papers.arxiv_2408_16799.selectionProb`. -/
theorem dkoSelectionProb_eq_selectionProb
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) :
    dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ =
      selectionProb ((gaussianReal 0 1).prod (gaussianReal 0 1)) fun p : ℝ × ℝ ↦
        Zth < |dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ p.1| -
          |dkoEffectiveWtilde qTildeHat vTildeHat lam p.2| := by
  rw [dkoSelectionProb_def, selectionProb_def]

/-- Measure representation of `Papers.arxiv_2408_16799.dkoSelectionProb`. -/
theorem dkoSelectionProb_eq_measureReal
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) :
    dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | Zth < |dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ p.1| -
          |dkoEffectiveWtilde qTildeHat vTildeHat lam p.2|} := by
  rw [dkoSelectionProb_eq_selectionProb, selectionProb_eq_measureReal]
  exact measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))

/-- `Papers.arxiv_2408_16799.dkoSelectionProb` is nonnegative. -/
theorem dkoSelectionProb_nonneg (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) :
    0 ≤ dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ := by
  rw [dkoSelectionProb_eq_selectionProb]; exact selectionProb_nonneg _ _

/-- `Papers.arxiv_2408_16799.dkoSelectionProb` is at most $1$. -/
theorem dkoSelectionProb_le_one (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) :
    dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ ≤ 1 := by
  rw [dkoSelectionProb_eq_selectionProb]; exact selectionProb_le_one _ _

/-- `Papers.arxiv_2408_16799.dkoSelectionProb` takes values in $[0, 1]$. -/
theorem dkoSelectionProb_mem_Icc (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ : ℝ) :
    dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀ ∈ Set.Icc 0 1 :=
  ⟨dkoSelectionProb_nonneg _ _ _ _ _ _ _ _ _ _, dkoSelectionProb_le_one _ _ _ _ _ _ _ _ _ _⟩

/-- Raising $Z_{\mathrm{th}}$ cannot increase `Papers.arxiv_2408_16799.dkoSelectionProb`. -/
theorem dkoSelectionProb_anti_Zth (qHat qTildeHat mHat chiHat vHat vTildeHat lam ξ w₀ : ℝ)
    {Zth₁ Zth₂ : ℝ} (hZ : Zth₁ ≤ Zth₂) :
    dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂ ξ w₀ ≤
      dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁ ξ w₀ := by
  rw [dkoSelectionProb_eq_measureReal, dkoSelectionProb_eq_measureReal]
  exact measureReal_mono fun _ hp ↦ lt_of_le_of_lt hZ hp

private lemma sm_dkoSel0 (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    StronglyMeasurable (fun ξ : ℝ ↦
      dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0) := by
  have hm : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
      if Zth < |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
          |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (Continuous.measurable (by fun_prop)))
      measurable_const measurable_const
  exact hm.stronglyMeasurable.integral_prod_right

private lemma sm_dkoInd (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦
      if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
        then (1 : ℝ) else 0) :=
  (Measurable.ite (measurableSet_lt measurable_const
    (stronglyMeasurable_dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam
      Zth).measurable)
    measurable_const measurable_const).stronglyMeasurable

private lemma sm_dkoInd0 (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    StronglyMeasurable (fun ξ : ℝ ↦
      if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
        then (1 : ℝ) else 0) :=
  (Measurable.ite (measurableSet_lt measurable_const
    (sm_dkoSel0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth).measurable)
    measurable_const measurable_const).stronglyMeasurable

private lemma int_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : StronglyMeasurable f) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (h0 ω)]; exact h1 ω)

private lemma int_dkoSel {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2) μ :=
  int_unit (stronglyMeasurable_dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)
    (fun p ↦ dkoSelectionProb_nonneg qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2)
    (fun p ↦ dkoSelectionProb_le_one qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2)

private lemma int_dkoSel0 (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    Integrable (fun ξ : ℝ ↦
      dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0)
      (gaussianReal 0 1) :=
  int_unit (sm_dkoSel0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)
    (fun ξ ↦ dkoSelectionProb_nonneg qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0)
    (fun ξ ↦ dkoSelectionProb_le_one qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0)

private lemma int_dkoInd (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
        then (1 : ℝ) else 0) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  int_unit (sm_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)

private lemma int_dkoInd0 (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    Integrable (fun ξ : ℝ ↦
      if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
        then (1 : ℝ) else 0) (gaussianReal 0 1) :=
  int_unit (sm_dkoInd0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)

/-- Asymptotic dKO true positive rate
$\mathrm{TPR}_{\mathrm{dKO}} = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1),\, w_0 \sim \phi_+}[
\mathbf{1}(\Pi_{\mathrm{dKO}}(\xi, w_0) > \Pi_{\mathrm{th}})]$. -/
noncomputable def dkoTPR (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    (if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
      then (1 : ℝ) else 0) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Defining formula for `Papers.arxiv_2408_16799.dkoTPR`. -/
lemma dkoTPR_def (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh =
      ∫ p : ℝ × ℝ, (if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth
        p.1 p.2 then (1 : ℝ) else 0) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-- Asymptotic dKO false positive rate
$\mathrm{FPR}_{\mathrm{dKO}} = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}[
\mathbf{1}(\Pi_{\mathrm{dKO}}(\xi, 0) > \Pi_{\mathrm{th}})]$. -/
noncomputable def dkoFPR (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) : ℝ :=
  ∫ ξ : ℝ, (if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
    then (1 : ℝ) else 0) ∂(gaussianReal 0 1)

/-- Defining formula for `Papers.arxiv_2408_16799.dkoFPR`. -/
lemma dkoFPR_def (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh =
      ∫ ξ : ℝ, (if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
        then (1 : ℝ) else 0) ∂(gaussianReal 0 1) := rfl

/-- Asymptotic dKO false discovery rate $\mathrm{FDR}_{\mathrm{dKO}}$. -/
noncomputable def dkoFDR (ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) : ℝ :=
  ((1 - ρ) * dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh) /
    ∫ p : ℝ × ℝ, (if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth
      p.1 p.2 then (1 : ℝ) else 0) ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))

/-- Defining formula for `Papers.arxiv_2408_16799.dkoFDR`. -/
lemma dkoFDR_def (ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoFDR ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh =
      ((1 - ρ) * dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh) /
        ∫ p : ℝ × ℝ, (if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth
          p.1 p.2 then (1 : ℝ) else 0) ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := rfl

/-- Asymptotic vanilla knockoff true positive rate
$\mathrm{TPR}_{\mathrm{KO}} = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1),\, w_0 \sim \phi_+}[
\Pi_{\mathrm{dKO}}(\xi, w_0)]$. -/
noncomputable def vanillaKOTPR (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Defining formula for `Papers.arxiv_2408_16799.vanillaKOTPR`. -/
lemma vanillaKOTPR_def (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth =
      ∫ p : ℝ × ℝ, dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

/-- Asymptotic vanilla knockoff false positive rate
$\mathrm{FPR}_{\mathrm{KO}} = \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}[
\Pi_{\mathrm{dKO}}(\xi, 0)]$. -/
noncomputable def vanillaKOFPR (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) : ℝ :=
  ∫ ξ : ℝ, dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
    ∂(gaussianReal 0 1)

/-- Defining formula for `Papers.arxiv_2408_16799.vanillaKOFPR`. -/
lemma vanillaKOFPR_def (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth =
      ∫ ξ : ℝ, dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
        ∂(gaussianReal 0 1) := rfl

/-- Asymptotic vanilla knockoff false discovery rate $\mathrm{FDR}_{\mathrm{KO}}$. -/
noncomputable def vanillaKOFDR (ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) : ℝ :=
  ((1 - ρ) * vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth) /
    ∫ p : ℝ × ℝ, dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
      ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))

/-- Defining formula for `Papers.arxiv_2408_16799.vanillaKOFDR`. -/
lemma vanillaKOFDR_def (ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOFDR ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth =
      ((1 - ρ) * vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth) /
        ∫ p : ℝ × ℝ, dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
          ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := rfl

private lemma integral_prod_gaussBernoulli {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (f : ℝ → ℝ → ℝ)
    (hf_sm : StronglyMeasurable (Function.uncurry f)) (hf0 : ∀ x y, 0 ≤ f x y)
    (hf1 : ∀ x y, f x y ≤ 1) :
    ∫ p : ℝ × ℝ, f p.1 p.2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) =
      ρ * (∫ p : ℝ × ℝ, f p.1 p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) +
        (1 - ρ) * ∫ ξ : ℝ, f ξ 0 ∂(gaussianReal 0 1) := by
  have hprob := isProbabilityMeasure_gaussBernoulliMeasure hρ
  have hint_gb : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    int_unit hf_sm (fun p ↦ hf0 p.1 p.2) (fun p ↦ hf1 p.1 p.2)
  have hint_g : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    int_unit hf_sm (fun p ↦ hf0 p.1 p.2) (fun p ↦ hf1 p.1 p.2)
  have hint_x : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f x y) (gaussianReal 0 1) := fun x ↦
    int_unit (hf_sm.comp_measurable (measurable_const.prodMk measurable_id)) (hf0 x) (hf1 x)
  have hmeas0 : Measurable (fun ξ : ℝ ↦ (ξ, (0 : ℝ))) := measurable_id.prodMk measurable_const
  have hint_0 : Integrable (fun ξ : ℝ ↦ f ξ 0) (gaussianReal 0 1) :=
    int_unit (hf_sm.comp_measurable hmeas0) (fun ξ ↦ hf0 ξ 0) (fun ξ ↦ hf1 ξ 0)
  rw [integral_prod _ hint_gb, integral_prod _ hint_g]
  simp_rw [fun ξ ↦ integral_gaussBernoulliMeasure hρ (hint_x ξ)]
  rw [integral_add (hint_g.integral_prod_left.const_mul ρ) (hint_0.const_mul (1 - ρ)),
    integral_const_mul, integral_const_mul]

/-- Exact Gauss–Bernoulli mixture denominator decomposition for
`Papers.arxiv_2408_16799.dkoFDR` when $\rho \in [0, 1]$. -/
theorem dkoFDR_eq_mixture {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoFDR ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh =
      ((1 - ρ) * dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh) /
        (ρ * dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh +
          (1 - ρ) * dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh) := by
  rw [dkoFDR_def, dkoTPR_def, dkoFPR_def]; congr 1
  exact integral_prod_gaussBernoulli hρ
    (fun ξ w₀ ↦ if piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀
      then (1 : ℝ) else 0)
    (sm_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh)
    (fun _ _ ↦ by split_ifs <;> norm_num) (fun _ _ ↦ by split_ifs <;> norm_num)

/-- Exact Gauss–Bernoulli mixture denominator decomposition for
`Papers.arxiv_2408_16799.vanillaKOFDR` when $\rho \in [0, 1]$. -/
theorem vanillaKOFDR_eq_mixture {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOFDR ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth =
      ((1 - ρ) * vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth) /
        (ρ * vanillaKOTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth +
          (1 - ρ) * vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth) := by
  rw [vanillaKOFDR_def, vanillaKOTPR_def, vanillaKOFPR_def]; congr 1
  exact integral_prod_gaussBernoulli hρ
    (fun ξ w₀ ↦ dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ w₀)
    (stronglyMeasurable_dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)
    (dkoSelectionProb_nonneg qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)
    (dkoSelectionProb_le_one qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)

private lemma integral_mem_Icc_of_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf1 : ∀ ω, f ω ≤ 1) : (∫ ω, f ω ∂μ) ∈ Set.Icc 0 1 :=
  ⟨integral_nonneg hf0, (integral_mono hf (integrable_const 1) hf1).trans_eq (by simp)⟩

private lemma mixture_div_mem_Icc {ρ a b : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : ((1 - ρ) * b) / (ρ * a + (1 - ρ) * b) ∈ Set.Icc 0 1 := by
  have h1 : 0 ≤ (1 - ρ) * b := mul_nonneg (sub_nonneg.mpr hρ.2) hb.1
  have h2 : 0 ≤ ρ * a := mul_nonneg hρ.1 ha.1
  exact ⟨div_nonneg h1 (add_nonneg h2 h1), div_le_one_of_le₀ (le_add_of_nonneg_left h2)
    (add_nonneg h2 h1)⟩

/-- `Papers.arxiv_2408_16799.dkoTPR` lies in $[0, 1]$. -/
theorem dkoTPR_mem_Icc (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ∈ Set.Icc 0 1 :=
  integral_mem_Icc_of_unit (int_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)

/-- `Papers.arxiv_2408_16799.dkoFPR` lies in $[0, 1]$. -/
theorem dkoFPR_mem_Icc (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ∈ Set.Icc 0 1 :=
  integral_mem_Icc_of_unit (int_dkoInd0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)

/-- `Papers.arxiv_2408_16799.dkoFDR` lies in $[0, 1]$ for $\rho \in [0, 1]$. -/
theorem dkoFDR_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    dkoFDR ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ∈ Set.Icc 0 1 :=
  dkoFDR_eq_mixture hρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ▸
    mixture_div_mem_Icc hρ (dkoTPR_mem_Icc _ _ _ _ _ _ _ _ _) (dkoFPR_mem_Icc _ _ _ _ _ _ _ _ _)

/-- `Papers.arxiv_2408_16799.vanillaKOTPR` lies in $[0, 1]$. -/
theorem vanillaKOTPR_mem_Icc (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ∈ Set.Icc 0 1 :=
  integral_mem_Icc_of_unit (int_dkoSel qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)
    (fun p ↦ dkoSelectionProb_nonneg qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2)
    (fun p ↦ dkoSelectionProb_le_one qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2)

/-- `Papers.arxiv_2408_16799.vanillaKOFPR` lies in $[0, 1]$. -/
theorem vanillaKOFPR_mem_Icc (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ∈ Set.Icc 0 1 :=
  integral_mem_Icc_of_unit (int_dkoSel0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth)
    (fun ξ ↦ dkoSelectionProb_nonneg qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0)
    (fun ξ ↦ dkoSelectionProb_le_one qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0)

/-- `Papers.arxiv_2408_16799.vanillaKOFDR` lies in $[0, 1]$ for $\rho \in [0, 1]$. -/
theorem vanillaKOFDR_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOFDR ρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ∈ Set.Icc 0 1 :=
  vanillaKOFDR_eq_mixture hρ qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ▸
    mixture_div_mem_Icc hρ (vanillaKOTPR_mem_Icc _ _ _ _ _ _ _ _)
      (vanillaKOFPR_mem_Icc _ _ _ _ _ _ _ _)

/-- `Papers.arxiv_2408_16799.dkoTPR` is antitone in $\Pi_{\mathrm{th}}$. -/
theorem dkoTPR_anti_piTh (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ)
    {piTh₁ piTh₂ : ℝ} (h : piTh₁ ≤ piTh₂) :
    dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh₂ ≤
      dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh₁ := by
  refine integral_mono (int_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh₂)
    (int_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh₁) fun p ↦ ?_
  by_cases h2 : piTh₂ < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
  · simp [h2, lt_of_le_of_lt h h2]
  · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num

/-- `Papers.arxiv_2408_16799.dkoTPR` is antitone in $Z_{\mathrm{th}}$. -/
theorem dkoTPR_anti_Zth (qHat qTildeHat mHat chiHat vHat vTildeHat lam piTh : ℝ)
    {Zth₁ Zth₂ : ℝ} (hZ : Zth₁ ≤ Zth₂) :
    dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂ piTh ≤
      dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁ piTh := by
  refine integral_mono (int_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂ piTh)
    (int_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁ piTh) fun p ↦ ?_
  by_cases h2 : piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂ p.1 p.2
  · simp [h2, lt_of_lt_of_le h2 (dkoSelectionProb_anti_Zth _ _ _ _ _ _ _ _ _ hZ)]
  · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num

/-- `Papers.arxiv_2408_16799.vanillaKOTPR` is antitone in $Z_{\mathrm{th}}$. -/
theorem vanillaKOTPR_anti_Zth (qHat qTildeHat mHat chiHat vHat vTildeHat lam : ℝ)
    {Zth₁ Zth₂ : ℝ} (hZ : Zth₁ ≤ Zth₂) :
    vanillaKOTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂ ≤
      vanillaKOTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁ :=
  integral_mono (int_dkoSel qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂)
    (int_dkoSel qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁)
    fun _ ↦ dkoSelectionProb_anti_Zth _ _ _ _ _ _ _ _ _ hZ

/-- `Papers.arxiv_2408_16799.vanillaKOFPR` is antitone in $Z_{\mathrm{th}}$. -/
theorem vanillaKOFPR_anti_Zth (qHat qTildeHat mHat chiHat vHat vTildeHat lam : ℝ)
    {Zth₁ Zth₂ : ℝ} (hZ : Zth₁ ≤ Zth₂) :
    vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂ ≤
      vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁ :=
  integral_mono (int_dkoSel0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₂)
    (int_dkoSel0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth₁)
    fun _ ↦ dkoSelectionProb_anti_Zth _ _ _ _ _ _ _ _ _ hZ

/-- Markov's inequality $\Pi_{\mathrm{th}} \cdot \mathrm{TPR}_{\mathrm{dKO}} \le
\mathrm{TPR}_{\mathrm{KO}}$. -/
theorem mul_dkoTPR_le_vanillaKOTPR (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    piTh * dkoTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ≤
      vanillaKOTPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth := by
  rw [dkoTPR_def, vanillaKOTPR_def, ← integral_const_mul]
  refine integral_mono ((int_dkoInd qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth
    piTh).const_mul piTh) (int_dkoSel qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth) fun p ↦ ?_
  by_cases hp : piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth p.1 p.2
  · simp only [hp, ↓reduceIte, mul_one]; exact hp.le
  · simp only [hp, ↓reduceIte, mul_zero]; exact dkoSelectionProb_nonneg _ _ _ _ _ _ _ _ p.1 p.2

/-- Markov's inequality $\Pi_{\mathrm{th}} \cdot \mathrm{FPR}_{\mathrm{dKO}} \le
\mathrm{FPR}_{\mathrm{KO}}$. -/
theorem mul_dkoFPR_le_vanillaKOFPR (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh : ℝ) :
    piTh * dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ≤
      vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth := by
  rw [dkoFPR_def, vanillaKOFPR_def, ← integral_const_mul]
  refine integral_mono
    ((int_dkoInd0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh).const_mul piTh)
    (int_dkoSel0 qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth) fun ξ ↦ ?_
  by_cases hξ : piTh < dkoSelectionProb qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ξ 0
  · simp only [hξ, ↓reduceIte, mul_one]; exact hξ.le
  · simp only [hξ, ↓reduceIte, mul_zero]; exact dkoSelectionProb_nonneg _ _ _ _ _ _ _ _ ξ 0

/-- Identification of `Papers.arxiv_2408_16799.vanillaKOFPR` with the probability of
$\{Z_0 > Z_{\mathrm{th}}\}$ under $\mathcal{N}(0, 1)^{\otimes 3}$. -/
theorem vanillaKOFPR_eq_measureReal (qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth : ℝ) :
    vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth =
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).real
        {q : ℝ × ℝ × ℝ | Zth < |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
          |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|} := by
  let S : Set (ℝ × ℝ × ℝ) := {q : ℝ × ℝ × ℝ | Zth <
    |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
      |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|}
  have hm := measurable_dkoLCDPair qHat qTildeHat mHat chiHat vHat vTildeHat lam
  have hmS : MeasurableSet S := measurableSet_lt measurable_const (hm.fst.sub hm.snd)
  have hind : (fun q : ℝ × ℝ × ℝ ↦
      if Zth < |dkoEffectiveW qHat mHat chiHat vHat lam q.1 0 q.2.1| -
          |dkoEffectiveWtilde qTildeHat vTildeHat lam q.2.2|
        then (1 : ℝ) else 0) = S.indicator (1 : ℝ × ℝ × ℝ → ℝ) := by
    ext q; simp only [Set.indicator_apply, Pi.one_apply, S, Set.mem_ofPred_eq]
  have hint : Integrable (S.indicator (1 : ℝ × ℝ × ℝ → ℝ))
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
    int_unit (measurable_const.indicator hmS).stronglyMeasurable
      (fun q ↦ by by_cases hq : q ∈ S <;> simp [hq])
      (fun q ↦ by by_cases hq : q ∈ S <;> simp [hq])
  rw [vanillaKOFPR_def]; simp_rw [dkoSelectionProb_def]
  rw [← integral_indicator_one hmS, ← hind, integral_prod _ (hind ▸ hint)]

/-- Null vanilla KO FPR bound: $\mathrm{FPR}_{\mathrm{KO}} \le 1 / 2$ for every
$Z_{\mathrm{th}} \ge 0$ when $\hat{Q}_{\mathrm{dKO}} = \hat{\tilde{Q}}_{\mathrm{dKO}}$ and
$\hat{\tilde{v}}_{\mathrm{dKO}} = \hat{\chi}_{\mathrm{dKO}} + \hat{v}_{\mathrm{dKO}}$
($\hat{\chi}_{\mathrm{dKO}}, \hat{v}_{\mathrm{dKO}} \ge 0$). -/
theorem vanillaKOFPR_le_half {qHat qTildeHat mHat chiHat vHat vTildeHat : ℝ}
    (hq_eq : qHat = qTildeHat) (hchi : 0 ≤ chiHat) (hv : 0 ≤ vHat)
    (hvTilde : vTildeHat = chiHat + vHat) (lam : ℝ) {Zth : ℝ} (hZ : 0 ≤ Zth) :
    vanillaKOFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ≤ 1 / 2 :=
  vanillaKOFPR_eq_measureReal qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth ▸
    measureReal_dkoNullLCD_gt_le_half hq_eq hchi hv hvTilde lam hZ

/-- Null dKO FPR Markov bound: $\Pi_{\mathrm{th}} \cdot \mathrm{FPR}_{\mathrm{dKO}} \le 1 / 2$
under the same knockoff symmetry hypotheses for every $Z_{\mathrm{th}} \ge 0$. -/
theorem mul_dkoFPR_le_half {qHat qTildeHat mHat chiHat vHat vTildeHat : ℝ}
    (hq_eq : qHat = qTildeHat) (hchi : 0 ≤ chiHat) (hv : 0 ≤ vHat)
    (hvTilde : vTildeHat = chiHat + vHat) (lam : ℝ) {Zth : ℝ} (hZ : 0 ≤ Zth) (piTh : ℝ) :
    piTh * dkoFPR qHat qTildeHat mHat chiHat vHat vTildeHat lam Zth piTh ≤ 1 / 2 :=
  (mul_dkoFPR_le_vanillaKOFPR _ _ _ _ _ _ _ _ _).trans
    (vanillaKOFPR_le_half hq_eq hchi hv hvTilde lam hZ)

end SelectionProbAndRates

end Papers.arxiv_2408_16799

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2408_16799.SingleBodyDKO

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Mean-Field Self-Consistent Equations for Derandomized Knockoffs (Section 4.2)

Formalization of the derandomized knockoff (dKO) mean-field self-consistent equations in
Section 4.2 (`main.tex`, `arXiv:2408.16799v1`, lines 655–690)
of Takashi Takahashi, *Replica Analysis for Ensemble Techniques in Variable Selection*, including
structural identities, a closed-form unregularized (`λ = 0`) solution witnessing joint
non-vacuity, and the underdetermination counterexample for Eq. (657).

## Main declarations

- **Self-consistent equations & structural theorems**: `SatisfiesDKOSelfConsistentEqsSource`,
  `SatisfiesDKOSelfConsistentEqs`, `SatisfiesDKOSelfConsistentEqs.toSource`,
  `qHat_eq_of_satisfiesDKO`, `chi_nonneg_of_satisfiesDKO`, `qHat_le_alpha_of_satisfiesDKO`,
  `mse_nonneg_of_satisfiesDKO`, `nonneg_and_pos_of_satisfiesDKO`,
  `qHat_mul_chi_eq_measureReal_of_satisfiesDKO`,
  `qTildeHat_mul_chiTilde_eq_two_mul_gaussianQ_of_satisfiesDKO`.
- **Closed-form unregularized solution & Erratum 3 witness**:
  `exists_satisfiesDKOSelfConsistentEqs_lam_zero`, `erratum_dko_mHat_underdetermined`.

## Source correspondence

`main.tex` (`arXiv:2408.16799v1`, Section 4.2, lines 655–690):
- Eqs. `\eqref{eq: self-consistent ko qhat}`–`\eqref{eq: self-consistent ko chik}`
  (lines 657–690): `SatisfiesDKOSelfConsistentEqs`, `SatisfiesDKOSelfConsistentEqsSource`,
  `qHat_eq_of_satisfiesDKO`, `chi_nonneg_of_satisfiesDKO`, `qHat_le_alpha_of_satisfiesDKO`,
  `mse_nonneg_of_satisfiesDKO`, `nonneg_and_pos_of_satisfiesDKO`,
  `qHat_mul_chi_eq_measureReal_of_satisfiesDKO`,
  `qTildeHat_mul_chiTilde_eq_two_mul_gaussianQ_of_satisfiesDKO`,
  `exists_satisfiesDKOSelfConsistentEqs_lam_zero`, `erratum_dko_mHat_underdetermined`.

## Formalization Notes

- **Section 4.2 (`main.tex`, line 657, `arXiv:2408.16799v1`)**: Eq. (657) writes
  `\hat{Q}_{\mathrm{dKO}} = \hat{\tilde{Q}}_{\mathrm{dKO}} = \alpha / (1 + \chi_{\mathrm{dKO}}
  + \tilde{\chi}_{\mathrm{dKO}})`, omitting `\hat{m}_{\mathrm{dKO}}` even though line 655 states
  that Eqs. (657)–(690) determine `\hat{m}_{\mathrm{dKO}}`. Without `\hat{m}_{\mathrm{dKO}} =
  \alpha / (1 + \chi_{\mathrm{dKO}} + \tilde{\chi}_{\mathrm{dKO}})`,
  `SatisfiesDKOSelfConsistentEqsSource` leaves `\hat{m}_{\mathrm{dKO}}` underdetermined
  (`erratum_dko_mHat_underdetermined`). Adding `\hat{m}_{\mathrm{dKO}} = \hat{Q}_{\mathrm{dKO}}`
  in `SatisfiesDKOSelfConsistentEqs` yields an exact closed-form solution at `\lambda = 0` for
  all `\alpha > 2`, `\rho \in [0, 1]`, and `\Delta \ge 0`
  (`exists_satisfiesDKOSelfConsistentEqs_lam_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2408_16799

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-! ## Section 4.2 (continued): dKO Self-Consistent Equations and Erratum 3 -/

section SelfConsistentEquations

/-- Verbatim source formulation of Eqs. (657)–(690) of `main.tex`, which omits the equation for
$\hat{m}_{\mathrm{dKO}}$. -/
def SatisfiesDKOSelfConsistentEqsSource
    (α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ) : Prop :=
  qHat = α / (1 + χ + χTilde) ∧ qTildeHat = α / (1 + χ + χTilde) ∧
  chiHat = (α / (1 + χ + χTilde) ^ 2) * (q - 2 * m + ρ + Δ) ∧
  vHat = (α / (1 + χ + χTilde) ^ 2) * (v + vTilde) ∧ vTildeHat = chiHat + vHat ∧
  q = ∫ p : ℝ × ℝ,
      (∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat lam p.1 p.2 η ∂(gaussianReal 0 1)) ^ 2
      ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) ∧
  m = ∫ r : (ℝ × ℝ) × ℝ, dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2 * r.2
      ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) ∧
  χ = ∫ r : (ℝ × ℝ) × ℝ, deriv (fun h ↦ (1 / qHat) * Real.softThreshold lam h)
        (dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2)
      ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) ∧
  v = ∫ p : ℝ × ℝ,
      ((∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat lam p.1 p.2 η ^ 2 ∂(gaussianReal 0 1)) -
        (∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat lam p.1 p.2 η ∂(gaussianReal 0 1)) ^ 2)
      ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) ∧
  vTilde = ∫ ηTilde : ℝ, dkoEffectiveWtilde qTildeHat vTildeHat lam ηTilde ^ 2
      ∂(gaussianReal 0 1) ∧
  χTilde = ∫ ηTilde : ℝ, deriv (fun h ↦ (1 / qTildeHat) * Real.softThreshold lam h)
      (dkoKnockoffField vTildeHat ηTilde) ∂(gaussianReal 0 1)

/-- Repaired replica-symmetric self-consistent equations for derandomized knockoffs (Eqs. (657)–
(690) of `main.tex`, restoring $\hat{m}_{\mathrm{dKO}} = \alpha / (1 + \chi_{\mathrm{dKO}} +
\tilde{\chi}_{\mathrm{dKO}})$). -/
def SatisfiesDKOSelfConsistentEqs
    (α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ) : Prop :=
  mHat = α / (1 + χ + χTilde) ∧
  SatisfiesDKOSelfConsistentEqsSource
    α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde

/-- Any solution of `SatisfiesDKOSelfConsistentEqs` satisfies
`SatisfiesDKOSelfConsistentEqsSource`. -/
theorem SatisfiesDKOSelfConsistentEqs.toSource
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde) :
    SatisfiesDKOSelfConsistentEqsSource α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde := h.2

private lemma deriv_inv_mul_softThreshold {q lam : ℝ} (hq : q ≠ 0) (hlam : 0 ≤ lam) (x : ℝ) :
    deriv (fun t ↦ (1 / q) * Real.softThreshold lam t) x =
      if lam = 0 then 1 / q else if lam < |x| then 1 / q else 0 := by
  let f : ℝ → ℝ := fun t ↦ (1 / q) * Real.softThreshold lam t
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [↓reduceIte]
    have heq : f =ᶠ[𝓝 x] fun t ↦ (1 / q) * t :=
      Eventually.of_forall fun t ↦ by simp only [f, Real.softThreshold_zero_left]
    exact (((hasDerivAt_id x).const_mul (1 / q)).congr_of_eventuallyEq heq).congr_deriv
      (by ring) |>.deriv
  · simp only [hlam_pos.ne', ↓reduceIte]
    by_cases hx_gt : lam < |x|
    · simp only [hx_gt, ↓reduceIte]
      rcases lt_abs.mp hx_gt with hx_pos | hx_neg
      · have heq : f =ᶠ[𝓝 x] fun t ↦ (1 / q) * (t - lam) :=
          Eventually.mono (isOpen_Ioi.mem_nhds hx_pos) fun t (ht : lam < t) ↦ by
            simp [f, Real.softThreshold_of_ge hlam ht.le]
        exact ((((hasDerivAt_id x).sub_const lam).const_mul (1 / q)).congr_of_eventuallyEq
          heq).congr_deriv (by ring) |>.deriv
      · have heq : f =ᶠ[𝓝 x] fun t ↦ (1 / q) * (t + lam) :=
          Eventually.mono (isOpen_Iio.mem_nhds (by linarith : x < -lam)) fun t (ht : t < -lam) ↦ by
            simp [f, Real.softThreshold_of_le_neg hlam ht.le]
        exact ((((hasDerivAt_id x).add_const lam).const_mul (1 / q)).congr_of_eventuallyEq
          heq).congr_deriv (by ring) |>.deriv
    · simp only [hx_gt, ↓reduceIte]; push Not at hx_gt
      rcases eq_or_lt_of_le hx_gt with hx_eq | hx_lt
      · have hnot_lam : ¬ DifferentiableAt ℝ f lam := by
          intro hdiff
          have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
          have hflam : f lam = 0 := by
            simp [f, Real.softThreshold_of_abs_le (by rw [abs_of_pos hlam_pos])]
          have hlim : Tendsto (fun t : ℝ ↦ lam + t) (𝓝 0) (𝓝 lam) := by
            have hcont : Continuous (fun t : ℝ ↦ lam + t) := by fun_prop
            simpa only [add_zero] using hcont.tendsto (0 : ℝ)
          have hpos_t : Tendsto (fun t : ℝ ↦ lam + t) (𝓝[>] 0) (𝓝[≠] lam) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨hlim.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ne_of_gt (by linarith)⟩
          have hneg_t : Tendsto (fun t : ℝ ↦ lam + t) (𝓝[<] 0) (𝓝[≠] lam) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨hlim.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ ne_of_lt (by linarith)⟩
          have hr : Tendsto (fun t : ℝ ↦ slope f lam (lam + t)) (𝓝[>] 0) (𝓝 (1 / q)) := by
            refine tendsto_const_nhds.congr'
              (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
            have hflt : f (lam + t) = (1 / q) * t := by
              simp only [f, Real.softThreshold_of_ge hlam (by linarith : lam ≤ lam + t),
                add_sub_cancel_left]
            simp only [slope, hflam, hflt, add_sub_cancel_left, vsub_eq_sub, sub_zero, smul_eq_mul]
            field_simp [ht.ne', hq]
          have hl : Tendsto (fun t : ℝ ↦ slope f lam (lam + t)) (𝓝[<] 0) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT (by linarith : -2 * lam < 0)] with t ht
            have habs : |lam + t| ≤ lam := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hflt : f (lam + t) = 0 := by simp [f, Real.softThreshold_of_abs_le habs]
            simp only [slope, hflam, hflt, vsub_self, smul_zero]
          exact one_div_ne_zero hq ((tendsto_nhds_unique (hslope.comp hpos_t) hr).symm.trans
            (tendsto_nhds_unique (hslope.comp hneg_t) hl))
        rcases (abs_eq hlam_pos.le).mp hx_eq with rfl | hx_neg
        · exact deriv_zero_of_not_differentiableAt hnot_lam
        · have hnot_neg : ¬ DifferentiableAt ℝ f (-lam) := fun hdiff ↦ by
            have hcomp : DifferentiableAt ℝ (fun t ↦ -f (-t)) lam :=
              (hdiff.comp lam differentiableAt_id.neg).neg
            rw [show (fun t ↦ -f (-t)) = f from funext fun t ↦ by simp [f]] at hcomp
            exact hnot_lam hcomp
          rw [hx_neg]; exact deriv_zero_of_not_differentiableAt hnot_neg
      · have heq : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
          Eventually.mono (isOpen_Ioo.mem_nhds (abs_lt.mp hx_lt)) fun t ht ↦ by
            simp [f, Real.softThreshold_of_abs_le (abs_lt.mpr ht).le]
        exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq).deriv

private lemma deriv_inv_mul_softThreshold_nonneg {q lam : ℝ} (hq : 0 < q) (hlam : 0 ≤ lam)
    (x : ℝ) : 0 ≤ deriv (fun t ↦ (1 / q) * Real.softThreshold lam t) x := by
  rw [deriv_inv_mul_softThreshold hq.ne' hlam]; split_ifs <;> positivity

private lemma integrable_id_gaussianReal :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma integrable_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hm : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

private lemma integrable_gaussBernoulli {ρ : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) : Integrable f (gaussBernoulliMeasure ρ) := by
  rw [gaussBernoulliMeasure_def]
  exact (hf.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma abs_dkoEffectiveW_le (qHat mHat chiHat vHat lam ξ w₀ η : ℝ) :
    |dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η| ≤
      2 * |1 / qHat| * |mHat| * |w₀| + 2 * |1 / qHat| * |Real.sqrt chiHat| * |ξ| +
        2 * |1 / qHat| * |Real.sqrt vHat| * |η| + 2 * |1 / qHat| * |lam| := by
  have hmax : ∀ a : ℝ, |max a 0| ≤ |a| := fun a ↦ by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg a
  have hsoft : ∀ x : ℝ, |Real.softThreshold lam x| ≤ 2 * |x| + 2 * |lam| := fun x ↦ by
    rw [Real.softThreshold_def]
    calc |max (x - lam) 0 - max (-x - lam) 0|
        ≤ |max (x - lam) 0| + |max (-x - lam) 0| := abs_sub _ _
      _ ≤ |x - lam| + |-x - lam| := add_le_add (hmax _) (hmax _)
      _ ≤ (|x| + |lam|) + (|-x| + |lam|) := add_le_add (abs_sub _ _) (abs_sub _ _)
      _ = 2 * |x| + 2 * |lam| := by rw [abs_neg]; ring
  rw [dkoEffectiveW_def, abs_mul, dkoLocalField_def]
  calc |1 / qHat| * |Real.softThreshold lam _|
      ≤ |1 / qHat| * (2 * |mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η| +
          2 * |lam|) := mul_le_mul_of_nonneg_left (hsoft _) (abs_nonneg _)
    _ ≤ |1 / qHat| * (2 * (|mHat| * |w₀| + |Real.sqrt chiHat| * |ξ| +
          |Real.sqrt vHat| * |η|) + 2 * |lam|) := by
        gcongr
        calc |mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η|
            ≤ |mHat * w₀ + Real.sqrt chiHat * ξ| + |Real.sqrt vHat * η| := abs_add_le _ _
          _ ≤ (|mHat * w₀| + |Real.sqrt chiHat * ξ|) + |Real.sqrt vHat * η| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by simp only [abs_mul]
    _ = _ := by ring

private lemma sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg ((a + b) - (c + d))]

private lemma integrable_dkoEffectiveW_slice (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    Integrable (fun η : ℝ ↦ dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η)
      (gaussianReal 0 1) ∧
    Integrable (fun η : ℝ ↦ dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η ^ 2)
      (gaussianReal 0 1) := by
  have hsm : StronglyMeasurable (fun η : ℝ ↦ dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η) :=
    Continuous.stronglyMeasurable (by fun_prop)
  let C : ℝ := 2 * |1 / qHat| * |mHat| * |w₀| + 2 * |1 / qHat| * |Real.sqrt chiHat| * |ξ| +
    2 * |1 / qHat| * |lam|
  let D : ℝ := 2 * |1 / qHat| * |Real.sqrt vHat|
  have hw_le : ∀ η : ℝ, |dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η| ≤ C + D * |η| := fun η ↦ by
    linarith [abs_dkoEffectiveW_le qHat mHat chiHat vHat lam ξ w₀ η]
  refine ⟨((integrable_const C).add
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul D)).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun η ↦ by rw [Real.norm_eq_abs]; exact hw_le η),
    ((integrable_const (2 * C ^ 2)).add (integrable_sq_gaussianReal.const_mul (2 * D ^ 2))).mono'
      (hsm.pow 2).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η ^ 2 ≤ (C + D * |η|) ^ 2 := by
    rw [← sq_abs (dkoEffectiveW _ _ _ _ _ _ _ _)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_le η) 2
  have h2 : (C + D * |η|) ^ 2 ≤ 2 * C ^ 2 + 2 * D ^ 2 * η ^ 2 := by
    nlinarith [sq_nonneg (C - D * |η|), sq_abs η]
  exact h1.trans h2

private lemma integrable_dkoEffectiveW_prod_data {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat mHat chiHat vHat lam : ℝ) :
    let wBar : ℝ × ℝ → ℝ :=
      fun p ↦ ∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat lam p.1 p.2 η ∂(gaussianReal 0 1)
    Integrable (fun p : ℝ × ℝ ↦ wBar p ^ 2) ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) ∧
    Integrable (fun p : ℝ × ℝ ↦ wBar p * p.2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) ∧
    Integrable (fun r : (ℝ × ℝ) × ℝ ↦
        dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2 * r.2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) := by
  intro wBar
  have hprob_gb := isProbabilityMeasure_gaussBernoulliMeasure hρ
  let c1 : ℝ := 2 * |1 / qHat| * |mHat|
  let c2 : ℝ := 2 * |1 / qHat| * |Real.sqrt chiHat|
  let c3 : ℝ := 2 * |1 / qHat| * |Real.sqrt vHat|
  let c4 : ℝ := 2 * |1 / qHat| * |lam|
  let Mη : ℝ := ∫ η : ℝ, |η| ∂(gaussianReal 0 1)
  let c0 : ℝ := c3 * Mη + c4
  have hwBar_bd : ∀ ξ w₀ : ℝ, |wBar (ξ, w₀)| ≤ c1 * |w₀| + c2 * |ξ| + c0 := fun ξ w₀ ↦ by
    have hi23 : Integrable (fun η : ℝ ↦ c3 * |η| + c4) (gaussianReal 0 1) :=
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul c3).add
        (integrable_const _)
    have hi : Integrable (fun η : ℝ ↦ (c1 * |w₀| + c2 * |ξ|) + (c3 * |η| + c4))
        (gaussianReal 0 1) :=
      (integrable_const _).add hi23
    have hnorm := norm_integral_le_integral_norm (μ := gaussianReal 0 1)
      (fun η ↦ dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η)
    simp only [Real.norm_eq_abs] at hnorm
    have hmono := integral_mono
      (integrable_dkoEffectiveW_slice qHat mHat chiHat vHat lam ξ w₀).1.norm hi (fun η ↦ by
        simp only [Real.norm_eq_abs]
        refine (abs_dkoEffectiveW_le qHat mHat chiHat vHat lam ξ w₀ η).trans_eq ?_
        dsimp only [c1, c2, c3, c4]; ring)
    have hint : (∫ η : ℝ, (c1 * |w₀| + c2 * |ξ|) + (c3 * |η| + c4) ∂(gaussianReal 0 1)) =
        c1 * |w₀| + c2 * |ξ| + c0 := by
      rw [integral_add (integrable_const _) hi23,
        integral_add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul c3)
          (integrable_const _),
        integral_const_mul, integral_const, integral_const]
      simp [c0, Mη, Measure.real, add_assoc]
    exact hnorm.trans (hmono.trans_eq hint)
  have hsm_wBar : StronglyMeasurable wBar :=
    (Continuous.stronglyMeasurable (by fun_prop)).integral_prod_right
  have hξ2_ngb : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    integrable_sq_gaussianReal.comp_fst (gaussBernoulliMeasure ρ)
  have hw2_ngb : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    (integrable_gaussBernoulli integrable_sq_gaussianReal).comp_snd (gaussianReal 0 1)
  have hwBar2 : Integrable (fun p : ℝ × ℝ ↦ wBar p ^ 2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    refine (((hw2_ngb.const_mul (3 * c1 ^ 2)).add (hξ2_ngb.const_mul (3 * c2 ^ 2))).add
      (integrable_const (3 * c0 ^ 2))).mono' (hsm_wBar.pow 2).aestronglyMeasurable
      (ae_of_all _ fun ⟨ξ, w₀⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : wBar (ξ, w₀) ^ 2 ≤ (c1 * |w₀| + c2 * |ξ| + c0) ^ 2 := by
      rw [← sq_abs (wBar (ξ, w₀))]; exact pow_le_pow_left₀ (abs_nonneg _) (hwBar_bd ξ w₀) 2
    have h3 := sq_add_three_le (c1 * |w₀|) (c2 * |ξ|) c0
    simp only [mul_pow, sq_abs] at h3
    exact h1.trans (by
      change (c1 * |w₀| + c2 * |ξ| + c0) ^ 2 ≤
        (3 * c1 ^ 2 * w₀ ^ 2 + 3 * c2 ^ 2 * ξ ^ 2) + 3 * c0 ^ 2
      linarith)
  have hwBar_mul : Integrable (fun p : ℝ × ℝ ↦ wBar p * p.2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    refine (hwBar2.add hw2_ngb).mono'
      (hsm_wBar.mul continuous_snd.stronglyMeasurable).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ (|wBar p| - |p.2|) ^ 2 := sq_nonneg _
    change |wBar p| * |p.2| ≤ wBar p ^ 2 + p.2 ^ 2
    nlinarith [sq_abs (wBar p), sq_abs p.2]
  have hprod_mul : Integrable (fun r : (ℝ × ℝ) × ℝ ↦
      dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2 * r.2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) := by
    let μ₃ := ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)
    have hsm3 : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ ↦
        dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2 * r.2) :=
      Continuous.stronglyMeasurable (by fun_prop)
    have hξ2 : Integrable (fun r : (ℝ × ℝ) × ℝ ↦ r.1.1 ^ 2) μ₃ :=
      (integrable_sq_gaussianReal.comp_fst (gaussianReal 0 1)).comp_fst (gaussBernoulliMeasure ρ)
    have hη2 : Integrable (fun r : (ℝ × ℝ) × ℝ ↦ r.1.2 ^ 2) μ₃ :=
      (integrable_sq_gaussianReal.comp_snd (gaussianReal 0 1)).comp_fst (gaussBernoulliMeasure ρ)
    have hw2 : Integrable (fun r : (ℝ × ℝ) × ℝ ↦ r.2 ^ 2) μ₃ :=
      (integrable_gaussBernoulli integrable_sq_gaussianReal).comp_snd
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
    refine ((((hw2.const_mul (4 * c1 ^ 2 + 1)).add (hξ2.const_mul (4 * c2 ^ 2))).add
      (hη2.const_mul (4 * c3 ^ 2))).add (integrable_const (4 * c4 ^ 2))).mono'
      hsm3.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hw1 : |dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2| ^ 2 ≤
        (c1 * |r.2| + c2 * |r.1.1| + c3 * |r.1.2| + c4) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_dkoEffectiveW_le _ _ _ _ _ _ _ _) 2
    have h4 := sq_add_four_le (c1 * |r.2|) (c2 * |r.1.1|) (c3 * |r.1.2|) c4
    simp only [mul_pow, sq_abs] at h4
    have hmul : |dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2| * |r.2| ≤
        |dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2| ^ 2 + r.2 ^ 2 := by
      nlinarith [sq_nonneg (|dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2| - |r.2|),
        sq_abs r.2]
    change |dkoEffectiveW qHat mHat chiHat vHat lam r.1.1 r.2 r.1.2| * |r.2| ≤
      ((4 * c1 ^ 2 + 1) * r.2 ^ 2 + 4 * c2 ^ 2 * r.1.1 ^ 2) +
        4 * c3 ^ 2 * r.1.2 ^ 2 + 4 * c4 ^ 2
    linarith
  exact ⟨hwBar2, hwBar_mul, hprod_mul⟩

private lemma integral_triple_prod_eq_iterated {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF : Integrable (fun r : (ℝ × ℝ) × ℝ ↦ F r.1.1 r.2 r.1.2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ))) :
    ∫ r : (ℝ × ℝ) × ℝ, F r.1.1 r.2 r.1.2
        ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) =
      ∫ p : ℝ × ℝ, (∫ η : ℝ, F p.1 p.2 η ∂(gaussianReal 0 1))
        ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
  have hprob_gb := isProbabilityMeasure_gaussBernoulliMeasure hρ
  let μ := gaussianReal 0 1
  let ν := gaussBernoulliMeasure ρ
  let e2 : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm
  have mp1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      ((μ.prod μ).prod ν) (μ.prod (μ.prod ν)) := measurePreserving_prodAssoc μ μ ν
  have mp2 : MeasurePreserving e2 (μ.prod (μ.prod ν)) (μ.prod (ν.prod μ)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μ) (ν := ν))
  have mp3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      ((μ.prod ν).prod μ) (μ.prod (ν.prod μ)) := measurePreserving_prodAssoc μ ν μ
  have hF2 : Integrable (fun b : ℝ × ℝ × ℝ ↦ F b.1 b.2.2 b.2.1) (μ.prod (μ.prod ν)) := by
    rw [← mp1.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding]; exact hF
  have hF3 : Integrable (fun c : ℝ × ℝ × ℝ ↦ F c.1 c.2.1 c.2.2) (μ.prod (ν.prod μ)) := by
    rw [← mp2.integrable_comp_emb e2.measurableEmbedding]; exact hF2
  have hF4 : Integrable (fun d : (ℝ × ℝ) × ℝ ↦ F d.1.1 d.1.2 d.2) ((μ.prod ν).prod μ) := by
    rw [← mp3.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding] at hF3; exact hF3
  calc ∫ r : (ℝ × ℝ) × ℝ, F r.1.1 r.2 r.1.2 ∂((μ.prod μ).prod ν)
      = ∫ b : ℝ × ℝ × ℝ, F b.1 b.2.2 b.2.1 ∂(μ.prod (μ.prod ν)) := by
        rw [← mp1.integral_comp']; rfl
    _ = ∫ c : ℝ × ℝ × ℝ, F c.1 c.2.1 c.2.2 ∂(μ.prod (ν.prod μ)) := by
        rw [← mp2.integral_comp']; rfl
    _ = ∫ d : (ℝ × ℝ) × ℝ, F d.1.1 d.1.2 d.2 ∂((μ.prod ν).prod μ) := by
        rw [← mp3.integral_comp']; rfl
    _ = ∫ p : ℝ × ℝ, (∫ η : ℝ, F p.1 p.2 η ∂μ) ∂(μ.prod ν) := integral_prod _ hF4

/-- Parameter identifications $\hat{Q}_{\mathrm{dKO}} = \hat{\tilde{Q}}_{\mathrm{dKO}} =
\hat{m}_{\mathrm{dKO}}$. -/
theorem qHat_eq_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde) :
    qHat = qTildeHat ∧ qHat = mHat :=
  ⟨h.2.1.trans h.2.2.1.symm, h.2.1.trans h.1.symm⟩

/-- Nonnegativity of $\chi_{\mathrm{dKO}}$ and $\tilde{\chi}_{\mathrm{dKO}}$ from
$\hat{Q}_{\mathrm{dKO}} > 0$ and $\lambda \ge 0$. -/
theorem chi_nonneg_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde)
    (hlam : 0 ≤ lam) (hqHat : 0 < qHat) : 0 ≤ χ ∧ 0 ≤ χTilde := by
  have hqTilde : 0 < qTildeHat := (qHat_eq_of_satisfiesDKO h).1 ▸ hqHat
  refine ⟨?_, ?_⟩
  · rw [h.2.2.2.2.2.2.2.2.1]
    exact integral_nonneg fun _ ↦ deriv_inv_mul_softThreshold_nonneg hqHat hlam _
  · rw [h.2.2.2.2.2.2.2.2.2.2.2]
    exact integral_nonneg fun _ ↦ deriv_inv_mul_softThreshold_nonneg hqTilde hlam _

/-- Upper bound $\hat{Q}_{\mathrm{dKO}} \le \alpha$ for $\alpha > 0$, $\lambda \ge 0$, and
$\hat{Q}_{\mathrm{dKO}} > 0$. -/
theorem qHat_le_alpha_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde)
    (hα : 0 < α) (hlam : 0 ≤ lam) (hqHat : 0 < qHat) : qHat ≤ α := by
  obtain ⟨hχ, hχTilde⟩ := chi_nonneg_of_satisfiesDKO h hlam hqHat
  rw [h.2.1]; exact div_le_self hα.le (by linarith)

/-- Exact MSE nonnegativity $0 \le q_{\mathrm{dKO}} - 2 m_{\mathrm{dKO}} + \rho$ for
$\rho \in [0, 1]$. -/
theorem mse_nonneg_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde)
    (hρ : ρ ∈ Set.Icc 0 1) : 0 ≤ q - 2 * m + ρ := by
  have hprob_gb := isProbabilityMeasure_gaussBernoulliMeasure hρ
  let wBar : ℝ × ℝ → ℝ :=
    fun p ↦ ∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat lam p.1 p.2 η ∂(gaussianReal 0 1)
  obtain ⟨hwBar2, hwBar_mul, hprod_mul⟩ :=
    integrable_dkoEffectiveW_prod_data hρ qHat mHat chiHat vHat lam
  have hm_eq :
      m = ∫ p : ℝ × ℝ, wBar p * p.2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    rw [h.2.2.2.2.2.2.2.1, integral_triple_prod_eq_iterated hρ
      (fun ξ w₀ η ↦ dkoEffectiveW qHat mHat chiHat vHat lam ξ w₀ η * w₀) hprod_mul]
    congr 1 with p; exact integral_mul_const p.2 _
  have hρ_eq : ρ = ∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    rw [integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussBernoulliMeasure ρ)
      (fun w₀ : ℝ ↦ w₀ ^ 2), probReal_univ, one_smul, integral_sq_gaussBernoulliMeasure hρ]
  have hw2_ngb : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    (integrable_gaussBernoulli integrable_sq_gaussianReal).comp_snd (gaussianReal 0 1)
  have hq_eq : q =
      ∫ p : ℝ × ℝ, wBar p ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    h.2.2.2.2.2.2.1
  have hmse : q - 2 * m + ρ =
      ∫ p : ℝ × ℝ, (wBar p - p.2) ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    have hsub_int : Integrable (fun p : ℝ × ℝ ↦ wBar p ^ 2 - 2 * (wBar p * p.2))
        ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := hwBar2.sub (hwBar_mul.const_mul 2)
    calc q - 2 * m + ρ
        = (∫ p : ℝ × ℝ, wBar p ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))) -
            (∫ p : ℝ × ℝ, 2 * (wBar p * p.2)
              ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))) +
            (∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))) := by
          rw [hq_eq, hm_eq, ← integral_const_mul]; congr 1
      _ = (∫ p : ℝ × ℝ, (wBar p ^ 2 - 2 * (wBar p * p.2))
            ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))) +
            (∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))) := by
          rw [← integral_sub hwBar2 (hwBar_mul.const_mul 2)]
      _ = ∫ p : ℝ × ℝ, ((wBar p ^ 2 - 2 * (wBar p * p.2)) + p.2 ^ 2)
            ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
          rw [← integral_add hsub_int hw2_ngb]
      _ = ∫ p : ℝ × ℝ, (wBar p - p.2) ^ 2
            ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
          congr 1 with p; ring
  rw [hmse]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of $v_{\mathrm{dKO}}$, $\tilde{v}_{\mathrm{dKO}}$, $\hat{\chi}_{\mathrm{dKO}}$,
$\hat{v}_{\mathrm{dKO}}$, $\hat{\tilde{v}}_{\mathrm{dKO}}$, and strict positivity
$\hat{\chi}_{\mathrm{dKO}} > 0$, $\hat{\tilde{v}}_{\mathrm{dKO}} > 0$ when $\Delta > 0$. -/
theorem nonneg_and_pos_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde)
    (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ) (hqHat : 0 < qHat) :
    (0 ≤ v ∧ 0 ≤ vTilde ∧ 0 ≤ chiHat ∧ 0 ≤ vHat ∧ 0 ≤ vTildeHat) ∧
      (0 < Δ → 0 < chiHat ∧ 0 < vTildeHat) := by
  have hv_nn : 0 ≤ v := by
    rw [h.2.2.2.2.2.2.2.2.2.1]
    refine integral_nonneg fun p ↦ ?_
    let f : ℝ → ℝ := fun η ↦ dkoEffectiveW qHat mHat chiHat vHat lam p.1 p.2 η
    obtain ⟨hf1, hf2⟩ := integrable_dkoEffectiveW_slice qHat mHat chiHat vHat lam p.1 p.2
    let c : ℝ := ∫ η : ℝ, f η ∂(gaussianReal 0 1)
    have hvar : 0 ≤ ∫ η : ℝ, (f η - c) ^ 2 ∂(gaussianReal 0 1) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ η : ℝ, (f η - c) ^ 2 ∂(gaussianReal 0 1) =
        (∫ η : ℝ, f η ^ 2 ∂(gaussianReal 0 1)) - c ^ 2 := by
      have heq : (fun η : ℝ ↦ (f η - c) ^ 2) = fun η ↦ (f η ^ 2 - 2 * c * f η) + c ^ 2 := by
        ext η; ring
      have hf_sub : Integrable (fun η : ℝ ↦ f η ^ 2 - 2 * c * f η) (gaussianReal 0 1) :=
        hf2.sub (hf1.const_mul (2 * c))
      rw [heq, integral_add hf_sub (integrable_const (c ^ 2)),
        integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; dsimp only [c]; ring
    exact hexp ▸ hvar
  have hvTilde_nn : 0 ≤ vTilde := by
    rw [h.2.2.2.2.2.2.2.2.2.2.1]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hmse := mse_nonneg_of_satisfiesDKO h hρ
  have hden_ne : 1 + χ + χTilde ≠ 0 := fun h0 ↦ by
    have hq0 := h.2.1; rw [h0, div_zero] at hq0; linarith
  have hfac_pos : 0 < α / (1 + χ + χTilde) ^ 2 := div_pos hα (sq_pos_of_ne_zero hden_ne)
  have hchiHat_nn : 0 ≤ chiHat := by rw [h.2.2.2.1]; exact mul_nonneg hfac_pos.le (by linarith)
  have hvHat_nn : 0 ≤ vHat := by
    rw [h.2.2.2.2.1]; exact mul_nonneg hfac_pos.le (add_nonneg hv_nn hvTilde_nn)
  have hvTildeHat_nn : 0 ≤ vTildeHat := by
    rw [h.2.2.2.2.2.1]; exact add_nonneg hchiHat_nn hvHat_nn
  refine ⟨⟨hv_nn, hvTilde_nn, hchiHat_nn, hvHat_nn, hvTildeHat_nn⟩, fun hΔpos ↦ ?_⟩
  have hchiHat_pos : 0 < chiHat := by rw [h.2.2.2.1]; exact mul_pos hfac_pos (by linarith)
  exact ⟨hchiHat_pos, by rw [h.2.2.2.2.2.1]; linarith⟩

/-- Exact susceptibility formula $\hat{Q}_{\mathrm{dKO}}\,\chi_{\mathrm{dKO}} =
\mathbb{P}(|h_{\mathrm{dKO}}| > \lambda)$ whenever $\lambda > 0$ or $\Delta > 0$. -/
theorem qHat_mul_chi_eq_measureReal_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde)
    (hα : 0 < α) (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ) (hlam : 0 ≤ lam) (hqHat : 0 < qHat)
    (hpos : 0 < lam ∨ 0 < Δ) :
    qHat * χ =
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)).real
        {r : (ℝ × ℝ) × ℝ | lam < |dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2|} := by
  have hprob_gb := isProbabilityMeasure_gaussBernoulliMeasure hρ
  let μ₃ := ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {r : (ℝ × ℝ) × ℝ | lam < |dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2|}
  have hmS : MeasurableSet S :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  have hpos_branch : 0 < lam → ∀ᵐ r ∂μ₃,
      qHat * deriv (fun t ↦ (1 / qHat) * Real.softThreshold lam t)
          (dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2) =
        S.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) r := fun hlam_pos ↦ ae_of_all _ fun r ↦ by
    rw [deriv_inv_mul_softThreshold hqHat.ne' hlam]
    simp only [hlam_pos.ne', ↓reduceIte, Set.indicator_apply, Pi.one_apply, S, Set.mem_ofPred_eq]
    split_ifs <;> simp [hqHat.ne']
  have hderiv_eq : ∀ᵐ r ∂μ₃,
      qHat * deriv (fun t ↦ (1 / qHat) * Real.softThreshold lam t)
          (dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2) =
        S.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) r := by
    rcases hpos with hlam_pos | hΔ_pos
    · exact hpos_branch hlam_pos
    · rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · obtain ⟨⟨_, _, hchiHat_nn, hvHat_nn, _⟩, hposΔ⟩ :=
          nonneg_and_pos_of_satisfiesDKO h hα hρ hΔ hqHat
        have hv_pos : 0 < chiHat + vHat := by linarith [(hposΔ hΔ_pos).1]
        have hzero :
            μ₃ {r : (ℝ × ℝ) × ℝ | dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2 = 0} = 0 := by
          have hm0 : MeasurableSet
              {r : (ℝ × ℝ) × ℝ | dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2 = 0} :=
            (measurableSet_singleton 0).preimage (Continuous.measurable (by fun_prop))
          rw [Measure.prod_apply_symm hm0]
          have hslice0 : ∀ w₀ : ℝ, ((gaussianReal 0 1).prod (gaussianReal 0 1))
              {p : ℝ × ℝ | dkoLocalField mHat chiHat vHat p.1 w₀ p.2 = 0} = 0 := by
            intro w₀
            let f : ℝ × ℝ → ℝ := fun p ↦ mHat * w₀ + Real.sqrt chiHat * p.1 + Real.sqrt vHat * p.2
            have hf_law : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f =
                gaussianReal (mHat * w₀) (⟨chiHat + vHat, hv_pos.le⟩ : ℝ≥0) := by
              rw [map_gaussianReal_prod_const_add_linear]; congr 1
              exact NNReal.eq (by simp [Real.sq_sqrt hchiHat_nn, Real.sq_sqrt hvHat_nn]; rfl)
            have hmf : Measurable f := Continuous.measurable (by unfold f; fun_prop)
            have hv_nn_ne : (⟨chiHat + vHat, hv_pos.le⟩ : ℝ≥0) ≠ 0 := by
              intro h0; exact hv_pos.ne' (congrArg Subtype.val h0)
            have hnull := nullSingletonClass_gaussianReal (μ := mHat * w₀) hv_nn_ne
            rw [show {p : ℝ × ℝ | dkoLocalField mHat chiHat vHat p.1 w₀ p.2 = 0} = f ⁻¹' {0} by
                  ext p; rfl,
              ← Measure.map_apply hmf (measurableSet_singleton 0), hf_law, measure_singleton]
          simp [hslice0]
        have hae : ∀ᵐ r ∂μ₃, dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2 ≠ 0 := by
          rw [ae_iff]; simpa only [not_not] using hzero
        filter_upwards [hae] with r hr
        rw [deriv_inv_mul_softThreshold hqHat.ne' le_rfl]
        have hmem : r ∈ S := abs_pos.mpr hr
        simp [hmem, hqHat.ne']
      · exact hpos_branch hlam_pos
  rw [h.2.2.2.2.2.2.2.2.1, ← integral_const_mul, integral_congr_ae hderiv_eq,
    integral_indicator_one hmS]

/-- Exact susceptibility formula for the knockoff variable:
$\hat{\tilde{Q}}_{\mathrm{dKO}}\,\tilde{\chi}_{\mathrm{dKO}} =
\mathbb{P}(|\tilde{h}_{\mathrm{dKO}}| > \lambda) =
2\,Q(\lambda / \sqrt{\hat{\tilde{v}}_{\mathrm{dKO}}})$ whenever
$\hat{\tilde{v}}_{\mathrm{dKO}} > 0$. -/
theorem qTildeHat_mul_chiTilde_eq_two_mul_gaussianQ_of_satisfiesDKO
    {α ρ Δ lam qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ}
    (h : SatisfiesDKOSelfConsistentEqs α ρ Δ lam
      qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde)
    (hlam : 0 ≤ lam) (hqHat : 0 < qHat) (hvTilde : 0 < vTildeHat) :
    qTildeHat * χTilde =
        (gaussianReal 0 1).real {ηTilde : ℝ | lam < |dkoKnockoffField vTildeHat ηTilde|} ∧
      qTildeHat * χTilde = 2 * ProbabilityTheory.gaussianQ (lam / Real.sqrt vTildeHat) := by
  have hqTilde : 0 < qTildeHat := (qHat_eq_of_satisfiesDKO h).1 ▸ hqHat
  let S : Set ℝ := {ηTilde : ℝ | lam < |dkoKnockoffField vTildeHat ηTilde|}
  have hmS : MeasurableSet S :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  have hderiv_eq : ∀ᵐ ηTilde ∂(gaussianReal 0 1),
      qTildeHat * deriv (fun t ↦ (1 / qTildeHat) * Real.softThreshold lam t)
          (dkoKnockoffField vTildeHat ηTilde) = S.indicator (1 : ℝ → ℝ) ηTilde := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hnull : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      have hae : ∀ᵐ ηTilde : ℝ ∂(gaussianReal 0 1), ηTilde ≠ 0 := by
        rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} by ext a; simp]
        exact measure_singleton 0
      filter_upwards [hae] with ηTilde hη
      rw [deriv_inv_mul_softThreshold hqTilde.ne' le_rfl]
      have hmem : ηTilde ∈ S := by
        simp only [S, Set.mem_ofPred_eq, dkoKnockoffField_def, abs_mul]
        exact mul_pos (abs_pos.mpr (Real.sqrt_pos.mpr hvTilde).ne') (abs_pos.mpr hη)
      simp [hmem, hqTilde.ne']
    · refine ae_of_all _ fun ηTilde ↦ ?_
      rw [deriv_inv_mul_softThreshold hqTilde.ne' hlam]
      simp only [hlam_pos.ne', ↓reduceIte, Set.indicator_apply, Pi.one_apply, S, Set.mem_ofPred_eq]
      split_ifs <;> simp [hqTilde.ne']
  have h1 : qTildeHat * χTilde = (gaussianReal 0 1).real S := by
    rw [h.2.2.2.2.2.2.2.2.2.2.2, ← integral_const_mul, integral_congr_ae hderiv_eq,
      integral_indicator_one hmS]
  refine ⟨h1, ?_⟩
  rw [h1]
  let c : ℝ := lam / Real.sqrt vTildeHat
  have hsqrt_pos : 0 < Real.sqrt vTildeHat := Real.sqrt_pos.mpr hvTilde
  have hS_eq : S = Set.Ioi c ∪ Set.Iio (-c) := by
    ext ηTilde; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, S,
      dkoKnockoffField_def, abs_mul, abs_of_pos hsqrt_pos]
    rw [mul_comm, ← div_lt_iff₀ hsqrt_pos, lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi c) (Set.Iio (-c)) := Set.disjoint_left.mpr fun x h1' h2' ↦ by
    have hc_nn : 0 ≤ c := div_nonneg hlam hsqrt_pos.le
    simp only [Set.mem_Ioi, Set.mem_Iio] at h1' h2'; linarith
  have hneg_Iio : (gaussianReal 0 1).real (Set.Iio (-c)) = (gaussianReal 0 1).real (Set.Ioi c) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi c = Set.Iio (-c) := by ext x; simp [lt_neg]
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi, gaussianReal_map_neg,
      neg_zero]
  rw [hS_eq, measureReal_union hdisj measurableSet_Iio, hneg_Iio, ← two_mul,
    gaussianQ_eq_measureReal_Ioi]

private lemma integral_sq_add_const_gaussianReal (a b : ℝ) :
    ∫ η : ℝ, (a + b * η) ^ 2 ∂(gaussianReal 0 1) = a ^ 2 + b ^ 2 := by
  have hexp : (fun η : ℝ ↦ (a + b * η) ^ 2) = fun η ↦ (a ^ 2 + 2 * a * b * η) + b ^ 2 * η ^ 2 := by
    ext η; ring
  have hi1 : Integrable (fun _ : ℝ ↦ a ^ 2) (gaussianReal 0 1) := integrable_const _
  have hi2 : Integrable (fun η : ℝ ↦ 2 * a * b * η) (gaussianReal 0 1) :=
    integrable_id_gaussianReal.const_mul _
  have hi3 : Integrable (fun η : ℝ ↦ b ^ 2 * η ^ 2) (gaussianReal 0 1) :=
    integrable_sq_gaussianReal.const_mul _
  have hi12 : Integrable (fun η : ℝ ↦ a ^ 2 + 2 * a * b * η) (gaussianReal 0 1) := hi1.add hi2
  rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const, integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]
  simp [Measure.real]

private lemma satisfiesDKOSelfConsistentEqsSource_lam_zero {α ρ Δ mHat : ℝ} (hα : 2 < α)
    (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ) :
    let qHat := α - 2
    let chiHat := (α - 2) ^ 2 / (α - 1) * ((mHat / (α - 2) - 1) ^ 2 * ρ + Δ)
    let vHat := chiHat / (α - 2)
    let vTildeHat := chiHat + vHat
    let q := (mHat ^ 2 * ρ + chiHat) / (α - 2) ^ 2
    let m := (mHat / (α - 2)) * ρ
    let χ := 1 / (α - 2)
    let v := vHat / (α - 2) ^ 2
    let vTilde := vTildeHat / (α - 2) ^ 2
    SatisfiesDKOSelfConsistentEqsSource α ρ Δ 0
      qHat qHat mHat chiHat vHat vTildeHat q m χ v vTilde χ := by
  intro qHat chiHat vHat vTildeHat q m χ v vTilde
  have hprob_gb := isProbabilityMeasure_gaussBernoulliMeasure hρ
  have hq_pos : 0 < qHat := by dsimp [qHat]; linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hchiHat_nn : 0 ≤ chiHat := mul_nonneg (div_nonneg (sq_nonneg _) hα1_pos.le)
    (add_nonneg (mul_nonneg (sq_nonneg _) hρ.1) hΔ)
  have hvHat_nn : 0 ≤ vHat := div_nonneg hchiHat_nn hq_pos.le
  have hvTildeHat_nn : 0 ≤ vTildeHat := add_nonneg hchiHat_nn hvHat_nn
  have hden_eq : 1 + χ + χ = α / qHat := by dsimp [χ, qHat]; field_simp [hq_pos.ne']; ring
  have hq_eq : qHat = α / (1 + χ + χ) := by rw [hden_eq, div_div_cancel₀ (by linarith)]
  have hfac_eq : α / (1 + χ + χ) ^ 2 = qHat ^ 2 / α := by
    rw [hden_eq]; field_simp [(by linarith : α ≠ 0), hq_pos.ne']
  have hchiHat_eq : chiHat = (α / (1 + χ + χ) ^ 2) * (q - 2 * m + ρ + Δ) := by
    rw [hfac_eq]; dsimp [q, m, chiHat, qHat]
    field_simp [(by linarith : α ≠ 0), hα1_pos.ne', hq_pos.ne']; ring
  have hvHat_eq : vHat = (α / (1 + χ + χ) ^ 2) * (v + vTilde) := by
    rw [hfac_eq]; dsimp [v, vTilde, vTildeHat, vHat, qHat]
    field_simp [(by linarith : α ≠ 0), hq_pos.ne']; ring
  have hη_int : ∀ ξ w₀ : ℝ,
      ∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat 0 ξ w₀ η ∂(gaussianReal 0 1) =
        (mHat * w₀ + Real.sqrt chiHat * ξ) / qHat := fun ξ w₀ ↦ by
    simp_rw [dkoEffectiveW_zero_lam, dkoLocalField_def]
    rw [integral_const_mul,
      integral_add (integrable_const _) (integrable_id_gaussianReal.const_mul _),
      integral_const_mul, integral_id_gaussianReal, integral_const]
    simp [Measure.real, div_eq_inv_mul]
  have hξ_sq : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) = 1 := by
    have := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussBernoulliMeasure ρ)
      (fun ξ : ℝ ↦ ξ ^ 2)
    simpa [Measure.real, TauCeti.Probability.integral_sq_gaussianReal] using this
  have hw_sq : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) = ρ := by
    have := integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussBernoulliMeasure ρ)
      (fun w₀ : ℝ ↦ w₀ ^ 2)
    simpa [Measure.real, integral_sq_gaussBernoulliMeasure hρ] using this
  have hξw : ∫ p : ℝ × ℝ, p.1 * p.2 ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) = 0 := by
    have := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussBernoulliMeasure ρ)
      (fun ξ : ℝ ↦ ξ) (fun w₀ : ℝ ↦ w₀)
    simpa [integral_id_gaussianReal] using this
  have hξ2_ngb : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    integrable_sq_gaussianReal.comp_fst (gaussBernoulliMeasure ρ)
  have hw2_ngb : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    (integrable_gaussBernoulli integrable_sq_gaussianReal).comp_snd (gaussianReal 0 1)
  have hξw_ngb : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
    integrable_id_gaussianReal.mul_prod (integrable_gaussBernoulli integrable_id_gaussianReal)
  have hq_val : q = ∫ p : ℝ × ℝ,
      (∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat 0 p.1 p.2 η ∂(gaussianReal 0 1)) ^ 2
      ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    simp_rw [hη_int]
    let f1 := fun p : ℝ × ℝ ↦ (mHat ^ 2 / qHat ^ 2) * p.2 ^ 2
    let f2 := fun p : ℝ × ℝ ↦ (2 * mHat * Real.sqrt chiHat / qHat ^ 2) * (p.1 * p.2)
    let f3 := fun p : ℝ × ℝ ↦ (chiHat / qHat ^ 2) * p.1 ^ 2
    have heq : (fun p : ℝ × ℝ ↦ ((mHat * p.2 + Real.sqrt chiHat * p.1) / qHat) ^ 2) =
        fun p ↦ (f1 p + f2 p) + f3 p := funext fun p ↦ by
      simp only [f1, f2, f3]
      rw [div_pow, add_sq, mul_pow, mul_pow, Real.sq_sqrt hchiHat_nn]; ring
    have hf12 : Integrable (fun p : ℝ × ℝ ↦ f1 p + f2 p)
        ((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) :=
      (hw2_ngb.const_mul _).add (hξw_ngb.const_mul _)
    rw [heq, integral_add hf12 (hξ2_ngb.const_mul _),
      integral_add (hw2_ngb.const_mul _) (hξw_ngb.const_mul _)]
    simp only [integral_const_mul, hw_sq, hξw, hξ_sq]
    dsimp [q, qHat]; ring
  have hm_val : m = ∫ r : (ℝ × ℝ) × ℝ,
      dkoEffectiveW qHat mHat chiHat vHat 0 r.1.1 r.2 r.1.2 * r.2
      ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) := by
    obtain ⟨_, _, hprod_mul⟩ := integrable_dkoEffectiveW_prod_data hρ qHat mHat chiHat vHat 0
    rw [integral_triple_prod_eq_iterated hρ
      (fun ξ w₀ η ↦ dkoEffectiveW qHat mHat chiHat vHat 0 ξ w₀ η * w₀) hprod_mul]
    simp_rw [integral_mul_const, hη_int]
    let g1 := fun p : ℝ × ℝ ↦ (mHat / qHat) * p.2 ^ 2
    let g2 := fun p : ℝ × ℝ ↦ (Real.sqrt chiHat / qHat) * (p.1 * p.2)
    have heq : (fun p : ℝ × ℝ ↦ (mHat * p.2 + Real.sqrt chiHat * p.1) / qHat * p.2) =
        fun p ↦ g1 p + g2 p := funext fun p ↦ by simp only [g1, g2]; ring
    rw [heq, integral_add (hw2_ngb.const_mul _) (hξw_ngb.const_mul _)]
    simp only [integral_const_mul, hw_sq, hξw]; dsimp [m, qHat]; ring
  have hχ_const : ∀ r : (ℝ × ℝ) × ℝ, deriv (fun h ↦ (1 / qHat) * Real.softThreshold 0 h)
      (dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2) = 1 / qHat := fun r ↦ by
    rw [deriv_inv_mul_softThreshold hq_pos.ne' le_rfl]; simp
  have hχ_val : χ = ∫ r : (ℝ × ℝ) × ℝ,
      deriv (fun h ↦ (1 / qHat) * Real.softThreshold 0 h)
        (dkoLocalField mHat chiHat vHat r.1.1 r.2 r.1.2)
      ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussBernoulliMeasure ρ)) := by
    simp_rw [hχ_const, integral_const]; simp [Measure.real, χ, qHat]
  have hv_val : v = ∫ p : ℝ × ℝ,
      ((∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat 0 p.1 p.2 η ^ 2 ∂(gaussianReal 0 1)) -
        (∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat 0 p.1 p.2 η ∂(gaussianReal 0 1)) ^ 2)
      ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := by
    have hslice : ∀ p : ℝ × ℝ,
        (∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat 0 p.1 p.2 η ^ 2 ∂(gaussianReal 0 1)) -
          (∫ η : ℝ, dkoEffectiveW qHat mHat chiHat vHat 0 p.1 p.2 η ∂(gaussianReal 0 1)) ^ 2 =
          vHat / qHat ^ 2 := fun p ↦ by
      rw [hη_int]; simp_rw [dkoEffectiveW_zero_lam, dkoLocalField_def]
      have hfun : (fun η : ℝ ↦
          ((1 / qHat) * (mHat * p.2 + Real.sqrt chiHat * p.1 + Real.sqrt vHat * η)) ^ 2) =
          fun η ↦ ((mHat * p.2 + Real.sqrt chiHat * p.1) / qHat +
            (Real.sqrt vHat / qHat) * η) ^ 2 := funext fun η ↦ by ring_nf
      have hsq : Real.sqrt vHat ^ 2 = vHat := Real.sq_sqrt hvHat_nn
      rw [hfun, integral_sq_add_const_gaussianReal, div_pow, div_pow, hsq]; ring
    simp_rw [hslice, integral_const]; simp [Measure.real, v, qHat]
  have hvTilde_val : vTilde = ∫ ηTilde : ℝ, dkoEffectiveWtilde qHat vTildeHat 0 ηTilde ^ 2
      ∂(gaussianReal 0 1) := by
    simp_rw [dkoEffectiveWtilde_zero_lam, dkoKnockoffField_def]
    have hfun : (fun ηTilde : ℝ ↦ ((1 / qHat) * (Real.sqrt vTildeHat * ηTilde)) ^ 2) =
        fun ηTilde ↦ (0 + (Real.sqrt vTildeHat / qHat) * ηTilde) ^ 2 := funext fun _ ↦ by ring_nf
    rw [hfun, integral_sq_add_const_gaussianReal, zero_pow two_ne_zero, zero_add, div_pow,
      Real.sq_sqrt hvTildeHat_nn]
  have hχT_const : ∀ ηTilde : ℝ, deriv (fun h ↦ (1 / qHat) * Real.softThreshold 0 h)
      (dkoKnockoffField vTildeHat ηTilde) = 1 / qHat := fun _ ↦ by
    rw [deriv_inv_mul_softThreshold hq_pos.ne' le_rfl]; simp
  have hχTilde_val : χ = ∫ ηTilde : ℝ,
      deriv (fun h ↦ (1 / qHat) * Real.softThreshold 0 h) (dkoKnockoffField vTildeHat ηTilde)
      ∂(gaussianReal 0 1) := by
    simp_rw [hχT_const, integral_const]; simp [Measure.real, χ, qHat]
  exact ⟨hq_eq, hq_eq, hchiHat_eq, hvHat_eq, rfl, hq_val, hm_val, hχ_val, hv_val, hvTilde_val,
    hχTilde_val⟩

/-- Joint non-vacuity and exact closed-form solution at $\lambda = 0$ for $\alpha > 2$,
$\rho \in [0, 1]$, and $\Delta \ge 0$. -/
theorem exists_satisfiesDKOSelfConsistentEqs_lam_zero {α ρ Δ : ℝ} (hα : 2 < α)
    (hρ : ρ ∈ Set.Icc 0 1) (hΔ : 0 ≤ Δ) :
    ∃ qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde : ℝ,
      0 < qHat ∧ qHat = α - 2 ∧ qTildeHat = qHat ∧ mHat = qHat ∧
      m = ρ ∧ q = ρ + chiHat / qHat ^ 2 ∧
      v = vHat / qHat ^ 2 ∧ vTilde = vTildeHat / qHat ^ 2 ∧
      chiHat = qHat ^ 2 * Δ / (α - 1) ∧ vHat = qHat * Δ / (α - 1) ∧
      vTildeHat = qHat * Δ ∧ χ = 1 / qHat ∧ χTilde = 1 / qHat ∧
      SatisfiesDKOSelfConsistentEqs α ρ Δ 0
        qHat qTildeHat mHat chiHat vHat vTildeHat q m χ v vTilde χTilde := by
  let qHat : ℝ := α - 2
  have hq_pos : 0 < qHat := by dsimp [qHat]; linarith
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hsrc := satisfiesDKOSelfConsistentEqsSource_lam_zero (mHat := qHat) hα hρ hΔ
  dsimp at hsrc
  let chiHat := (α - 2) ^ 2 / (α - 1) * ((qHat / (α - 2) - 1) ^ 2 * ρ + Δ)
  let vHat := chiHat / (α - 2)
  let vTildeHat := chiHat + vHat
  let q := (qHat ^ 2 * ρ + chiHat) / (α - 2) ^ 2
  let m := (qHat / (α - 2)) * ρ
  let χ := 1 / (α - 2)
  let v := vHat / (α - 2) ^ 2
  let vTilde := vTildeHat / (α - 2) ^ 2
  have hchiHat_eq : chiHat = qHat ^ 2 * Δ / (α - 1) := by
    dsimp [chiHat, qHat]; rw [div_self hq_pos.ne']; ring
  have hvHat_eq : vHat = qHat * Δ / (α - 1) := by
    dsimp [vHat]; rw [hchiHat_eq]; change qHat ^ 2 * Δ / (α - 1) / qHat = qHat * Δ / (α - 1)
    field_simp [hq_pos.ne', hα1_ne]
  have hvTildeHat_eq : vTildeHat = qHat * Δ := by
    dsimp [vTildeHat]; rw [hchiHat_eq, hvHat_eq]; field_simp [hα1_ne]; ring
  have hm_eq : m = ρ := by dsimp [m, qHat]; rw [div_self hq_pos.ne', one_mul]
  have hq_eq : q = ρ + chiHat / qHat ^ 2 := by dsimp [q, qHat]; field_simp [hq_pos.ne']
  exact ⟨qHat, qHat, qHat, chiHat, vHat, vTildeHat, q, m, χ, v, vTilde, χ,
    hq_pos, rfl, rfl, rfl, hm_eq, hq_eq, rfl, rfl, hchiHat_eq, hvHat_eq, hvTildeHat_eq, rfl, rfl,
    hsrc.1, hsrc⟩

/-- **Erratum 3 witness (`main.tex` line 657)**:
omitting $\hat{m}_{\mathrm{dKO}} = \alpha / (1 + \chi_{\mathrm{dKO}} + \tilde{\chi}_{\mathrm{dKO}})$

leaves $\hat{m}_{\mathrm{dKO}}$ underdetermined in `SatisfiesDKOSelfConsistentEqsSource`: for
every $\alpha > 2$, $\rho \in [0, 1]$, and $\Delta \ge 0$,
both $\hat{m}_{\mathrm{dKO}} = \alpha - 2$
and $\hat{m}_{\mathrm{dKO}} = 0$ solve the verbatim equations, while only $\alpha - 2$ solves
`SatisfiesDKOSelfConsistentEqs`. -/
theorem erratum_dko_mHat_underdetermined {α ρ Δ : ℝ} (hα : 2 < α) (hρ : ρ ∈ Set.Icc 0 1)
    (hΔ : 0 ≤ Δ) :
    ∃ qHat qTildeHat mHat₁ mHat₂ chiHat₁ chiHat₂ vHat₁ vHat₂ vTildeHat₁ vTildeHat₂
      q₁ q₂ m₁ m₂ χ v₁ v₂ vTilde₁ vTilde₂ χTilde : ℝ,
      0 < qHat ∧ mHat₁ ≠ mHat₂ ∧
      SatisfiesDKOSelfConsistentEqs α ρ Δ 0
        qHat qTildeHat mHat₁ chiHat₁ vHat₁ vTildeHat₁ q₁ m₁ χ v₁ vTilde₁ χTilde ∧
      SatisfiesDKOSelfConsistentEqsSource α ρ Δ 0
        qHat qTildeHat mHat₂ chiHat₂ vHat₂ vTildeHat₂ q₂ m₂ χ v₂ vTilde₂ χTilde ∧
      ¬ SatisfiesDKOSelfConsistentEqs α ρ Δ 0
        qHat qTildeHat mHat₂ chiHat₂ vHat₂ vTildeHat₂ q₂ m₂ χ v₂ vTilde₂ χTilde := by
  let qHat : ℝ := α - 2
  let χ : ℝ := 1 / (α - 2)
  let chiHat₁ := (α - 2) ^ 2 / (α - 1) * ((qHat / (α - 2) - 1) ^ 2 * ρ + Δ)
  let vHat₁ := chiHat₁ / (α - 2)
  let vTildeHat₁ := chiHat₁ + vHat₁
  let q₁ := (qHat ^ 2 * ρ + chiHat₁) / (α - 2) ^ 2
  let m₁ := (qHat / (α - 2)) * ρ
  let v₁ := vHat₁ / (α - 2) ^ 2
  let vTilde₁ := vTildeHat₁ / (α - 2) ^ 2
  let chiHat₂ := (α - 2) ^ 2 / (α - 1) * (((0 : ℝ) / (α - 2) - 1) ^ 2 * ρ + Δ)
  let vHat₂ := chiHat₂ / (α - 2)
  let vTildeHat₂ := chiHat₂ + vHat₂
  let q₂ := ((0 : ℝ) ^ 2 * ρ + chiHat₂) / (α - 2) ^ 2
  let m₂ := ((0 : ℝ) / (α - 2)) * ρ
  let v₂ := vHat₂ / (α - 2) ^ 2
  let vTilde₂ := vTildeHat₂ / (α - 2) ^ 2
  have hq_pos : 0 < qHat := by dsimp [qHat]; linarith
  have h1 := satisfiesDKOSelfConsistentEqsSource_lam_zero (mHat := qHat) hα hρ hΔ
  have h2 := satisfiesDKOSelfConsistentEqsSource_lam_zero (mHat := 0) hα hρ hΔ
  dsimp at h1 h2
  refine ⟨qHat, qHat, qHat, 0, chiHat₁, chiHat₂, vHat₁, vHat₂, vTildeHat₁, vTildeHat₂,
    q₁, q₂, m₁, m₂, χ, v₁, v₂, vTilde₁, vTilde₂, χ, hq_pos, hq_pos.ne', ⟨h1.1, h1⟩, h2, ?_⟩
  intro hrep
  have hm := hrep.1
  rw [← hrep.2.1] at hm
  exact hq_pos.ne' hm.symm

end SelfConsistentEquations

end Papers.arxiv_2408_16799

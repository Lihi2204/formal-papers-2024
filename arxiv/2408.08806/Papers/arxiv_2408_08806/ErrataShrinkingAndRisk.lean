module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2408_08806.ConcentrationBounds
public import Papers.arxiv_2408_08806.NormalLocation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples Documenting Statement Discrepancies (Parts 3 and 4)

Self-contained counterexamples under standard Lean axioms on genuine statistical-model carriers
(`ProbabilityTheory.gaussianReal`, `Measure.pi`, `centeredGibbsPosterior`, and
`normalLocationRisk`) documenting Discrepancies 3 and 4 from the formalization of McLatchie, Fong,
Frazier, and Knoblauch (`arXiv:2408.08806`).

## Main declarations

* `Papers.arxiv_2408_08806.HasSingleRadiusLossDecay`,
  `Papers.arxiv_2408_08806.errata_lemma5_single_radius_counterexample`:
  a 1D Gaussian prior and i.i.d. $\mathcal{N}(0, 1)^{\otimes n}$ data-generating law together with
  an empirical loss satisfying the single-radius decay condition `HasSingleRadiusLossDecay` and
  `HasPriorKLVNeighborhoodMass`, yet whose `centeredGibbsPosterior` tail outside
  $K_{\mathrm{mult}} \varepsilon_n$ exceeds $C_0 \exp(-n K_{\mathrm{mult}}^2 c \tau_n
  \varepsilon_n^2 / 2)$ for all sufficiently large `n` and every sample `y` (hence with probability
  `1`).
* `Papers.arxiv_2408_08806.errata_supp_normal_risk_finite_prior`:
  exact evaluation of the integrated predictive Kullback–Leibler risk at `n = 1, τ = 1, σ₀ = 1`
  showing that the exact risk `(1 / 2) * log (3 / 2) - 1 / 12` differs from the finite-prior
  expression with un-squared coefficient `τ * σ_n^2` by `-1 / 12`.

## Source correspondence

* `tex/supp.tex` (`arXiv:2408.08806`):
  Assumption 3 (`\label{ass:concentration_alt1}`, lines 207–212), Lemma 5 (`\label{lem:extra_conv}`,
  lines 306–343), and finite-prior Normal location risk calculation (Section B.1, lines 360–380).

## Formalization Notes

* **Discrepancy 3 (`supp.tex` lines 207–212 and 306–312)**: the
  single-sequence decay condition at $r = s_n$ stated in Assumption 3 does not imply
  concentration at the larger rate $\varepsilon_n = \max(s_n, t_n^{1/2})$ unless decay is also
  assumed along radii $r_n \ge s_n$.
* **Discrepancy 4 (`supp.tex` lines 375–376)**: in the finite-prior Normal location risk formula,
  $\mathbb{E}[\mu_n^2] = n \tau^2 \sigma_n^4$ for $\mu_0 = 0, \sigma = 1$ (since
  $\mathbb{E}[\bar{y}_{1:n}^2] = 1 / n$), whereas writing $1 + \tau \sigma_n^2$ in the numerator
  misses a factor $\tau \sigma_n^2$ and yields a strictly different value at $n = 1, \tau = 1,
  \sigma_0 = 1$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08806

/-! ### 1. Discrepancy 3: Single-Radius Decay at s_n Does Not Suffice for Lemma 5 -/

section Discrepancy3

/-- Single-radius empirical-objective decay at scale `s n` only, without quantifying over larger
radii `r n ≥ s n`. -/
structure HasSingleRadiusLossDecay {Θ : Type*} {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]
    (P : ∀ n : ℕ, Measure (Yn n)) (Ln : ∀ n : ℕ, Yn n → Θ → ℝ)
    (d : Θ → Θ → ℝ) (θStar : Θ) (τSeq s : ℕ → ℝ) (c₁ : ℝ) : Prop where
  /-- Strict positivity of `c₁`. -/
  c₁_pos : 0 < c₁
  /-- Strict positivity of `s n`. -/
  s_pos : ∀ n : ℕ, 0 < s n
  /-- Vanishing of `s n → 0`. -/
  tendsto_s : Tendsto s atTop (nhds 0)
  /-- Strict positivity of `τSeq n`. -/
  τSeq_pos : ∀ n : ℕ, 0 < τSeq n
  /-- Divergence of `n * s n ^ 2 * τSeq n → ∞`. -/
  tendsto_scaled : Tendsto (fun n : ℕ ↦ (n : ℝ) * s n ^ 2 * τSeq n) atTop atTop
  /-- Single-radius vanishing probability of objective excess beyond radius `s n`. -/
  single_radius_decay :
    Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
      ∃ θ : Θ, s n ≤ d θ θStar ∧
        -(c₁ * (n : ℝ) * s n ^ 2 * τSeq n) <
          (n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)}) atTop (nhds 0)

/-- Characterization of `HasSingleRadiusLossDecay`. -/
@[simp, grind =] theorem hasSingleRadiusLossDecay_iff {Θ : Type*} {Yn : ℕ → Type*}
    [∀ n, MeasurableSpace (Yn n)] {P : ∀ n : ℕ, Measure (Yn n)}
    {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τSeq s : ℕ → ℝ} {c₁ : ℝ} :
    HasSingleRadiusLossDecay P Ln d θStar τSeq s c₁ ↔
      0 < c₁ ∧ (∀ n : ℕ, 0 < s n) ∧ Tendsto s atTop (nhds 0) ∧ (∀ n : ℕ, 0 < τSeq n) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * s n ^ 2 * τSeq n) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
        ∃ θ : Θ, s n ≤ d θ θStar ∧
          -(c₁ * (n : ℝ) * s n ^ 2 * τSeq n) <
            (n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)}) atTop (nhds 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

private noncomputable def errataTau (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))

private noncomputable def errataS (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) ^ (-(3 / 8 : ℝ))

private noncomputable def errataT (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))

private noncomputable def errataClippedObs (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  if h : 0 < n then (if |y ⟨0, h⟩| ≤ 1 then y ⟨0, h⟩ else 0) else 0

private lemma errataClippedObs_abs_le_one (n : ℕ) (y : Fin n → ℝ) :
    |errataClippedObs n y| ≤ 1 := by
  rw [errataClippedObs]
  split_ifs with h1 h2
  · exact h2
  · norm_num
  · norm_num

private lemma measurable_errataClippedObs (n : ℕ) : Measurable (errataClippedObs n) := by
  by_cases h : 0 < n
  · have heq : errataClippedObs n = fun y ↦ if |y ⟨0, h⟩| ≤ 1 then y ⟨0, h⟩ else 0 := by
      ext y; simp [errataClippedObs, h]
    rw [heq]
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _))
      measurable_const) (measurable_pi_apply _) measurable_const
  · have heq : errataClippedObs n = fun _ ↦ 0 := by
      ext y; simp [errataClippedObs, h]
    rw [heq]
    exact measurable_const

private lemma integral_errataClippedObs (n : ℕ) :
    ∫ y : Fin n → ℝ, errataClippedObs n y ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 0 := by
  by_cases hn : 0 < n
  · let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let φ : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then x else 0
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) ⟨0, hn⟩
    have heq : (fun y : Fin n → ℝ ↦ errataClippedObs n y) = fun y ↦ φ (y ⟨0, hn⟩) := by
      ext y; simp [errataClippedObs, hn, φ]
    have hmap : ∫ y : Fin n → ℝ, errataClippedObs n y ∂P = ∫ x : ℝ, φ x ∂(gaussianReal 0 1) := by
      rw [heq]
      have h1 : (∫ x : ℝ, φ x ∂(Measure.map (Function.eval ⟨0, hn⟩) P)) =
          ∫ y : Fin n → ℝ, φ (Function.eval ⟨0, hn⟩ y) ∂P :=
        integral_map (measurable_pi_apply (⟨0, hn⟩ : Fin n)).aemeasurable
          hφ_meas.aestronglyMeasurable
      rw [← hmp.map_eq, h1]
    rw [hmap, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hodd : (fun x : ℝ ↦ gaussianPDFReal 0 1 (-x) • φ (-x)) =
        fun x : ℝ ↦ -(gaussianPDFReal 0 1 x • φ x) := by
      ext x
      have hpdf : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
        simp [gaussianPDFReal_def]
      rw [hpdf]
      dsimp only [φ]
      rw [abs_neg]
      split_ifs <;> simp [smul_eq_mul]
    have hself := integral_neg_eq_self (fun x : ℝ ↦ gaussianPDFReal 0 1 x • φ x) volume
    rw [hodd, integral_neg] at hself
    linarith
  · simp [errataClippedObs, hn]

private noncomputable def errataDecayCounterLoss (n : ℕ) (y : Fin n → ℝ) (θ : ℝ) : ℝ :=
  if |θ| ≤ √(errataT n) then -θ ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y
  else -(errataS n) ^ 2

private lemma errataDecayCounterLoss_at_zero (n : ℕ) (y : Fin n → ℝ) :
    errataDecayCounterLoss n y 0 = 0 := by
  dsimp [errataDecayCounterLoss]
  rw [abs_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (Real.sqrt_nonneg _) h)]
  ring

private lemma errataDecayCounterLoss_diff_le_inv (n : ℕ) (hn : 1 ≤ n) (y : Fin n → ℝ) (θ : ℝ) :
    errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0 ≤ (1 / 4 : ℝ) * (n : ℝ)⁻¹ := by
  rw [errataDecayCounterLoss_at_zero, sub_zero]
  dsimp [errataDecayCounterLoss]
  split_ifs
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : 0 ≤ (θ - (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * errataClippedObs n y) ^ 2 :=
      sq_nonneg _
    have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1
        by norm_num, Real.rpow_neg_one]
    have hobs : errataClippedObs n y ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (errataClippedObs_abs_le_one n y) 2
      rwa [sq_abs, one_pow] at this
    nlinarith [hsq, hpow, hobs, inv_nonneg.mpr hn_pos.le]
  · exact le_trans (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma errataDecayCounterLoss_single_radius_le (n : ℕ) (hn : 256 ≤ n)
    (y : Fin n → ℝ) {θ : ℝ} (hθ : errataS n ≤ dist θ 0) :
    errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0 ≤ -(1 / 2 : ℝ) * errataS n ^ 2 := by
  rw [errataDecayCounterLoss_at_zero, sub_zero]
  rw [Real.dist_eq, sub_zero] at hθ
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hs_pos : 0 < errataS n := Real.rpow_pos_of_pos (by positivity) _
  dsimp [errataDecayCounterLoss]
  split_ifs with hle
  · have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn18 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have hle_p := Real.rpow_le_rpow (by positivity) hn_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [h256, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hle_p
      norm_num at hle_p; exact hle_p
    have hns : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) * errataS n := by
      rw [errataS, max_eq_left (by omega : 1 ≤ n)]
      have hsplit : (n : ℝ) ^ (-(3 / 8 : ℝ)) =
          (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      rw [hsplit]
      nlinarith [Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))]
    have hobs : |errataClippedObs n y| ≤ 1 := errataClippedObs_abs_le_one n y
    have hlin : (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y ≤ (1 / 2 : ℝ) * θ ^ 2 := by
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * |θ| * |errataClippedObs n y| := by
        have := le_abs_self ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y)
        rwa [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at this
      have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * |θ| * |errataClippedObs n y| ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * |θ| :=
        mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (abs_nonneg θ)) hobs
      have h3 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * |θ| ≤ (1 / 2 : ℝ) * errataS n * |θ| :=
        mul_le_mul_of_nonneg_right hns (abs_nonneg θ)
      have h4 : (1 / 2 : ℝ) * errataS n * |θ| ≤ (1 / 2 : ℝ) * θ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ (1 / 2 : ℝ) * |θ|)
        nlinarith [sq_abs θ]
      linarith
    have hsq_s : errataS n ^ 2 ≤ θ ^ 2 := by
      have := pow_le_pow_left₀ hs_pos.le hθ 2
      rwa [sq_abs] at this
    linarith
  · have := sq_nonneg (errataS n); linarith

private lemma gaussianReal_centered_interval_real_ge (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 * (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ))) * r ≤
      (gaussianReal 0 1).real (Icc (-r) r) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [measureReal_def, gaussianReal_apply 0 h1 (Icc (-r) r)]
  simp_rw [gaussianPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hpt : ∀ᵐ x ∂volume.restrict (Icc (-r) r),
      (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ)) ≤ gaussianPDFReal 0 1 x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [gaussianPDFReal_def]
    dsimp only; simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ 1 := by
      have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have := pow_le_pow_left₀ (abs_nonneg x) habs 2
      rwa [sq_abs, one_pow] at this
    linarith
  have hle : ∫ _ in Icc (-r) r, (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ)) ≤
      ∫ x in Icc (-r) r, gaussianPDFReal 0 1 x :=
    integral_mono_ae (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (integrable_gaussianPDFReal 0 1).integrableOn hpt
  rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by linarith)] at hle
  linarith

private lemma gaussianReal_zero_one_Ioi_one_pos :
    0 < (gaussianReal 0 1).real (Ioi (1 : ℝ)) := by
  have hsub : Icc (2 : ℝ) 3 ⊆ Ioi (1 : ℝ) := fun x hx ↦ by
    simp only [mem_Icc, mem_Ioi] at hx ⊢; linarith [hx.1]
  have hmono : (gaussianReal 0 1).real (Icc (2 : ℝ) 3) ≤
      (gaussianReal 0 1).real (Ioi (1 : ℝ)) := measureReal_mono hsub
  have hpos_icc : 0 < (gaussianReal 0 1).real (Icc (2 : ℝ) 3) := by
    rw [measureReal_def, gaussianReal_apply 0 one_ne_zero (Icc (2 : ℝ) 3)]
    simp_rw [gaussianPDF_def]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
        (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
    have hpt : ∀ᵐ x ∂volume.restrict (Icc (2 : ℝ) 3),
        (√(2 * π))⁻¹ * Real.exp (-(9 / 2 : ℝ)) ≤ gaussianPDFReal 0 1 x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [gaussianPDFReal_def]
      dsimp only; simp only [NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : x ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
      linarith
    have hle : ∫ _ in Icc (2 : ℝ) 3, (√(2 * π))⁻¹ * Real.exp (-(9 / 2 : ℝ)) ≤
        ∫ x in Icc (2 : ℝ) 3, gaussianPDFReal 0 1 x :=
      integral_mono_ae (integrableOn_const (by rw [volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        (integrable_gaussianPDFReal 0 1).integrableOn hpt
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by norm_num)] at hle
    have hc_pos : 0 < (√(2 * π))⁻¹ * Real.exp (-(9 / 2 : ℝ)) := by positivity
    linarith
  exact lt_of_lt_of_le hpos_icc hmono

private lemma errata_hasSingleRadiusLossDecay :
    HasSingleRadiusLossDecay
      (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      errataDecayCounterLoss dist 0 errataTau errataS (1 / 4 : ℝ) := by
  refine ⟨by norm_num, fun n ↦ Real.rpow_pos_of_pos (by positivity) _, ?_,
    fun n ↦ Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩
  · have hnat : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hnat
  · have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [errataS, errataTau, max_eq_left hn, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    symm
    calc (n : ℝ) * (n : ℝ) ^ (-(3 / 8 : ℝ) * ((2 : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) *
            ((n : ℝ) ^ (-(3 / 8 : ℝ) * ((2 : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(3 / 8 : ℝ) * ((2 : ℕ) : ℝ) + -(1 / 8 : ℝ))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (1 / 8 : ℝ) := by congr 1; norm_num
  · have hzero : ∀ᶠ n : ℕ in atTop,
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          {y : Fin n → ℝ | ∃ θ : ℝ, errataS n ≤ dist θ 0 ∧
            -((1 / 4 : ℝ) * (n : ℝ) * errataS n ^ 2 * errataTau n) <
              (n : ℝ) * errataTau n *
                (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)} = 0 := by
      filter_upwards [eventually_ge_atTop 256] with n hn
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hτ_pos : 0 < errataTau n := Real.rpow_pos_of_pos (by positivity) _
      have hs_pos : 0 < errataS n := Real.rpow_pos_of_pos (by positivity) _
      have hempty :
          {y : Fin n → ℝ | ∃ θ : ℝ, errataS n ≤ dist θ 0 ∧
            -((1 / 4 : ℝ) * (n : ℝ) * errataS n ^ 2 * errataTau n) <
              (n : ℝ) * errataTau n *
                (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
        intro θ hθ
        have hle := errataDecayCounterLoss_single_radius_le n hn y hθ
        have h1 : (n : ℝ) * errataTau n *
            (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0) ≤
            (n : ℝ) * errataTau n * (-(1 / 2 : ℝ) * errataS n ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        have h2 : (n : ℝ) * errataTau n * (-(1 / 2 : ℝ) * errataS n ^ 2) ≤
            -((1 / 4 : ℝ) * (n : ℝ) * errataS n ^ 2 * errataTau n) := by
          have : 0 ≤ (n : ℝ) * errataTau n * errataS n ^ 2 := by positivity
          linarith
        exact h1.trans h2
      rw [hempty, measureReal_empty]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)

private lemma errata_hasPriorKLVNeighborhoodMass :
    HasPriorKLVNeighborhoodMass (gaussianReal 0 1)
      (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      errataDecayCounterLoss (fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2) (fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2)
      0 errataTau errataT := by
  have hsqrt_le_one : ∀ {n : ℕ}, 1 ≤ n → √(errataT n) ≤ 1 := fun {n} hn ↦ by
    have ht_le : errataT n ≤ 1 := by
      rw [errataT, max_eq_left hn]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt ht_le
  have hmem_iff : ∀ (n : ℕ) (θ : ℝ),
      θ ∈ klvNeighborhood (fun θ₁ θ₂ : ℝ ↦ (θ₁ - θ₂) ^ 2)
        (fun θ₁ θ₂ : ℝ ↦ (θ₁ - θ₂) ^ 2) 0 (errataT n) ↔ |θ| ≤ √(errataT n) := fun n θ ↦ by
    rw [mem_klvNeighborhood_iff]
    simp only [zero_sub, neg_sq, max_self]
    rw [← Real.sqrt_sq_eq_abs]
    have ht_nn : 0 ≤ errataT n := Real.rpow_nonneg (by positivity) _
    exact ⟨fun h ↦ Real.sqrt_le_sqrt h, fun h ↦ by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (θ ^ 2)) h 2
      rw [Real.sq_sqrt (sq_nonneg θ), Real.sq_sqrt ht_nn] at hsq
      exact hsq⟩
  refine ⟨fun n ↦ Real.rpow_pos_of_pos (by positivity) _, ?_, ?_, by fun_prop, by fun_prop,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnat : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat
  · have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
    refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [errataT, errataTau, max_eq_left hn]
    symm
    calc (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))
        = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + -(1 / 8 : ℝ))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (3 / 8 : ℝ) := by congr 1; norm_num
  · intro n
    have hL : (fun p : ℝ × (Fin n → ℝ) ↦
        errataDecayCounterLoss n p.2 0 - errataDecayCounterLoss n p.2 p.1) =
        fun p : ℝ × (Fin n → ℝ) ↦ -(if |p.1| ≤ √(errataT n) then
          -p.1 ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ)) * p.1 * errataClippedObs n p.2
        else -(errataS n) ^ 2) := by
      ext ⟨θ, y⟩; rw [errataDecayCounterLoss_at_zero, zero_sub]; rfl
    rw [hL]
    have hclip : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ errataClippedObs n p.2) :=
      (measurable_errataClippedObs n).comp measurable_snd
    exact (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_fst)
      measurable_const) (by fun_prop) measurable_const).neg
  · intro n hn y
    have hmeas : Measurable (fun θ : ℝ ↦
        Real.exp ((n : ℝ) * errataTau n *
          (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0))) := by
      have heq : (fun θ : ℝ ↦ Real.exp ((n : ℝ) * errataTau n *
            (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0))) =
          fun θ : ℝ ↦ Real.exp ((n : ℝ) * errataTau n * (if |θ| ≤ √(errataT n) then
            -θ ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y
          else -(errataS n) ^ 2)) := by
        ext θ; rw [errataDecayCounterLoss_at_zero, sub_zero]; rfl
      rw [heq]
      have hm_in : Measurable (fun θ : ℝ ↦
          if |θ| ≤ √(errataT n) then
            -θ ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y
          else -(errataS n) ^ 2) :=
        Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
          (by fun_prop) measurable_const
      exact (measurable_const.mul hm_in).exp
    refine (integrable_const (Real.exp ((1 / 4 : ℝ) * errataTau n))).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hle := errataDecayCounterLoss_diff_le_inv n hn y θ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hτ_pos : 0 < errataTau n := Real.rpow_pos_of_pos (by positivity) _
    calc (n : ℝ) * errataTau n *
          (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)
        ≤ (n : ℝ) * errataTau n * ((1 / 4 : ℝ) * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / 4 : ℝ) * errataTau n := by
          have := hn_pos.ne'; field_simp
  · intro n hn θ hθ
    have hle : |θ| ≤ √(errataT n) := (hmem_iff n θ).mp hθ
    have heq : (fun y : Fin n → ℝ ↦
        errataDecayCounterLoss n y 0 - errataDecayCounterLoss n y θ) =
        fun y : Fin n → ℝ ↦ θ ^ 2 - (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y := by
      ext y; rw [errataDecayCounterLoss_at_zero, zero_sub, errataDecayCounterLoss, ite_eq_left hle]
      ring
    rw [heq]
    have hmeas : Measurable (fun y : Fin n → ℝ ↦
        θ ^ 2 - (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) :=
      measurable_const.sub (measurable_const.mul (measurable_errataClippedObs n))
    refine (integrable_const (θ ^ 2 + (n : ℝ) ^ (-(1 / 2 : ℝ)) * |θ|)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_sub (θ ^ 2) ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y)
    have h2 : |(n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y| ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * |θ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (abs_nonneg θ)) (errataClippedObs_abs_le_one n y)
    rw [abs_of_nonneg (sq_nonneg θ)] at h1
    linarith
  · intro n hn θ hθ
    have hle : |θ| ≤ √(errataT n) := (hmem_iff n θ).mp hθ
    have heq : (fun y : Fin n → ℝ ↦
        errataDecayCounterLoss n y 0 - errataDecayCounterLoss n y θ) =
        fun y : Fin n → ℝ ↦ θ ^ 2 - (n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y := by
      ext y; rw [errataDecayCounterLoss_at_zero, zero_sub, errataDecayCounterLoss, ite_eq_left hle]
      ring
    rw [heq]
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    have hclip_int : Integrable (errataClippedObs n) P :=
      (integrable_const (1 : ℝ)).mono' (measurable_errataClippedObs n).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact errataClippedObs_abs_le_one n y)
    rw [integral_sub (integrable_const _) (hclip_int.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_errataClippedObs n, mul_zero, sub_zero,
      zero_sub, neg_sq]
  · intro n hn θ hθ
    have hle : |θ| ≤ √(errataT n) := (hmem_iff n θ).mp hθ
    have heq : (fun y : Fin n → ℝ ↦
        ((errataDecayCounterLoss n y 0 - errataDecayCounterLoss n y θ) - (0 - θ) ^ 2) ^ 2) =
        fun y : Fin n → ℝ ↦
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2 := by
      ext y; rw [errataDecayCounterLoss_at_zero, zero_sub, errataDecayCounterLoss, ite_eq_left hle]
      ring_nf
    rw [heq]
    have hmeas : Measurable (fun y : Fin n → ℝ ↦
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2) :=
      (measurable_const.mul (measurable_errataClippedObs n)).pow_const 2
    refine (integrable_const ((n : ℝ)⁻¹ * θ ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1
        by norm_num, Real.rpow_neg_one]
    have hobs : errataClippedObs n y ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (errataClippedObs_abs_le_one n y) 2
      rwa [sq_abs, one_pow] at this
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) hobs
  · intro n hn θ hθ
    have hle : |θ| ≤ √(errataT n) := (hmem_iff n θ).mp hθ
    have heq : (fun y : Fin n → ℝ ↦
        ((errataDecayCounterLoss n y 0 - errataDecayCounterLoss n y θ) - (0 - θ) ^ 2) ^ 2) =
        fun y : Fin n → ℝ ↦
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2 := by
      ext y; rw [errataDecayCounterLoss_at_zero, zero_sub, errataDecayCounterLoss, ite_eq_left hle]
      ring_nf
    rw [heq]
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1
        by norm_num, Real.rpow_neg_one]
    have hpt : ∀ y : Fin n → ℝ,
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2 ≤ (n : ℝ)⁻¹ * θ ^ 2 := by
      intro y
      rw [mul_pow, mul_pow, hpow]
      have hobs : errataClippedObs n y ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (errataClippedObs_abs_le_one n y) 2
        rwa [sq_abs, one_pow] at this
      exact mul_le_of_le_one_right (by positivity) hobs
    have hint_lhs : Integrable (fun y : Fin n → ℝ ↦
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2) P :=
      (integrable_const ((n : ℝ)⁻¹ * θ ^ 2)).mono'
        ((measurable_const.mul (measurable_errataClippedObs n)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
    have hint_le : ∫ y, ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2 ∂P ≤
        (n : ℝ)⁻¹ * θ ^ 2 := by
      refine (integral_mono hint_lhs (integrable_const _) hpt).trans_eq ?_
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (n : ℝ) * ∫ y, ((n : ℝ) ^ (-(1 / 2 : ℝ)) * θ * errataClippedObs n y) ^ 2 ∂P
        ≤ (n : ℝ) * ((n : ℝ)⁻¹ * θ ^ 2) := mul_le_mul_of_nonneg_left hint_le hn_pos.le
      _ = θ ^ 2 := by have := hn_pos.ne'; field_simp
      _ = (0 - θ) ^ 2 := by simp
  · refine ⟨2 * (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ)), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hset : klvNeighborhood (fun θ₁ θ₂ : ℝ ↦ (θ₁ - θ₂) ^ 2)
        (fun θ₁ θ₂ : ℝ ↦ (θ₁ - θ₂) ^ 2) 0 (errataT n) = Icc (-√(errataT n)) (√(errataT n)) := by
      ext θ; rw [hmem_iff n θ, mem_Icc, abs_le]
    rw [hset]
    have hr_nn : 0 ≤ √(errataT n) := Real.sqrt_nonneg _
    have hmass := gaussianReal_centered_interval_real_ge (√(errataT n)) hr_nn (hsqrt_le_one hn)
    have hsqrt_eq : √(errataT n) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [errataT, max_eq_left hn, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hscaled : (n : ℝ) * errataTau n * errataT n = (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [errataT, errataTau, max_eq_left hn]
      calc (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Real.rpow_one, mul_assoc]
        _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ) + -(1 / 2 : ℝ))) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (3 / 8 : ℝ) := by congr 1; norm_num
    have hexp_le : Real.exp (-2 * (n : ℝ) * errataTau n * errataT n) ≤ √(errataT n) := by
      rw [show -2 * (n : ℝ) * errataTau n * errataT n = -(2 * (n : ℝ) ^ (3 / 8 : ℝ)) by
        linear_combination -2 * hscaled, hsqrt_eq]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hrpow_le : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have hexp_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.exp (2 * (n : ℝ) ^ (3 / 8 : ℝ)) := by
        have h38_nn : 0 ≤ (n : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hn_pos.le _
        have hadd := Real.add_one_le_exp (2 * (n : ℝ) ^ (3 / 8 : ℝ))
        linarith
      rw [Real.rpow_neg hn_pos.le, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hn_pos _)]
      exact hexp_ge
    calc (2 * (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ))) *
          Real.exp (-2 * (n : ℝ) * errataTau n * errataT n)
        ≤ (2 * (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ))) * √(errataT n) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ (gaussianReal 0 1).real (Icc (-√(errataT n)) (√(errataT n))) := hmass

/-- Replacing the multi-radius condition `HasUniformLossDecay` (for all `r n ≥ s n`) by the
single-radius condition `HasSingleRadiusLossDecay` (at `r n = s n` only) permits slower tail
decay: there exists a shrinking-temperature Gibbs model satisfying `HasSingleRadiusLossDecay`
and `HasPriorKLVNeighborhoodMass` (with `n * τSeq n * ε_n^2 → ∞`) whose `centeredGibbsPosterior`
tail outside `K_mult * ε_n` exceeds `C₀ * exp (-n * K_mult^2 * c * τSeq n * ε_n^2 / 2)` for
every `c > 0`, `C₀ > 0`, `K_mult > 0`, all sufficiently large `n`, and every sample `y`. -/
theorem errata_lemma5_single_radius_counterexample :
    ∃ (P : ∀ n : ℕ, Measure (Fin n → ℝ))
      (Ln : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ)
      (K V : ℝ → ℝ → ℝ) (τSeq s t : ℕ → ℝ) (c₁ : ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      Tendsto τSeq atTop (nhds 0) ∧
      HasSingleRadiusLossDecay P Ln dist 0 τSeq s c₁ ∧
      HasPriorKLVNeighborhoodMass (gaussianReal 0 1) P Ln K V 0 τSeq t ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * τSeq n * (max (s n) √(t n)) ^ 2) atTop atTop ∧
      (∀ {c C₀ K_mult : ℝ}, 0 < c → 0 < C₀ → 0 < K_mult →
        ∀ᶠ n : ℕ in atTop, ∀ y : Fin n → ℝ,
          C₀ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c * τSeq n * (max (s n) √(t n)) ^ 2 / 2) <
            (centeredGibbsPosterior (gaussianReal 0 1) n (τSeq n) (Ln n y) 0).real
              (paramBall dist 0 (K_mult * max (s n) √(t n)))ᶜ) := by
  let P : ∀ n : ℕ, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let K : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ (θ₁ - θ₂) ^ 2
  have hτ_zero : Tendsto errataTau atTop (nhds 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((max n 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ le_max_left n 1) tendsto_id)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnat
  have hmax_eq : ∀ {n : ℕ}, 1 ≤ n → max (errataS n) √(errataT n) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt : √(errataT n) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [errataT, max_eq_left hn, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hs : errataS n = (n : ℝ) ^ (-(3 / 8 : ℝ)) := by rw [errataS, max_eq_left hn]
    rw [hsqrt, hs, max_eq_right]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hrate : Tendsto (fun n : ℕ ↦
      (n : ℝ) * errataTau n * (max (errataS n) √(errataT n)) ^ 2) atTop atTop := by
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
    refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hmax_eq hn, errataTau, max_eq_left hn, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    symm
    calc (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ))
        = (n : ℝ) ^ (1 : ℝ) *
            ((n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ))) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ) + -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (3 / 8 : ℝ) := by congr 1; norm_num
  refine ⟨P, errataDecayCounterLoss, K, K, errataTau, errataS, errataT, (1 / 4 : ℝ),
    fun _ ↦ inferInstance, hτ_zero, errata_hasSingleRadiusLossDecay,
    errata_hasPriorKLVNeighborhoodMass, hrate, ?_⟩
  intro c C₀ K_mult hc hC₀ hK
  let pTail : ℝ := (gaussianReal 0 1).real (Ioi (1 : ℝ))
  have hpTail_pos : 0 < pTail := gaussianReal_zero_one_Ioi_one_pos
  let cTail : ℝ := pTail * Real.exp (-(1 / 4 : ℝ))
  have hcTail_pos : 0 < cTail := by positivity
  have hε_zero : Tendsto (fun n : ℕ ↦ K_mult * max (errataS n) √(errataT n)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h0' : Tendsto (fun n : ℕ ↦ max (errataS n) √(errataT n)) atTop (nhds 0) :=
      h0.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hmax_eq hn).symm)
    simpa only [mul_zero] using h0'.const_mul K_mult
  have hdiff_top : Tendsto (fun n : ℕ ↦
      (K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ) - (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop := by
    have ha_pos : 0 < K_mult ^ 2 * c / 2 := by positivity
    have h14 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h18 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ h18
    filter_upwards [eventually_ge_atTop 1,
      h14.eventually_ge_atTop (2 / (K_mult ^ 2 * c / 2))] with n hn hge
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsplit : (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have h2 : 2 ≤ (K_mult ^ 2 * c / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := (div_le_iff₀' ha_pos).mp hge
    have h18_nn : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hn_pos.le _
    rw [hsplit]
    nlinarith
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (C₀ / cTail) <
        (K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ) - (n : ℝ) ^ (1 / 8 : ℝ) :=
    hdiff_top.eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop 2,
    hε_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)), hbound_ev]
    with n hn hrad_lt1 hlog_lt
  intro y
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hτ_pos : 0 < errataTau n := Real.rpow_pos_of_pos (by positivity) _
  have hτ_le1 : errataTau n ≤ 1 := by
    rw [errataTau, max_eq_left hn1]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
  have ht_lt1 : √(errataT n) < 1 := by
    have htn_nn : 0 ≤ errataT n := Real.rpow_nonneg (by positivity) _
    have hlt : errataT n < 1 := by
      rw [errataT, max_eq_left hn1]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by norm_num)
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt htn_nn hlt
  have hZ_le : centeredGibbsPartition (gaussianReal 0 1) n (errataTau n)
      (errataDecayCounterLoss n y) 0 ≤ Real.exp (1 / 4 : ℝ) := by
    rw [centeredGibbsPartition_def]
    have hg_int := errata_hasPriorKLVNeighborhoodMass.integrable_gibbs hn1 y
    have hpt : ∀ θ : ℝ, Real.exp ((n : ℝ) * errataTau n *
        (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)) ≤
        Real.exp (1 / 4 : ℝ) := fun θ ↦ by
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left (errataDecayCounterLoss_diff_le_inv n hn1 y θ)
        (mul_nonneg hn_pos.le hτ_pos.le)
      have h2 : (n : ℝ) * errataTau n * ((1 / 4 : ℝ) * (n : ℝ)⁻¹) = (1 / 4 : ℝ) * errataTau n := by
        have := hn_pos.ne'; field_simp
      linarith
    refine (integral_mono hg_int (integrable_const _) hpt).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsub_ball : Ioi (1 : ℝ) ⊆
      (paramBall dist 0 (K_mult * max (errataS n) √(errataT n)))ᶜ := fun θ hθ ↦ by
    rw [mem_compl_paramBall_iff, Real.dist_eq, sub_zero, abs_of_pos (lt_trans zero_lt_one hθ)]
    exact lt_trans hrad_lt1 hθ
  have hAc_meas : MeasurableSet
      (paramBall dist (0 : ℝ) (K_mult * max (errataS n) √(errataT n)))ᶜ :=
    (measurableSet_paramBall (measurable_id.dist measurable_const) _).compl
  have hg_int := errata_hasPriorKLVNeighborhoodMass.integrable_gibbs hn1 y
  have hpost_ge : cTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) ≤
      (centeredGibbsPosterior (gaussianReal 0 1) n (errataTau n)
        (errataDecayCounterLoss n y) 0).real
        (paramBall dist 0 (K_mult * max (errataS n) √(errataT n)))ᶜ := by
    rw [centeredGibbsPosterior_real_apply hAc_meas hg_int]
    have hnum_ge : pTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) ≤
        ∫ θ in (paramBall dist 0 (K_mult * max (errataS n) √(errataT n)))ᶜ,
          Real.exp ((n : ℝ) * errataTau n *
            (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)) ∂gaussianReal 0 1 := by
      have hIoi_ge : pTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) ≤
          ∫ θ in Ioi (1 : ℝ), Real.exp ((n : ℝ) * errataTau n *
            (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)) ∂gaussianReal 0 1 := by
        have hconst_eq : ∀ᵐ θ ∂(gaussianReal 0 1).restrict (Ioi (1 : ℝ)),
            Real.exp ((n : ℝ) * errataTau n *
              (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)) =
            Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ (hθ : 1 < θ)
          have hnot : ¬ |θ| ≤ √(errataT n) := by
            rw [abs_of_pos (lt_trans zero_lt_one hθ)]; linarith
          rw [errataDecayCounterLoss_at_zero, sub_zero, errataDecayCounterLoss, ite_eq_right hnot]
          congr 1
          rw [errataTau, errataS, max_eq_left hn1, ← Real.rpow_natCast,
            ← Real.rpow_mul hn_pos.le]
          have hcomb : (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) *
              (n : ℝ) ^ (-(3 / 8 : ℝ) * ((2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 / 8 : ℝ) := by
            calc (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(3 / 8 : ℝ) * ((2 : ℕ) : ℝ))
                = (n : ℝ) ^ (1 : ℝ) *
                    ((n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(3 / 8 : ℝ) * ((2 : ℕ) : ℝ))) := by
                  rw [Real.rpow_one, mul_assoc]
              _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ) + -(3 / 8 : ℝ) * ((2 : ℕ) : ℝ))) := by
                  rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              _ = (n : ℝ) ^ (1 / 8 : ℝ) := by congr 1; norm_num
          linear_combination -hcomb
        rw [integral_congr_ae hconst_eq, integral_const, smul_eq_mul,
          measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
      exact hIoi_ge.trans (setIntegral_mono_set hg_int.integrableOn
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (Eventually.of_forall hsub_ball))
    have hZ_pos : 0 < centeredGibbsPartition (gaussianReal 0 1) n (errataTau n)
        (errataDecayCounterLoss n y) 0 := centeredGibbsPartition_pos hg_int
    calc cTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ)))
        = (pTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ)))) / Real.exp (1 / 4 : ℝ) := by
            dsimp only [cTail]; rw [Real.exp_neg]; ring
      _ ≤ (∫ θ in (paramBall dist 0 (K_mult * max (errataS n) √(errataT n)))ᶜ,
            Real.exp ((n : ℝ) * errataTau n *
              (errataDecayCounterLoss n y θ - errataDecayCounterLoss n y 0)) ∂gaussianReal 0 1) /
            centeredGibbsPartition (gaussianReal 0 1) n (errataTau n)
              (errataDecayCounterLoss n y) 0 :=
          div_le_div₀ (by positivity) hnum_ge hZ_pos hZ_le
  have hstrict : C₀ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c * errataTau n *
      (max (errataS n) √(errataT n)) ^ 2 / 2) < cTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by
    have hexp_eq : -(n : ℝ) * K_mult ^ 2 * c * errataTau n *
        (max (errataS n) √(errataT n)) ^ 2 / 2 =
        -((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ)) := by
      rw [hmax_eq hn1, errataTau, max_eq_left hn1,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
      have hcomb : (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) *
          (n : ℝ) ^ (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ)) = (n : ℝ) ^ (3 / 8 : ℝ) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ))
            = (n : ℝ) ^ (1 : ℝ) *
                ((n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ) * ((2 : ℕ) : ℝ))) := by
              rw [Real.rpow_one, mul_assoc]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-(1 / 8 : ℝ) + -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ))) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          _ = (n : ℝ) ^ (3 / 8 : ℝ) := by congr 1; norm_num
      linear_combination -(K_mult ^ 2 * c / 2) * hcomb
    rw [hexp_eq]
    have hstep : C₀ / cTail < Real.exp ((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ) -
        (n : ℝ) ^ (1 / 8 : ℝ)) := by
      rw [← Real.exp_log (div_pos hC₀ hcTail_pos)]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hdiv_lt : (C₀ / cTail) * Real.exp (-((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ))) <
        Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by
      calc (C₀ / cTail) * Real.exp (-((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ)))
          < Real.exp ((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ) - (n : ℝ) ^ (1 / 8 : ℝ)) *
              Real.exp (-((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ))) :=
            mul_lt_mul_of_pos_right hstep (Real.exp_pos _)
        _ = Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    calc C₀ * Real.exp (-((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ)))
        = cTail * ((C₀ / cTail) *
            Real.exp (-((K_mult ^ 2 * c / 2) * (n : ℝ) ^ (3 / 8 : ℝ)))) := by
          field_simp [hcTail_pos.ne']
      _ < cTail * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) :=
          mul_lt_mul_of_pos_left hdiv_lt hcTail_pos
  exact lt_of_lt_of_le hstrict hpost_ge

end Discrepancy3

/-! ### 2. Discrepancy 4: Finite-Prior Normal Location KL Risk Formula -/

section Discrepancy4

/-- For the centered finite-variance prior $\mathcal{N}(0, \sigma_0^2)$ with $\sigma = 1$,
$1 \le n$, $0 < \tau$, and $0 < \sigma_0$, the exact integrated predictive Kullback–Leibler risk
`normalLocationRisk n τ σ₀` is strictly smaller than `(1 / 2) * log (1 + σ_n^2) +
(1 + τ * σ_n^2) / (2 * (1 + σ_n^2)) - 1 / 2` (which omits a factor `n * τ * σ_n^2` in front of
`τ * σ_n^2`). At `n = 1, τ = 1, σ₀ = 1`, the exact expected risk equals
`(1 / 2) * log (3 / 2) - 1 / 12`. -/
theorem errata_supp_normal_risk_finite_prior :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {τ σ₀ : ℝ}, 0 < τ → 0 < σ₀ →
      let σn2 := normalLocationPosteriorVar n τ 1 σ₀
      normalLocationRisk n τ σ₀ <
        (1 / 2 : ℝ) * Real.log (1 + σn2) + (1 + τ * σn2) / (2 * (1 + σn2)) - (1 / 2 : ℝ)) ∧
    (∫ y : Fin 1 → ℝ,
        (InformationTheory.klDiv (gaussianReal 0 1)
          (predictiveMeasure (volume : Measure ℝ)
            (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
            (powerPosterior (gaussianReal 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1))) 1
              (normalLocationLikelihood y 1)))).toReal
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) =
      (1 / 2 : ℝ) * Real.log (3 / 2 : ℝ) - (1 / 12 : ℝ) ∧
    (1 / 2 : ℝ) * Real.log (3 / 2 : ℝ) - (1 / 12 : ℝ) ≠
      (1 / 2 : ℝ) * Real.log (1 + normalLocationPosteriorVar 1 1 1 1) +
        (1 + 1 * normalLocationPosteriorVar 1 1 1 1) /
          (2 * (1 + normalLocationPosteriorVar 1 1 1 1)) - (1 / 2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn τ σ₀ hτ hσ₀ σn2
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hv_pos : 0 < σn2 := normalLocationPosteriorVar_pos n hτ.le 1 hσ₀.ne'
    have hlt_one : (n : ℝ) * τ * σn2 < 1 := by
      have hden : (n : ℝ) * τ < (n : ℝ) * τ / 1 ^ 2 + 1 / σ₀ ^ 2 := by
        simp only [one_pow, div_one]; linarith [div_pos one_pos (sq_pos_of_pos hσ₀)]
      have hσ_eq : σn2 = ((n : ℝ) * τ / 1 ^ 2 + 1 / σ₀ ^ 2)⁻¹ :=
        normalLocationPosteriorVar_def _ _ _ _
      rw [hσ_eq]
      calc (n : ℝ) * τ * ((n : ℝ) * τ / 1 ^ 2 + 1 / σ₀ ^ 2)⁻¹
          < ((n : ℝ) * τ / 1 ^ 2 + 1 / σ₀ ^ 2) * ((n : ℝ) * τ / 1 ^ 2 + 1 / σ₀ ^ 2)⁻¹ :=
            mul_lt_mul_of_pos_right hden (inv_pos.mpr (by positivity))
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hnum_lt : (n : ℝ) * τ ^ 2 * σn2 ^ 2 < τ * σn2 := by
      calc (n : ℝ) * τ ^ 2 * σn2 ^ 2
          = ((n : ℝ) * τ * σn2) * (τ * σn2) := by ring
        _ < 1 * (τ * σn2) := mul_lt_mul_of_pos_right hlt_one (mul_pos hτ hv_pos)
        _ = τ * σn2 := one_mul _
    rw [normalLocationRisk_def]
    change (1 / 2 : ℝ) * Real.log (1 + σn2) +
        (1 + (n : ℝ) * τ ^ 2 * σn2 ^ 2) / (2 * (1 + σn2)) - (1 / 2 : ℝ) <
      (1 / 2 : ℝ) * Real.log (1 + σn2) + (1 + τ * σn2) / (2 * (1 + σn2)) - (1 / 2 : ℝ)
    have hfrac : (1 + (n : ℝ) * τ ^ 2 * σn2 ^ 2) / (2 * (1 + σn2)) <
        (1 + τ * σn2) / (2 * (1 + σn2)) :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    linarith
  · rw [integral_normalLocationSampleKL_centered le_rfl one_pos zero_le_one,
      normalLocationRisk_def]
    have hv : normalLocationPosteriorVar 1 1 1 1 = 1 / 2 := by
      rw [normalLocationPosteriorVar_def]; norm_num
    rw [hv]; norm_num; ring
  · have hv : normalLocationPosteriorVar 1 1 1 1 = 1 / 2 := by
      rw [normalLocationPosteriorVar_def]; norm_num
    rw [hv]; norm_num

end Discrepancy4

end Papers.arxiv_2408_08806


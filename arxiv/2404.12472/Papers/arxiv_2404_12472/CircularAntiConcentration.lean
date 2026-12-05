module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Anti-concentration applied to roots of randomized derivatives of polynomials",
   arXiv:2404.12472, https://arxiv.org/abs/2404.12472, DOI: https://doi.org/10.1214/24-ejp1180.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaAntiConcentration
public import Papers.arxiv_2404_12472.Models

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Quantitative Anti-Concentration for Circular Randomized Derivatives (`prop6`)

This module formalizes Proposition 6 (`prop6`) and its general anti-concentration / polynomial-tail
analog (lines 629–862) from Galligo--Najnudel--Vu (*Anti-concentration applied to roots of
randomized derivatives of polynomials*, `arXiv:2404.12472`):

1. **Deterministic-`Z` anti-concentration estimate (`circular_antiConcentration_deterministic`)**:
   for any probability measure `ρ` supported on `[0, ∞)` satisfying `HasIntervalHolder ρ α` and
   `HasPolyTail ρ c`, any `A > 0`, and any compactly supported `C²` test function `φ : ℂ → ℝ`,
   there exist `C, K > 0` depending only on `ρ, α, c, A, φ` such that for every `n ≥ 2` and every
   `Z : Fin n → ℂ`,
   `(Measure.pi fun _ ↦ ρ).real {γ | K * log n / n ≤ |∫ φ d tilde ν_n - ∫ φ d μ_n|} ≤`
   `C * n^(-A) * (1 + min_k ‖Z k‖)`.
2. **Random-`Z` unconditional `ENNReal` and Bochner expectation versions
   (`circular_antiConcentration_of_hasIntervalHolder_hasPolyTail_lintegral`,
   `circular_antiConcentration_of_hasIntervalHolder_hasPolyTail`)**:
   lifting via independence of `Z` and `γ` without unguarded `Integrable` totalization.
3. **Gamma specialization (`circular_antiConcentration_gammaMeasure_deterministic`,
   `circular_antiConcentration_gammaMeasure_lintegral`,
   `circular_antiConcentration_gammaMeasure`)**:
   instantiating `ρ = gammaMeasure (β / 2) 1` for `β > 0` (`prop6`).

## Main declarations

* `Papers.arxiv_2404_12472.circular_antiConcentration_deterministic`
* `Papers.arxiv_2404_12472.circular_antiConcentration_of_hasIntervalHolder_hasPolyTail_lintegral`
* `Papers.arxiv_2404_12472.circular_antiConcentration_of_hasIntervalHolder_hasPolyTail`
* `Papers.arxiv_2404_12472.circular_antiConcentration_gammaMeasure_deterministic`
* `Papers.arxiv_2404_12472.circular_antiConcentration_gammaMeasure_lintegral`
* `Papers.arxiv_2404_12472.circular_antiConcentration_gammaMeasure`

## Source correspondence

* `prop6` (lines 629–862 of
  `anti-concentration_randomized_derivative_4.tex`):
  `circular_antiConcentration_gammaMeasure`,
  `circular_antiConcentration_gammaMeasure_lintegral`,
  `circular_antiConcentration_gammaMeasure_deterministic`, and their general Hölder/poly-tail
  counterparts.

## Formalization Notes

None (overall `-1` sign convention in `circularRandDerivPoly_eval_eq_neg_mul_sum` leaves the
modulus `‖V_n(z) / P_n(z)‖` identical).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Laplacian NNReal Polynomial

namespace Papers.arxiv_2404_12472

section CircularHelpers

private noncomputable def circularLogDerivSum {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ)
    (z : ℂ) : ℂ :=
  ∑ k : Fin n, ((Z k + z) / (Z k - z)) * (γ k : ℂ)

private noncomputable def logPos (x : ℝ) : ℝ := max (Real.log x) 0

private noncomputable def logNeg (x : ℝ) : ℝ := max (-Real.log x) 0

private lemma abs_log_eq_logPos_add_logNeg (x : ℝ) :
    |Real.log x| = logPos x + logNeg x := by
  dsimp only [logPos, logNeg]
  rcases le_total (Real.log x) 0 with hle | hge
  · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_add]
  · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), add_zero]

private lemma le_add_max_sub (a b : ℝ) : a ≤ b + max (a - b) 0 := by
  rcases le_total a b with h | h
  · linarith [le_max_right (a - b) 0]
  · linarith [le_max_left (a - b) 0]

private lemma volume_ball_eq (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [Complex.volume_ball, mul_comm, hpi, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul Real.pi_pos.le]

private lemma volume_closedBall_zero_eq {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [Complex.volume_closedBall, mul_comm, hpi, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul Real.pi_pos.le]

private lemma measurable_circularLogDerivSum {n : ℕ} (Z : Fin n → ℂ) :
    Measurable (fun p : (Fin n → ℝ) × ℂ ↦ circularLogDerivSum Z p.1 p.2) := by
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul ?_ ?_
  · refine Measurable.div ?_ ?_
    · exact (continuous_const.add continuous_snd).measurable
    · exact (continuous_const.sub continuous_snd).measurable
  · exact (Complex.continuous_ofReal.comp
      ((continuous_apply k).comp continuous_fst)).measurable

private lemma measurable_circularLogDerivSum_z {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    Measurable (fun z : ℂ ↦ circularLogDerivSum Z γ z) :=
  (measurable_circularLogDerivSum Z).comp (measurable_const.prodMk measurable_id)

private lemma ae_pos_pi_of_hasIntervalHolder {n : ℕ} (hn : 1 ≤ n) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {α : ℝ} (hρ_nonneg : ∀ᵐ x ∂ρ, 0 ≤ x)
    (hρ_holder : HasIntervalHolder ρ α) :
    ∀ᵐ γ : Fin n → ℝ ∂(Measure.pi fun _ ↦ ρ), (∀ k, 0 < γ k) ∧ 0 < ∑ k, γ k := by
  obtain ⟨hα0, _, C, _, hbound⟩ := hρ_holder
  have hzero : ρ {0} = 0 := by
    have h0 := hbound 0 0 le_rfl le_rfl
    rw [Set.Icc_self, sub_self, Real.zero_rpow hα0.ne', mul_zero, ENNReal.ofReal_zero] at h0
    exact le_antisymm h0 bot_le
  have hρ_pos : ∀ᵐ x ∂ρ, 0 < x := by
    filter_upwards [hρ_nonneg, ae_iff.mpr (by simpa using hzero : ρ {x | ¬ x ≠ 0} = 0)] with x
      hx0 hxne
    exact lt_of_le_of_ne hx0 hxne.symm
  have hall : ∀ᵐ γ : Fin n → ℝ ∂(Measure.pi fun _ ↦ ρ), ∀ k, 0 < γ k := by
    rw [ae_iff]
    have hcomp : {γ : Fin n → ℝ | ¬ ∀ k, 0 < γ k} =
        ⋃ k : Fin n, {γ : Fin n → ℝ | ¬ 0 < γ k} := by
      ext γ; simp
    rw [hcomp, measure_iUnion_null_iff]
    intro k
    have hpre : {γ : Fin n → ℝ | ¬ 0 < γ k} = (fun γ : Fin n → ℝ ↦ γ k) ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
    have hmp : (Measure.pi fun _ : Fin n ↦ ρ).map (fun γ : Fin n → ℝ ↦ γ k) = ρ :=
      (measurePreserving_eval (fun _ : Fin n ↦ ρ) k).map_eq
    have hset : MeasurableSet {x : ℝ | ¬ 0 < x} :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hset, hmp]
    exact ae_iff.mp hρ_pos
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  filter_upwards [hall] with γ hγ
  exact ⟨hγ, Finset.sum_pos (fun k _ ↦ hγ k) Finset.univ_nonempty⟩

private lemma lintegral_Ioi_ofReal_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * s))) = ENNReal.ofReal α⁻¹ := by
  have h1 : ∫⁻ s, exponentialPDF α s = 1 := lintegral_exponentialPDF_eq_one hα
  have hsplit : ∫⁻ s, exponentialPDF α s =
      (∫⁻ s in Set.Ioi (0 : ℝ), exponentialPDF α s) +
        ∫⁻ s in (Set.Ioi (0 : ℝ))ᶜ, exponentialPDF α s :=
    (lintegral_add_compl (exponentialPDF α) measurableSet_Ioi).symm
  have hcompl : ∫⁻ s in (Set.Ioi (0 : ℝ))ᶜ, exponentialPDF α s = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))ᶜ), s ≠ 0 := by
      rw [ae_iff, Measure.restrict_apply₀ (by measurability)]
      exact measure_mono_null (fun x hx ↦ by simpa using hx.1) (measure_singleton 0)
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi.compl] with s hs0 hs_mem
    exact exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp hs_mem) hs0)
  have hpos_int : ∫⁻ s in Set.Ioi (0 : ℝ), exponentialPDF α s =
      ENNReal.ofReal α * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(α * s))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [exponentialPDF_of_nonneg (Set.mem_Ioi.mp hs).le, ENNReal.ofReal_mul hα.le]
  rw [hsplit, hcompl, add_zero, hpos_int] at h1
  have hα_pos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have h2 := congrArg (fun x : ℝ≥0∞ ↦ (ENNReal.ofReal α)⁻¹ * x) h1
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hα_pos ENNReal.ofReal_ne_top, one_mul, mul_one,
    ENNReal.ofReal_inv_of_pos hα] using h2

private lemma exists_closedBall_and_bounds {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ (R MΔ : ℝ), 1 ≤ R ∧ tsupport φ ⊆ closedBall (0 : ℂ) R ∧
      0 ≤ MΔ ∧ (∀ z, |Δ φ z| ≤ MΔ) := by
  obtain ⟨R₀, hR₀⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hts : tsupport φ ⊆ closedBall (0 : ℂ) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨MΔ₀, hMΔ₀⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image
    hφ.continuous_laplacian.norm.continuousOn
  refine ⟨R, max MΔ₀ 0, le_max_right R₀ 1, hts, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  · exact (hMΔ₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  · have htsΔ : tsupport (Δ φ) ⊆ closedBall (0 : ℂ) R :=
      (TauCeti.tsupport_laplacian_subset φ).trans hts
    rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (htsΔ hmem), abs_zero]
    exact le_max_right _ _

private lemma circular_deterministic_pot_reduction {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) {R MΔ : ℝ} (hts : tsupport φ ⊆ closedBall (0 : ℂ) R)
    (hΔ_bd : ∀ z, |Δ φ z| ≤ MΔ) :
    let _ : NeZero n := ⟨by omega⟩
    ENNReal.ofReal |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)| ≤
      ENNReal.ofReal ((2 * Real.pi * n)⁻¹ * MΔ) *
        ((∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖)) +
         (∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖))) := by
  let _ : NeZero n := ⟨by omega⟩
  let p : ℂ[X] := usualBasePoly Z
  let q : ℂ[X] := circularRandDerivPoly Z γ
  have hsum_pos : 0 < ∑ k : Fin n, γ k :=
    Finset.sum_pos (fun k _ ↦ hγ k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hp : p ≠ 0 := usualBasePoly_ne_zero Z
  have hdp : p.natDegree = n := usualBasePoly_natDegree Z
  have hq : q ≠ 0 := circularRandDerivPoly_ne_zero (by omega) Z hsum_pos.ne'
  have hdq : q.natDegree = n := circularRandDerivPoly_natDegree (by omega) Z hsum_pos.ne'
  have hdiff : ∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ) =
      (2 * Real.pi * n)⁻¹ * ∫ z, Real.log ‖q.eval z / p.eval z‖ * Δ φ z := by
    rw [circularDerivMeasure_def, usualBaseMeasure_eq_polyEmpiricalMeasure]
    have hlap := Polynomial.integral_polyEmpiricalMeasure_sub_eq_laplacian hp hdp hq hdq hφ hc
    simpa only [sub_self, zero_div, zero_mul, zero_add] using hlap
  have hint_norm : Integrable (fun z ↦ ‖Real.log ‖q.eval z / p.eval z‖ * Δ φ z‖) :=
    (Polynomial.integral_log_norm_div_mul_laplacian hp hq hφ hc).1.norm
  have hnull : ∀ᵐ z : ℂ ∂volume, ∀ k : Fin n, z ≠ Z k := by
    have hzero : volume (Set.range Z) = 0 := (Set.finite_range Z).countable.measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hzero
    push Not at hz; obtain ⟨k, rfl⟩ := hz; exact ⟨k, rfl⟩
  have hterm_real : |(2 * Real.pi * n)⁻¹ * ∫ z, Real.log ‖q.eval z / p.eval z‖ * Δ φ z| ≤
      (2 * Real.pi * n)⁻¹ * ∫ z, ‖Real.log ‖q.eval z / p.eval z‖ * Δ φ z‖ := by
    have hc_pos : 0 ≤ (2 * Real.pi * n : ℝ)⁻¹ := by positivity
    rw [abs_mul, abs_of_nonneg hc_pos]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm fun z ↦ Real.log ‖q.eval z / p.eval z‖ * Δ φ z) hc_pos
  dsimp only
  rw [hdiff]
  refine (ENNReal.ofReal_le_ofReal hterm_real).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
  have htsΔ : tsupport (Δ φ) ⊆ closedBall (0 : ℂ) R :=
    (TauCeti.tsupport_laplacian_subset φ).trans hts
  have hae_le : (fun z : ℂ ↦ ENNReal.ofReal ‖Real.log ‖q.eval z / p.eval z‖ * Δ φ z‖) ≤ᵐ[volume]
      (closedBall (0 : ℂ) R).indicator fun z ↦
        ENNReal.ofReal MΔ *
          (ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖) +
           ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖)) := by
    filter_upwards [hnull] with z hz
    by_cases hmem : z ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hmem]
      have hpz : p.eval z ≠ 0 := by
        dsimp only [p]; rw [usualBasePoly_eval, Finset.prod_ne_zero_iff]
        exact fun j _ ↦ sub_ne_zero.mpr (hz j)
      have hdiv : ‖q.eval z / p.eval z‖ = ‖circularLogDerivSum Z γ z‖ := by
        dsimp only [q, p, circularLogDerivSum]
        rw [circularRandDerivPoly_eval_eq_neg_mul_sum Z γ hz, neg_div,
          mul_div_cancel_left₀ _ hpz, norm_neg]
      rw [Real.norm_eq_abs, abs_mul, hdiv, abs_log_eq_logPos_add_logNeg, mul_comm _ |Δ φ z|,
        ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_add (by dsimp only [logPos]; exact le_max_right _ _)
          (by dsimp only [logNeg]; exact le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hΔ_bd z)) bot_le
    · have h0 : Δ φ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hmem (htsΔ h)
      simp [h0, Set.indicator_of_notMem hmem]
  have hl_le : ∫⁻ z, ENNReal.ofReal ‖Real.log ‖q.eval z / p.eval z‖ * Δ φ z‖ ≤
      ENNReal.ofReal MΔ *
        ((∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖)) +
         (∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖))) := by
    refine (lintegral_mono_ae hae_le).trans_eq ?_
    rw [lintegral_indicator measurableSet_closedBall,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left]
    exact ((measurable_circularLogDerivSum_z Z γ).norm.log.max measurable_const).ennreal_ofReal
  calc ENNReal.ofReal (2 * Real.pi * ↑n)⁻¹ *
        ∫⁻ z, ENNReal.ofReal ‖Real.log ‖q.eval z / p.eval z‖ * Δ φ z‖
      ≤ ENNReal.ofReal (2 * Real.pi * ↑n)⁻¹ *
          (ENNReal.ofReal MΔ *
            ((∫⁻ z in closedBall (0 : ℂ) R,
                ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖)) +
             (∫⁻ z in closedBall (0 : ℂ) R,
                ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖)))) :=
        mul_le_mul_of_nonneg_left hl_le bot_le
    _ = ENNReal.ofReal ((2 * Real.pi * ↑n)⁻¹ * MΔ) *
          ((∫⁻ z in closedBall (0 : ℂ) R,
              ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖)) +
           (∫⁻ z in closedBall (0 : ℂ) R,
              ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma circular_logPos_tail_event {n : ℕ} (hn : 2 ≤ n) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {c C_T A : ℝ} (hc : 0 < c)
    (h_tail : ∀ R : ℝ, 1 ≤ R → ρ {x : ℝ | R < ‖x‖} ≤ ENNReal.ofReal (C_T * R ^ (-c)))
    (hA : 0 < A) :
    (Measure.pi fun _ : Fin n ↦ ρ) {γ : Fin n → ℝ | ∃ k : Fin n, (n : ℝ) ^ ((A + 1) / c) < γ k} ≤
      ENNReal.ofReal (C_T * (n : ℝ) ^ (-A)) := by
  let U : ℝ := (n : ℝ) ^ ((A + 1) / c)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hU1 : 1 ≤ U := Real.one_le_rpow hn1 (by positivity)
  have hunion : {γ : Fin n → ℝ | ∃ k : Fin n, U < γ k} =
      ⋃ k : Fin n, {γ : Fin n → ℝ | U < γ k} := by
    ext γ; simp
  rw [hunion]
  refine (measure_iUnion_le _).trans ?_
  have hterm : ∀ k : Fin n, (Measure.pi fun _ : Fin n ↦ ρ) {γ : Fin n → ℝ | U < γ k} ≤
      ENNReal.ofReal (C_T * (n : ℝ) ^ (-(A + 1))) := fun k ↦ by
    have hpre : {γ : Fin n → ℝ | U < γ k} = (fun γ : Fin n → ℝ ↦ γ k) ⁻¹' {x : ℝ | U < x} := rfl
    have hmp : (Measure.pi fun _ : Fin n ↦ ρ).map (fun γ : Fin n → ℝ ↦ γ k) = ρ :=
      (measurePreserving_eval (fun _ : Fin n ↦ ρ) k).map_eq
    have hset : MeasurableSet {x : ℝ | U < x} := measurableSet_lt measurable_const measurable_id
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hset, hmp]
    have hsub : {x : ℝ | U < x} ⊆ {x : ℝ | U < ‖x‖} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢; exact hx.trans_le (le_abs_self x)
    refine (measure_mono hsub).trans ((h_tail U hU1).trans_eq ?_)
    have hn0 : (0 : ℝ) < n := by positivity
    rw [show U ^ (-c) = (n : ℝ) ^ (-(A + 1)) by
      dsimp only [U]
      rw [← Real.rpow_mul hn0.le, show (A + 1) / c * -c = -(A + 1) by field_simp [hc.ne']]]
  calc ∑' k : Fin n, (Measure.pi fun _ : Fin n ↦ ρ) {γ : Fin n → ℝ | U < γ k}
      = ∑ k : Fin n, (Measure.pi fun _ : Fin n ↦ ρ) {γ : Fin n → ℝ | U < γ k} := tsum_fintype _
    _ ≤ ∑ _k : Fin n, ENNReal.ofReal (C_T * (n : ℝ) ^ (-(A + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ENNReal.ofReal ((n : ℝ) * (C_T * (n : ℝ) ^ (-(A + 1)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    _ = ENNReal.ofReal (C_T * (n : ℝ) ^ (-A)) := by
        have hn0 : (0 : ℝ) < n := by positivity
        rw [show (n : ℝ) * (C_T * (n : ℝ) ^ (-(A + 1))) =
            C_T * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(A + 1))) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hn0, show (1 : ℝ) + -(A + 1) = -A by ring]

private lemma circular_Ioi_eq_iUnion_Ioc :
    Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
  ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
  refine ⟨fun ht ↦ ?_, fun ⟨m, hm, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg m) hm⟩
  have hceil_pos : 1 ≤ Nat.ceil t := Nat.ceil_pos.mpr ht
  have hcast : ((Nat.ceil t - 1 : ℕ) : ℝ) = (Nat.ceil t : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos]; simp
  refine ⟨Nat.ceil t - 1, ?_, ?_⟩
  · rw [hcast]; by_contra hle; push Not at hle
    have hc : Nat.ceil t ≤ Nat.ceil t - 1 := Nat.ceil_le.mpr (by linarith); omega
  · rw [hcast, sub_add_cancel]; exact Nat.le_ceil t

private lemma circular_logPos_slice_subset {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k, 0 < γ k) {c A R : ℝ} (hc : 0 < c) (hA : 0 < A) (hR : 1 ≤ R)
    (hγ_le : ∀ k, γ k ≤ (n : ℝ) ^ ((A + 1) / c))
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1)) :
    closedBall (0 : ℂ) R ∩
      {z : ℂ | t < max (logPos ‖circularLogDerivSum Z γ z‖ - (10 + (A + 1) / c) * Real.log n) 0} ⊆
      ⋃ k : Fin n, ball (Z k) (8 * R * (n : ℝ) ^ (-9 : ℝ) * Real.exp (-m)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  let L : ℝ := (10 + (A + 1) / c) * Real.log n
  have hL : 0 < L := by have : 0 < Real.log n := hlog2.trans_le hlogn_ge; positivity
  intro z ⟨hz_ball, hz⟩
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at ht hz
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg m) ht.1
  have hmax_lt : t < logPos ‖circularLogDerivSum Z γ z‖ - L :=
    (lt_max_iff.mp hz).resolve_right (not_lt.mpr ht0.le)
  have hlog_gt : L + m < Real.log ‖circularLogDerivSum Z γ z‖ := by
    have hm_lt : (m : ℝ) < logPos ‖circularLogDerivSum Z γ z‖ - L := ht.1.trans hmax_lt
    have hpos_val : 0 < Real.log ‖circularLogDerivSum Z γ z‖ := by
      have hlp : 0 < logPos ‖circularLogDerivSum Z γ z‖ := by linarith
      by_contra hle
      rw [logPos, max_eq_right (not_lt.mp hle)] at hlp
      exact lt_irrefl 0 hlp
    rw [logPos, max_eq_left hpos_val.le] at hm_lt
    linarith
  have hexp_lt : Real.exp (L + m) < ‖circularLogDerivSum Z γ z‖ := by
    have hne : ‖circularLogDerivSum Z γ z‖ ≠ 0 := by
      intro h0; rw [h0, Real.log_zero] at hlog_gt
      have : 0 ≤ L + m := by positivity
      linarith
    rw [← Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hne.symm)]
    exact Real.exp_lt_exp.mpr hlog_gt
  have hex_k : ∃ k : Fin n,
      Real.exp (L + m) / n < ‖((Z k + z) / (Z k - z)) * (γ k : ℂ)‖ := by
    by_contra hall
    push Not at hall
    have hle : ∑ k : Fin n, ‖((Z k + z) / (Z k - z)) * (γ k : ℂ)‖ ≤
        ∑ _k : Fin n, (Real.exp (L + m) / n) := Finset.sum_le_sum fun k _ ↦ hall k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    rw [mul_div_cancel₀ _ hn0.ne'] at hle
    exact (lt_of_lt_of_le hexp_lt ((norm_sum_le _ _).trans hle)).false
  obtain ⟨k, hk⟩ := hex_k
  have hzne : Z k - z ≠ 0 := by
    intro h0; rw [h0, div_zero, zero_mul, norm_zero] at hk
    have : 0 < Real.exp (L + m) / n := by positivity
    linarith
  have hsplit_term : (Z k + z) / (Z k - z) = 2 * Z k / (Z k - z) - 1 := by
    field_simp [hzne]; ring
  have hterm_bd : ‖((Z k + z) / (Z k - z)) * (γ k : ℂ)‖ ≤
      (2 * ‖Z k‖ / ‖z - Z k‖ + 1) * γ k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hγ_pos k).le]
    refine mul_le_mul_of_nonneg_right ?_ (hγ_pos k).le
    rw [hsplit_term]
    calc ‖2 * Z k / (Z k - z) - 1‖
        ≤ ‖2 * Z k / (Z k - z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 * ‖Z k‖ / ‖z - Z k‖ + 1 := by
          rw [norm_div, norm_mul, Complex.norm_two, norm_one, norm_sub_rev]
  have hexp_eq : Real.exp (L + m) / n = (n : ℝ) ^ (9 + (A + 1) / c) * Real.exp m := by
    rw [Real.exp_add]
    have hL_eq : Real.exp L = (n : ℝ) ^ (10 + (A + 1) / c) := by
      dsimp only [L]; rw [mul_comm, Real.rpow_def_of_pos hn0]
    rw [hL_eq, show (n : ℝ) ^ (10 + (A + 1) / c) = (n : ℝ) * (n : ℝ) ^ (9 + (A + 1) / c) by
      rw [← Real.rpow_one_add' hn0.le (by positivity)]; congr 1; ring]
    field_simp [hn0.ne']
  have hdiv_γ : (n : ℝ) ^ (9 : ℝ) * Real.exp m < 2 * ‖Z k‖ / ‖z - Z k‖ + 1 := by
    have h1 : (n : ℝ) ^ (9 + (A + 1) / c) * Real.exp m < (2 * ‖Z k‖ / ‖z - Z k‖ + 1) * γ k :=
      (hexp_eq ▸ hk).trans_le hterm_bd
    have h2 : (2 * ‖Z k‖ / ‖z - Z k‖ + 1) * γ k ≤
        (2 * ‖Z k‖ / ‖z - Z k‖ + 1) * (n : ℝ) ^ ((A + 1) / c) :=
      mul_le_mul_of_nonneg_left (hγ_le k) (by positivity)
    have h3 := h1.trans_le h2
    rw [show (n : ℝ) ^ (9 + (A + 1) / c) = (n : ℝ) ^ (9 : ℝ) * (n : ℝ) ^ ((A + 1) / c) by
      rw [Real.rpow_add hn0], mul_assoc, mul_comm ((n : ℝ) ^ ((A + 1) / c)) (Real.exp m),
      ← mul_assoc] at h3
    exact lt_of_mul_lt_mul_right h3 (Real.rpow_pos_of_pos hn0 _).le
  have hlarge : 512 ≤ (n : ℝ) ^ (9 : ℝ) * Real.exp m := by
    have h2_pow : (512 : ℝ) ≤ (n : ℝ) ^ (9 : ℝ) := by
      have h9 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
      rw [h9]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
    have hexp_ge : 1 ≤ Real.exp m := Real.one_le_exp (Nat.cast_nonneg m)
    nlinarith
  have hhalf_lt : (1 / 2 : ℝ) * ((n : ℝ) ^ (9 : ℝ) * Real.exp m) < 2 * ‖Z k‖ / ‖z - Z k‖ := by
    linarith
  have hZk_lt : ‖Z k‖ < 2 * R := by
    by_contra hge
    push Not at hge
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz_ball
    have hdist_ge : ‖Z k‖ / 2 ≤ ‖z - Z k‖ := by
      have htri : ‖Z k‖ - ‖z‖ ≤ ‖z - Z k‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (Z k) z
      linarith
    have hzk_pos : 0 < ‖z - Z k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro hEq; apply hzne; rw [hEq, sub_self]))
    have hquot : 2 * ‖Z k‖ / ‖z - Z k‖ ≤ 4 := by
      rw [div_le_iff₀ hzk_pos]
      linarith
    linarith
  have hdist : ‖z - Z k‖ < 8 * R * (n : ℝ) ^ (-9 : ℝ) * Real.exp (-m) := by
    have hzk_pos : 0 < ‖z - Z k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
      intro hEq; apply hzne; rw [hEq, sub_self]))
    have hmul_pos : 0 < (1 / 2 : ℝ) * ((n : ℝ) ^ (9 : ℝ) * Real.exp m) := by positivity
    have h1 : (1 / 2 : ℝ) * ((n : ℝ) ^ (9 : ℝ) * Real.exp m) < 4 * R / ‖z - Z k‖ := by
      have h2 : 2 * ‖Z k‖ / ‖z - Z k‖ < 4 * R / ‖z - Z k‖ :=
        div_lt_div_of_pos_right (by linarith) hzk_pos
      exact hhalf_lt.trans h2
    have hprod : ‖z - Z k‖ * ((1 / 2 : ℝ) * ((n : ℝ) ^ (9 : ℝ) * Real.exp m)) < 4 * R := by
      rw [mul_comm]; exact (lt_div_iff₀ hzk_pos).mp h1
    have h2 : ‖z - Z k‖ < 4 * R / ((1 / 2 : ℝ) * ((n : ℝ) ^ (9 : ℝ) * Real.exp m)) :=
      (lt_div_iff₀ hmul_pos).mpr hprod
    refine h2.trans_eq ?_
    rw [Real.rpow_neg hn0.le, Real.exp_neg]
    have hn9 : (n : ℝ) ^ (9 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    field_simp [hn9, (Real.exp_pos _).ne']
    ring
  exact Set.mem_iUnion.mpr ⟨k, mem_ball_iff_norm.mpr hdist⟩

private lemma circular_logPos_bound_of_weights_le {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k, 0 < γ k) {c A R : ℝ} (hc : 0 < c) (hA : 0 < A) (hR : 1 ≤ R)
    (hγ_le : ∀ k, γ k ≤ (n : ℝ) ^ ((A + 1) / c)) :
    let K₂ : ℝ := Real.pi * R ^ 2 * (10 + (A + 1) / c) +
      (64 * Real.pi * R ^ 2 / (1 - Real.exp (-2))) / Real.log 2
    ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖) ≤
      ENNReal.ofReal (K₂ * Real.log n) := by
  intro K₂
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  let L : ℝ := (10 + (A + 1) / c) * Real.log n
  have hL : 0 < L := by have : 0 < Real.log n := hlog2.trans_le hlogn_ge; positivity
  have hpt : ∀ z : ℂ, ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖) ≤
      ENNReal.ofReal L + ENNReal.ofReal (max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0) :=
    fun z ↦ by
      rw [← ENNReal.ofReal_add hL.le (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (le_add_max_sub _ _)
  have hint_le : ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖) ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * L) +
        ∫⁻ z in closedBall (0 : ℂ) R,
          ENNReal.ofReal (max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0) := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const,
      volume_closedBall_zero_eq (by positivity : 0 ≤ R), mul_comm,
      ← ENNReal.ofReal_mul (by positivity)]
  have hlayer : ∫⁻ z in closedBall (0 : ℂ) R,
        ENNReal.ofReal (max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict (closedBall (0 : ℂ) R))
        {z : ℂ | t < max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0} :=
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun _ ↦ le_max_right _ _)
      (((((measurable_circularLogDerivSum_z Z γ).norm.log.max measurable_const).sub
        measurable_const).max measurable_const).aemeasurable)
  have hvol_slice : ∀ m : ℕ, ∀ t ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1),
      (volume.restrict (closedBall (0 : ℂ) R))
        {z : ℂ | t < max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0} ≤
      ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
        (ENNReal.ofReal (Real.exp (-2))) ^ m := by
    intro m t ht
    have hmeas_slice :
        MeasurableSet {z : ℂ | t < max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0} :=
      measurableSet_lt measurable_const
        ((((measurable_circularLogDerivSum_z Z γ).norm.log.max measurable_const).sub
          measurable_const).max measurable_const)
    rw [Measure.restrict_apply hmeas_slice]
    refine ((measure_mono (by
      rw [Set.inter_comm]
      exact circular_logPos_slice_subset hn Z hγ_pos hc hA hR hγ_le m ht)).trans
        ((measure_iUnion_le _).trans ?_))
    have hball : ∀ k : Fin n,
        volume (ball (Z k) (8 * R * (n : ℝ) ^ (-9 : ℝ) * Real.exp (-m))) =
          ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-18 : ℝ) * (Real.exp (-2)) ^ m) :=
      fun k ↦ by
        rw [volume_ball_eq _ (by positivity)]
        congr 1
        have hnpow : ((n : ℝ) ^ (-9 : ℝ)) ^ 2 = (n : ℝ) ^ (-18 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-9 : ℝ)) 2, ← Real.rpow_mul hn0.le]
          norm_num
        have hexp : (Real.exp (-(m : ℝ))) ^ 2 = (Real.exp (-2)) ^ m := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          ring
        calc Real.pi * (8 * R * (n : ℝ) ^ (-9 : ℝ) * Real.exp (-m)) ^ 2
            = Real.pi * (64 * R ^ 2 * ((n : ℝ) ^ (-9 : ℝ)) ^ 2 *
                (Real.exp (-(m : ℝ))) ^ 2) := by ring
          _ = 64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-18 : ℝ) * (Real.exp (-2)) ^ m := by
              rw [hnpow, hexp]
              ring
    exact (calc ∑' k : Fin n, volume (ball (Z k) (8 * R * (n : ℝ) ^ (-9 : ℝ) * Real.exp (-m)))
        = ∑ k : Fin n, volume (ball (Z k) (8 * R * (n : ℝ) ^ (-9 : ℝ) * Real.exp (-m))) :=
          tsum_fintype _
      _ = (n : ℝ≥0∞) *
            ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-18 : ℝ) * (Real.exp (-2)) ^ m) := by
          simp_rw [hball, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ) * (Real.exp (-2)) ^ m) := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1
          have hpow : (n : ℝ) * (n : ℝ) ^ (-18 : ℝ) = (n : ℝ) ^ (-17 : ℝ) := by
            rw [← Real.rpow_one_add' hn0.le (by norm_num : (1 : ℝ) + -18 ≠ 0)]; norm_num
          calc (n : ℝ) * (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-18 : ℝ) * Real.exp (-2) ^ m)
              = 64 * Real.pi * R ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-18 : ℝ)) * Real.exp (-2) ^ m := by
                ring
            _ = 64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ) * Real.exp (-2) ^ m := by rw [hpow]
      _ = ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
            (ENNReal.ofReal (Real.exp (-2))) ^ m := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.exp_pos _).le]).le
  have hrem_le : ∫⁻ z in closedBall (0 : ℂ) R,
        ENNReal.ofReal (max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0) ≤
      ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
        (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ := by
    calc ∫⁻ z in closedBall (0 : ℂ) R,
          ENNReal.ofReal (max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0)
        = ∫⁻ t in ⋃ m : ℕ, Set.Ioc (m : ℝ) ((m : ℝ) + 1),
            (volume.restrict (closedBall (0 : ℂ) R))
              {z : ℂ | t < max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0} := by
            rw [hlayer, circular_Ioi_eq_iUnion_Ioc]
      _ ≤ ∑' m : ℕ, ∫⁻ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1),
            (volume.restrict (closedBall (0 : ℂ) R))
              {z : ℂ | t < max (logPos ‖circularLogDerivSum Z γ z‖ - L) 0} :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ∫⁻ _t in Set.Ioc (m : ℝ) ((m : ℝ) + 1),
            (ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
              (ENNReal.ofReal (Real.exp (-2))) ^ m) :=
            tsum_le_tsum fun m ↦ setLIntegral_mono_ae' measurableSet_Ioc
              (ae_of_all _ fun t ht ↦ hvol_slice m t ht)
      _ = ∑' m : ℕ, ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
            (ENNReal.ofReal (Real.exp (-2))) ^ m :=
            tsum_congr fun m ↦ by
              rw [setLIntegral_const, Real.volume_Ioc, show (m : ℝ) + 1 - m = 1 by ring,
                ENNReal.ofReal_one, mul_one]
      _ = ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
            (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hexp_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1_sub : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-2)) =
      ENNReal.ofReal (1 - Real.exp (-2)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  have hnpow_le : (n : ℝ) ^ (-17 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hn0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 (by norm_num))
  have hrem_enn : ENNReal.ofReal (64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ)) *
        (1 - ENNReal.ofReal (Real.exp (-2)))⁻¹ ≤
      ENNReal.ofReal (((64 * Real.pi * R ^ 2 / (1 - Real.exp (-2))) / Real.log 2) *
        Real.log n) := by
    rw [h1_sub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hexp_lt1),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.log n / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
    have hden : 0 < 1 - Real.exp (-2) := sub_pos.mpr hexp_lt1
    calc 64 * Real.pi * R ^ 2 * (n : ℝ) ^ (-17 : ℝ) * (1 - Real.exp (-2))⁻¹
        ≤ 64 * Real.pi * R ^ 2 * 1 * (1 - Real.exp (-2))⁻¹ := by gcongr
      _ = (64 * Real.pi * R ^ 2 / (1 - Real.exp (-2))) * 1 := by ring
      _ ≤ (64 * Real.pi * R ^ 2 / (1 - Real.exp (-2))) * (Real.log n / Real.log 2) := by gcongr
      _ = ((64 * Real.pi * R ^ 2 / (1 - Real.exp (-2))) / Real.log 2) * Real.log n := by ring
  refine hint_le.trans ((add_le_add le_rfl (hrem_le.trans hrem_enn)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; dsimp only [K₂, L]; ring

private lemma circular_logNeg_slice_measure {n : ℕ} (Z : Fin n → ℂ) (k₀ : Fin n)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α C_H : ℝ}
    (h_abs : ∀ c r : ℝ, 0 ≤ r → ρ.real {x : ℝ | |x - c| ≤ r} ≤ C_H * (2 * r) ^ α)
    {z : ℂ} (hz : ∀ k : Fin n, z ≠ Z k) (hz_neg : z ≠ -Z k₀)
    {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s) :
    (Measure.pi fun _ : Fin n ↦ ρ)
        {γ : Fin n → ℝ | s < max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0} ≤
      ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α *
        Real.exp (-(α * t₀)) * Real.exp (-(α * s))) := by
  let E_split := Equiv.piSplitAt k₀ (fun _ : Fin n ↦ ℝ)
  have hmp : MeasurePreserving E_split (Measure.pi fun _ : Fin n ↦ ρ)
      (ρ.prod (Measure.pi fun _ : {i : Fin n // i ≠ k₀} ↦ ρ)) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ ρ) k₀
  have hE_symm_meas : Measurable E_split.symm := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases hj : j = k₀
    · subst hj
      have hfun : (fun p : ℝ × ({i : Fin n // i ≠ j} → ℝ) ↦ E_split.symm p j) = Prod.fst := by
        ext p; simp [E_split]
      rw [hfun]; exact measurable_fst
    · have hfun : (fun p : ℝ × ({i : Fin n // i ≠ k₀} → ℝ) ↦ E_split.symm p j) =
          fun p ↦ p.2 (⟨j, hj⟩ : {i : Fin n // i ≠ k₀}) := by
        ext p; simp [E_split, hj]
      rw [hfun]; exact (measurable_pi_apply (⟨j, hj⟩ : {i : Fin n // i ≠ k₀})).comp measurable_snd
  let S_set : Set (Fin n → ℝ) :=
    {γ : Fin n → ℝ | s < max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0}
  have hS_meas : MeasurableSet S_set := by
    have hm0 : Measurable (fun γ : Fin n → ℝ ↦ circularLogDerivSum Z γ z) :=
      (measurable_circularLogDerivSum Z).comp (measurable_id.prodMk measurable_const)
    exact measurableSet_lt measurable_const
      (((hm0.norm.log.neg.max measurable_const).sub measurable_const).max measurable_const)
  have hpre_eq : E_split ⁻¹' (E_split.symm ⁻¹' S_set) = S_set := by ext γ; simp [E_split]
  have hpre_meas : MeasurableSet (E_split.symm ⁻¹' S_set) := hS_meas.preimage hE_symm_meas
  rw [show (Measure.pi fun _ : Fin n ↦ ρ) S_set =
      (Measure.pi fun _ : Fin n ↦ ρ) (E_split ⁻¹' (E_split.symm ⁻¹' S_set)) by rw [hpre_eq]]
  rw [hmp.measure_preimage hpre_meas.nullMeasurableSet, Measure.prod_apply_symm hpre_meas]
  have hsum_split : ∀ (x : ℝ) (w : {i : Fin n // i ≠ k₀} → ℝ),
      circularLogDerivSum Z (E_split.symm (x, w)) z =
        ((Z k₀ + z) / (Z k₀ - z)) * (x : ℂ) +
          ∑ j : {i : Fin n // i ≠ k₀}, ((Z j.1 + z) / (Z j.1 - z)) * (w j : ℂ) := fun x w ↦ by
    dsimp only [circularLogDerivSum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hx_eq : E_split.symm (x, w) k₀ = x := by simp [E_split]
    rw [hx_eq]; congr 1
    refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.erase k₀) ↦
        ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj ↦ by simp [E_split, Finset.ne_of_mem_erase hj])
  have hfib : ∀ w : {i : Fin n // i ≠ k₀} → ℝ,
      ρ {x : ℝ | (x, w) ∈ E_split.symm ⁻¹' S_set} ≤
      ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α *
        Real.exp (-(α * t₀)) * Real.exp (-(α * s))) := by
    intro w
    let S' : ℂ := ∑ j : {i : Fin n // i ≠ k₀}, ((Z j.1 + z) / (Z j.1 - z)) * (w j : ℂ)
    let ratio : ℂ := (Z k₀ - z) / (Z k₀ + z)
    let c₀ : ℝ := -(ratio * S').re
    let r₀ : ℝ := (‖z - Z k₀‖ / ‖z + Z k₀‖) * Real.exp (-(t₀ + s))
    have hsub : {x : ℝ | (x, w) ∈ E_split.symm ⁻¹' S_set} ⊆ {x : ℝ | |x - c₀| ≤ r₀} := by
      intro x hx
      simp only [Set.mem_preimage, S_set, Set.mem_ofPred_eq] at hx ⊢
      have hln_gt : t₀ + s < logNeg ‖circularLogDerivSum Z (E_split.symm (x, w)) z‖ := by
        linarith [(lt_max_iff.mp hx).resolve_right (not_lt.mpr hs.le)]
      have hnorm_pos : 0 < ‖circularLogDerivSum Z (E_split.symm (x, w)) z‖ := by
        by_contra h0
        have hzero : ‖circularLogDerivSum Z (E_split.symm (x, w)) z‖ = 0 :=
          le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [hzero, logNeg, Real.log_zero, neg_zero, max_self] at hln_gt; linarith
      have hneg_log : 0 < -Real.log ‖circularLogDerivSum Z (E_split.symm (x, w)) z‖ := by
        by_contra hle; rw [logNeg, max_eq_right (not_lt.mp hle)] at hln_gt; linarith
      rw [logNeg, max_eq_left hneg_log.le] at hln_gt
      have hnorm_le : ‖circularLogDerivSum Z (E_split.symm (x, w)) z‖ ≤
          Real.exp (-(t₀ + s)) := by
        rw [← Real.exp_log hnorm_pos]; exact (Real.exp_lt_exp.mpr (by linarith)).le
      have hzk_sub : Z k₀ - z ≠ 0 := sub_ne_zero.mpr (hz k₀).symm
      have hzk_add : Z k₀ + z ≠ 0 := fun h0 ↦ hz_neg (by rw [eq_neg_of_add_eq_zero_right h0])
      have hmul_eq : ratio * circularLogDerivSum Z (E_split.symm (x, w)) z =
          (x : ℂ) + ratio * S' := by
        rw [hsum_split x w, mul_add]
        dsimp only [ratio]
        have hinv : (Z k₀ - z) / (Z k₀ + z) * ((Z k₀ + z) / (Z k₀ - z)) = 1 := by
          field_simp [hzk_sub, hzk_add]
        rw [← mul_assoc, hinv, one_mul]
      have hratio_norm : ‖ratio‖ = ‖z - Z k₀‖ / ‖z + Z k₀‖ := by
        dsimp only [ratio]
        rw [norm_div, norm_sub_rev, add_comm (Z k₀) z]
      have hre_le : |x - c₀| ≤ ‖(x : ℂ) + ratio * S'‖ := by
        rw [show x - c₀ = ((x : ℂ) + ratio * S').re by
          dsimp only [c₀]; rw [sub_neg_eq_add, Complex.add_re, Complex.ofReal_re]]
        exact Complex.abs_re_le_norm _
      calc |x - c₀|
          ≤ ‖ratio * circularLogDerivSum Z (E_split.symm (x, w)) z‖ := hmul_eq ▸ hre_le
        _ = ‖ratio‖ * ‖circularLogDerivSum Z (E_split.symm (x, w)) z‖ := norm_mul _ _
        _ ≤ r₀ := by rw [hratio_norm]; exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    have hρ_bd := h_abs c₀ r₀ (by positivity)
    have hC_nn : 0 ≤ C_H * (2 * r₀) ^ α := le_trans measureReal_nonneg hρ_bd
    have hrpow_eq : C_H * (2 * r₀) ^ α =
        C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α *
          Real.exp (-(α * t₀)) * Real.exp (-(α * s)) := by
      dsimp only [r₀]
      rw [show 2 * (‖z - Z k₀‖ / ‖z + Z k₀‖ * Real.exp (-(t₀ + s))) =
          (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) * Real.exp (-(t₀ + s)) by ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.exp_mul, show -(t₀ + s) * α = -(α * t₀) + -(α * s) by ring, Real.exp_add]
      ring
    have hρ_enn : ρ {x : ℝ | |x - c₀| ≤ r₀} ≤ ENNReal.ofReal (C_H * (2 * r₀) ^ α) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hC_nn).mpr hρ_bd
    exact (measure_mono hsub).trans (hρ_enn.trans_eq (by rw [hrpow_eq]))
  have _ : IsProbabilityMeasure (Measure.pi fun _ : {i : Fin n // i ≠ k₀} ↦ ρ) := inferInstance
  calc ∫⁻ w : {i : Fin n // i ≠ k₀} → ℝ, ρ {x : ℝ | (x, w) ∈ E_split.symm ⁻¹' S_set}
        ∂(Measure.pi fun _ : {i : Fin n // i ≠ k₀} ↦ ρ)
      ≤ ∫⁻ _w : {i : Fin n // i ≠ k₀} → ℝ,
          ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α *
            Real.exp (-(α * t₀)) * Real.exp (-(α * s)))
          ∂(Measure.pi fun _ : {i : Fin n // i ≠ k₀} ↦ ρ) := lintegral_mono hfib
    _ = ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α *
          Real.exp (-(α * t₀)) * Real.exp (-(α * s))) := by simp

private lemma circular_lintegral_closedBall_inv_rpow {α R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (a : ℂ) :
    ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖z + a‖ ^ (-α)) ≤
      ENNReal.ofReal (Real.pi * R ^ 2 + 2 * Real.pi) := by
  have hpt : ∀ z : ℂ,
      (closedBall (0 : ℂ) R).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z ≤
        (closedBall (0 : ℂ) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) z +
          (ball (-a) 1).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      by_cases hn : 1 ≤ ‖z + a‖
      · have hle : ‖z + a‖ ^ (-α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
        exact (ENNReal.ofReal_le_one.mpr hle).trans le_self_add
      · push Not at hn
        have hball : z ∈ ball (-a) 1 := by
          rw [mem_ball_iff_norm, sub_neg_eq_add]
          exact hn
        rw [Set.indicator_of_mem hball]
        exact le_add_self
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hterm1 : ∫⁻ z, (closedBall (0 : ℂ) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) z =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one,
      volume_closedBall_zero_eq hR]
  have hterm2_trans :
      ∫⁻ z, (ball (-a) 1).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z =
        ∫⁻ w, (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-α))) w := by
    rw [← lintegral_add_right_eq_self
      (fun z ↦ (ball (-a) 1).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z) (-a)]
    refine lintegral_congr fun w ↦ ?_
    have hmem : w + (-a) ∈ ball (-a) 1 ↔ w ∈ ball (0 : ℂ) 1 := by
      simp
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw, neg_add_cancel_right]
    · rw [Set.indicator_of_notMem (fun h ↦ hw (hmem.mp h)), Set.indicator_of_notMem hw]
  have hterm2_polar :
      ∫⁻ w, (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-α))) w ≤
        ENNReal.ofReal (2 * Real.pi) := by
    have hm : Measurable
        ((ball (0 : ℂ) 1).indicator fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ (-α))) :=
      (measurable_norm.pow_const _).ennreal_ofReal.indicator measurableSet_ball
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm]
    have hray : ∀ u : sphere (0 : ℂ) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ ℂ - 1)) *
            (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-α))) (r • (u : ℂ))) ≤
          1 := fun u ↦ by
      have hpt_r : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ ℂ - 1)) *
            (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-α))) (r • (u : ℂ)) ≤
            (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) r := fun r hr ↦ by
        have hr0 : 0 < r := Set.mem_Ioi.mp hr
        have hnorm_u : ‖r • (u : ℂ)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
        by_cases hr1 : r < 1
        · have hmem : r • (u : ℂ) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, hnorm_u]; exact hr1
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hr0, hr1⟩),
            Complex.finrank_real_complex, show 2 - 1 = 1 by norm_num, pow_one,
            hnorm_u, ← ENNReal.ofReal_mul hr0.le]
          refine ENNReal.ofReal_le_one.mpr ?_
          calc r * r ^ (-α) = r ^ (1 : ℝ) * r ^ (-α) := by rw [Real.rpow_one]
            _ = r ^ (1 + -α) := (Real.rpow_add hr0 1 (-α)).symm
            _ ≤ 1 := Real.rpow_le_one hr0.le hr1.le (by linarith)
        · have hnot : r • (u : ℂ) ∉ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, hnorm_u]; exact hr1
          rw [Set.indicator_of_notMem hnot, mul_zero]; exact bot_le
      calc (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ ℂ - 1)) *
              (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-α))) (r • (u : ℂ)))
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) r :=
            setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt_r)
        _ ≤ ∫⁻ r, (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) r :=
            setLIntegral_le_lintegral _ _
        _ = 1 := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo, sub_zero,
              ENNReal.ofReal_one]
    calc ∫⁻ u : sphere (0 : ℂ) 1, (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (Module.finrank ℝ ℂ - 1)) *
              (ball (0 : ℂ) 1).indicator (fun w ↦ ENNReal.ofReal (‖w‖ ^ (-α))) (r • (u : ℂ)))
          ∂(volume : Measure ℂ).toSphere
        ≤ ∫⁻ _u : sphere (0 : ℂ) 1, 1 ∂(volume : Measure ℂ).toSphere := lintegral_mono hray
      _ = (volume : Measure ℂ).toSphere Set.univ := by simp
      _ = ENNReal.ofReal (2 * Real.pi) := by
          rw [TauCeti.toSphere_volume_apply_univ, Complex.finrank_real_complex]
          simp [Real.Gamma_one]
  calc ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖z + a‖ ^ (-α))
      = ∫⁻ z, (closedBall (0 : ℂ) R).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z := by
        rw [lintegral_indicator measurableSet_closedBall]
    _ ≤ ∫⁻ z, ((closedBall (0 : ℂ) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) z +
          (ball (-a) 1).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z) :=
        lintegral_mono hpt
    _ = (∫⁻ z, (closedBall (0 : ℂ) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) +
          ∫⁻ z, (ball (-a) 1).indicator (fun w ↦ ENNReal.ofReal (‖w + a‖ ^ (-α))) z :=
        lintegral_add_left (measurable_one.indicator measurableSet_closedBall) _
    _ ≤ ENNReal.ofReal (Real.pi * R ^ 2) + ENNReal.ofReal (2 * Real.pi) :=
        add_le_add (hterm1.le) (hterm2_trans ▸ hterm2_polar)
    _ = ENNReal.ofReal (Real.pi * R ^ 2 + 2 * Real.pi) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

private lemma circular_logNeg_inner_bound {n : ℕ} (Z : Fin n → ℂ) (k₀ : Fin n)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α C_H : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hC_H : 0 < C_H)
    (h_abs : ∀ c r : ℝ, 0 ≤ r → ρ.real {x : ℝ | |x - c| ≤ r} ≤ C_H * (2 * r) ^ α)
    {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ R) (hn : 2 ≤ n)
    {z : ℂ} (hz_ball : z ∈ closedBall (0 : ℂ) R)
    (hz : ∀ k : Fin n, z ≠ Z k) (hz_neg : z ≠ -Z k₀) :
    let t₀ : ℝ := (A / α) * Real.log n
    ∫⁻ γ, ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0)
        ∂(Measure.pi fun _ : Fin n ↦ ρ) ≤
      ENNReal.ofReal (C_H * (2 * R) ^ α * α⁻¹ * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) *
        ENNReal.ofReal (‖z + Z k₀‖ ^ (-α)) := by
  intro t₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hn0 : (0 : ℝ) < n := by positivity
  have ht₀ : 0 < t₀ := by dsimp only [t₀]; positivity
  have heq_t0 : Real.exp (-(α * t₀)) = (n : ℝ) ^ (-A) := by
    dsimp only [t₀]
    rw [show -(α * (A / α * Real.log n)) = Real.log n * (-A) by field_simp [hα0.ne'],
      Real.rpow_def_of_pos hn0]
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ρ
  have _ : IsProbabilityMeasure μ := inferInstance
  have hlayer : ∫⁻ γ, ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0) ∂μ =
      ∫⁻ s in Set.Ioi (0 : ℝ),
        μ {γ : Fin n → ℝ | s < max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0} := by
    refine lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun _ ↦ le_max_right _ _) ?_
    have hm0 : Measurable (fun γ : Fin n → ℝ ↦ circularLogDerivSum Z γ z) :=
      (measurable_circularLogDerivSum Z).comp (measurable_id.prodMk measurable_const)
    exact ((((hm0.norm.log.neg.max measurable_const).sub
      measurable_const).max measurable_const).aemeasurable)
  have hslice_ae : ∫⁻ s in Set.Ioi (0 : ℝ),
        μ {γ : Fin n → ℝ | s < max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0} ≤
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α * (n : ℝ) ^ (-A)) *
          ENNReal.ofReal (Real.exp (-(α * s))) := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs ↦ ?_)
    have hbd := circular_logNeg_slice_measure Z k₀ h_abs hz hz_neg ht₀ (Set.mem_Ioi.mp hs)
    rw [heq_t0, ENNReal.ofReal_mul (by positivity)] at hbd
    exact hbd
  have hint_s : ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α * (n : ℝ) ^ (-A)) *
          ENNReal.ofReal (Real.exp (-(α * s))) =
      ENNReal.ofReal (C_H * (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α * α⁻¹ * (n : ℝ) ^ (-A)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_ofReal_exp_neg_mul hα0,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hdist_le : ‖z - Z k₀‖ ≤ R * (1 + ‖Z k₀‖) := by
    calc ‖z - Z k₀‖ ≤ ‖z‖ + ‖Z k₀‖ := norm_sub_le z (Z k₀)
      _ ≤ R + ‖Z k₀‖ := by linarith [mem_closedBall_zero_iff.mp hz_ball]
      _ ≤ R * (1 + ‖Z k₀‖) := by nlinarith [norm_nonneg (Z k₀)]
  have hpow_le : (2 * ‖z - Z k₀‖) ^ α ≤ (2 * R) ^ α * (1 + ‖Z k₀‖) := by
    have h1 : (2 * ‖z - Z k₀‖) ^ α ≤ ((2 * R) * (1 + ‖Z k₀‖)) ^ α := by
      rw [show (2 * R) * (1 + ‖Z k₀‖) = 2 * (R * (1 + ‖Z k₀‖)) by ring]
      exact Real.rpow_le_rpow (by positivity) (by gcongr) hα0.le
    have h2 : (1 + ‖Z k₀‖) ^ α ≤ 1 + ‖Z k₀‖ :=
      Real.rpow_le_self_of_one_le (by linarith [norm_nonneg (Z k₀)]) hα1
    calc (2 * ‖z - Z k₀‖) ^ α
        ≤ ((2 * R) * (1 + ‖Z k₀‖)) ^ α := h1
      _ = (2 * R) ^ α * (1 + ‖Z k₀‖) ^ α := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 * R) ^ α * (1 + ‖Z k₀‖) := by gcongr
  have hsplit_pow : (2 * (‖z - Z k₀‖ / ‖z + Z k₀‖)) ^ α =
      (2 * ‖z - Z k₀‖) ^ α * (‖z + Z k₀‖ ^ (-α)) := by
    rw [show 2 * (‖z - Z k₀‖ / ‖z + Z k₀‖) = (2 * ‖z - Z k₀‖) / ‖z + Z k₀‖ by ring,
      Real.div_rpow (by positivity) (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
      div_eq_mul_inv]
  refine (hlayer ▸ hslice_ae).trans (hint_s ▸ ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hsplit_pow]
  calc C_H * ((2 * ‖z - Z k₀‖) ^ α * ‖z + Z k₀‖ ^ (-α)) * α⁻¹ * (n : ℝ) ^ (-A)
      ≤ C_H * ((2 * R) ^ α * (1 + ‖Z k₀‖) * ‖z + Z k₀‖ ^ (-α)) * α⁻¹ * (n : ℝ) ^ (-A) := by
        gcongr
    _ = C_H * (2 * R) ^ α * α⁻¹ * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖) * ‖z + Z k₀‖ ^ (-α) := by ring

private lemma circular_logNeg_tail_prob {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (Z : Fin n → ℂ)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α : ℝ} (hρ_nonneg : ∀ᵐ x ∂ρ, 0 ≤ x)
    (hρ_holder : HasIntervalHolder ρ α) {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ R) :
    let K₄ : ℝ := A / α
    let C_rem : ℝ := (Real.pi * R ^ 2 + 2 * Real.pi) *
      (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose *
      (2 * R) ^ α * α⁻¹ / (10 * Real.log 2)
    let G : (Fin n → ℝ) → ℝ≥0∞ := fun γ ↦
      ∫⁻ z in closedBall (0 : ℂ) R,
        ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - K₄ * Real.log n) 0)
    0 < C_rem ∧
      (Measure.pi fun _ : Fin n ↦ ρ) {γ : Fin n → ℝ | ENNReal.ofReal (10 * Real.log n) ≤ G γ} ≤
        ENNReal.ofReal (C_rem * (n : ℝ) ^ (-A) *
          (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖)) := by
  intro K₄ C_rem G
  have hα0 : 0 < α := hρ_holder.1
  have hα1 : α ≤ 1 := hρ_holder.2.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  let C_H : ℝ := (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose
  have hC_H : 0 < C_H := (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose_spec.1
  have h_abs := (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose_spec.2
  refine ⟨by dsimp only [C_rem, C_H]; positivity, ?_⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k : Fin n ↦ ‖Z k‖)
    Finset.univ_nonempty
  have hinf_eq : (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) = ‖Z k₀‖ :=
    le_antisymm (Finset.inf'_le (fun k ↦ ‖Z k‖) (Finset.mem_univ k₀))
      (Finset.le_inf' _ _ fun k _ ↦ hk₀ k (Finset.mem_univ k))
  let t₀ : ℝ := K₄ * Real.log n
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ρ
  have _ : IsProbabilityMeasure μ := inferInstance
  have hF_meas : Measurable (Function.uncurry fun (γ : Fin n → ℝ) (z : ℂ) ↦
      ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0)) :=
    (((((measurable_circularLogDerivSum Z).norm.log.neg.max measurable_const).sub
      measurable_const).max measurable_const).ennreal_ofReal)
  have hG_meas : Measurable G := hF_meas.lintegral_prod_right'
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hG_meas (ENNReal.ofReal (10 * Real.log n))
  have htonelli : ∫⁻ γ, G γ ∂μ =
      ∫⁻ z in closedBall (0 : ℂ) R,
        ∫⁻ γ, ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0) ∂μ :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hnull : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R)),
      (∀ k : Fin n, z ≠ Z k) ∧ z ≠ -Z k₀ := by
    have hfin : (Set.range Z ∪ {-Z k₀}).Finite :=
      (Set.finite_range Z).union (Set.finite_singleton _)
    have hzero : volume (Set.range Z ∪ {-Z k₀}) = 0 := hfin.countable.measure_zero volume
    rw [ae_iff, Measure.restrict_apply₀ (by measurability)]
    refine measure_mono_null (fun z hz ↦ ?_) hzero
    by_cases h1 : ∃ k : Fin n, z = Z k
    · obtain ⟨k, rfl⟩ := h1; exact Or.inl ⟨k, rfl⟩
    · refine Or.inr (by
        by_contra hne
        exact hz.1 ⟨fun k h ↦ h1 ⟨k, h⟩, hne⟩)
  have htotal_int : ∫⁻ γ, G γ ∂μ ≤
      ENNReal.ofReal ((Real.pi * R ^ 2 + 2 * Real.pi) * C_H * (2 * R) ^ α * α⁻¹ *
        (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) := by
    rw [htonelli]
    have hae_z : ∀ᵐ z ∂(volume.restrict (closedBall (0 : ℂ) R)),
        ∫⁻ γ, ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0) ∂μ ≤
          ENNReal.ofReal (C_H * (2 * R) ^ α * α⁻¹ * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) *
            ENNReal.ofReal (‖z + Z k₀‖ ^ (-α)) := by
      filter_upwards [hnull, ae_restrict_mem measurableSet_closedBall] with z ⟨hz, hz_neg⟩ hzm
      exact circular_logNeg_inner_bound Z k₀ hα0 hα1 hC_H h_abs hA hR hn hzm hz hz_neg
    calc ∫⁻ z in closedBall (0 : ℂ) R,
          ∫⁻ γ, ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - t₀) 0) ∂μ
        ≤ ∫⁻ z in closedBall (0 : ℂ) R,
            ENNReal.ofReal (C_H * (2 * R) ^ α * α⁻¹ * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) *
              ENNReal.ofReal (‖z + Z k₀‖ ^ (-α)) := lintegral_mono_ae hae_z
      _ = ENNReal.ofReal (C_H * (2 * R) ^ α * α⁻¹ * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) *
            ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (‖z + Z k₀‖ ^ (-α)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C_H * (2 * R) ^ α * α⁻¹ * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) *
            ENNReal.ofReal (Real.pi * R ^ 2 + 2 * Real.pi) :=
          mul_le_mul_of_nonneg_left
            (circular_lintegral_closedBall_inv_rpow hα0 hα1 (by positivity) (Z k₀)) bot_le
      _ = ENNReal.ofReal ((Real.pi * R ^ 2 + 2 * Real.pi) * C_H * (2 * R) ^ α * α⁻¹ *
            (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h10_pos : ENNReal.ofReal (10 * Real.log n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hdiv : μ {γ : Fin n → ℝ | ENNReal.ofReal (10 * Real.log n) ≤ G γ} ≤
      (ENNReal.ofReal (10 * Real.log n))⁻¹ * ∫⁻ γ, G γ ∂μ := by
    calc μ {γ : Fin n → ℝ | ENNReal.ofReal (10 * Real.log n) ≤ G γ}
        = (ENNReal.ofReal (10 * Real.log n))⁻¹ *
            (ENNReal.ofReal (10 * Real.log n) *
              μ {γ : Fin n → ℝ | ENNReal.ofReal (10 * Real.log n) ≤ G γ}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel h10_pos ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (10 * Real.log n))⁻¹ * ∫⁻ γ, G γ ∂μ :=
            mul_le_mul_of_nonneg_left hmarkov bot_le
  refine hdiv.trans ((mul_le_mul_of_nonneg_left htotal_int bot_le).trans ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), hinf_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv_le : (10 * Real.log n)⁻¹ ≤ (10 * Real.log 2)⁻¹ :=
    inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
        (by norm_num))
  calc (10 * Real.log n)⁻¹ *
        ((Real.pi * R ^ 2 + 2 * Real.pi) * C_H * (2 * R) ^ α * α⁻¹ *
          (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖))
      ≤ (10 * Real.log 2)⁻¹ *
          ((Real.pi * R ^ 2 + 2 * Real.pi) * C_H * (2 * R) ^ α * α⁻¹ *
            (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖)) := by gcongr
    _ = C_rem * (n : ℝ) ^ (-A) * (1 + ‖Z k₀‖) := by dsimp only [C_rem]; ring

end CircularHelpers

/-! ### 1. Deterministic and General Hölder/Poly-Tail Anti-Concentration (Circular) -/

section GeneralCircularAntiConcentration

/-- **Deterministic-`Z` anti-concentration estimate for circular randomized derivatives**:
given any Borel probability measure `ρ` supported on `[0, ∞)` with `HasIntervalHolder ρ α` and
`HasPolyTail ρ c`, `A > 0`, and a compactly supported `C²` test function `φ : ℂ → ℝ`, there exist
`C, K > 0` depending only on `ρ, α, c, A, φ` such that for all `n ≥ 2` and all `Z : Fin n → ℂ`,
`(Measure.pi fun _ ↦ ρ).real {γ | K * log n / n ≤ |∫ φ d tilde ν_n - ∫ φ d μ_n|} ≤`
`C * n ^ (-A) * (1 + min_k ‖Z k‖)`. -/
theorem circular_antiConcentration_deterministic {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {α c : ℝ} (hρ_nonneg : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ_holder : HasIntervalHolder ρ α)
    (hρ_tail : HasPolyTail ρ c) {A : ℝ} (hA : 0 < A) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → ℂ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (Measure.pi fun _ : Fin n ↦ ρ).real {γ : Fin n → ℝ |
        K * Real.log n / n ≤
          |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)|} ≤
        C * (n : ℝ) ^ (-A) * (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) := by
  obtain ⟨R, MΔ, hR, hts, hMΔ, hΔ_bd⟩ := exists_closedBall_and_bounds hφ hc
  obtain ⟨C_T, hC_T, h_tail⟩ := hρ_tail.measure_gt_le
  have hc_pos : 0 < c := hρ_tail.c_pos
  have hα0 : 0 < α := hρ_holder.1
  let K₂ : ℝ := Real.pi * R ^ 2 * (10 + (A + 1) / c) +
    (64 * Real.pi * R ^ 2 / (1 - Real.exp (-2))) / Real.log 2
  let K₄ : ℝ := A / α
  let C_rem : ℝ := (Real.pi * R ^ 2 + 2 * Real.pi) *
    (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose *
    (2 * R) ^ α * α⁻¹ / (10 * Real.log 2)
  let K : ℝ := (2 * Real.pi)⁻¹ * MΔ * (K₂ + Real.pi * R ^ 2 * K₄ + 10) + 1
  have hK : 0 < K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hK2 : 0 ≤ K₂ := by dsimp only [K₂]; positivity
    have hK4 : 0 ≤ K₄ := by dsimp only [K₄]; positivity
    dsimp only [K]; positivity
  have hC_rem_pos : 0 < C_rem := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hC_H : 0 < (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose :=
      (hρ_holder.measureReal_abs_sub_le hρ_nonneg).choose_spec.1
    dsimp only [C_rem]; positivity
  refine ⟨C_T + C_rem, K, by positivity, hK, fun n hn Z ↦ ?_⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ρ
  have _ : IsProbabilityMeasure μ := inferInstance
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  let E_bad : Set (Fin n → ℝ) := {γ : Fin n → ℝ |
    K * Real.log n / n ≤
      |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)|}
  let E_tail : Set (Fin n → ℝ) := {γ : Fin n → ℝ | ∃ k : Fin n, (n : ℝ) ^ ((A + 1) / c) < γ k}
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun γ ↦
    ∫⁻ z in closedBall (0 : ℂ) R,
      ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - K₄ * Real.log n) 0)
  let E_neg : Set (Fin n → ℝ) := {γ : Fin n → ℝ | ENNReal.ofReal (10 * Real.log n) ≤ G γ}
  have hae_pos := ae_pos_pi_of_hasIntervalHolder (by omega : 1 ≤ n) hρ_nonneg hρ_holder
  have hsub_ae : ∀ᵐ γ ∂μ, γ ∈ E_bad → γ ∈ E_tail ∪ E_neg := by
    filter_upwards [hae_pos] with γ ⟨hγ_pos, _⟩ hγ_bad
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_tail, hnot_neg⟩
    have hγ_le : ∀ k : Fin n, γ k ≤ (n : ℝ) ^ ((A + 1) / c) := fun k ↦ by
      by_contra hgt; push Not at hgt; exact hnot_tail ⟨k, hgt⟩
    have hG_lt : G γ < ENNReal.ofReal (10 * Real.log n) := lt_of_not_ge hnot_neg
    have hlogPos_bd := circular_logPos_bound_of_weights_le hn Z hγ_pos hc_pos hA hR hγ_le
    have hlogNeg_bd :
        ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖) ≤
        ENNReal.ofReal ((Real.pi * R ^ 2 * K₄ + 10) * Real.log n) := by
      have hpt : ∀ z : ℂ, ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖) ≤
          ENNReal.ofReal (K₄ * Real.log n) +
            ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - K₄ * Real.log n) 0) :=
        fun z ↦ by
          rw [← ENNReal.ofReal_add (by dsimp only [K₄]; positivity) (le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (le_add_max_sub _ _)
      have hsplit : ∫⁻ z in closedBall (0 : ℂ) R,
            (ENNReal.ofReal (K₄ * Real.log n) +
              ENNReal.ofReal (max (logNeg ‖circularLogDerivSum Z γ z‖ - K₄ * Real.log n) 0)) =
          ENNReal.ofReal (Real.pi * R ^ 2 * (K₄ * Real.log n)) + G γ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          volume_closedBall_zero_eq (by positivity : 0 ≤ R), mul_comm,
          ← ENNReal.ofReal_mul (by positivity)]
      refine (lintegral_mono hpt).trans (hsplit ▸ ?_)
      refine (add_le_add le_rfl hG_lt.le).trans_eq ?_
      rw [← ENNReal.ofReal_add (by dsimp only [K₄]; positivity) (by positivity)]
      congr 1; ring
    have hpot := circular_deterministic_pot_reduction hn Z hγ_pos hφ hc hts hΔ_bd
    have hexp_pos : 0 < 1 - Real.exp (-2) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hK2 : 0 ≤ K₂ := by dsimp only [K₂]; positivity
    have hK4 : 0 ≤ K₄ := by dsimp only [K₄]; positivity
    have hsum_bd :
        (∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logPos ‖circularLogDerivSum Z γ z‖)) +
          (∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (logNeg ‖circularLogDerivSum Z γ z‖)) ≤
        ENNReal.ofReal ((K₂ + (Real.pi * R ^ 2 * K₄ + 10)) * Real.log n) := by
      refine (add_le_add hlogPos_bd hlogNeg_bd).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have htot_lt : ENNReal.ofReal |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
          ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)| <
        ENNReal.ofReal (K * Real.log n / n) := by
      have hpot' : ENNReal.ofReal |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)| ≤
          ENNReal.ofReal ((2 * Real.pi * n)⁻¹ * MΔ) *
            ENNReal.ofReal ((K₂ + (Real.pi * R ^ 2 * K₄ + 10)) * Real.log n) :=
        hpot.trans (mul_le_mul_of_nonneg_left hsum_bd bot_le)
      rw [← ENNReal.ofReal_mul (by positivity)] at hpot'
      refine hpot'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have hrw : (2 * Real.pi * ↑n)⁻¹ * MΔ *
            ((K₂ + (Real.pi * R ^ 2 * K₄ + 10)) * Real.log n) =
          ((2 * Real.pi)⁻¹ * MΔ * (K₂ + Real.pi * R ^ 2 * K₄ + 10)) *
            Real.log n / n := by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn_ne]; ring
      have hK_eq : K * Real.log n / n =
          ((2 * Real.pi)⁻¹ * MΔ * (K₂ + Real.pi * R ^ 2 * K₄ + 10)) *
            Real.log n / n + Real.log n / n := by
        dsimp only [K]; ring
      have hpos_ln : 0 < Real.log n / n := by positivity
      linarith [hrw, hK_eq, hpos_ln]
    have hlt_real : |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
          ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)| < K * Real.log n / n :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp htot_lt
    exact (lt_irrefl _ (hlt_real.trans_le hγ_bad))
  have hmeas_le : μ E_bad ≤ μ E_tail + μ E_neg :=
    (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
  have htail_bd := circular_logPos_tail_event hn hc_pos h_tail hA
  have hneg_bd := (circular_logNeg_tail_prob hn Z hρ_nonneg hρ_holder hA hR).2
  have hmin_ge1 : 1 ≤ 1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖ := by
    have hnn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖ :=
      Finset.le_inf' _ _ fun k _ ↦ norm_nonneg _
    linarith
  have htot_enn : μ E_bad ≤
      ENNReal.ofReal ((C_T + C_rem) * (n : ℝ) ^ (-A) *
        (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖)) := by
    refine hmeas_le.trans ((add_le_add htail_bd hneg_bd).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : C_T * (n : ℝ) ^ (-A) ≤
        C_T * (n : ℝ) ^ (-A) * (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) :=
      le_mul_of_one_le_right (mul_nonneg hC_T.le (Real.rpow_nonneg (Nat.cast_nonneg n) (-A)))
        hmin_ge1
    calc C_T * (n : ℝ) ^ (-A) +
          C_rem * (n : ℝ) ^ (-A) * (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖)
        ≤ C_T * (n : ℝ) ^ (-A) * (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) +
            C_rem * (n : ℝ) ^ (-A) * (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) :=
          add_le_add hle1 le_rfl
      _ = (C_T + C_rem) * (n : ℝ) ^ (-A) *
            (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) := by ring
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ E_bad) (by positivity)).mp htot_enn

/-- **Unconditional `ENNReal` (`lintegral`) anti-concentration for circular randomized
derivatives under general Hölder/poly-tail weights**: holds without requiring integrability of
`min_k ‖Z k ω‖`. -/
theorem circular_antiConcentration_of_hasIntervalHolder_hasPolyTail_lintegral
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α c : ℝ}
    (hρ_nonneg : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ_holder : HasIntervalHolder ρ α)
    (hρ_tail : HasPolyTail ρ c) {A : ℝ} (hA : 0 < A) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → Ω → ℂ) (γ : Fin n → Ω → ℝ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (∀ k, Measurable (Z k)) → (∀ k, Measurable (γ k)) →
      IndepFun (fun ω k ↦ Z k ω) (fun ω k ↦ γ k ω) P →
      iIndepFun γ P → (∀ k, HasLaw (γ k) ρ P) →
      P {ω | K * Real.log n / n ≤
          |∫ z, φ z ∂(circularDerivMeasure (fun k ↦ Z k ω) (fun k ↦ γ k ω) : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-A)) *
          (1 + ∫⁻ ω, ENNReal.ofReal
            (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P) := by
  obtain ⟨C, K, hC, hK, hdet⟩ :=
    circular_antiConcentration_deterministic hρ_nonneg hρ_holder hρ_tail hA hφ hc
  refine ⟨C, K, hC, hK, fun {Ω} _ {P} _ n hn Z γ hZm hγm hind hγ_ind hγ_law ↦ ?_⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Z' : Ω → Fin n → ℂ := fun ω k ↦ Z k ω
  let γ' : Ω → Fin n → ℝ := fun ω k ↦ γ k ω
  have hZ' : Measurable Z' := measurable_pi_iff.mpr hZm
  have hγ' : Measurable γ' := measurable_pi_iff.mpr hγm
  let B : Set ((Fin n → ℂ) × (Fin n → ℝ)) := {p |
    K * Real.log n / n ≤
      |∫ z, φ z ∂(circularDerivMeasure p.1 p.2 : Measure ℂ) -
        ∫ z, φ z ∂(usualBaseMeasure p.1 : Measure ℂ)|}
  have hB_meas : MeasurableSet B := by
    have hg₁ : Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
        ∫ z, φ z ∂(circularDerivMeasure p.1 p.2 : Measure ℂ) :=
      measurable_integral_circularDerivMeasure hφ.continuous.measurable
    have hg₂ : Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
        ∫ z, φ z ∂(usualBaseMeasure p.1 : Measure ℂ) :=
      (measurable_integral_usualBaseMeasure hφ.continuous.measurable).comp measurable_fst
    exact measurableSet_le measurable_const (hg₁.sub hg₂).norm
  have hlaw_γ : HasLaw γ' (Measure.pi fun _ : Fin n ↦ ρ) P := hγ_ind.hasLaw_pi hγ_law
  have hprod_eq : P.map (fun ω ↦ (Z' ω, γ' ω)) =
      (P.map Z').prod (Measure.pi fun _ : Fin n ↦ ρ) := by
    rw [hind.map_prod_eq_prod_map_map hZ'.aemeasurable hγ'.aemeasurable, hlaw_γ.map_eq]
  have hpre : {ω | K * Real.log n / n ≤
        |∫ z, φ z ∂(circularDerivMeasure (fun k ↦ Z k ω) (fun k ↦ γ k ω) : Measure ℂ) -
          ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} =
      (fun ω ↦ (Z' ω, γ' ω)) ⁻¹' B := rfl
  have _ : IsProbabilityMeasure (P.map Z') :=
    (Measure.isProbabilityMeasure_map_iff hZ'.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ ρ) := inferInstance
  rw [hpre, ← Measure.map_apply (hZ'.prodMk hγ') hB_meas, hprod_eq, Measure.prod_apply hB_meas]
  have hslice : ∀ z : Fin n → ℂ, (Measure.pi fun _ : Fin n ↦ ρ) (Prod.mk z ⁻¹' B) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-A)) *
        (1 + ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖)) := by
    intro z
    have hnn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖ :=
      Finset.le_inf' _ _ fun k _ ↦ norm_nonneg _
    have henn : (Measure.pi fun _ : Fin n ↦ ρ) (Prod.mk z ⁻¹' B) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-A) *
          (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖)) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr (hdet n hn z)
    refine henn.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hnn, ENNReal.ofReal_one]
  have hmin_meas : Measurable (fun z : Fin n → ℂ ↦
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖) :=
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun k _ ↦
      (continuous_apply k).norm).measurable
  calc ∫⁻ z, (Measure.pi fun _ : Fin n ↦ ρ) (Prod.mk z ⁻¹' B) ∂(P.map Z')
      ≤ ∫⁻ z, ENNReal.ofReal (C * (n : ℝ) ^ (-A)) *
          (1 + ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖)) ∂(P.map Z') :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (C * (n : ℝ) ^ (-A)) *
          (1 + ∫⁻ z, ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖z k‖)
            ∂(P.map Z')) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (C * (n : ℝ) ^ (-A)) *
          (1 + ∫⁻ ω, ENNReal.ofReal
            (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P) := by
        rw [lintegral_map hmin_meas.ennreal_ofReal hZ']

/-- **General Bochner anti-concentration inequality for circular randomized derivatives**:
under `HasIntervalHolder ρ α`, `HasPolyTail ρ c`, independence of `Z` and i.i.d. `γ`, and
`Integrable (fun ω ↦ min_k ‖Z k ω‖) P`, gives the exact real probability bound
`P.real {ω | K * log n / n ≤ |∫ φ d tilde ν_n - ∫ φ d μ_n|} ≤`
`C * n ^ (-A) * (1 + ∫ ω, min_k ‖Z k ω‖ ∂P)`. -/
theorem circular_antiConcentration_of_hasIntervalHolder_hasPolyTail
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α c : ℝ}
    (hρ_nonneg : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ_holder : HasIntervalHolder ρ α)
    (hρ_tail : HasPolyTail ρ c) {A : ℝ} (hA : 0 < A) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → Ω → ℂ) (γ : Fin n → Ω → ℝ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (∀ k, Measurable (Z k)) → (∀ k, Measurable (γ k)) →
      IndepFun (fun ω k ↦ Z k ω) (fun ω k ↦ γ k ω) P →
      iIndepFun γ P → (∀ k, HasLaw (γ k) ρ P) →
      Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) P →
      P.real {ω | K * Real.log n / n ≤
          |∫ z, φ z ∂(circularDerivMeasure (fun k ↦ Z k ω) (fun k ↦ γ k ω) : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} ≤
        C * (n : ℝ) ^ (-A) *
          (1 + ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P) := by
  obtain ⟨C, K, hC, hK, hlin⟩ :=
    circular_antiConcentration_of_hasIntervalHolder_hasPolyTail_lintegral
      hρ_nonneg hρ_holder hρ_tail hA hφ hc
  refine ⟨C, K, hC, hK, fun {Ω} _ {P} _ n hn Z γ hZm hγm hind hγ_ind hγ_law hZ_int ↦ ?_⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hbd := hlin n hn Z γ hZm hγm hind hγ_ind hγ_law
  have hnn : 0 ≤ᵐ[P] fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖ :=
    ae_of_all _ fun ω ↦ Finset.le_inf' _ _ fun k _ ↦ norm_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hZ_int hnn, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (integral_nonneg_of_ae hnn),
    ← ENNReal.ofReal_mul (by positivity)] at hbd
  have hint_nn : 0 ≤ ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P :=
    integral_nonneg_of_ae hnn
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp hbd

end GeneralCircularAntiConcentration

/-! ### 2. Gamma Specialization (`prop6`) -/

section GammaCircularAntiConcentration

/-- **Deterministic-`Z` anti-concentration estimate for circular randomized derivatives with
`Gamma(β / 2, 1)` weights.** -/
theorem circular_antiConcentration_gammaMeasure_deterministic {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → ℂ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (Measure.pi fun _ : Fin n ↦ gammaMeasure (β / 2) 1).real {γ : Fin n → ℝ |
        K * Real.log n / n ≤
          |∫ z, φ z ∂(circularDerivMeasure Z γ : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure Z : Measure ℂ)|} ≤
        C * (n : ℝ) ^ (-A) * (1 + Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k‖) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hβ2 one_pos
  exact circular_antiConcentration_deterministic
    ((TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1).mono fun _ hx ↦ hx.le)
    (hasIntervalHolder_gammaMeasure hβ2 one_pos)
    (hasPolyTail_gammaMeasure hβ2 one_pos one_pos)
    hA hφ hc

/-- **Unconditional `ENNReal` (`lintegral`) anti-concentration estimate for circular randomized
derivatives with `Gamma(β / 2, 1)` weights.** -/
theorem circular_antiConcentration_gammaMeasure_lintegral {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → Ω → ℂ) (γ : Fin n → Ω → ℝ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (∀ k, Measurable (Z k)) → (∀ k, Measurable (γ k)) →
      IndepFun (fun ω k ↦ Z k ω) (fun ω k ↦ γ k ω) P →
      iIndepFun γ P → (∀ k, HasLaw (γ k) (gammaMeasure (β / 2) 1) P) →
      P {ω | K * Real.log n / n ≤
          |∫ z, φ z ∂(circularDerivMeasure (fun k ↦ Z k ω) (fun k ↦ γ k ω) : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-A)) *
          (1 + ∫⁻ ω, ENNReal.ofReal
            (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hβ2 one_pos
  exact circular_antiConcentration_of_hasIntervalHolder_hasPolyTail_lintegral
    ((TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1).mono fun _ hx ↦ hx.le)
    (hasIntervalHolder_gammaMeasure hβ2 one_pos)
    (hasPolyTail_gammaMeasure hβ2 one_pos one_pos)
    hA hφ hc

/-- **Anti-concentration inequality for circular randomized derivatives with `Gamma(β / 2, 1)`
weights**:
for all `β > 0`, `A > 0`, and compactly supported `C²` test functions `φ : ℂ → ℝ`, there exist
`C, K > 0` depending only on `β, A, φ` such that for every `n ≥ 2`, measurable `Z` and `γ` with
`Z` independent of `γ` and `γ` i.i.d. `Gamma(β / 2, 1)`, and
`Integrable (fun ω ↦ min_k ‖Z k ω‖) P`,
`P.real {ω | K * log n / n ≤ |∫ φ d tilde ν_n - ∫ φ d μ_n|} ≤`
`C * n ^ (-A) * (1 + ∫ ω, min_k ‖Z k ω‖ ∂P)`. -/
theorem circular_antiConcentration_gammaMeasure {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (n : ℕ) (hn : 2 ≤ n) (Z : Fin n → Ω → ℂ) (γ : Fin n → Ω → ℝ),
      let _ : NeZero n := ⟨by omega⟩
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      (∀ k, Measurable (Z k)) → (∀ k, Measurable (γ k)) →
      IndepFun (fun ω k ↦ Z k ω) (fun ω k ↦ γ k ω) P →
      iIndepFun γ P → (∀ k, HasLaw (γ k) (gammaMeasure (β / 2) 1) P) →
      Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) P →
      P.real {ω | K * Real.log n / n ≤
          |∫ z, φ z ∂(circularDerivMeasure (fun k ↦ Z k ω) (fun k ↦ γ k ω) : Measure ℂ) -
            ∫ z, φ z ∂(usualBaseMeasure (fun k ↦ Z k ω) : Measure ℂ)|} ≤
        C * (n : ℝ) ^ (-A) *
          (1 + ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖Z k ω‖) ∂P) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  have _ : IsProbabilityMeasure (gammaMeasure (β / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hβ2 one_pos
  exact circular_antiConcentration_of_hasIntervalHolder_hasPolyTail
    ((TauCeti.Probability.ae_pos_gammaMeasure (β / 2) 1).mono fun _ hx ↦ hx.le)
    (hasIntervalHolder_gammaMeasure hβ2 one_pos)
    (hasPolyTail_gammaMeasure hβ2 one_pos one_pos)
    hA hφ hc

end GammaCircularAntiConcentration

end Papers.arxiv_2404_12472

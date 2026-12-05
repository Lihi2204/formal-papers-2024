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

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2408_08806.ConcentrationBounds
public import Papers.arxiv_2408_08806.ErrataKLModel
public import Papers.arxiv_2408_08806.NormalLocation

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples Documenting Statement Discrepancies (Parts 1 and 2)

Self-contained counterexamples under standard Lean axioms on genuine statistical-model carriers
(`Measure ℝ`, `ProbabilityTheory.gaussianReal`, `Measure.pi`, and `powerPosterior`) documenting why
the first two statement adjustments in this formalization are mathematically necessary under the
paper's standing assumptions. Counterexamples for shrinking-temperature decay (Discrepancy 3) and
the finite-prior Normal location risk calculation (Discrepancy 4) live in
`Papers.arxiv_2408_08806.ErrataShrinkingAndRisk`.

## Main declarations

* `Papers.arxiv_2408_08806.sq_hellinger_gaussianPDFReal_one`,
  `Papers.arxiv_2408_08806.errata_ass2_hellinger_modulus_lower_bound`,
  `Papers.arxiv_2408_08806.errata_ass2_no_vanishing_modulus_ratio`:
  exact squared Hellinger distance $2(1 - \exp(-\theta^2 / 8))$ on the standard Normal location
  model, forcing $M_r \ge 1 / 4$ for every $0 < r \le \varepsilon_0$ and showing
  $\neg (M_{\nu_n} / \nu_n \to 0)$ whenever $\nu_n \to 0^+$.
* `Papers.arxiv_2408_08806.errata_lemma2_klDiv_eq_top`:
  a statistical model satisfying `IsPredictiveModelFamily`, `IsLocalHellingerLipschitz`, and
  `HasPosteriorConcentration` whose predictive Kullback–Leibler divergence against the power
  posterior equals `∞` with probability `1` for every `1 ≤ n` and every `τ ∈ [τMin, τMax]`.

## Source correspondence

* `tex/body.tex` (`arXiv:2408.08806`):
  Assumption 1 (`\label{ass:lipz}`, lines 73–80), Assumption 2 (`\label{ass:concentration}`,
  lines 83–91), and Lemma 2 (`\label{lemma:kl}`, lines 153–159).
* `tex/supp.tex` (`arXiv:2408.08806`):
  proof of Lemma 2 (lines 103–156).

## Formalization Notes

* **Discrepancy 1 (`body.tex` line 90)**: the side condition
  $M_{\nu_n} \ll \nu_n$ is incompatible with Assumption 1 on regular
  statistical models with positive Fisher information, including the flagship Normal location
  model, where $M_r \ge 1 / 4$ on $(0, \varepsilon_0]$ prevents $M_{\nu_n} / \nu_n \to 0$.
* **Discrepancy 2 (`body.tex` lines 153–159)**: Assumption 2 alone
  (parameter-ball concentration without local KL control or KL-ball concentration) does not keep
  the predictive Kullback–Leibler divergence finite; `klCounterDensity` satisfies
  `IsPredictiveModelFamily`, `IsLocalHellingerLipschitz`, and `HasPosteriorConcentration` while
  yielding `klDiv = ∞` with probability `1`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08806

/-! ### 1. Discrepancy 1: Positive Fisher Information vs. M_{ν_n} ≪ ν_n -/

section Discrepancy1

private lemma sqrt_gaussianPDFReal_one_mul_eq (θ : ℝ) :
    (fun x : ℝ ↦ √(gaussianPDFReal θ 1 x) * √(gaussianPDFReal 0 1 x)) =
      fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(θ ^ 2 / 8)) *
        Real.exp (-(1 / 2 : ℝ) * (x - θ / 2) ^ 2) := by
  ext x
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]
  have hpow : ((√(2 * π))⁻¹ * Real.exp (-(x - θ) ^ 2 / 2)) *
      ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) =
      ((√(2 * π))⁻¹ * Real.exp (-(θ ^ 2 / 8)) *
        Real.exp (-(1 / 2 : ℝ) * (x - θ / 2) ^ 2)) ^ 2 := by
    have hexp2 : ∀ u : ℝ, Real.exp u ^ 2 = Real.exp (2 * u) := fun u ↦ by
      rw [sq, ← Real.exp_add, two_mul]
    rw [mul_pow, mul_pow, hexp2, hexp2]
    have harg : -((x - θ) ^ 2 / 2) + -(x ^ 2 / 2) =
        2 * -(θ ^ 2 / 8) + 2 * (-(1 / 2 : ℝ) * (x - θ / 2) ^ 2) := by ring
    calc ((√(2 * π))⁻¹ * Real.exp (-(x - θ) ^ 2 / 2)) *
          ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2))
        = ((√(2 * π))⁻¹) ^ 2 * (Real.exp (-(x - θ) ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by
            ring
      _ = ((√(2 * π))⁻¹) ^ 2 * (Real.exp (2 * -(θ ^ 2 / 8)) *
            Real.exp (2 * (-(1 / 2 : ℝ) * (x - θ / 2) ^ 2))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; linarith
      _ = ((√(2 * π))⁻¹) ^ 2 * Real.exp (2 * -(θ ^ 2 / 8)) *
            Real.exp (2 * (-(1 / 2 : ℝ) * (x - θ / 2) ^ 2)) := by ring
  rw [hpow, Real.sqrt_sq (by positivity)]

private lemma integrable_sqrt_gaussianPDFReal_one_mul (θ : ℝ) :
    Integrable (fun x : ℝ ↦ √(gaussianPDFReal θ 1 x) * √(gaussianPDFReal 0 1 x)) volume := by
  rw [sqrt_gaussianPDFReal_one_mul_eq θ]
  exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).comp_sub_right
    (θ / 2)).const_mul _

/-- Exact squared Hellinger integral on the unit-variance Normal location model:
`∫ x, (√(gaussianPDFReal θ 1 x) - √(gaussianPDFReal 0 1 x)) ^ 2 = 2 * (1 - exp (-θ ^ 2 / 8))`. -/
theorem sq_hellinger_gaussianPDFReal_one (θ : ℝ) :
    ∫ x : ℝ, (√(gaussianPDFReal θ 1 x) - √(gaussianPDFReal 0 1 x)) ^ 2 =
      2 * (1 - Real.exp (-θ ^ 2 / 8)) := by
  have hintθ : Integrable (gaussianPDFReal θ 1) volume := integrable_gaussianPDFReal θ 1
  have hint0 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hint_prod := integrable_sqrt_gaussianPDFReal_one_mul θ
  have hexp : ∀ x : ℝ, (√(gaussianPDFReal θ 1 x) - √(gaussianPDFReal 0 1 x)) ^ 2 =
      (gaussianPDFReal θ 1 x + gaussianPDFReal 0 1 x) -
        2 * (√(gaussianPDFReal θ 1 x) * √(gaussianPDFReal 0 1 x)) := fun x ↦ by
    rw [sub_sq, Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _),
      Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)]
    ring
  simp_rw [hexp]
  have hsub : (fun x : ℝ ↦ (gaussianPDFReal θ 1 x + gaussianPDFReal 0 1 x) -
        2 * (√(gaussianPDFReal θ 1 x) * √(gaussianPDFReal 0 1 x))) =
      fun x : ℝ ↦ (gaussianPDFReal θ 1 + gaussianPDFReal 0 1) x -
        (fun a : ℝ ↦ 2 * (√(gaussianPDFReal θ 1 a) * √(gaussianPDFReal 0 1 a))) x := rfl
  rw [hsub, integral_sub (hintθ.add hint0) (hint_prod.const_mul 2)]
  rw [show ∫ a : ℝ, (gaussianPDFReal θ 1 + gaussianPDFReal 0 1) a =
      ∫ a : ℝ, gaussianPDFReal θ 1 a + gaussianPDFReal 0 1 a from rfl,
    integral_add hintθ hint0, integral_gaussianPDFReal_eq_one θ one_ne_zero,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  have hmul : ∫ x : ℝ, (fun x : ℝ ↦ 2 * (√(gaussianPDFReal θ 1 x) *
        √(gaussianPDFReal 0 1 x))) x =
      2 * ∫ x : ℝ, √(gaussianPDFReal θ 1 x) * √(gaussianPDFReal 0 1 x) :=
    integral_const_mul 2 _
  rw [hmul]
  have hcross : ∫ x : ℝ, √(gaussianPDFReal θ 1 x) * √(gaussianPDFReal 0 1 x) =
      Real.exp (-θ ^ 2 / 8) := by
    rw [sqrt_gaussianPDFReal_one_mul_eq θ, integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun a : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a ^ 2))
        (θ / 2),
      integral_gaussian (1 / 2 : ℝ)]
    have hsqrt : √(π / (1 / 2 : ℝ)) = √(2 * π) := by congr 1; ring
    have hpos : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    rw [hsqrt]
    calc (√(2 * π))⁻¹ * Real.exp (-(θ ^ 2 / 8)) * √(2 * π)
        = ((√(2 * π))⁻¹ * √(2 * π)) * Real.exp (-(θ ^ 2 / 8)) := by ring
      _ = 1 * Real.exp (-(θ ^ 2 / 8)) := by rw [inv_mul_cancel₀ hpos.ne']
      _ = Real.exp (-θ ^ 2 / 8) := by rw [one_mul]; congr 1; ring
  rw [hcross]; ring

private lemma tendsto_sq_hellinger_div_sq :
    Tendsto (fun θ : ℝ ↦ (2 * (1 - Real.exp (-θ ^ 2 / 8))) / θ ^ 2) (𝓝[>] 0)
      (nhds (1 / 4 : ℝ)) := by
  have hderiv_num : ∀ θ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 2 * (1 - Real.exp (-t ^ 2 / 8)))
        (θ / 2 * Real.exp (-θ ^ 2 / 8)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 8) (-θ / 4) θ := by
      convert (((hasDerivAt_pow 2 θ).neg).div_const 8) using 1; ring
    have h2 := (h1.exp).const_sub 1 |>.const_mul 2
    convert h2 using 1; ring
  have hderiv_den : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ :=
    fun θ _ ↦ by simpa using hasDerivAt_pow 2 θ
  have hden_ne : ∀ θ ∈ Ioo (0 : ℝ) 1, (2 * θ : ℝ) ≠ 0 := fun θ hθ ↦ by linarith [hθ.1]
  have hnum0 : Tendsto (fun t : ℝ ↦ 2 * (1 - Real.exp (-t ^ 2 / 8))) (𝓝[>] 0) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * (1 - Real.exp (-t ^ 2 / 8))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun θ : ℝ ↦ (θ / 2 * Real.exp (-θ ^ 2 / 8)) / (2 * θ)) (𝓝[>] 0)
      (nhds (1 / 4 : ℝ)) := by
    have hcongr : (fun θ : ℝ ↦ (θ / 2 * Real.exp (-θ ^ 2 / 8)) / (2 * θ)) =ᶠ[𝓝[>] 0]
        fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-θ ^ 2 / 8) := by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      field_simp [hθ.ne']; ring
    refine Tendsto.congr' hcongr.symm ?_
    have hc : Continuous (fun θ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-θ ^ 2 / 8)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one hderiv_num hderiv_den hden_ne hnum0 hden0
    hratio

/-- On the unit-variance Normal location model, any local Hellinger Lipschitz modulus `M` around
`θStar = 0` must satisfy `1 / 4 ≤ M r` for every `0 < r ≤ ε₀`. -/
theorem errata_ass2_hellinger_modulus_lower_bound {ε₀ : ℝ} {M : ℝ → ℝ}
    (hlip : IsLocalHellingerLipschitz volume
      (fun (_ : ℕ) (_ : Fin 1 → ℝ) θ x ↦ gaussianPDFReal θ 1 x) dist 0 ε₀ M)
    {r : ℝ} (hr0 : 0 < r) (hrε : r ≤ ε₀) :
    (1 / 4 : ℝ) ≤ M r := by
  have hev_le : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      (2 * (1 - Real.exp (-θ ^ 2 / 8))) / θ ^ 2 ≤ M r := by
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds hr0))] with θ ⟨hθ_pos, hθ_lt⟩
    have hdist : dist θ 0 ≤ r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact hθ_lt.le
    have hbound := hlip.sq_hellinger_integral_le hr0 hrε 1 (fun _ ↦ 0) hdist
    rw [sq_hellinger_gaussianPDFReal_one θ, Real.dist_eq, sub_zero, sq_abs] at hbound
    exact (div_le_iff₀ (sq_pos_of_pos hθ_pos)).mpr hbound
  exact le_of_tendsto tendsto_sq_hellinger_div_sq hev_le

/-- On the unit-variance Normal location model, for any `(ε₀, M)` satisfying
`IsLocalHellingerLipschitz` and any positive sequence `ν n → 0`, the ratio `M (ν n) / ν n`
diverges to `+∞` and in particular does not converge to `0`. -/
theorem errata_ass2_no_vanishing_modulus_ratio {ε₀ : ℝ} {M : ℝ → ℝ}
    (hlip : IsLocalHellingerLipschitz volume
      (fun (_ : ℕ) (_ : Fin 1 → ℝ) θ x ↦ gaussianPDFReal θ 1 x) dist 0 ε₀ M)
    {ν : ℕ → ℝ} (hν_pos : ∀ n : ℕ, 0 < ν n) (hν_zero : Tendsto ν atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ M (ν n) / ν n) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦ M (ν n) / ν n) atTop (nhds 0) := by
  have hinv_atTop : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (ν n)⁻¹) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hν_zero (Eventually.of_forall hν_pos)))
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) * (ν n)⁻¹ ≤ M (ν n) / ν n := by
    filter_upwards [hν_zero.eventually (ge_mem_nhds hlip.ε₀_pos)] with n hn_le
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (errata_ass2_hellinger_modulus_lower_bound hlip (hν_pos n) hn_le) (hν_pos n).le
  have htop : Tendsto (fun n : ℕ ↦ M (ν n) / ν n) atTop atTop :=
    tendsto_atTop_mono' atTop hev hinv_atTop
  exact ⟨htop, not_tendsto_nhds_of_tendsto_atTop htop 0⟩

end Discrepancy1

/-! ### 2. Discrepancy 2: Infinite Predictive KL Divergence Under Assumption 2 Alone -/

section Discrepancy2

/-- Under `IsPredictiveModelFamily`, `IsLocalHellingerLipschitz`, and `HasPosteriorConcentration`
alone (without local Kullback–Leibler control or Kullback–Leibler-ball concentration), the
predictive Kullback–Leibler divergence `klDiv (modelMeasure volume (f n y) 0)
(predictiveMeasure volume (f n y) (πPost n τ y))` can equal `∞` for every sample
`y : KlCounterSample n`, every `n : ℕ`, and every `τ ∈ [τMin, τMax]`. -/
theorem errata_lemma2_klDiv_eq_top {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hτ_le : τMin ≤ τMax) :
    ∃ (ε : ℕ → ℝ),
      IsPredictiveModelFamily (Yn := KlCounterSample) volume (fun _ _ ↦ klCounterDensity) ∧
      IsLocalHellingerLipschitz (Yn := KlCounterSample) volume (fun _ _ ↦ klCounterDensity) dist 0
        (1 : ℝ) (fun _ ↦ 4) ∧
      HasPosteriorConcentration (fun n : ℕ ↦ klCounterDGP n)
        (fun n τ (y : KlCounterSample n) ↦ powerPosterior klCounterPrior τ
          (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1))
        (fun _ _ ↦ 0) dist 0 τMin τMax (1 : ℝ) (fun _ ↦ 4) (1 / 8 : ℝ) ε (fun _ ↦ 0) ∧
      ∀ (n : ℕ) {τ : ℝ}, τ ∈ Icc τMin τMax → ∀ (y : KlCounterSample n),
        InformationTheory.klDiv (modelMeasure volume klCounterDensity 0)
          (predictiveMeasure volume klCounterDensity
            (powerPosterior klCounterPrior τ
              (fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1))) = ∞ := by
  obtain ⟨ε, hconc⟩ := klCounter_hasPosteriorConcentration hτMin hτ_le
  refine ⟨ε, isPredictiveModelFamily_klCounterDensity, klCounter_isLocalHellingerLipschitz, hconc,
    fun n {τ} hτ y ↦ ?_⟩
  let μ := modelMeasure volume klCounterDensity 0
  let lik : ℝ → ℝ := fun θ ↦ ∏ i : Fin n, klCounterDensity θ (y i).1
  let Q := powerPosterior klCounterPrior τ lik
  let ν := predictiveMeasure volume klCounterDensity Q
  have hτ_nn : 0 ≤ τ := (lt_of_lt_of_le hτMin hτ.1).le
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_powerPosterior_klCounter hτ_nn y
  have hμ_prob : IsProbabilityMeasure μ :=
    isPredictiveModelFamily_klCounterDensity.isProbabilityMeasure_modelMeasure n y 0
  have hν_prob : IsProbabilityMeasure ν :=
    isPredictiveModelFamily_klCounterDensity.isProbabilityMeasure_predictiveMeasure n y Q
  by_cases hμν : μ ≪ ν
  swap
  · exact klDiv_of_not_ac hμν
  · refine klDiv_of_not_integrable fun hint_llr ↦ ?_
    let Z := powerPartition klCounterPrior τ lik
    have hZ_pos : 0 < Z := powerPartition_klCounter_pos y hτ_nn
    have hlik_int := integrable_klCounter_rpow_of_nonneg y hτ_nn
    have hp_ub : ∀ x ∈ Ioo (3 / 4 : ℝ) 1,
        predictiveDensity klCounterDensity Q x ≤
          (6 / (klCounterWeightSum * Z)) * Real.exp (-(1 / 4 : ℝ) / (1 - x)) := by
      intro x hx
      have h1x_pos : 0 < 1 - x := by linarith [hx.2]
      have h1x_lt : 1 - x < 1 / 4 := by linarith [hx.1]
      have hinv_ge : 2 ≤ (√(1 - x))⁻¹ := by
        have hsqrt_lt : √(1 - x) < 1 / 2 := by
          have := Real.sqrt_lt_sqrt h1x_pos.le h1x_lt
          have h14 : √(1 / 4 : ℝ) = 1 / 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hsqrt_pos : 0 < √(1 - x) := Real.sqrt_pos.mpr h1x_pos
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hsqrt_pos]
        linarith
      obtain ⟨m, hm_ge, hm_lt⟩ := exists_dyadic_pow_ge (by linarith : 1 ≤ (√(1 - x))⁻¹)
      have hm_ge1 : 1 ≤ m := by
        by_contra hm0
        have hm_eq0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp hm0)
        rw [hm_eq0, pow_zero] at hm_ge
        linarith [hinv_ge]
      have hm_sq : (1 / 4 : ℝ) / (1 - x) ≤ (4 : ℝ) ^ (m - 1) := by
        have hsq : ((√(1 - x))⁻¹) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm_ge 2
        have h4eq : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
        have h4succ : (4 : ℝ) ^ m = 4 * (4 : ℝ) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm_ge1]
        rw [h4eq, h4succ, inv_pow, Real.sq_sqrt h1x_pos.le] at hsq
        rw [div_le_iff₀ h1x_pos]
        have h2 : 1 ≤ 4 * (4 : ℝ) ^ (m - 1) * (1 - x) := by
          calc 1 = (1 - x)⁻¹ * (1 - x) := (inv_mul_cancel₀ h1x_pos.ne').symm
            _ ≤ (4 * (4 : ℝ) ^ (m - 1)) * (1 - x) := mul_le_mul_of_nonneg_right hsq h1x_pos.le
        linarith
      have hp_eq : predictiveDensity klCounterDensity Q x =
          ∑' k : ℕ, (klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z)) *
            klCounterDensity (klCounterAtom k) x := by
        rw [predictiveDensity_apply]
        have hf_int : Integrable (fun θ ↦ klCounterDensity θ x) Q := by
          refine (integrable_const (3 : ℝ)).mono'
            ((measurable_uncurry_klCounterDensity.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
            (ae_of_all _ fun θ ↦ ?_)
          rw [Real.norm_of_nonneg (klCounterDensity_nonneg θ x)]
          by_cases h1 : x ∈ Icc (0 : ℝ) (1 / 2 : ℝ)
          · linarith [hx.1, h1.2]
          · rw [klCounterDensity_def]; dsimp only
            set t := min |θ| (1 / 2 : ℝ)
            have ht_nn : 0 ≤ t := le_min (abs_nonneg θ) (by norm_num)
            have ht_le : t ≤ 1 / 2 := min_le_right _ _
            have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith
            by_cases h2 : x ∈ Ioc (1 / 2 : ℝ) (1 - t ^ 2)
            · rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
              rw [div_le_iff₀ (by linarith)]; nlinarith
            · rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
              norm_num
        have hlik_meas : Measurable lik := by
          refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
          exact measurable_uncurry_klCounterDensity.comp (measurable_id.prodMk measurable_const)
        have hmeas_pd : Measurable (powerDensity klCounterPrior τ lik) := by
          rw [show powerDensity klCounterPrior τ lik = fun θ ↦ Z⁻¹ * lik θ ^ τ from
            funext fun θ ↦ powerDensity_apply klCounterPrior τ lik θ]
          exact measurable_const.mul (hlik_meas.pow_const τ)
        have hpd_nn : ∀ θ, 0 ≤ powerDensity klCounterPrior τ lik θ := fun θ ↦ by
          rw [powerDensity_apply]
          have hZ_nn : 0 ≤ powerPartition klCounterPrior τ lik := by
            rw [powerPartition_def]
            exact integral_nonneg fun _ ↦ Real.rpow_nonneg
              (Finset.prod_nonneg fun _ _ ↦ klCounterDensity_nonneg _ _) τ
          exact mul_nonneg (inv_nonneg.mpr hZ_nn)
            (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ klCounterDensity_nonneg _ _) τ)
        have hwd_int : Integrable (fun θ ↦ powerDensity klCounterPrior τ lik θ *
              klCounterDensity θ x) klCounterPrior := by
          have hQ_eq : Q = klCounterPrior.withDensity
              (fun θ ↦ ENNReal.ofReal (powerDensity klCounterPrior τ lik θ)) :=
            powerPosterior_def klCounterPrior τ lik
          rw [hQ_eq] at hf_int
          have hmul_int := (integrable_withDensity_iff_integrable_smul'
            hmeas_pd.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hf_int
          refine hmul_int.congr (ae_of_all _ fun θ ↦ ?_)
          change (ENNReal.ofReal (powerDensity klCounterPrior τ lik θ)).toReal *
              klCounterDensity θ x =
            powerDensity klCounterPrior τ lik θ * klCounterDensity θ x
          rw [ENNReal.toReal_ofReal (hpd_nn θ)]
        have hwd_eq : ∫ θ, klCounterDensity θ x ∂Q =
            ∫ θ, powerDensity klCounterPrior τ lik θ * klCounterDensity θ x ∂klCounterPrior := by
          have hQ_eq : Q = klCounterPrior.withDensity
              (fun θ ↦ ENNReal.ofReal (powerDensity klCounterPrior τ lik θ)) :=
            powerPosterior_def klCounterPrior τ lik
          rw [hQ_eq, integral_withDensity_eq_integral_toReal_smul₀
            hmeas_pd.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          change (ENNReal.ofReal (powerDensity klCounterPrior τ lik θ)).toReal *
              klCounterDensity θ x =
            powerDensity klCounterPrior τ lik θ * klCounterDensity θ x
          rw [ENNReal.toReal_ofReal (hpd_nn θ)]
        rw [hwd_eq, integral_klCounterPrior hwd_int]
        refine tsum_congr fun k ↦ ?_
        rw [powerDensity_apply]; ring
      rw [hp_eq]
      let maj : ℕ → ℝ := fun k ↦ if k < m - 1 then 0 else
        (3 / (klCounterWeightSum * Z)) * Real.exp (-((4 : ℝ) ^ (m - 1))) *
          Real.exp (-((k - (m - 1) : ℕ) : ℝ))
      have hterm_le : ∀ k : ℕ,
          (klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z)) *
            klCounterDensity (klCounterAtom k) x ≤ maj k := by
        intro k
        have hm_atom := klCounterAtom_mem_Ioc k
        have hlik_le1 : lik (klCounterAtom k) ^ τ ≤ 1 := by
          have hlik_eq : lik (klCounterAtom k) = (1 - klCounterAtom k ^ 2) ^ n := by
            dsimp [lik]; rw [likelihood_klCounterSample_eq y, abs_of_pos hm_atom.1,
              min_eq_left hm_atom.2]
          rw [hlik_eq]
          exact Real.rpow_le_one (pow_nonneg (by nlinarith [hm_atom.1, hm_atom.2]) n)
            (pow_le_one₀ (by nlinarith [hm_atom.1, hm_atom.2])
              (by nlinarith [sq_nonneg (klCounterAtom k)])) hτ_nn
        by_cases hkm : k < m - 1
        · dsimp [maj]; rw [ite_eq_left hkm]
          have h2k2_le : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ m := by
            refine pow_le_pow_right₀ (by norm_num) ?_; omega
          have hsqrt_pos : 0 < √(1 - x) := Real.sqrt_pos.mpr h1x_pos
          have h2k1_lt : (2 : ℝ) ^ (k + 1) < (√(1 - x))⁻¹ := by
            have h1 : (2 : ℝ) * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 2) := by
              rw [show k + 2 = (k + 1) + 1 by ring, pow_succ']; ring
            linarith
          have hak_gt_sq : √(1 - x) < klCounterAtom k := by
            rw [klCounterAtom_def, one_div, inv_pow]
            exact (lt_inv_comm₀ hsqrt_pos (by positivity)).mpr h2k1_lt
          have h1x_lt_sq : 1 - x < klCounterAtom k ^ 2 := by
            have h1 := pow_lt_pow_left₀ hak_gt_sq hsqrt_pos.le (by norm_num : 2 ≠ 0)
            simpa [Real.sq_sqrt h1x_pos.le] using h1
          have hdens0 : klCounterDensity (klCounterAtom k) x = 0 := by
            rw [klCounterDensity_def]; dsimp only
            rw [abs_of_pos hm_atom.1, min_eq_left hm_atom.2]
            have hn1 : x ∉ Icc (0 : ℝ) (1 / 2 : ℝ) := fun h ↦ by linarith [hx.1, h.2]
            have hn2 : x ∉ Ioc (1 / 2 : ℝ) (1 - klCounterAtom k ^ 2) := fun h ↦ by linarith [h.2]
            rw [indicator_of_notMem hn1, indicator_of_notMem hn2, add_zero]
          rw [hdens0, mul_zero]
        · dsimp [maj]; rw [ite_eq_right hkm]
          have hmk : m - 1 ≤ k := not_lt.mp hkm
          have hdens_le3 : klCounterDensity (klCounterAtom k) x ≤ 3 := by
            rw [klCounterDensity_def]; dsimp only
            rw [abs_of_pos hm_atom.1, min_eq_left hm_atom.2]
            have hn1 : x ∉ Icc (0 : ℝ) (1 / 2 : ℝ) := fun h ↦ by linarith [hx.1, h.2]
            rw [indicator_of_notMem hn1, zero_add]
            by_cases h2 : x ∈ Ioc (1 / 2 : ℝ) (1 - klCounterAtom k ^ 2)
            · rw [indicator_of_mem h2, div_le_iff₀ (by nlinarith [hm_atom.1, hm_atom.2])]
              nlinarith [hm_atom.1, hm_atom.2]
            · rw [indicator_of_notMem h2]; norm_num
          have hk_split : k = (m - 1) + (k - (m - 1)) := (Nat.add_sub_cancel' hmk).symm
          have hw_le : klCounterWeight k ≤
              Real.exp (-((4 : ℝ) ^ (m - 1))) * Real.exp (-((k - (m - 1) : ℕ) : ℝ)) := by
            rw [← Real.exp_add, klCounterWeight_def]
            refine Real.exp_le_exp.mpr ?_
            have h4 := four_pow_add_ge (m - 1) (k - (m - 1))
            rw [← hk_split] at h4
            linarith
          have hmass_le : klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z) ≤
              (klCounterWeightSum * Z)⁻¹ *
                (Real.exp (-((4 : ℝ) ^ (m - 1))) * Real.exp (-((k - (m - 1) : ℕ) : ℝ))) := by
            have h1 : klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z) ≤
                klCounterPriorMass k * (1 / Z) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlik_le1 hZ_pos.le)
                (klCounterPriorMass_nonneg k)
            refine h1.trans ?_
            rw [klCounterPriorMass_def, show klCounterWeight k / klCounterWeightSum * (1 / Z) =
                (klCounterWeightSum * Z)⁻¹ * klCounterWeight k by ring]
            exact mul_le_mul_of_nonneg_left hw_le
              (inv_nonneg.mpr (mul_nonneg klCounterWeightSum_pos.le hZ_pos.le))
          have hprod := mul_le_mul hmass_le hdens_le3 (klCounterDensity_nonneg _ _)
            (mul_nonneg (inv_nonneg.mpr (mul_nonneg klCounterWeightSum_pos.le hZ_pos.le))
              (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
          refine hprod.trans_eq ?_; ring
      have hterm_nn : ∀ k : ℕ, 0 ≤ (klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z)) *
          klCounterDensity (klCounterAtom k) x := fun k ↦
        mul_nonneg (mul_nonneg (klCounterPriorMass_nonneg k)
          (div_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦
            klCounterDensity_nonneg _ _) τ) hZ_pos.le)) (klCounterDensity_nonneg _ _)
      have hmaj_sum : Summable maj := by
        let geom : ℕ → ℝ := fun j ↦
          (3 / (klCounterWeightSum * Z)) * Real.exp (-((4 : ℝ) ^ (m - 1))) * (Real.exp (-1)) ^ j
        have hgeom_sum : Summable geom :=
          ((summable_geometric_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (by norm_num)))).mul_left _
        have hshift : Summable fun k : ℕ ↦ maj (k + (m - 1)) := by
          refine hgeom_sum.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
          · dsimp [maj]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num)
                (mul_nonneg klCounterWeightSum_pos.le hZ_pos.le)) (Real.exp_nonneg _))
                (Real.exp_nonneg _)
          · dsimp [maj, geom]
            rw [ite_eq_right (not_lt.mpr (Nat.le_add_left (m - 1) j)), Nat.add_sub_cancel,
              ← Real.exp_nat_mul, show (j : ℝ) * -1 = -((j : ℝ)) by ring]
        exact (summable_nat_add_iff (m - 1)).mp hshift
      have hsum_term : Summable (fun k : ℕ ↦
          (klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z)) *
            klCounterDensity (klCounterAtom k) x) :=
        Summable.of_nonneg_of_le hterm_nn hterm_le hmaj_sum
      have htsum_maj : (∑' k : ℕ, maj k) =
          (3 / (klCounterWeightSum * Z)) * Real.exp (-((4 : ℝ) ^ (m - 1))) *
            (1 - Real.exp (-1))⁻¹ := by
        rw [← hmaj_sum.sum_add_tsum_nat_add (m - 1)]
        have hhead : ∑ k ∈ Finset.range (m - 1), maj k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            dsimp [maj]; exact ite_eq_left (Finset.mem_range.mp hk)
        rw [hhead, zero_add]
        have htail_eq : (fun j : ℕ ↦ maj (j + (m - 1))) = fun j : ℕ ↦
            (3 / (klCounterWeightSum * Z)) * Real.exp (-((4 : ℝ) ^ (m - 1))) *
              (Real.exp (-1)) ^ j := by
          ext j; dsimp [maj]
          rw [ite_eq_right (not_lt.mpr (Nat.le_add_left (m - 1) j)), Nat.add_sub_cancel,
            ← Real.exp_nat_mul, show (j : ℝ) * -1 = -((j : ℝ)) by ring]
        rw [htail_eq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by norm_num))]
      have hconst_inv : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
        have h1e_pos : 0 < 1 - Real.exp (-1) := by
          linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
        rw [inv_le_comm₀ h1e_pos (by norm_num)]
        linarith [Real.exp_neg_one_lt_half]
      calc ∑' k : ℕ, (klCounterPriorMass k * (lik (klCounterAtom k) ^ τ / Z)) *
              klCounterDensity (klCounterAtom k) x
          ≤ ∑' k : ℕ, maj k := hsum_term.tsum_le_tsum hterm_le hmaj_sum
        _ = (3 / (klCounterWeightSum * Z)) * Real.exp (-((4 : ℝ) ^ (m - 1))) *
              (1 - Real.exp (-1))⁻¹ := htsum_maj
        _ ≤ (3 / (klCounterWeightSum * Z)) * Real.exp (-(1 / 4 : ℝ) / (1 - x)) * 2 := by
              have h1 : Real.exp (-((4 : ℝ) ^ (m - 1))) ≤ Real.exp (-(1 / 4 : ℝ) / (1 - x)) := by
                refine Real.exp_le_exp.mpr ?_
                rw [neg_div]
                linarith [hm_sq]
              have hc_nn : 0 ≤ 3 / (klCounterWeightSum * Z) :=
                div_nonneg (by norm_num) (mul_nonneg klCounterWeightSum_pos.le hZ_pos.le)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc_nn) hconst_inv
                (inv_nonneg.mpr (sub_nonneg.mpr
                  (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).le))
                (mul_nonneg hc_nn (Real.exp_nonneg _))
        _ = (6 / (klCounterWeightSum * Z)) * Real.exp (-(1 / 4 : ℝ) / (1 - x)) := by ring
    let C₀ : ℝ := 6 / (klCounterWeightSum * Z)
    have hC₀_pos : 0 < C₀ := by
      have := klCounterWeightSum_pos; positivity
    have hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (klCounterDensity 0 x)) :=
      modelMeasure_def volume klCounterDensity 0
    have hν_eq : ν = volume.withDensity
        (fun x ↦ ENNReal.ofReal (predictiveDensity klCounterDensity Q x)) :=
      predictiveMeasure_def volume klCounterDensity Q
    have hp_meas : Measurable (predictiveDensity klCounterDensity Q) :=
      measurable_predictiveDensity Q measurable_uncurry_klCounterDensity
    have hf0_meas : Measurable (klCounterDensity 0) :=
      measurable_uncurry_klCounterDensity.comp (measurable_const.prodMk measurable_id)
    have hS0 : ν {x | predictiveDensity klCounterDensity Q x ≤ 0} = 0 := by
      rw [hν_eq, withDensity_apply _ (measurableSet_le hp_meas measurable_const),
        lintegral_eq_zero_iff hp_meas.ennreal_ofReal]
      filter_upwards [ae_restrict_mem (measurableSet_le hp_meas measurable_const)] with _ hx
      exact ENNReal.ofReal_eq_zero.mpr hx
    have hμS0 : μ {x | predictiveDensity klCounterDensity Q x ≤ 0} = 0 := hμν hS0
    have hp_pos_ae : ∀ᵐ x ∂volume.restrict (Ioo (3 / 4 : ℝ) 1),
        0 < predictiveDensity klCounterDensity Q x := by
      have hμ_Ioo : ∀ᵐ x ∂volume.restrict (Ioo (3 / 4 : ℝ) 1),
          ¬ predictiveDensity klCounterDensity Q x ≤ 0 := by
        rw [ae_iff]
        have hinter_meas : MeasurableSet
            ({x | predictiveDensity klCounterDensity Q x ≤ 0} ∩ Ioo (3 / 4 : ℝ) 1) :=
          (measurableSet_le hp_meas measurable_const).inter measurableSet_Ioo
        have hμ_inter : μ ({x | predictiveDensity klCounterDensity Q x ≤ 0} ∩
            Ioo (3 / 4 : ℝ) 1) = 0 := measure_mono_null inter_subset_left hμS0
        rw [hμ_eq, withDensity_apply _ hinter_meas,
          lintegral_eq_zero_iff hf0_meas.ennreal_ofReal] at hμ_inter
        have h_empty : ∀ᵐ x ∂volume, x ∉ ({x | predictiveDensity klCounterDensity Q x ≤ 0} ∩
            Ioo (3 / 4 : ℝ) 1) := by
          have hae_res := ae_restrict_iff' hinter_meas |>.mp hμ_inter
          filter_upwards [hae_res] with x hx_z hx_mem
          have h0 := ENNReal.ofReal_eq_zero.mp (hx_z hx_mem)
          have h1x := klCounterDensity_zero_of_mem ⟨by linarith [hx_mem.2.1], hx_mem.2.2.le⟩
          linarith
        have hsub : {a : ℝ | ¬ ¬ predictiveDensity klCounterDensity Q a ≤ 0} ∩
            Ioo (3 / 4 : ℝ) 1 ⊆
            {a : ℝ | ¬ (a ∉ {x | predictiveDensity klCounterDensity Q x ≤ 0} ∩
              Ioo (3 / 4 : ℝ) 1)} :=
          fun _ hx ↦ not_not.mpr ⟨not_not.mp hx.1, hx.2⟩
        have hmeas_nn : MeasurableSet {a : ℝ | ¬ ¬ predictiveDensity klCounterDensity Q a ≤ 0} :=
          (measurableSet_le hp_meas measurable_const).compl.compl
        rw [Measure.restrict_apply hmeas_nn]
        exact measure_mono_null hsub (ae_iff.mp h_empty)
      exact hμ_Ioo.mono fun x hx ↦ lt_of_not_ge hx
    have hrn_ae : ∀ᵐ x ∂volume.restrict (Ioo (3 / 4 : ℝ) 1),
        (μ.rnDeriv ν x).toReal = (predictiveDensity klCounterDensity Q x)⁻¹ := by
      have hrn_u := Measure.rnDeriv_withDensity volume hf0_meas.ennreal_ofReal
      have hrn_v := Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal
      have hchain := Measure.rnDeriv_mul_rnDeriv (κ := volume) hμν
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hp_pos_ae,
        ae_restrict_of_ae hrn_u, ae_restrict_of_ae hrn_v, ae_restrict_of_ae hchain] with
          x hx hp_pos hru hrv hc
      have hru' : (μ.rnDeriv volume x) = ENNReal.ofReal (klCounterDensity 0 x) := by
        rw [hμ_eq]; exact hru
      have hrv' : (ν.rnDeriv volume x) =
          ENNReal.ofReal (predictiveDensity klCounterDensity Q x) := by
        rw [hν_eq]; exact hrv
      have hprod : μ.rnDeriv ν x * ENNReal.ofReal (predictiveDensity klCounterDensity Q x) =
          ENNReal.ofReal (klCounterDensity 0 x) := by
        rw [Pi.mul_apply, hrv'] at hc
        exact hc.trans hru'
      have htoReal := congrArg ENNReal.toReal hprod
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_pos.le,
        ENNReal.toReal_ofReal (klCounterDensity_nonneg 0 x),
        klCounterDensity_zero_of_mem ⟨by linarith [hx.1], hx.2.le⟩] at htoReal
      exact eq_inv_of_mul_eq_one_left htoReal
    have hllr_lb : ∀ᵐ x ∂volume.restrict (Ioo (3 / 4 : ℝ) 1),
        (1 / 4 : ℝ) * (1 - x)⁻¹ - Real.log C₀ ≤ llr μ ν x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hp_pos_ae, hrn_ae] with x hx hp_pos hrn
      rw [congrFun (llr_def μ ν) x, hrn, Real.log_inv]
      have hpx_ub : predictiveDensity klCounterDensity Q x ≤
          C₀ * Real.exp (-(1 / 4 : ℝ) / (1 - x)) := hp_ub x hx
      have hlog_le : Real.log (predictiveDensity klCounterDensity Q x) ≤
          Real.log C₀ - (1 / 4 : ℝ) / (1 - x) := by
        calc Real.log (predictiveDensity klCounterDensity Q x)
            ≤ Real.log (C₀ * Real.exp (-(1 / 4 : ℝ) / (1 - x))) :=
              Real.log_le_log hp_pos hpx_ub
          _ = Real.log C₀ + Real.log (Real.exp (-(1 / 4 : ℝ) / (1 - x))) :=
              Real.log_mul hC₀_pos.ne' (Real.exp_ne_zero _)
          _ = Real.log C₀ - (1 / 4 : ℝ) / (1 - x) := by rw [Real.log_exp]; ring
      linarith [show (1 / 4 : ℝ) * (1 - x)⁻¹ = (1 / 4 : ℝ) / (1 - x) by ring]
    have hint_Ioo_llr : IntegrableOn (llr μ ν) (Ioo (3 / 4 : ℝ) 1) volume := by
      have hint_μ : Integrable (llr μ ν) (μ.restrict (Ioo (3 / 4 : ℝ) 1)) := hint_llr.integrableOn
      have hvol_le : volume.restrict (Ioo (3 / 4 : ℝ) 1) ≤ μ.restrict (Ioo (3 / 4 : ℝ) 1) := by
        refine Measure.le_iff.mpr fun s hs ↦ ?_
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs, hμ_eq,
          withDensity_apply _ (hs.inter measurableSet_Ioo)]
        have hset : ∫⁻ x in s ∩ Ioo (3 / 4 : ℝ) 1,
            ENNReal.ofReal (klCounterDensity 0 x) ∂volume =
            volume (s ∩ Ioo (3 / 4 : ℝ) 1) := by
          have hcongr : EqOn (fun x ↦ ENNReal.ofReal (klCounterDensity 0 x))
              (fun _ ↦ (1 : ℝ≥0∞)) (s ∩ Ioo (3 / 4 : ℝ) 1) := fun x hx ↦ by
            change ENNReal.ofReal (klCounterDensity 0 x) = 1
            rw [klCounterDensity_zero_of_mem ⟨by linarith [hx.2.1], hx.2.2.le⟩, ENNReal.ofReal_one]
          rw [setLIntegral_congr_fun (hs.inter measurableSet_Ioo) hcongr, lintegral_one,
            Measure.restrict_apply_univ]
        rw [hset]
      exact hint_μ.mono_measure hvol_le
    have hint_inv_sub : IntegrableOn (fun x : ℝ ↦ (1 - x)⁻¹) (Ioo (3 / 4 : ℝ) 1) volume := by
      have hsub_int : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x)⁻¹ - Real.log C₀)
          (Ioo (3 / 4 : ℝ) 1) volume := by
        have hmeas_inv : Measurable fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x)⁻¹ - Real.log C₀ := by
          fun_prop
        have hC₀_int : IntegrableOn (fun _ : ℝ ↦ |Real.log C₀|) (Ioo (3 / 4 : ℝ) 1) volume :=
          integrableOn_const (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top.ne) eNorm_ne_top
        refine Integrable.mono' (hint_Ioo_llr.norm.add hC₀_int)
          hmeas_inv.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hllr_lb] with x hx hlb
        have h1x_pos : 0 < 1 - x := by linarith [hx.2]
        have h1 : 0 ≤ (1 / 4 : ℝ) * (1 - x)⁻¹ := by positivity
        have hlow : -(|llr μ ν x| + |Real.log C₀|) ≤ (1 / 4 : ℝ) * (1 - x)⁻¹ - Real.log C₀ := by
          have h2 : -|Real.log C₀| ≤ -Real.log C₀ := by linarith [le_abs_self (Real.log C₀)]
          have h3 : 0 ≤ |llr μ ν x| := abs_nonneg _
          linarith
        have hup : (1 / 4 : ℝ) * (1 - x)⁻¹ - Real.log C₀ ≤ |llr μ ν x| + |Real.log C₀| := by
          have h3 : llr μ ν x ≤ |llr μ ν x| := le_abs_self _
          have h4 : 0 ≤ |Real.log C₀| := abs_nonneg _
          linarith
        change |(1 / 4 : ℝ) * (1 - x)⁻¹ - Real.log C₀| ≤ ‖llr μ ν x‖ + |Real.log C₀|
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨hlow, hup⟩
      have hadd : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x)⁻¹)
          (Ioo (3 / 4 : ℝ) 1) volume := by
        have hlog_int : IntegrableOn (fun _ : ℝ ↦ Real.log C₀) (Ioo (3 / 4 : ℝ) 1) volume :=
          integrableOn_const (by rw [volume_Ioo]; exact ENNReal.ofReal_lt_top.ne) eNorm_ne_top
        exact (hsub_int.add hlog_int).congr_fun (fun x _ ↦ by dsimp; ring) measurableSet_Ioo
      have hmul : IntegrableOn (fun x : ℝ ↦ 4 * ((1 / 4 : ℝ) * (1 - x)⁻¹))
          (Ioo (3 / 4 : ℝ) 1) volume := hadd.const_mul (4 : ℝ)
      exact hmul.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
    have hiv_int : IntervalIntegrable (fun x : ℝ ↦ (x - 1)⁻¹) volume (3 / 4 : ℝ) 1 := by
      have hneg : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioc (3 / 4 : ℝ) 1) volume := by
        have hIoo : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioo (3 / 4 : ℝ) 1) volume := by
          refine hint_inv_sub.neg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
          rw [Pi.neg_apply, ← inv_neg, neg_sub]
        exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hneg
    rw [intervalIntegrable_sub_inv_iff] at hiv_int
    rcases hiv_int with heq | hmem
    · norm_num at heq
    · exact hmem (by rw [uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)

end Discrepancy2

end Papers.arxiv_2408_08806

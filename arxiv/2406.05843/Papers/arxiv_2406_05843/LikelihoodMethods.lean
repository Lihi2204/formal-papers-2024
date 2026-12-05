module

/- Source paper attribution (adapted work):
Authors: Michael Evans.
Title: The Concept of Statistical Evidence: Historical Roots and Current Developments.
Source: https://arxiv.org/abs/2406.05843v1 (arXiv:2406.05843v1, source dated 2024-06-09).
Copyright © 2024 Michael Evans.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer: provided as-is without warranties (CC BY 4.0 Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original author or arXiv is implied. -/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Basic.Real.Sign
public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Likelihood Methods, Profile vs. Integrated Likelihood, and Examples 4–5

Formalization of Section 3.3 (Likelihood, lines 513–694) of Michael Evans, *The Concept of
Statistical Evidence: Historical Roots and Current Developments* (arXiv:2406.05843, 2024-06-09).

## Main declarations

- **Likelihood, likelihood ratio, relative likelihood, and likelihood regions**:
  - `Papers.arxiv_2406_05843.likelihood`,
    `Papers.arxiv_2406_05843.relLikelihood`,
    `Papers.arxiv_2406_05843.likelihoodRegion`.
  - `Papers.arxiv_2406_05843.likelihood_ratio_eq_of_pos`,
    `Papers.arxiv_2406_05843.relLikelihood_smul_eq`,
    `Papers.arxiv_2406_05843.relLikelihood_mem_Icc`,
    `Papers.arxiv_2406_05843.relLikelihood_div_le_of_inv_le`,
    `Papers.arxiv_2406_05843.relLikelihood_div_le_of_mem_likelihoodRegion`.
- **Profile likelihood vs. integrated likelihood**:
  - `Papers.arxiv_2406_05843.profileLikelihood`,
    `Papers.arxiv_2406_05843.integratedLikelihood`,
    `Papers.arxiv_2406_05843.integratedModel`.
  - `Papers.arxiv_2406_05843.profileLikelihood_const_mul`,
    `Papers.arxiv_2406_05843.integratedLikelihood_const_mul`,
    `Papers.arxiv_2406_05843.integratedLikelihood_likelihood`,
    `Papers.arxiv_2406_05843.integratedLikelihood_le_profileLikelihood`,
    `Papers.arxiv_2406_05843.integratedModel_nonneg`,
    `Papers.arxiv_2406_05843.measurable_integratedModel`,
    `Papers.arxiv_2406_05843.integrable_integratedModel`,
    `Papers.arxiv_2406_05843.integral_integratedModel_eq_one`.
- **Example 4 (location normal with $\psi = |\mu|$)**:
  - `Papers.arxiv_2406_05843.prod_gaussianPDFReal_eq_sampleSumSqDev_mul_sampleMean`,
    `Papers.arxiv_2406_05843.relLikelihood_prod_gaussianPDFReal_eq`.
  - `Papers.arxiv_2406_05843.profileLikelihood_locationNormal_abs`,
    `Papers.arxiv_2406_05843.profileLikelihood_locationNormal_le`,
    `Papers.arxiv_2406_05843.profileLikelihood_locationNormal_eq_max_iff`.
  - `Papers.arxiv_2406_05843.hasLaw_abs_sampleMean_pi_gaussianReal`,
    `Papers.arxiv_2406_05843.hasLaw_abs_sampleMean_of_iIndepFun`,
    `Papers.arxiv_2406_05843.hasPDF_abs_sampleMean_pi_gaussianReal`,
    `Papers.arxiv_2406_05843.pdf_abs_sampleMean_pi_gaussianReal`,
    `Papers.arxiv_2406_05843.foldedNormalPDFReal_div_sqrt_eq`,
    `Papers.arxiv_2406_05843.foldedNormalPDFReal_div_sqrt_eq_sign`,
    `Papers.arxiv_2406_05843.not_proportional_profileLikelihood_foldedNormalDensity`.
  - `Papers.arxiv_2406_05843.twoPointAbsPrior`,
    `Papers.arxiv_2406_05843.isProbabilityMeasure_twoPointAbsPrior`,
    `Papers.arxiv_2406_05843.twoPointAbsPrior_ae_abs_eq`,
    `Papers.arxiv_2406_05843.integratedLikelihood_twoPointAbsPrior`,
    `Papers.arxiv_2406_05843.integratedLikelihood_locationNormal_twoPointAbsPrior`.
- **Example 5 (prediction with scale normal)**:
  - `Papers.arxiv_2406_05843.scaleNormalLikelihood`,
    `Papers.arxiv_2406_05843.predScaleLikelihood`.
  - `Papers.arxiv_2406_05843.prod_gaussianPDFReal_zero_eq_scaleNormalLikelihood`,
    `Papers.arxiv_2406_05843.predScaleLikelihood_eq_mul_scaleNormalLikelihood`,
    `Papers.arxiv_2406_05843.prod_gaussianPDFReal_zero_mul_eq_predScaleLikelihood`.
  - `Papers.arxiv_2406_05843.scaleNormalLikelihood_le_max`,
    `Papers.arxiv_2406_05843.scaleNormalLikelihood_eq_max_iff`,
    `Papers.arxiv_2406_05843.scaleNormalLikelihood_eq_max_iff_eq`.
  - `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_sigma`,
    `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_sigma_le`,
    `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_sigma_eq_max_iff`.
  - `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_y`,
    `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_y_ne`,
    `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_y_le`,
    `Papers.arxiv_2406_05843.profileLikelihood_predScaleLikelihood_y_eq_max_iff`,
    `Papers.arxiv_2406_05843.scaleNormal_profileMLE_sq_ne_mle_sq`.
  - `Papers.arxiv_2406_05843.integral_predScaleLikelihood_eq_scaleNormalLikelihood`,
    `Papers.arxiv_2406_05843.integral_scaleNormalLikelihood_mul_gaussianPDFReal`,
    `Papers.arxiv_2406_05843.integral_pi_gaussianReal_scaleNormalLikelihood`,
    `Papers.arxiv_2406_05843.integratedLikelihood_predScaleLikelihood_le`,
    `Papers.arxiv_2406_05843.integratedLikelihood_predScaleLikelihood_eq_max_iff`.

## Source correspondence

Corresponds to `Evansarticle.tex`, Section 3.3 (ll. 513–694):
- Pure likelihood theory, ratios, relative likelihood, likelihood regions (ll. 518–550):
  `likelihood`, `relLikelihood`, `likelihoodRegion`, `likelihood_ratio_eq_of_pos`,
  `relLikelihood_smul_eq`, `relLikelihood_mem_Icc`, `relLikelihood_div_le_of_inv_le`,
  `relLikelihood_div_le_of_mem_likelihoodRegion`.
- Profile and integrated likelihood, marginal model `m(x | ψ)` (ll. 551–578):
  `profileLikelihood`, `integratedLikelihood`, `integratedModel`, and their normalization
  and Tonelli/Fubini properties.
- Example 4 (`\label{dens1}`, `\label{intlik}`, ll. 579–639):
  normal factorization, profile likelihood over `abs`, folded normal density via
  `TauCeti.Probability.foldedNormalMeasure` and `TauCeti.Probability.foldedNormalPDFReal`,
  non-proportionality proof, and two-point integrated likelihood.
- Example 5 (ll. 644–672):
  `scaleNormalLikelihood`, `predScaleLikelihood`, unique MLE `σ^2 = s_x^2 / n`,
  profiling out `σ` (unique maximizer `y = 0`), profiling out `y` (profile likelihood differing
  from `scaleNormalLikelihood` and maximized at `σ^2 = s_x^2 / (n + k)`), and marginalizing out
  `y` or `σ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2406_05843

/-! ### Likelihood, likelihood ratio, and relative likelihood -/

section LikelihoodBasics

/-- Likelihood function `L(θ | x) = c * f_θ(x)` associated with a family of densities
`f : Θ → X → ℝ` and a positive scaling constant `c`. -/
def likelihood {Θ X : Type*} (c : ℝ) (f : Θ → X → ℝ) (x : X) (θ : Θ) : ℝ :=
  c * f θ x

/-- Unfolding lemma for `Papers.arxiv_2406_05843.likelihood`. -/
lemma likelihood_def {Θ X : Type*} (c : ℝ) (f : Θ → X → ℝ) (x : X) :
    likelihood c f x = fun θ ↦ c * f θ x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.likelihood`. -/
@[simp, grind =]
lemma likelihood_apply {Θ X : Type*} (c : ℝ) (f : Θ → X → ℝ) (x : X) (θ : Θ) :
    likelihood c f x θ = c * f θ x := rfl

/-- Relative likelihood function `L^{rel}(θ | x) = f_θ(x) / sup_{θ'} f_{θ'}(x)`. -/
def relLikelihood {Θ X : Type*} (f : Θ → X → ℝ) (x : X) (θ : Θ) : ℝ :=
  f θ x / sSup (Set.range fun θ' ↦ f θ' x)

/-- Unfolding lemma for `Papers.arxiv_2406_05843.relLikelihood`. -/
lemma relLikelihood_def {Θ X : Type*} (f : Θ → X → ℝ) (x : X) :
    relLikelihood f x = fun θ ↦ f θ x / sSup (Set.range fun θ' ↦ f θ' x) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.relLikelihood`. -/
@[simp, grind =]
lemma relLikelihood_apply {Θ X : Type*} (f : Θ → X → ℝ) (x : X) (θ : Θ) :
    relLikelihood f x θ = f θ x / sSup (Set.range fun θ' ↦ f θ' x) := rfl

/-- Likelihood region `{θ | 1 / r ≤ L^{rel}(θ | x)}` at level `1 / r`. -/
def likelihoodRegion {Θ X : Type*} (f : Θ → X → ℝ) (x : X) (r : ℝ) : Set Θ :=
  {θ | 1 / r ≤ relLikelihood f x θ}

/-- Unfolding lemma for `Papers.arxiv_2406_05843.likelihoodRegion`. -/
lemma likelihoodRegion_def {Θ X : Type*} (f : Θ → X → ℝ) (x : X) (r : ℝ) :
    likelihoodRegion f x r = {θ | 1 / r ≤ relLikelihood f x θ} := rfl

/-- Membership characterization for `Papers.arxiv_2406_05843.likelihoodRegion`. -/
@[simp, grind =]
lemma mem_likelihoodRegion_iff {Θ X : Type*} (f : Θ → X → ℝ) (x : X) (r : ℝ) (θ : Θ) :
    θ ∈ likelihoodRegion f x r ↔ 1 / r ≤ relLikelihood f x θ := Iff.rfl

/-- Likelihood ratios are invariant under multiplying the sampling model by a positive constant
`c`. -/
theorem likelihood_ratio_eq_of_pos {Θ X : Type*} {c : ℝ} (hc : 0 < c)
    (f : Θ → X → ℝ) (x : X) (θ₁ θ₂ : Θ) :
    likelihood c f x θ₁ / likelihood c f x θ₂ = f θ₁ x / f θ₂ x := by
  simp only [likelihood_apply]
  exact mul_div_mul_left (f θ₁ x) (f θ₂ x) hc.ne'

/-- Relative likelihood is invariant under multiplying the sampling model by a positive constant
`c`. -/
theorem relLikelihood_smul_eq {Θ X : Type*} {c : ℝ} (hc : 0 < c)
    (f : Θ → X → ℝ) (x : X) (θ : Θ) :
    relLikelihood (fun θ' y ↦ c * f θ' y) x θ = relLikelihood f x θ := by
  simp only [relLikelihood_apply]
  have hrange : (Set.range fun θ' ↦ c * f θ' x) = c • Set.range fun θ' ↦ f θ' x := by
    ext y
    simp [Set.mem_smul_set, smul_eq_mul, eq_comm]
  rw [hrange, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]
  exact mul_div_mul_left (f θ x) (sSup (Set.range fun θ' ↦ f θ' x)) hc.ne'

/-- Relative likelihood of a nonnegative model always lies in `[0, 1]`. -/
theorem relLikelihood_mem_Icc {Θ X : Type*} {f : Θ → X → ℝ} {x : X}
    (hf : ∀ θ', 0 ≤ f θ' x) (θ : Θ) :
    relLikelihood f x θ ∈ Set.Icc 0 1 := by
  rw [relLikelihood_apply]
  set S : Set ℝ := Set.range fun θ' ↦ f θ' x
  have hS_nonneg : 0 ≤ sSup S := by
    by_cases hbdd : BddAbove S
    · exact (hf θ).trans (le_csSup hbdd ⟨θ, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  refine ⟨div_nonneg (hf θ) hS_nonneg, ?_⟩
  by_cases hbdd : BddAbove S
  · rcases eq_or_lt_of_le hS_nonneg with h0 | hpos
    · rw [← h0, div_zero]
      exact zero_le_one
    · exact div_le_one_of_le₀ (le_csSup hbdd ⟨θ, rfl⟩) hpos.le
  · rw [Real.sSup_of_not_bddAbove hbdd, div_zero]
    exact zero_le_one

/-- If `L^{rel}(θ | x) ≥ 1 / r` (`r > 0`), then no other parameter value `θ'` has more than `r`
times the relative likelihood of `θ`. -/
theorem relLikelihood_div_le_of_inv_le {Θ X : Type*} {f : Θ → X → ℝ} {x : X}
    (hf : ∀ θ'', 0 ≤ f θ'' x) {r : ℝ} (hr : 0 < r) {θ : Θ}
    (hθ : 1 / r ≤ relLikelihood f x θ) (θ' : Θ) :
    relLikelihood f x θ' / relLikelihood f x θ ≤ r := by
  have h1 : relLikelihood f x θ' ≤ 1 := (relLikelihood_mem_Icc hf θ').2
  have hpos_r : 0 < 1 / r := one_div_pos.mpr hr
  have hpos_θ : 0 < relLikelihood f x θ := hpos_r.trans_le hθ
  calc
    relLikelihood f x θ' / relLikelihood f x θ
        ≤ 1 / relLikelihood f x θ := div_le_div_of_nonneg_right h1 hpos_θ.le
    _ ≤ 1 / (1 / r) := one_div_le_one_div_of_le hpos_r hθ
    _ = r := one_div_one_div r

/-- Every `θ` in the likelihood region at level `1 / r` (`r > 0`) satisfies
`L^{rel}(θ' | x) / L^{rel}(θ | x) ≤ r` for all `θ'`. -/
theorem relLikelihood_div_le_of_mem_likelihoodRegion {Θ X : Type*} {f : Θ → X → ℝ} {x : X}
    (hf : ∀ θ'', 0 ≤ f θ'' x) {r : ℝ} (hr : 0 < r) {θ : Θ}
    (hθ : θ ∈ likelihoodRegion f x r) (θ' : Θ) :
    relLikelihood f x θ' / relLikelihood f x θ ≤ r :=
  relLikelihood_div_le_of_inv_le hf hr hθ θ'

end LikelihoodBasics

/-! ### Profile likelihood vs. integrated likelihood -/

section ProfileAndIntegrated

/-- Profile likelihood `L_Ψ^{prof}(ψ) = sup_{θ : Ψ θ = ψ} L(θ)` eliminating nuisance
parameters by maximization over the pre-image `Ψ ⁻¹' {ψ}`. -/
def profileLikelihood {Θ Λ : Type*} (L : Θ → ℝ) (Ψ : Θ → Λ) (ψ : Λ) : ℝ :=
  sSup (L '' {θ | Ψ θ = ψ})

/-- Unfolding lemma for `Papers.arxiv_2406_05843.profileLikelihood`. -/
lemma profileLikelihood_def {Θ Λ : Type*} (L : Θ → ℝ) (Ψ : Θ → Λ) :
    profileLikelihood L Ψ = fun ψ ↦ sSup (L '' {θ | Ψ θ = ψ}) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.profileLikelihood`. -/
@[simp, grind =]
lemma profileLikelihood_apply {Θ Λ : Type*} (L : Θ → ℝ) (Ψ : Θ → Λ) (ψ : Λ) :
    profileLikelihood L Ψ ψ = sSup (L '' {θ | Ψ θ = ψ}) := rfl

/-- Integrated likelihood `L_Ψ^{int}(ψ) = ∫ θ, L(θ) ∂(condPrior ψ)` eliminating nuisance
parameters by integrating against a conditional prior `condPrior ψ`. -/
def integratedLikelihood {Θ Λ : Type*} [MeasurableSpace Θ] (L : Θ → ℝ)
    (condPrior : Λ → Measure Θ) (ψ : Λ) : ℝ :=
  ∫ θ, L θ ∂(condPrior ψ)

/-- Unfolding lemma for `Papers.arxiv_2406_05843.integratedLikelihood`. -/
lemma integratedLikelihood_def {Θ Λ : Type*} [MeasurableSpace Θ] (L : Θ → ℝ)
    (condPrior : Λ → Measure Θ) :
    integratedLikelihood L condPrior = fun ψ ↦ ∫ θ, L θ ∂(condPrior ψ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.integratedLikelihood`. -/
@[simp, grind =]
lemma integratedLikelihood_apply {Θ Λ : Type*} [MeasurableSpace Θ] (L : Θ → ℝ)
    (condPrior : Λ → Measure Θ) (ψ : Λ) :
    integratedLikelihood L condPrior ψ = ∫ θ, L θ ∂(condPrior ψ) := rfl

/-- Marginal sampling density `m(x | ψ) = ∫ θ, f_θ(x) ∂(condPrior ψ)` induced by a family of
conditional priors `condPrior : Λ → Measure Θ`. -/
def integratedModel {Θ X Λ : Type*} [MeasurableSpace Θ] (f : Θ → X → ℝ)
    (condPrior : Λ → Measure Θ) (ψ : Λ) (x : X) : ℝ :=
  ∫ θ, f θ x ∂(condPrior ψ)

/-- Unfolding lemma for `Papers.arxiv_2406_05843.integratedModel`. -/
lemma integratedModel_def {Θ X Λ : Type*} [MeasurableSpace Θ] (f : Θ → X → ℝ)
    (condPrior : Λ → Measure Θ) (ψ : Λ) :
    integratedModel f condPrior ψ = fun x ↦ ∫ θ, f θ x ∂(condPrior ψ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.integratedModel`. -/
@[simp, grind =]
lemma integratedModel_apply {Θ X Λ : Type*} [MeasurableSpace Θ] (f : Θ → X → ℝ)
    (condPrior : Λ → Measure Θ) (ψ : Λ) (x : X) :
    integratedModel f condPrior ψ x = ∫ θ, f θ x ∂(condPrior ψ) := rfl

/-- Scaling the likelihood by `c ≥ 0` scales `profileLikelihood` by `c`. -/
theorem profileLikelihood_const_mul {Θ Λ : Type*} {c : ℝ} (hc : 0 ≤ c)
    (L : Θ → ℝ) (Ψ : Θ → Λ) (ψ : Λ) :
    profileLikelihood (fun θ ↦ c * L θ) Ψ ψ = c * profileLikelihood L Ψ ψ := by
  simp only [profileLikelihood_apply]
  have himg : (fun θ ↦ c * L θ) '' {θ | Ψ θ = ψ} = c • (L '' {θ | Ψ θ = ψ}) := by
    ext y
    simp [Set.mem_smul_set, smul_eq_mul, eq_comm]
  rw [himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Scaling a likelihood function by `c` scales `integratedLikelihood` by `c`. -/
theorem integratedLikelihood_const_mul {Θ Λ : Type*} [MeasurableSpace Θ] (c : ℝ)
    (L : Θ → ℝ) (condPrior : Λ → Measure Θ) (ψ : Λ) :
    integratedLikelihood (fun θ ↦ c * L θ) condPrior ψ =
      c * integratedLikelihood L condPrior ψ := by
  simp only [integratedLikelihood_apply]
  exact integral_const_mul c L

/-- The integrated likelihood of `likelihood c f x` is the likelihood of the marginal sampling
model `integratedModel f condPrior` with the same constant `c`. -/
theorem integratedLikelihood_likelihood {Θ X Λ : Type*} [MeasurableSpace Θ] (c : ℝ)
    (f : Θ → X → ℝ) (condPrior : Λ → Measure Θ) (x : X) (ψ : Λ) :
    integratedLikelihood (likelihood c f x) condPrior ψ =
      likelihood c (integratedModel f condPrior) x ψ := by
  simp only [integratedLikelihood_apply, likelihood_apply, integratedModel_apply]
  exact integral_const_mul c (fun θ ↦ f θ x)

/-- Whenever `condPrior ψ` is a probability measure concentrated almost surely on `Ψ ⁻¹' {ψ}`,
an integrable bounded-above likelihood satisfies `L_Ψ^{int}(ψ) ≤ L_Ψ^{prof}(ψ)`. -/
theorem integratedLikelihood_le_profileLikelihood {Θ Λ : Type*} [MeasurableSpace Θ]
    {L : Θ → ℝ} {Ψ : Θ → Λ} {condPrior : Λ → Measure Θ} {ψ : Λ}
    [IsProbabilityMeasure (condPrior ψ)] (hL_int : Integrable L (condPrior ψ))
    (hL_bdd : BddAbove (L '' {θ | Ψ θ = ψ})) (hsupp : ∀ᵐ θ ∂condPrior ψ, Ψ θ = ψ) :
    integratedLikelihood L condPrior ψ ≤ profileLikelihood L Ψ ψ := by
  rw [integratedLikelihood_apply]
  have hle : L ≤ᵐ[condPrior ψ] fun _ ↦ profileLikelihood L Ψ ψ := by
    filter_upwards [hsupp] with θ hθ
    rw [profileLikelihood_apply]
    exact le_csSup hL_bdd ⟨θ, hθ, rfl⟩
  calc
    ∫ θ, L θ ∂condPrior ψ ≤ ∫ _, profileLikelihood L Ψ ψ ∂condPrior ψ :=
      integral_mono_ae hL_int (integrable_const _) hle
    _ = profileLikelihood L Ψ ψ := by simp

/-- The marginal model `m(x | ψ) = ∫ θ, f_θ(x) ∂(condPrior ψ)` is everywhere nonnegative for a
nonnegative sampling family `f`. -/
theorem integratedModel_nonneg {Θ X Λ : Type*} [MeasurableSpace Θ] (f : Θ → X → ℝ)
    (condPrior : Λ → Measure Θ) (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (ψ : Λ) (x : X) :
    0 ≤ integratedModel f condPrior ψ x := by
  rw [integratedModel_apply]
  exact integral_nonneg fun θ ↦ hf_nonneg θ x

/-- If `f` is jointly measurable and `condPrior ψ` is a probability measure for all `ψ`, then the
marginal density `x ↦ m(x | ψ)` is measurable. -/
theorem measurable_integratedModel {Θ X Λ : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {f : Θ → X → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {condPrior : Λ → Measure Θ} (hprior : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (ψ : Λ) :
    Measurable (integratedModel f condPrior ψ) := by
  have : IsProbabilityMeasure (condPrior ψ) := hprior ψ
  rw [integratedModel_def]
  exact hf_meas.stronglyMeasurable.integral_prod_left.measurable

private lemma integrable_and_integral_integratedModel {Θ X Λ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {f : Θ → X → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂ν = 1)
    {condPrior : Λ → Measure Θ} (hprior : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (ψ : Λ) :
    Integrable (integratedModel f condPrior ψ) ν ∧
      ∫ x, integratedModel f condPrior ψ x ∂ν = 1 := by
  have : IsProbabilityMeasure (condPrior ψ) := hprior ψ
  have hθ_int : ∀ θ, Integrable (f θ) ν := fun θ ↦ by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hf_int θ] at h0
    exact one_ne_zero h0
  have hθ_lint : ∀ θ, ∫⁻ x, ENNReal.ofReal (f θ x) ∂ν = 1 := fun θ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hθ_int θ) (ae_of_all ν (hf_nonneg θ)),
      hf_int θ, ENNReal.ofReal_one]
  let F : Θ → X → ℝ≥0∞ := fun θ x ↦ ENNReal.ofReal (f θ x)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcomp : Function.uncurry F = ENNReal.ofReal ∘ Function.uncurry f := rfl
    rw [hcomp]
    exact ENNReal.measurable_ofReal.comp hf_meas
  have htonelli :
      (∫⁻ x, ∫⁻ θ, F θ x ∂(condPrior ψ) ∂ν) =
        ∫⁻ θ, ∫⁻ x, F θ x ∂ν ∂(condPrior ψ) := by
    exact (lintegral_lintegral_swap hF_meas.aemeasurable).symm
  have hlint_one : (∫⁻ x, ∫⁻ θ, F θ x ∂(condPrior ψ) ∂ν) = 1 := by
    rw [htonelli]
    simp_rw [F, hθ_lint]
    simp
  have hm_meas : Measurable (integratedModel f condPrior ψ) :=
    measurable_integratedModel hf_meas hprior ψ
  have hae_lt : ∀ᵐ x ∂ν, ∫⁻ θ, F θ x ∂(condPrior ψ) < ⊤ := by
    refine ae_lt_top ?_ (by rw [hlint_one]; exact ENNReal.one_ne_top)
    exact (hF_meas.comp measurable_swap).lintegral_prod_right'
  have hae_eq :
      (fun x ↦ ENNReal.ofReal (integratedModel f condPrior ψ x)) =ᵐ[ν]
        fun x ↦ ∫⁻ θ, F θ x ∂(condPrior ψ) := by
    filter_upwards [hae_lt] with x hx
    have hfx_meas : Measurable (fun θ ↦ f θ x) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    have hfx_fin : HasFiniteIntegral (fun θ ↦ f θ x) (condPrior ψ) := by
      refine lt_of_le_of_lt (lintegral_mono fun θ ↦ ?_) hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg θ x)]
    have hfx_int : Integrable (fun θ ↦ f θ x) (condPrior ψ) :=
      ⟨hfx_meas.aestronglyMeasurable, hfx_fin⟩
    rw [integratedModel_apply,
      ← ofReal_integral_eq_lintegral_ofReal hfx_int (ae_of_all _ fun θ ↦ hf_nonneg θ x)]
  have hm_lint : ∫⁻ x, ENNReal.ofReal (integratedModel f condPrior ψ x) ∂ν = 1 := by
    rw [lintegral_congr_ae hae_eq, hlint_one]
  have hm_fin : HasFiniteIntegral (integratedModel f condPrior ψ) ν := by
    have hnorm :
        (fun x ↦ ‖integratedModel f condPrior ψ x‖ₑ) =
          fun x ↦ ENNReal.ofReal (integratedModel f condPrior ψ x) := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (integratedModel_nonneg f condPrior hf_nonneg ψ x)]
    rw [HasFiniteIntegral, hnorm, hm_lint]
    exact ENNReal.one_lt_top
  have hm_int : Integrable (integratedModel f condPrior ψ) ν :=
    ⟨hm_meas.aestronglyMeasurable, hm_fin⟩
  refine ⟨hm_int, ?_⟩
  have hofReal :
      ENNReal.ofReal (∫ x, integratedModel f condPrior ψ x ∂ν) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hm_int
      (ae_of_all ν (integratedModel_nonneg f condPrior hf_nonneg ψ)),
      hm_lint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (integratedModel_nonneg f condPrior hf_nonneg ψ)) zero_le_one).mp hofReal

/-- Under a jointly measurable nonnegative sampling model `{f_θ}` integrating to `1` for every
`θ`, the marginal model `m(· | ψ)` is `ν`-integrable for every conditional probability prior
`condPrior ψ`. -/
theorem integrable_integratedModel {Θ X Λ : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] {f : Θ → X → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂ν = 1)
    {condPrior : Λ → Measure Θ} (hprior : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (ψ : Λ) :
    Integrable (integratedModel f condPrior ψ) ν :=
  (integrable_and_integral_integratedModel hf_meas hf_nonneg hf_int hprior ψ).1

/-- Under a jointly measurable nonnegative sampling model `{f_θ}` integrating to `1` for every
`θ` and conditional probability priors `condPrior ψ`, the marginal model `m(· | ψ)` integrates to
`1` (hence defines a valid sampling density in `ψ`). -/
theorem integral_integratedModel_eq_one {Θ X Λ : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] {f : Θ → X → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂ν = 1)
    {condPrior : Λ → Measure Θ} (hprior : ∀ ψ, IsProbabilityMeasure (condPrior ψ))
    (ψ : Λ) :
    ∫ x, integratedModel f condPrior ψ x ∂ν = 1 :=
  (integrable_and_integral_integratedModel hf_meas hf_nonneg hf_int hprior ψ).2

end ProfileAndIntegrated

/-! ### Example 4: Location normal with $\psi = |\mu|$ -/

section LocationNormalExample

/-- Exact product likelihood factorization for an i.i.d. `N(μ, σ₀^2)` sample `x : Fin n → ℝ`:
the product density factors into a `μ`-independent factor times
`exp (-n * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))`. -/
theorem prod_gaussianPDFReal_eq_sampleSumSqDev_mul_sampleMean
    {n : ℕ} (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDFReal μ (σ₀ ^ 2).toNNReal (x i)) =
      (2 * π * σ₀ ^ 2) ^ (-(n : ℝ) / 2) *
        exp (-sampleSumSqDev x / (2 * σ₀ ^ 2)) *
        exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2)) := by
  have hvar : ((σ₀ ^ 2).toNNReal : ℝ) = σ₀ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ₀)
  have hconst : (√(2 * π * σ₀ ^ 2))⁻¹ ^ n = (2 * π * σ₀ ^ 2) ^ (-(n : ℝ) / 2) :=
    Real.inv_sqrt_pow_eq_rpow (by positivity) n
  have hexp :
      ∑ i : Fin n, -(x i - μ) ^ 2 / (2 * σ₀ ^ 2) =
        -sampleSumSqDev x / (2 * σ₀ ^ 2) +
          (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2)) := by
    have hss := sum_sq_sub_const_eq_sampleSumSqDev_add x μ
    rw [Fintype.card_fin] at hss
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hss]
    ring
  simp_rw [gaussianPDFReal_def, hvar]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, hconst, hexp, Real.exp_add]
  ring

/-- The relative likelihood of the i.i.d. `N(μ, σ₀^2)` product density coincides with the relative
likelihood of `exp (-n * (sampleMean y - μ) ^ 2 / (2 * σ₀ ^ 2))`. -/
theorem relLikelihood_prod_gaussianPDFReal_eq
    {n : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (x : Fin n → ℝ) (μ : ℝ) :
    relLikelihood
        (fun μ' (y : Fin n → ℝ) ↦ ∏ i : Fin n, gaussianPDFReal μ' (σ₀ ^ 2).toNNReal (y i))
        x μ =
      relLikelihood
        (fun μ' (y : Fin n → ℝ) ↦ exp (-(n : ℝ) * (sampleMean y - μ') ^ 2 / (2 * σ₀ ^ 2)))
        x μ := by
  set c : ℝ := (2 * π * σ₀ ^ 2) ^ (-(n : ℝ) / 2) * exp (-sampleSumSqDev x / (2 * σ₀ ^ 2))
  have hc : 0 < c := by positivity
  have hred :
      relLikelihood
          (fun μ' (y : Fin n → ℝ) ↦ ∏ i : Fin n, gaussianPDFReal μ' (σ₀ ^ 2).toNNReal (y i))
          x μ =
        relLikelihood
          (fun μ' (y : Fin n → ℝ) ↦ c * exp (-(n : ℝ) * (sampleMean y - μ') ^ 2 / (2 * σ₀ ^ 2)))
          x μ := by
    simp only [relLikelihood_apply]
    have hpt : ∀ μ' : ℝ,
        (∏ i : Fin n, gaussianPDFReal μ' (σ₀ ^ 2).toNNReal (x i)) =
          c * exp (-(n : ℝ) * (sampleMean x - μ') ^ 2 / (2 * σ₀ ^ 2)) := by
      intro μ'
      simpa only [c, mul_assoc] using prod_gaussianPDFReal_eq_sampleSumSqDev_mul_sampleMean μ' hσ₀ x
    simp_rw [hpt]
  rw [hred]
  exact relLikelihood_smul_eq hc
    (fun μ' (y : Fin n → ℝ) ↦ exp (-(n : ℝ) * (sampleMean y - μ') ^ 2 / (2 * σ₀ ^ 2))) x μ

/-- For `0 ≤ ψ`, the profile likelihood for `ψ = |μ|` from the normal location likelihood
`exp (-n * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))` equals
`exp (-n * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2))`. -/
theorem profileLikelihood_locationNormal_abs
    {n : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (x : Fin n → ℝ) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    profileLikelihood
        (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))) abs ψ =
      exp (-(n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [profileLikelihood_apply]
  let L : ℝ → ℝ := fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))
  have hle : ∀ μ : ℝ, |μ| = ψ → L μ ≤ exp (-(n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2)) := by
    intro μ hμ
    rw [← hμ]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (|sampleMean x| - |μ|) ^ 2 ≤ (sampleMean x - μ) ^ 2 :=
      sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (sampleMean x) μ)
    have hmul : (n : ℝ) * (|sampleMean x| - |μ|) ^ 2 ≤ (n : ℝ) * (sampleMean x - μ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
    have hdiv :
        (n : ℝ) * (|sampleMean x| - |μ|) ^ 2 / (2 * σ₀ ^ 2) ≤
          (n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    linarith [show -(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2) =
        -((n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2)) by ring,
      show -(n : ℝ) * (|sampleMean x| - |μ|) ^ 2 / (2 * σ₀ ^ 2) =
        -((n : ℝ) * (|sampleMean x| - |μ|) ^ 2 / (2 * σ₀ ^ 2)) by ring]
  have hmem : exp (-(n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2)) ∈ L '' {μ | |μ| = ψ} := by
    by_cases hm : 0 ≤ sampleMean x
    · refine ⟨ψ, abs_of_nonneg hψ, ?_⟩
      simp only [L, abs_of_nonneg hm]
    · refine ⟨-ψ, by simp [abs_of_nonneg hψ], ?_⟩
      have hm' : sampleMean x < 0 := not_le.mp hm
      simp only [L, abs_of_neg hm']
      congr 1
      ring
  have hne : (L '' {μ | |μ| = ψ}).Nonempty := ⟨_, hmem⟩
  have hbdd : BddAbove (L '' {μ | |μ| = ψ}) := by
    refine ⟨exp (-(n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2)), ?_⟩
    rintro y ⟨μ, hμ, rfl⟩
    exact hle μ hμ
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd hmem)
  rintro y ⟨μ, hμ, rfl⟩
  exact hle μ hμ

/-- On `[0, ∞)`, the profile likelihood for `ψ = |μ|` attains its global maximum at
`ψ = |sampleMean x|`. -/
theorem profileLikelihood_locationNormal_le
    {n : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (x : Fin n → ℝ) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    profileLikelihood
        (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))) abs ψ ≤
      profileLikelihood
        (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))) abs |sampleMean x| := by
  rw [profileLikelihood_locationNormal_abs hσ₀ x hψ,
    profileLikelihood_locationNormal_abs hσ₀ x (abs_nonneg _), sub_self, zero_pow two_ne_zero,
    mul_zero, zero_div, Real.exp_zero]
  refine Real.exp_le_one_iff.mpr ?_
  have hnum : 0 ≤ (n : ℝ) * (|sampleMean x| - ψ) ^ 2 := by positivity
  have hden : 0 < 2 * σ₀ ^ 2 := by positivity
  have hnonneg : 0 ≤ (n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2) := div_nonneg hnum hden.le
  linarith [show -(n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2) =
    -((n : ℝ) * (|sampleMean x| - ψ) ^ 2 / (2 * σ₀ ^ 2)) by ring]

/-- For `n > 0` and `σ₀ > 0`, `ψ = |sampleMean x|` is the unique maximizer of the profile
likelihood over `ψ ≥ 0`. -/
theorem profileLikelihood_locationNormal_eq_max_iff
    {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (x : Fin n → ℝ) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    profileLikelihood
        (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))) abs ψ =
      profileLikelihood
        (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))) abs |sampleMean x| ↔
      ψ = |sampleMean x| := by
  rw [profileLikelihood_locationNormal_abs hσ₀ x hψ,
    profileLikelihood_locationNormal_abs hσ₀ x (abs_nonneg _), sub_self, zero_pow two_ne_zero,
    mul_zero, zero_div, Real.exp_zero, Real.exp_eq_one_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (2 * σ₀ ^ 2) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr hn_pos.ne'), sq_eq_zero_iff, sub_eq_zero, eq_comm]

private lemma nnreal_sq_toNNReal_eq (σ₀ : ℝ) :
    (σ₀ ^ 2).toNNReal = ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ :=
  NNReal.coe_injective (Real.coe_toNNReal _ (sq_nonneg σ₀))

/-- Under i.i.d. `N(μ, σ₀^2)` observations (`0 < n`, `0 < σ₀`), `|sampleMean x|` follows the
folded normal law `foldedNormalMeasure μ (σ₀ / √n)`. -/
theorem hasLaw_abs_sampleMean_pi_gaussianReal
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    HasLaw (fun x : Fin n → ℝ ↦ |sampleMean x|)
      (foldedNormalMeasure μ (σ₀ / √n))
      (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ₀ ^ 2).toNNReal) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmean :
      HasLaw (sampleMean : (Fin n → ℝ) → ℝ)
        (gaussianReal μ ⟨σ₀ ^ 2 / (n : ℝ), by positivity⟩)
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ₀ ^ 2).toNNReal) := by
    simpa [Fintype.card_fin, nnreal_sq_toNNReal_eq σ₀] using
      hasLaw_sampleMean_pi_gaussianReal (ι := Fin n) μ hσ₀
  have hv : (⟨σ₀ ^ 2 / (n : ℝ), by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h0 : σ₀ ^ 2 / (n : ℝ) = 0 := congrArg NNReal.toReal h
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_pos (pow_pos hσ₀ 2) hn_pos).ne' h0
  have habs := hmean.abs_gaussianReal_foldedNormalMeasure hv
  convert habs using 2
  change σ₀ / √n = √(σ₀ ^ 2 / (n : ℝ))
  rw [Real.sqrt_div (sq_nonneg σ₀), Real.sqrt_sq hσ₀.le]

/-- Random-variable version: for mutually independent `X_i ~ N(μ, σ₀^2)` (`0 < n`, `0 < σ₀`),
`|sampleMean (X · ω)|` has law `foldedNormalMeasure μ (σ₀ / √n)`. -/
theorem hasLaw_abs_sampleMean_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} {μ σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ (σ₀ ^ 2).toNNReal) P) :
    HasLaw (fun ω ↦ |sampleMean (fun i ↦ X i ω)|) (foldedNormalMeasure μ (σ₀ / √n)) P :=
  (hasLaw_abs_sampleMean_pi_gaussianReal hn μ hσ₀).fun_comp (hind.hasLaw_pi hX)

/-- `|sampleMean x|` under i.i.d. `N(μ, σ₀^2)` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_abs_sampleMean_pi_gaussianReal
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    HasPDF (fun x : Fin n → ℝ ↦ |sampleMean x|)
      (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ₀ ^ 2).toNNReal) :=
  (hasLaw_abs_sampleMean_pi_gaussianReal hn μ hσ₀).hasPDF_foldedNormalMeasure

/-- The Lebesgue density of `|sampleMean x|` under i.i.d. `N(μ, σ₀^2)` agrees almost everywhere
with `foldedNormalPDF μ (σ₀ / √n)`. -/
theorem pdf_abs_sampleMean_pi_gaussianReal
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    pdf (fun x : Fin n → ℝ ↦ |sampleMean x|)
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ (σ₀ ^ 2).toNNReal) volume =ᵐ[volume]
      foldedNormalPDF μ (σ₀ / √n) :=
  (hasLaw_abs_sampleMean_pi_gaussianReal hn μ hσ₀).pdf_eq_foldedNormalPDF

/-- Explicit closed form of `foldedNormalPDFReal μ (σ₀ / √n) y` on `(0, ∞)` in terms of
`ψ = |μ|`. -/
theorem foldedNormalPDFReal_div_sqrt_eq
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {y : ℝ} (hy : 0 < y) :
    foldedNormalPDFReal μ (σ₀ / √n) y =
      (√n / (√(2 * π) * σ₀)) *
        (exp (-(n : ℝ) * (y - |μ|) ^ 2 / (2 * σ₀ ^ 2)) +
          exp (-(n : ℝ) * (y + |μ|) ^ 2 / (2 * σ₀ ^ 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n : 0 < √n := Real.sqrt_pos.mpr hn_pos
  have hs : 0 < σ₀ / √n := div_pos hσ₀ hsqrt_n
  rw [← foldedNormalPDFReal_abs_loc, foldedNormalPDFReal_of_pos hs hy]
  have hpref : (√(2 * π) * (σ₀ / √n))⁻¹ = √n / (√(2 * π) * σ₀) := by
    field_simp [hsqrt_n.ne', hσ₀.ne']
  have hexp1 : -(y - |μ|) ^ 2 / (2 * (σ₀ / √n) ^ 2) = -(n : ℝ) * (y - |μ|) ^ 2 / (2 * σ₀ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne', hσ₀.ne']
  have hexp2 : -(y + |μ|) ^ 2 / (2 * (σ₀ / √n) ^ 2) = -(n : ℝ) * (y + |μ|) ^ 2 / (2 * σ₀ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne', hσ₀.ne']
  rw [hpref, hexp1, hexp2]

/-- Equivalent `Real.sign μ` form of the folded normal density on `(0, ∞)`. -/
theorem foldedNormalPDFReal_div_sqrt_eq_sign
    {n : ℕ} (hn : 0 < n) (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {y : ℝ} (hy : 0 < y) :
    foldedNormalPDFReal μ (σ₀ / √n) y =
      (√n / (√(2 * π) * σ₀)) *
        (exp (-(n : ℝ) * (y - Real.sign μ * |μ|) ^ 2 / (2 * σ₀ ^ 2)) +
          exp (-(n : ℝ) * (y + Real.sign μ * |μ|) ^ 2 / (2 * σ₀ ^ 2))) := by
  have hsign : Real.sign μ * |μ| = μ := by
    rcases lt_trichotomy μ 0 with hμ | rfl | hμ
    · rw [Real.sign_of_neg hμ, abs_of_neg hμ]
      ring
    · simp
    · rw [Real.sign_of_pos hμ, abs_of_pos hμ, one_mul]
  rw [hsign]
  rcases le_or_gt 0 μ with hμ | hμ
  · rw [foldedNormalPDFReal_div_sqrt_eq hn μ hσ₀ hy, abs_of_nonneg hμ]
  · rw [foldedNormalPDFReal_div_sqrt_eq hn μ hσ₀ hy, abs_of_neg hμ]
    ring_nf

/-- When `sampleMean x ≠ 0`, the profile likelihood for `ψ = |μ|` is not proportional (by any
positive constant independent of `ψ ≥ 0`) to the folded normal density of `|sampleMean X|`
evaluated at `|sampleMean x|`. -/
theorem not_proportional_profileLikelihood_foldedNormalDensity
    {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {x : Fin n → ℝ} (hx : sampleMean x ≠ 0) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ψ : ℝ, 0 ≤ ψ →
      profileLikelihood
          (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2))) abs ψ =
        c * foldedNormalPDFReal ψ (σ₀ / √n) |sampleMean x| := by
  rintro ⟨c, hc_pos, hc⟩
  set a : ℝ := |sampleMean x|
  have ha : 0 < a := abs_pos.mpr hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set C₀ : ℝ := √n / (√(2 * π) * σ₀)
  have hC₀ : 0 < C₀ := by positivity
  have h0 := hc 0 le_rfl
  rw [profileLikelihood_locationNormal_abs hσ₀ x le_rfl,
    foldedNormalPDFReal_div_sqrt_eq hn 0 hσ₀ ha, abs_zero, sub_zero, add_zero] at h0
  have ha_eq := hc a ha.le
  rw [profileLikelihood_locationNormal_abs hσ₀ x ha.le,
    foldedNormalPDFReal_div_sqrt_eq hn a hσ₀ ha, abs_of_pos ha, sub_self, sq, mul_zero,
    mul_zero, zero_div, Real.exp_zero] at ha_eq
  have hexp0 : 0 < exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2)) := Real.exp_pos _
  have hhalf : c * C₀ = 1 / 2 := by
    have h0' :
        exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2)) =
          2 * (c * C₀) * exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2)) := by
      calc
        exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2))
            = c * (C₀ * (exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2)) +
                exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2)))) := h0
        _ = 2 * (c * C₀) * exp (-(n : ℝ) * a ^ 2 / (2 * σ₀ ^ 2)) := by ring
    have hmul : 1 = 2 * (c * C₀) := by
      exact mul_right_cancel₀ hexp0.ne' (by simpa [one_mul] using h0')
    linarith
  have hcross : 1 = (c * C₀) * (1 + exp (-(n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2))) := by
    calc
      (1 : ℝ) = c * (C₀ * (1 + exp (-(n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2)))) := ha_eq
      _ = (c * C₀) * (1 + exp (-(n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2))) := by ring
  rw [hhalf] at hcross
  have hexp_one : exp (-(n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2)) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at hexp_one
  have hneg : -(n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2) < 0 := by
    have hnum : 0 < (n : ℝ) * (a + a) ^ 2 := by positivity
    have hden : 0 < 2 * σ₀ ^ 2 := by positivity
    have hpos : 0 < (n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2) := div_pos hnum hden
    linarith [show -(n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2) =
      -((n : ℝ) * (a + a) ^ 2 / (2 * σ₀ ^ 2)) by ring]
  exact hneg.ne hexp_one

/-- Conditional prior `p • δ_ψ + (1 - p) • δ_{-ψ}` on `μ ∈ ℝ` given `ψ = |μ|`. -/
def twoPointAbsPrior (p ψ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac ψ + ENNReal.ofReal (1 - p) • Measure.dirac (-ψ)

/-- Unfolding lemma for `Papers.arxiv_2406_05843.twoPointAbsPrior`. -/
lemma twoPointAbsPrior_def (p : ℝ) :
    twoPointAbsPrior p =
      fun ψ ↦ ENNReal.ofReal p • Measure.dirac ψ +
        ENNReal.ofReal (1 - p) • Measure.dirac (-ψ) := rfl

/-- Evaluation of `Papers.arxiv_2406_05843.twoPointAbsPrior` on a set `s`. -/
@[simp, grind =]
lemma twoPointAbsPrior_apply (p ψ : ℝ) (s : Set ℝ) :
    twoPointAbsPrior p ψ s =
      ENNReal.ofReal p * Measure.dirac ψ s + ENNReal.ofReal (1 - p) * Measure.dirac (-ψ) s := by
  simp [twoPointAbsPrior]

/-- For `p ∈ [0, 1]`, `twoPointAbsPrior p ψ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointAbsPrior {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ψ : ℝ) :
    IsProbabilityMeasure (twoPointAbsPrior p ψ) where
  measure_univ := by
    rw [twoPointAbsPrior_apply, measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

/-- For `p ∈ [0, 1]` and `0 ≤ ψ`, `twoPointAbsPrior p ψ` is concentrated on `{μ | |μ| = ψ}`. -/
theorem twoPointAbsPrior_ae_abs_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ∀ᵐ μ ∂twoPointAbsPrior p ψ, |μ| = ψ := by
  have : IsProbabilityMeasure (twoPointAbsPrior p ψ) := isProbabilityMeasure_twoPointAbsPrior hp ψ
  rw [ae_iff]
  have hcomp : twoPointAbsPrior p ψ {μ | ¬(|μ| = ψ)} = 0 := by
    rw [twoPointAbsPrior_apply]
    have h1 : ψ ∉ {μ : ℝ | ¬(|μ| = ψ)} := by simp [abs_of_nonneg hψ]
    have h2 : -ψ ∉ {μ : ℝ | ¬(|μ| = ψ)} := by simp [abs_neg, abs_of_nonneg hψ]
    simp only [Measure.dirac_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
      mul_zero, add_zero]
  exact hcomp

/-- Integrating any function `L : ℝ → ℝ` against `twoPointAbsPrior p ψ` evaluates to
`p * L ψ + (1 - p) * L (-ψ)`. -/
theorem integratedLikelihood_twoPointAbsPrior {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (L : ℝ → ℝ) (ψ : ℝ) :
    integratedLikelihood L (twoPointAbsPrior p) ψ = p * L ψ + (1 - p) * L (-ψ) := by
  rw [integratedLikelihood_apply, twoPointAbsPrior]
  have h1 : Integrable L (ENNReal.ofReal p • Measure.dirac ψ) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable L (ENNReal.ofReal (1 - p) • Measure.dirac (-ψ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul, smul_eq_mul]

/-- Closed-form integrated likelihood for the location normal example with `p ∈ (0, 1)`. -/
theorem integratedLikelihood_locationNormal_twoPointAbsPrior
    {n : ℕ} {σ₀ : ℝ} (x : Fin n → ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (ψ : ℝ) :
    integratedLikelihood
        (fun μ ↦ exp (-(n : ℝ) * (sampleMean x - μ) ^ 2 / (2 * σ₀ ^ 2)))
        (twoPointAbsPrior p) ψ =
      p * exp (-(n : ℝ) * (sampleMean x - ψ) ^ 2 / (2 * σ₀ ^ 2)) +
        (1 - p) * exp (-(n : ℝ) * (sampleMean x + ψ) ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [integratedLikelihood_twoPointAbsPrior (Set.Ioo_subset_Icc_self hp)]
  simp only [sub_neg_eq_add]

end LocationNormalExample

/-! ### Example 5: Scale normal prediction -/

section ScaleNormalPrediction

/-- Scale-normal likelihood `L(σ^2 | x) = σ^{-n} exp (-s_x^2 / (2 σ^2))` for `n` i.i.d.
`N(0, σ^2)` observations with sum of squares `s_x_sq`. -/
def scaleNormalLikelihood (n : ℕ) (s_x_sq σ : ℝ) : ℝ :=
  σ ^ (-(n : ℤ)) * exp (-s_x_sq / (2 * σ ^ 2))

/-- Unfolding lemma for `Papers.arxiv_2406_05843.scaleNormalLikelihood`. -/
lemma scaleNormalLikelihood_def (n : ℕ) (s_x_sq : ℝ) :
    scaleNormalLikelihood n s_x_sq = fun σ ↦ σ ^ (-(n : ℤ)) * exp (-s_x_sq / (2 * σ ^ 2)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.scaleNormalLikelihood`. -/
@[simp, grind =]
lemma scaleNormalLikelihood_apply (n : ℕ) (s_x_sq σ : ℝ) :
    scaleNormalLikelihood n s_x_sq σ = σ ^ (-(n : ℤ)) * exp (-s_x_sq / (2 * σ ^ 2)) := rfl

/-- Predictive scale-normal likelihood
`L(σ^2, y | x) = σ^{-(n + k)} exp (-(s_x^2 + s_y^2) / (2 σ^2))` for `n` observed and `k` future
i.i.d. `N(0, σ^2)` variables. -/
def predScaleLikelihood (n k : ℕ) (s_x_sq s_y_sq σ : ℝ) : ℝ :=
  σ ^ (-((n + k : ℕ) : ℤ)) * exp (-(s_x_sq + s_y_sq) / (2 * σ ^ 2))

/-- Unfolding lemma for `Papers.arxiv_2406_05843.predScaleLikelihood`. -/
lemma predScaleLikelihood_def (n k : ℕ) (s_x_sq s_y_sq : ℝ) :
    predScaleLikelihood n k s_x_sq s_y_sq =
      fun σ ↦ σ ^ (-((n + k : ℕ) : ℤ)) * exp (-(s_x_sq + s_y_sq) / (2 * σ ^ 2)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2406_05843.predScaleLikelihood`. -/
@[simp, grind =]
lemma predScaleLikelihood_apply (n k : ℕ) (s_x_sq s_y_sq σ : ℝ) :
    predScaleLikelihood n k s_x_sq s_y_sq σ =
      σ ^ (-((n + k : ℕ) : ℤ)) * exp (-(s_x_sq + s_y_sq) / (2 * σ ^ 2)) := rfl

/-- Product Gaussian density of `x : Fin n → ℝ` under `N(0, σ^2)` (`0 < σ`) equals
`(2π)^{-n/2}` times `scaleNormalLikelihood n (∑ i, x i ^ 2) σ`. -/
theorem prod_gaussianPDFReal_zero_eq_scaleNormalLikelihood
    {n : ℕ} (x : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∏ i : Fin n, gaussianPDFReal 0 (σ ^ 2).toNNReal (x i)) =
      (2 * π) ^ (-(n : ℝ) / 2) * scaleNormalLikelihood n (∑ i, x i ^ 2) σ := by
  have hvar : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hconst : (√(2 * π * σ ^ 2))⁻¹ ^ n = (2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℤ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_inv, mul_pow,
      Real.inv_sqrt_pow_eq_rpow (by positivity) n, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hexp : ∑ i : Fin n, -(x i - 0) ^ 2 / (2 * σ ^ 2) = -(∑ i, x i ^ 2) / (2 * σ ^ 2) := by
    simp only [sub_zero, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [gaussianPDFReal_def, hvar]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, hconst, hexp, scaleNormalLikelihood_apply]
  ring

/-- For `0 < σ`, `predScaleLikelihood` factors as the product of the observed-data and
future-data scale-normal likelihoods. -/
theorem predScaleLikelihood_eq_mul_scaleNormalLikelihood
    (n k : ℕ) (s_x_sq s_y_sq : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    predScaleLikelihood n k s_x_sq s_y_sq σ =
      scaleNormalLikelihood n s_x_sq σ * scaleNormalLikelihood k s_y_sq σ := by
  simp only [predScaleLikelihood_apply, scaleNormalLikelihood_apply]
  have hz : (-((n + k : ℕ) : ℤ)) = -(n : ℤ) + -(k : ℤ) := by push_cast; ring
  have hexp : -(s_x_sq + s_y_sq) / (2 * σ ^ 2) =
      -s_x_sq / (2 * σ ^ 2) + -s_y_sq / (2 * σ ^ 2) := by ring
  rw [hz, zpow_add₀ hσ.ne', hexp, Real.exp_add]
  ring

/-- Joint product density of `(x, y)` under `N(0, σ^2)` (`0 < σ`) equals `(2π)^{-(n+k)/2}` times
`predScaleLikelihood`. -/
theorem prod_gaussianPDFReal_zero_mul_eq_predScaleLikelihood
    {n k : ℕ} (x : Fin n → ℝ) (y : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∏ i : Fin n, gaussianPDFReal 0 (σ ^ 2).toNNReal (x i)) *
        (∏ j : Fin k, gaussianPDFReal 0 (σ ^ 2).toNNReal (y j)) =
      (2 * π) ^ (-((n + k : ℕ) : ℝ) / 2) *
        predScaleLikelihood n k (∑ i, x i ^ 2) (∑ j, y j ^ 2) σ := by
  rw [prod_gaussianPDFReal_zero_eq_scaleNormalLikelihood x hσ,
    prod_gaussianPDFReal_zero_eq_scaleNormalLikelihood y hσ,
    predScaleLikelihood_eq_mul_scaleNormalLikelihood n k _ _ hσ]
  have hrpow : (2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ (-(k : ℝ) / 2) =
      (2 * π) ^ (-((n + k : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  calc
    ((2 * π) ^ (-(n : ℝ) / 2) * scaleNormalLikelihood n (∑ i, x i ^ 2) σ) *
        ((2 * π) ^ (-(k : ℝ) / 2) * scaleNormalLikelihood k (∑ j, y j ^ 2) σ)
        = ((2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ (-(k : ℝ) / 2)) *
            (scaleNormalLikelihood n (∑ i, x i ^ 2) σ *
              scaleNormalLikelihood k (∑ j, y j ^ 2) σ) := by ring
    _ = (2 * π) ^ (-((n + k : ℕ) : ℝ) / 2) *
          (scaleNormalLikelihood n (∑ i, x i ^ 2) σ *
            scaleNormalLikelihood k (∑ j, y j ^ 2) σ) := by rw [hrpow]

private lemma scaleNormalLikelihood_pos {n : ℕ} (s_x_sq : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < scaleNormalLikelihood n s_x_sq σ := by
  rw [scaleNormalLikelihood_apply]
  exact mul_pos (zpow_pos hσ _) (Real.exp_pos _)

private lemma scaleNormalLikelihood_at_sqrt_eq
    {n : ℕ} (hn : 0 < n) {s_x_sq : ℝ} (hs : 0 < s_x_sq) :
    scaleNormalLikelihood n s_x_sq √(s_x_sq / n) =
      (s_x_sq / n) ^ (-(n : ℝ) / 2) * exp (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv₀ : 0 < s_x_sq / n := div_pos hs hn_pos
  have hσ₀ : 0 < √(s_x_sq / n) := Real.sqrt_pos.mpr hv₀
  have hsq : √(s_x_sq / n) ^ 2 = s_x_sq / n := Real.sq_sqrt hv₀.le
  rw [scaleNormalLikelihood_apply]
  have hz : √(s_x_sq / n) ^ (-(n : ℤ)) = (s_x_sq / n) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_intCast _ (-(n : ℤ)), Real.sqrt_eq_rpow, ← Real.rpow_mul hv₀.le]
    congr 1
    push_cast
    ring
  have hexp : -s_x_sq / (2 * √(s_x_sq / n) ^ 2) = -(n : ℝ) / 2 := by
    rw [hsq]
    field_simp [hn_pos.ne', hs.ne']
  rw [hz, hexp]

private lemma scaleNormalLikelihood_div_max_eq
    {n : ℕ} (hn : 0 < n) {s_x_sq σ : ℝ} (hs : 0 < s_x_sq) (hσ : 0 < σ) :
    scaleNormalLikelihood n s_x_sq σ / scaleNormalLikelihood n s_x_sq √(s_x_sq / n) =
      ((s_x_sq / (n * σ ^ 2)) * exp (1 - s_x_sq / (n * σ ^ 2))) ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv₀ : 0 < s_x_sq / n := div_pos hs hn_pos
  have hσ₀ : 0 < √(s_x_sq / n) := Real.sqrt_pos.mpr hv₀
  have hm_pos : 0 < scaleNormalLikelihood n s_x_sq √(s_x_sq / n) :=
    scaleNormalLikelihood_pos s_x_sq hσ₀
  set t : ℝ := s_x_sq / (n * σ ^ 2)
  have ht : 0 < t := by positivity
  rw [scaleNormalLikelihood_apply, scaleNormalLikelihood_at_sqrt_eq hn hs]
  have hpow : σ ^ (-(n : ℤ)) / (s_x_sq / n) ^ (-(n : ℝ) / 2) = t ^ ((n : ℝ) / 2) := by
    have hσ_rpow : σ ^ (-(n : ℤ)) = (σ ^ 2) ^ (-(n : ℝ) / 2) := by
      rw [Real.sq_rpow_div_two hσ.le (-(n : ℝ)), ← Real.rpow_intCast σ (-(n : ℤ))]
      norm_cast
    rw [hσ_rpow, show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (sq_nonneg σ),
      Real.rpow_neg hv₀.le, inv_div_inv, ← Real.div_rpow hv₀.le (sq_nonneg σ)]
    congr 1
    simp only [t]
    ring
  have hexp :
      exp (-s_x_sq / (2 * σ ^ 2)) / exp (-(n : ℝ) / 2) =
        (exp (1 - t)) ^ ((n : ℝ) / 2) := by
    rw [← Real.exp_sub, ← Real.exp_mul]
    congr 1
    simp only [t]
    field_simp [hn_pos.ne', hσ.ne']
    ring
  rw [← div_mul_div_comm, hpow, hexp, ← Real.mul_rpow ht.le (Real.exp_pos _).le]

/-- For `0 < n` and `0 < s_x_sq`, `scaleNormalLikelihood n s_x_sq σ` attains its global maximum
over `σ > 0` at `σ = √(s_x_sq / n)` (i.e. `σ^2 = s_x_sq / n`). -/
theorem scaleNormalLikelihood_le_max
    {n : ℕ} (hn : 0 < n) {s_x_sq σ : ℝ} (hs : 0 < s_x_sq) (hσ : 0 < σ) :
    scaleNormalLikelihood n s_x_sq σ ≤ scaleNormalLikelihood n s_x_sq √(s_x_sq / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ₀ : 0 < √(s_x_sq / n) := Real.sqrt_pos.mpr (div_pos hs hn_pos)
  have hm_pos : 0 < scaleNormalLikelihood n s_x_sq √(s_x_sq / n) :=
    scaleNormalLikelihood_pos s_x_sq hσ₀
  rw [← div_le_one hm_pos, scaleNormalLikelihood_div_max_eq hn hs hσ]
  set t : ℝ := s_x_sq / (n * σ ^ 2)
  have ht : 0 < t := by positivity
  have hle1 : t * exp (1 - t) ≤ 1 := by
    have hexp : t ≤ exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    calc
      t * exp (1 - t) ≤ exp (t - 1) * exp (1 - t) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  exact Real.rpow_le_one (mul_nonneg ht.le (Real.exp_pos _).le) hle1 (by positivity)

/-- For `0 < n` and `0 < s_x_sq`, `σ^2 = s_x_sq / n` is the unique maximizer of
`scaleNormalLikelihood n s_x_sq` on `(0, ∞)`. -/
theorem scaleNormalLikelihood_eq_max_iff
    {n : ℕ} (hn : 0 < n) {s_x_sq σ : ℝ} (hs : 0 < s_x_sq) (hσ : 0 < σ) :
    scaleNormalLikelihood n s_x_sq σ = scaleNormalLikelihood n s_x_sq √(s_x_sq / n) ↔
      σ ^ 2 = s_x_sq / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ₀ : 0 < √(s_x_sq / n) := Real.sqrt_pos.mpr (div_pos hs hn_pos)
  have hm_pos : 0 < scaleNormalLikelihood n s_x_sq √(s_x_sq / n) :=
    scaleNormalLikelihood_pos s_x_sq hσ₀
  constructor
  · intro heq
    have hdiv :
        scaleNormalLikelihood n s_x_sq σ / scaleNormalLikelihood n s_x_sq √(s_x_sq / n) = 1 := by
      rw [heq, div_self hm_pos.ne']
    rw [scaleNormalLikelihood_div_max_eq hn hs hσ] at hdiv
    set t : ℝ := s_x_sq / (n * σ ^ 2)
    have ht : 0 < t := by positivity
    have hbase : 0 < t * exp (1 - t) := mul_pos ht (Real.exp_pos _)
    have hexp_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have ht1 : t * exp (1 - t) = 1 :=
      (Real.rpow_left_inj hbase.le zero_le_one hexp_pos.ne').mp
        (by simpa [Real.one_rpow] using hdiv)
    have hte : t = exp (t - 1) := by
      calc
        t = (t * exp (1 - t)) * exp (t - 1) := by
          rw [mul_assoc, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]
        _ = exp (t - 1) := by rw [ht1, one_mul]
    have ht_eq : t = 1 := by
      by_contra hne
      have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hlt : t < exp (t - 1) := by linarith [Real.add_one_lt_exp hsub]
      exact hlt.ne hte
    dsimp [t] at ht_eq
    field_simp [hn_pos.ne', hσ.ne'] at ht_eq ⊢
    linarith
  · intro hsq
    have hrt : σ = √(s_x_sq / n) := by
      rw [← Real.sqrt_sq hσ.le, hsq]
    rw [hrt]

/-- Equivalent form of uniqueness: `σ = √(s_x_sq / n)` is the unique maximizer of
`scaleNormalLikelihood n s_x_sq` on `(0, ∞)`. -/
theorem scaleNormalLikelihood_eq_max_iff_eq
    {n : ℕ} (hn : 0 < n) {s_x_sq σ : ℝ} (hs : 0 < s_x_sq) (hσ : 0 < σ) :
    scaleNormalLikelihood n s_x_sq σ = scaleNormalLikelihood n s_x_sq √(s_x_sq / n) ↔
      σ = √(s_x_sq / n) := by
  rw [scaleNormalLikelihood_eq_max_iff hn hs hσ]
  constructor
  · intro hsq
    rw [← Real.sqrt_sq hσ.le, hsq]
  · intro hrt
    rw [hrt, Real.sq_sqrt (div_pos hs (Nat.cast_pos.mpr hn)).le]

/-- Profiling out `σ > 0` from the predictive likelihood `predScaleLikelihood` evaluates to
`(s_x^2 + s_y^2) / (n + k)` plugged into the maximized scale-normal likelihood. -/
theorem profileLikelihood_predScaleLikelihood_sigma
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq) (y : Fin k → ℝ) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.snd y =
      ((s_x_sq + ∑ j, y j ^ 2) / (n + k : ℕ)) ^ (-((n + k : ℕ) : ℝ) / 2) *
        exp (-((n + k : ℕ) : ℝ) / 2) := by
  rw [profileLikelihood_apply]
  have hnk : 0 < n + k := Nat.add_pos_left hn k
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot_pos : 0 < s_x_sq + ∑ j, y j ^ 2 := add_pos_of_pos_of_nonneg hs hsum_nonneg
  have hnk_pos : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.mpr hnk
  set σ₀ : ℝ := √((s_x_sq + ∑ j, y j ^ 2) / (n + k : ℕ))
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.mpr (div_pos htot_pos hnk_pos)
  set M : ℝ := ((s_x_sq + ∑ j, y j ^ 2) / (n + k : ℕ)) ^ (-((n + k : ℕ) : ℝ) / 2) *
    exp (-((n + k : ℕ) : ℝ) / 2)
  have hM_eq : scaleNormalLikelihood (n + k) (s_x_sq + ∑ j, y j ^ 2) σ₀ = M :=
    scaleNormalLikelihood_at_sqrt_eq hnk htot_pos
  have hle : ∀ z ∈ (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
      predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1) '' {p | p.2 = y}, z ≤ M := by
    rintro z ⟨⟨σ, y'⟩, hy', rfl⟩
    change y' = y at hy'
    subst hy'
    dsimp only
    rw [← hM_eq]
    have hpred :
        predScaleLikelihood n k s_x_sq (∑ j, y' j ^ 2) (σ : ℝ) =
          scaleNormalLikelihood (n + k) (s_x_sq + ∑ j, y' j ^ 2) (σ : ℝ) := rfl
    rw [hpred]
    exact scaleNormalLikelihood_le_max hnk htot_pos σ.2
  have hmem :
      M ∈ (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
        predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1) '' {p | p.2 = y} := by
    refine ⟨(⟨σ₀, hσ₀⟩, y), rfl, ?_⟩
    exact hM_eq
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨M, hle⟩ hmem)

/-- Profiling `σ > 0` out of `predScaleLikelihood` attains its global maximum over `y : Fin k → ℝ`
at `y = 0`. -/
theorem profileLikelihood_predScaleLikelihood_sigma_le
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq) (y : Fin k → ℝ) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.snd y ≤
      profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.snd 0 := by
  rw [profileLikelihood_predScaleLikelihood_sigma hn k hs y,
    profileLikelihood_predScaleLikelihood_sigma hn k hs 0]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  have hnk_pos : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.mpr (Nat.add_pos_left hn k)
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiv_le : s_x_sq / (n + k : ℕ) ≤ (s_x_sq + ∑ j, y j ^ 2) / (n + k : ℕ) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hsum_nonneg) hnk_pos.le
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact Real.rpow_le_rpow_of_nonpos (div_pos hs hnk_pos) hdiv_le
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnk_pos.le) zero_le_two)

/-- For `0 < n` and `0 < s_x_sq`, `y = 0` is the unique maximizer of the predictive profile
likelihood after profiling out `σ > 0`. -/
theorem profileLikelihood_predScaleLikelihood_sigma_eq_max_iff
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq) (y : Fin k → ℝ) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.snd y =
      profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.snd 0 ↔
      y = 0 := by
  rw [profileLikelihood_predScaleLikelihood_sigma hn k hs y,
    profileLikelihood_predScaleLikelihood_sigma hn k hs 0]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  have hnk_pos : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.mpr (Nat.add_pos_left hn k)
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp_ne : exp (-((n + k : ℕ) : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_left_inj' hexp_ne]
  have hneg : (-((n + k : ℕ) : ℝ) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnk_pos.ne') two_ne_zero
  rw [Real.rpow_left_inj (div_pos (add_pos_of_pos_of_nonneg hs hsum_nonneg) hnk_pos).le
    (div_pos hs hnk_pos).le hneg]
  rw [div_left_inj₀ hnk_pos.ne', add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [funext_iff]

/-- Profiling out `y : Fin k → ℝ` from `predScaleLikelihood` for fixed `σ > 0` yields
`σ^{-(n + k)} exp (-s_x^2 / (2 σ^2))`. -/
theorem profileLikelihood_predScaleLikelihood_y
    (n k : ℕ) (s_x_sq : ℝ) (σ : Set.Ioi (0 : ℝ)) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.fst σ =
      (σ : ℝ) ^ (-((n + k : ℕ) : ℤ)) * exp (-s_x_sq / (2 * (σ : ℝ) ^ 2)) := by
  rw [profileLikelihood_apply]
  set M : ℝ := (σ : ℝ) ^ (-((n + k : ℕ) : ℤ)) * exp (-s_x_sq / (2 * (σ : ℝ) ^ 2))
  have hle : ∀ z ∈ (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
      predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1) '' {p | p.1 = σ}, z ≤ M := by
    rintro z ⟨⟨σ', y⟩, hσ', rfl⟩
    change σ' = σ at hσ'
    subst hσ'
    dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zpow_pos σ'.2 _).le
    have hsum_nonneg : 0 ≤ ∑ j : Fin k, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnum : -(s_x_sq + ∑ j : Fin k, y j ^ 2) ≤ -s_x_sq := by linarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hmem :
      M ∈ (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
        predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1) '' {p | p.1 = σ} := by
    refine ⟨(σ, 0), rfl, ?_⟩
    simp [M]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨M, hle⟩ hmem)

/-- For `0 < k` and `(σ : ℝ) ≠ 1`, profiling out `y` from `predScaleLikelihood` does not equal
`scaleNormalLikelihood n s_x_sq σ`. -/
theorem profileLikelihood_predScaleLikelihood_y_ne
    (n : ℕ) {k : ℕ} (hk : 0 < k) (s_x_sq : ℝ) (σ : Set.Ioi (0 : ℝ)) (hσ1 : (σ : ℝ) ≠ 1) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.fst σ ≠
      scaleNormalLikelihood n s_x_sq σ := by
  rw [profileLikelihood_predScaleLikelihood_y, scaleNormalLikelihood_apply]
  intro heq
  have hexp : exp (-s_x_sq / (2 * (σ : ℝ) ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hzpow : (σ : ℝ) ^ (-((n + k : ℕ) : ℤ)) = (σ : ℝ) ^ (-(n : ℤ)) :=
    mul_right_cancel₀ hexp heq
  have hsplit : (σ : ℝ) ^ (-((n + k : ℕ) : ℤ)) =
      (σ : ℝ) ^ (-(n : ℤ)) * (σ : ℝ) ^ (-(k : ℤ)) := by
    rw [show (-((n + k : ℕ) : ℤ)) = -(n : ℤ) + -(k : ℤ) by push_cast; ring, zpow_add₀ σ.2.ne']
  have h1 : (σ : ℝ) ^ (-(n : ℤ)) * (σ : ℝ) ^ (-(k : ℤ)) = (σ : ℝ) ^ (-(n : ℤ)) * 1 := by
    rw [← hsplit, hzpow, mul_one]
  have hk_one : (σ : ℝ) ^ (-(k : ℤ)) = 1 :=
    mul_left_cancel₀ (zpow_pos σ.2 _).ne' h1
  rw [zpow_neg, zpow_natCast, inv_eq_one, pow_eq_one_iff_of_nonneg σ.2.le hk.ne'] at hk_one
  exact hσ1 hk_one

/-- After profiling out `y`, the profile likelihood in `σ > 0` attains its maximum at
`σ^2 = s_x^2 / (n + k)`. -/
theorem profileLikelihood_predScaleLikelihood_y_le
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq) (σ : Set.Ioi (0 : ℝ)) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.fst σ ≤
      profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.fst ⟨√(s_x_sq / (n + k : ℕ)),
          Real.sqrt_pos.mpr (div_pos hs (Nat.cast_pos.mpr (Nat.add_pos_left hn k)))⟩ := by
  rw [profileLikelihood_predScaleLikelihood_y, profileLikelihood_predScaleLikelihood_y]
  change scaleNormalLikelihood (n + k) s_x_sq (σ : ℝ) ≤
    scaleNormalLikelihood (n + k) s_x_sq √(s_x_sq / (n + k : ℕ))
  exact scaleNormalLikelihood_le_max (Nat.add_pos_left hn k) hs σ.2

/-- After profiling out `y`, the profile likelihood in `σ > 0` is uniquely maximized at
`σ^2 = s_x^2 / (n + k)`. -/
theorem profileLikelihood_predScaleLikelihood_y_eq_max_iff
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq) (σ : Set.Ioi (0 : ℝ)) :
    profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.fst σ =
      profileLikelihood
        (fun p : Set.Ioi (0 : ℝ) × (Fin k → ℝ) ↦
          predScaleLikelihood n k s_x_sq (∑ j, p.2 j ^ 2) p.1)
        Prod.fst ⟨√(s_x_sq / (n + k : ℕ)),
          Real.sqrt_pos.mpr (div_pos hs (Nat.cast_pos.mpr (Nat.add_pos_left hn k)))⟩ ↔
      (σ : ℝ) ^ 2 = s_x_sq / (n + k) := by
  rw [profileLikelihood_predScaleLikelihood_y, profileLikelihood_predScaleLikelihood_y]
  change scaleNormalLikelihood (n + k) s_x_sq (σ : ℝ) =
      scaleNormalLikelihood (n + k) s_x_sq √(s_x_sq / (n + k : ℕ)) ↔
    (σ : ℝ) ^ 2 = s_x_sq / (n + k)
  simpa [Nat.cast_add] using scaleNormalLikelihood_eq_max_iff (Nat.add_pos_left hn k) hs σ.2

/-- When `0 < k`, `0 < n`, and `0 < s_x_sq`, the profile MLE `s_x^2 / (n + k)` differs from the
scale-normal MLE `s_x^2 / n`. -/
theorem scaleNormal_profileMLE_sq_ne_mle_sq
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {s_x_sq : ℝ} (hs : 0 < s_x_sq) :
    s_x_sq / ((n : ℝ) + k) ≠ s_x_sq / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact ne_of_lt (div_lt_div_of_pos_left hs hn_pos (lt_add_of_pos_right _ hk_pos))

/-- Integrating out `y : Fin k → ℝ` from `scaleNormalLikelihood n s_x_sq σ * ∏ j, φ_{0,σ^2}(y_j)`
with respect to Lebesgue measure recovers `scaleNormalLikelihood n s_x_sq σ`. -/
theorem integral_scaleNormalLikelihood_mul_gaussianPDFReal
    (n k : ℕ) (s_x_sq : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y : Fin k → ℝ,
        scaleNormalLikelihood n s_x_sq σ *
          (∏ j : Fin k, gaussianPDFReal 0 (σ ^ 2).toNNReal (y j)) =
      scaleNormalLikelihood n s_x_sq σ := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (sq_nonneg σ)]
    exact (pow_pos hσ 2).ne'
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (gaussianPDFReal 0 (σ ^ 2).toNNReal),
    integral_gaussianPDFReal_eq_one 0 hv, one_pow, mul_one]

/-- Integrating out `y : Fin k → ℝ` from the predictive likelihood `(2π)^{-k/2} predScaleLikelihood`
with respect to Lebesgue measure recovers `scaleNormalLikelihood n s_x_sq σ`. -/
theorem integral_predScaleLikelihood_eq_scaleNormalLikelihood
    (n k : ℕ) (s_x_sq : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (2 * π) ^ (-(k : ℝ) / 2) *
        ∫ y : Fin k → ℝ, predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ =
      scaleNormalLikelihood n s_x_sq σ := by
  rw [← integral_const_mul]
  have heq :
      (fun y : Fin k → ℝ ↦
          (2 * π) ^ (-(k : ℝ) / 2) * predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ) =
        fun y : Fin k → ℝ ↦
          scaleNormalLikelihood n s_x_sq σ *
            (∏ j : Fin k, gaussianPDFReal 0 (σ ^ 2).toNNReal (y j)) := by
    funext y
    rw [predScaleLikelihood_eq_mul_scaleNormalLikelihood n k _ _ hσ,
      prod_gaussianPDFReal_zero_eq_scaleNormalLikelihood y hσ]
    ring
  rw [heq]
  exact integral_scaleNormalLikelihood_mul_gaussianPDFReal n k s_x_sq hσ

/-- Integrating `scaleNormalLikelihood n s_x_sq σ` against the conditional distribution
`y ~ N(0, σ^2 I_k)` recovers `scaleNormalLikelihood n s_x_sq σ`. -/
theorem integral_pi_gaussianReal_scaleNormalLikelihood
    (n k : ℕ) (s_x_sq : ℝ) (σ : ℝ) :
    ∫ _ : Fin k → ℝ, scaleNormalLikelihood n s_x_sq σ
        ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 (σ ^ 2).toNNReal) =
      scaleNormalLikelihood n s_x_sq σ := by
  let _ : IsProbabilityMeasure (gaussianReal 0 (σ ^ 2).toNNReal) :=
    instIsProbabilityMeasureGaussianReal _ _
  simp

private lemma integrable_predScaleLikelihood_Ioi
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq)
    (μ : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure μ] (y : Fin k → ℝ) :
    Integrable
      (fun σ : Set.Ioi (0 : ℝ) ↦ predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ) μ := by
  have hnk : 0 < n + k := Nat.add_pos_left hn k
  let M : ℝ := scaleNormalLikelihood (n + k) s_x_sq √(s_x_sq / (n + k : ℕ))
  have hcont : Continuous fun σ : Set.Ioi (0 : ℝ) ↦
      predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ := by
    simp only [predScaleLikelihood_apply]
    refine Continuous.mul ?_ ?_
    · exact continuous_subtype_val.zpow₀ _ fun σ ↦ Or.inl σ.2.ne'
    · refine Real.continuous_exp.comp (Continuous.div continuous_const ?_ fun σ ↦ ?_)
      · exact continuous_const.mul (continuous_subtype_val.pow 2)
      · exact (mul_pos two_pos (pow_pos σ.2 2)).ne'
  refine (integrable_const M).mono' hcont.measurable.aestronglyMeasurable (ae_of_all μ fun σ ↦ ?_)
  have hnonneg : 0 ≤ predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) (σ : ℝ) := by
    rw [predScaleLikelihood_apply]
    exact mul_nonneg (zpow_pos σ.2 _).le (Real.exp_pos _).le
  have hle_zero :
      predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) (σ : ℝ) ≤
        scaleNormalLikelihood (n + k) s_x_sq (σ : ℝ) := by
    rw [predScaleLikelihood_apply, scaleNormalLikelihood_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zpow_pos σ.2 _).le
    have hsum_nonneg : 0 ≤ ∑ j : Fin k, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle_zero.trans (scaleNormalLikelihood_le_max hnk hs σ.2)

/-- Integrating out `σ > 0` from `predScaleLikelihood` against any probability distribution `μ` on
`(0, ∞)` is maximized at `y = 0`. -/
theorem integratedLikelihood_predScaleLikelihood_le
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq)
    (μ : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure μ] (y : Fin k → ℝ) :
    ∫ σ : Set.Ioi (0 : ℝ), predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ ∂μ ≤
      ∫ σ : Set.Ioi (0 : ℝ), predScaleLikelihood n k s_x_sq 0 σ ∂μ := by
  have hy := integrable_predScaleLikelihood_Ioi hn k hs μ y
  have h0 : Integrable (fun σ : Set.Ioi (0 : ℝ) ↦ predScaleLikelihood n k s_x_sq 0 σ) μ := by
    simpa using integrable_predScaleLikelihood_Ioi hn k hs μ 0
  refine integral_mono hy h0 fun σ ↦ ?_
  rw [predScaleLikelihood_apply, predScaleLikelihood_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zpow_pos σ.2 _).le
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, y j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For `0 < n`, `0 < s_x_sq`, and any probability distribution `μ` on `(0, ∞)`, `y = 0` is the
unique maximizer of the integrated predictive likelihood. -/
theorem integratedLikelihood_predScaleLikelihood_eq_max_iff
    {n : ℕ} (hn : 0 < n) (k : ℕ) {s_x_sq : ℝ} (hs : 0 < s_x_sq)
    (μ : Measure (Set.Ioi (0 : ℝ))) [IsProbabilityMeasure μ] (y : Fin k → ℝ) :
    (∫ σ : Set.Ioi (0 : ℝ), predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ ∂μ =
        ∫ σ : Set.Ioi (0 : ℝ), predScaleLikelihood n k s_x_sq 0 σ ∂μ) ↔
      y = 0 := by
  refine ⟨fun heq ↦ ?_, fun hy0 ↦ by simp [hy0]⟩
  by_contra hne
  have hy_int := integrable_predScaleLikelihood_Ioi hn k hs μ y
  have h0_int : Integrable (fun σ : Set.Ioi (0 : ℝ) ↦ predScaleLikelihood n k s_x_sq 0 σ) μ := by
    simpa using integrable_predScaleLikelihood_Ioi hn k hs μ 0
  have hsum_pos : 0 < ∑ j : Fin k, y j ^ 2 := by
    have hne' : ∃ j : Fin k, y j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne'
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let g : Set.Ioi (0 : ℝ) → ℝ := fun σ ↦
    predScaleLikelihood n k s_x_sq 0 σ - predScaleLikelihood n k s_x_sq (∑ j, y j ^ 2) σ
  have hg_pos : ∀ σ : Set.Ioi (0 : ℝ), 0 < g σ := by
    intro σ
    dsimp [g]
    have hσ : 0 < (σ : ℝ) := σ.2
    rw [sub_pos]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (zpow_pos hσ _)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hg_nonneg : 0 ≤ g := fun σ ↦ (hg_pos σ).le
  have hg_int : Integrable g μ := h0_int.sub hy_int
  have hsupp : Function.support g = Set.univ := by
    ext σ
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hg_pos σ).ne'
  have hint_pos : 0 < ∫ σ : Set.Ioi (0 : ℝ), g σ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int, hsupp]
    simp
  have hint_zero : ∫ σ : Set.Ioi (0 : ℝ), g σ ∂μ = 0 := by
    rw [integral_sub h0_int hy_int, heq, sub_self]
  exact hint_pos.ne' hint_zero

end ScaleNormalPrediction

end Papers.arxiv_2406_05843

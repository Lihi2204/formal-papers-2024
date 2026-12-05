module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00646.ChannelMoments
import PaperLib.Probability.RandomMatrix.ComplexGaussianQuartic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Exact Second-Order and Fourth-Order EU LMMSE Channel Moments (Section II.B)

Formalizes the exact second-order covariance matrices, LMMSE orthogonality, and fourth-order norm
and inner-product moments of the uplink LMMSE channel estimate `\hat{g}_{mj}^E` and estimation error
`\tilde{g}_{mj}^E` on the true non-Gaussian BD-RIS aggregated channel
`g_{mj}^E = h_{mj}^E + H_m^H \Theta z_j` for `arXiv:2402.00646v1` (Section II.B, Eq. (9)).

## Main declarations

* `Papers.arxiv_2402_00646.integral_euAggregatedChannel_mul_conj`:
  exact second-order covariance matrix `\mathbb{E}[g_{mj}^E (g_{mj}^E)^H] = \delta_{mj} I_L`.
* `Papers.arxiv_2402_00646.integral_euChannelEst_mul_conj`,
  `Papers.arxiv_2402_00646.integral_euChannelErr_mul_conj`,
  `Papers.arxiv_2402_00646.integral_euChannelEst_mul_conj_err`:
  exact second-order covariance matrices `\gamma_{mj}^E I_L` and `(\delta_{mj} - \gamma_{mj}^E) I_L`
  and LMMSE orthogonality `\mathbb{E}[\hat{g}_{mj}^E (\tilde{g}_{mj}^E)^H] = 0`.
* `Papers.arxiv_2402_00646.integral_channelNormSq_euChannelEst`,
  `Papers.arxiv_2402_00646.integral_channelNormSq_euChannelErr`,
  `Papers.arxiv_2402_00646.integral_channelNormSq_mul_euChannelEst`,
  `Papers.arxiv_2402_00646.integral_normSq_dotProduct_euChannelEst`:
  exact second-order norm expectations and fourth-order moments (`\mathbb{E}[‖\hat{g}_{mj}^E‖⁴]` and
  `\mathbb{E}[‖(\hat{g}_{mj}^E)^H \hat{g}_{mj}^E‖²]`) on the true non-Gaussian BD-RIS channel law,
  capturing the excess kurtosis `\mathrm{tr}((\bar{\Theta}_{mj})^2)` relative to an uncorrelated
  Gaussian approximation.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section II.B, lines 512–521):
  * Eq. (`eq:gammaI_APIU`, line 517): `integral_euChannelEst_mul_conj`,
    `integral_euChannelErr_mul_conj`, `integral_euChannelEst_mul_conj_err`,
    `integral_channelNormSq_euChannelEst`, `integral_channelNormSq_euChannelErr`,
    `integral_channelNormSq_mul_euChannelEst`, `integral_normSq_dotProduct_euChannelEst`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2402_00646

/-! ### 1. Exact Second-Order Aggregated Channel and EU LMMSE Moments (Section II.B) -/

private lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma integral_fst_prob {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (ν : Measure β)
    [SFinite μ] [IsProbabilityMeasure ν] (f : α → E) :
    ∫ p : α × β, f p.1 ∂μ.prod ν = ∫ x : α, f x ∂μ := by
  rw [integral_fun_fst, probReal_univ, one_smul]

private lemma integral_snd_prob {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) {ν : Measure β}
    [IsProbabilityMeasure μ] [SFinite ν] (g : β → E) :
    ∫ p : α × β, g p.2 ∂μ.prod ν = ∫ y : β, g y ∂ν := by
  rw [integral_fun_snd, probReal_univ, one_smul]

private lemma integral_add_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ : α → E}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    ∫ a, f₁ a + f₂ a ∂μ = (∫ a, f₁ a ∂μ) + (∫ a, f₂ a ∂μ) :=
  integral_add h₁ h₂

private lemma integral_add_four {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → E}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ a, (f₁ a + f₂ a) + (f₃ a + f₄ a) ∂μ =
      ((∫ a, f₁ a ∂μ) + (∫ a, f₂ a ∂μ)) + ((∫ a, f₃ a ∂μ) + (∫ a, f₄ a ∂μ)) :=
  (integral_add (h₁.add h₂) (h₃.add h₄)).trans
    (congrArg₂ (· + ·) (integral_add h₁ h₂) (integral_add h₃ h₄))

private lemma integral_add_four_left {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → E}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ a, ((f₁ a + f₂ a) + f₃ a) + f₄ a ∂μ =
      (((∫ a, f₁ a ∂μ) + (∫ a, f₂ a ∂μ)) + (∫ a, f₃ a ∂μ)) + (∫ a, f₄ a ∂μ) :=
  (integral_add ((h₁.add h₂).add h₃) h₄).trans
    (congrArg (· + ∫ a, f₄ a ∂μ)
      ((integral_add (h₁.add h₂) h₃).trans
        (congrArg (· + ∫ a, f₃ a ∂μ) (integral_add h₁ h₂))))

private lemma memLp_euAggregatedChannel_apply (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l : Fin L) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) p (euChannelProductLaw L N βmjE Ωm Ψj) := by
  rw [euChannelProductLaw_def, euDirectChannelLaw_def]
  have h1 := (memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1) l p
    hp).comp_fst ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj))
  have h2 := (memLp_cascaded_coord_apply L N Θ Ωm Ψj l p hp).comp_snd
    (properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1))
  exact show MemLp (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      r.1 l + (r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l) p _ from h1.add h2

private lemma integrable_euAggregatedChannel_mul_conj (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
        star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂))
      (euChannelProductLaw L N βmjE Ωm Ψj) :=
  (memLp_euAggregatedChannel_apply L N βmjE Θ Ωm Ψj l₁ 2 (by simp)).integrable_mul
    (memLp_euAggregatedChannel_apply L N βmjE Θ Ωm Ψj l₂ 2 (by simp)).star

/-- Exact second-order covariance matrix entry of the aggregated BD-RIS AP-to-EU channel:
`∫ r, g_{mj}^E(r) l₁ * star (g_{mj}^E(r) l₂) ∂euChannelProductLaw = if l₁ = l₂ then δ_{mj} else 0`.
-/
theorem integral_euAggregatedChannel_mul_conj (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    ∫ r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
        euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
          star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂)
        ∂euChannelProductLaw L N βmjE Ωm Ψj =
      if l₁ = l₂ then (effectiveEuGain βmjE Θ Ωm Ψj : ℂ) else 0 := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1)
  let μ₂ := (apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj)
  have hexp : (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
        star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂)) =
      fun r ↦ ((r.1 l₁ - 0) * star (r.1 l₂ - 0)) +
        ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁ * star ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₂)) +
        ((r.1 l₁ * star ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₂)) +
          ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁ * star (r.1 l₂))) := by
    funext r; simp only [euAggregatedChannel_apply, star_add, sub_zero]; ring
  have h1 : Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (r.1 l₁ - 0) * star (r.1 l₂ - 0)) (μ₁.prod μ₂) :=
    (integrable_mul_conj_sub_properComplexGaussianMeasure 0 _ l₁ l₂).comp_fst μ₂
  have h2 : Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁ * star ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₂)) (μ₁.prod μ₂) :=
    (integrable_cascaded_coord_mul_conj L N Θ Ωm Ψj l₁ l₂).comp_snd μ₁
  have h3 : Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      r.1 l₁ * star ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₂)) (μ₁.prod μ₂) :=
    ((memLp_apply_properComplexGaussianMeasure 0 _ l₁ 1 (by simp)).integrable le_rfl).mul_prod
      ((memLp_cascaded_coord_apply L N Θ Ωm Ψj l₂ 1 (by simp)).star.integrable le_rfl)
  have h4 : Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁ * star (r.1 l₂)) (μ₁.prod μ₂) := by
    have h4' : Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        star (r.1 l₂) * (r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁) (μ₁.prod μ₂) :=
      ((memLp_apply_properComplexGaussianMeasure 0 _ l₂ 1 (by simp)).star.integrable
        le_rfl).mul_prod (integrable_cascaded_coord_apply L N Θ Ωm Ψj l₁)
    exact h4'.congr (ae_of_all _ fun r ↦ mul_comm _ _)
  have hz3 : ∫ r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
      r.1 l₁ * star ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₂) ∂μ₁.prod μ₂ = 0 := by
    rw [integral_prod_mul (μ := μ₁) (ν := μ₂) (fun h : Fin L → ℂ ↦ h l₁)
      (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂)),
      integral_apply_properComplexGaussianMeasure_zero, zero_mul]
  have hz4 : ∫ r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
      (r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁ * star (r.1 l₂) ∂μ₁.prod μ₂ = 0 := by
    rw [funext fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        mul_comm ((r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l₁) (star (r.1 l₂)),
      integral_prod_mul (μ := μ₁) (ν := μ₂) (fun h : Fin L → ℂ ↦ star (h l₂))
      (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l₁),
      integral_cascaded_coord_apply L N Θ Ωm Ψj l₁, mul_zero]
  rw [euChannelProductLaw_def, euDirectChannelLaw_def, hexp,
    integral_add_four h1 h2 h3 h4,
    hz3, hz4, add_zero, add_zero,
    integral_fst_prob μ₂ (fun h : Fin L → ℂ ↦ (h l₁ - 0) * star (h l₂ - 0)),
    integral_snd_prob μ₁ (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      (r.1 *ᵥ (Θ *ᵥ r.2)) l₁ * star ((r.1 *ᵥ (Θ *ᵥ r.2)) l₂))]
  dsimp only [μ₁, μ₂]
  have h0 := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
    (posSemidef_smul_one L hβ) l₁ l₂
  simp only [Pi.zero_apply] at h0
  rw [h0, integral_cascaded_coord_mul_conj L N hΩ hΨ Θ l₁ l₂,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hl : l₁ = l₂
  · subst hl; simp [effectiveEuGain_def]
  · simp [hl]

private lemma integrable_euNoise_mul_conj (L N : ℕ) (βmjE : ℝ)
    (Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      q.2 l₁ * star (q.2 l₂))
      ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)) :=
  (integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
    (1 : Matrix (Fin L) (Fin L) ℂ) l₁ l₂).comp_snd (euChannelProductLaw L N βmjE Ωm Ψj) |>.congr
    (ae_of_all _ fun q ↦ by simp)

private lemma integral_euNoise_mul_conj (L N : ℕ) (βmjE : ℝ)
    (Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        q.2 l₁ * star (q.2 l₂)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      if l₁ = l₂ then 1 else 0 := by
  rw [integral_snd_prob (euChannelProductLaw L N βmjE Ωm Ψj)
    (fun w : Fin L → ℂ ↦ w l₁ * star (w l₂))]
  have h := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
    (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef) l₁ l₂
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply] at h
  exact h

private lemma integrable_euAggregated_mul_conj_noise (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ * star (q.2 l₂))
      ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)) :=
  ((memLp_euAggregatedChannel_apply L N βmjE Θ Ωm Ψj l₁ 1 (by simp)).integrable le_rfl).mul_prod
    ((memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 l₂ 1 (by simp)).star.integrable
      le_rfl)

private lemma integral_euAggregated_mul_conj_noise (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ * star (q.2 l₂)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) = 0 := by
  rw [integral_prod_mul (μ := euChannelProductLaw L N βmjE Ωm Ψj)
    (ν := properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
    (fun r ↦ euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁)
    (fun w : Fin L → ℂ ↦ star (w l₂))]
  have hz : ∫ w : Fin L → ℂ, star (w l₂) ∂properComplexGaussianMeasure (0 : Fin L → ℂ) 1 = 0 := by
    simpa [integral_apply_properComplexGaussianMeasure_zero] using
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ) 1 l₂ 1 (by simp)).integrable
          le_rfl)
  rw [hz, mul_zero]

private lemma integrable_noise_mul_conj_euAggregated (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      q.2 l₁ * star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))
      ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.integrable_comp
    (integrable_euAggregated_mul_conj_noise L N βmjE Θ Ωm Ψj l₂ l₁))
  exact h.congr (ae_of_all _ fun q ↦ by simp [mul_comm])

private lemma integral_noise_mul_conj_euAggregated (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        q.2 l₁ * star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) = 0 := by
  rw [funext fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
    mul_comm (q.2 l₁) (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)),
    integral_prod_mul (μ := euChannelProductLaw L N βmjE Ωm Ψj)
    (ν := properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
    (fun r ↦ star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂))
    (fun w : Fin L → ℂ ↦ w l₁),
    integral_apply_properComplexGaussianMeasure_zero, mul_zero]

private lemma lmmse_second_order_identities {τ ρu δ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hδ : 0 ≤ δ) :
    let c : ℂ := (lmmseScale τ ρu δ : ℂ)
    let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
    let γ : ℂ := (estVariance τ ρu δ : ℂ)
    (c * s) * (δ : ℂ) * star (c * s) + c * star c = γ ∧
    (1 - c * s) * (δ : ℂ) * star (1 - c * s) + (-c) * star (-c) = (δ : ℂ) - γ ∧
    (c * s) * (δ : ℂ) * star (1 - c * s) + c * star (-c) = 0 := by
  intro c s γ
  have hsq : Real.sqrt (τ * ρu) ^ 2 = τ * ρu := Real.sq_sqrt (mul_nonneg hτ hρ)
  have hden : τ * ρu * δ + 1 ≠ 0 := by positivity
  have hc_def : lmmseScale τ ρu δ = Real.sqrt (τ * ρu) * δ / (τ * ρu * δ + 1) := rfl
  have hc_star : star c = c := Complex.conj_ofReal _
  have hs_star : star s = s := Complex.conj_ofReal _
  have hr1 : (lmmseScale τ ρu δ * Real.sqrt (τ * ρu)) * δ *
      (lmmseScale τ ρu δ * Real.sqrt (τ * ρu)) + lmmseScale τ ρu δ * lmmseScale τ ρu δ =
      estVariance τ ρu δ := by
    rw [hc_def, estVariance_def]; field_simp [hden]; rw [hsq]
  have hr2 : (1 - lmmseScale τ ρu δ * Real.sqrt (τ * ρu)) * δ *
      (1 - lmmseScale τ ρu δ * Real.sqrt (τ * ρu)) + (-lmmseScale τ ρu δ) * (-lmmseScale τ ρu δ) =
      δ - estVariance τ ρu δ := by
    rw [hc_def, estVariance_def]; field_simp [hden]; rw [hsq]; ring
  have hr3 : (lmmseScale τ ρu δ * Real.sqrt (τ * ρu)) * δ *
      (1 - lmmseScale τ ρu δ * Real.sqrt (τ * ρu)) + lmmseScale τ ρu δ * (-lmmseScale τ ρu δ) =
      0 := by
    rw [hc_def]; field_simp [hden]; rw [hsq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [star_mul, hc_star, hs_star]
    simpa [c, s, γ, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.ofReal hr1
  · rw [star_sub, star_one, star_mul, hc_star, hs_star, star_neg, hc_star]
    simpa [c, s, γ, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.ofReal hr2
  · rw [star_sub, star_one, star_mul, hc_star, hs_star, star_neg, hc_star]
    simpa [c, s, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.ofReal hr3

private lemma integral_linear_comb_euChannel_mul_conj (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (a₁ b₁ a₂ b₂ : ℂ) (l₁ l₂ : Fin L) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let ν := (euChannelProductLaw L N βmjE Ωm Ψj).prod
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        (a₁ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + b₁ * q.2 l₁) *
          star (a₂ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + b₂ * q.2 l₂) ∂ν =
      if l₁ = l₂ then a₁ * (δmj : ℂ) * star a₂ + b₁ * star b₂ else 0 := by
  intro δmj ν
  have hexp : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (a₁ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + b₁ * q.2 l₁) *
        star (a₂ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + b₂ * q.2 l₂)) =
      fun q ↦ ((a₁ * star a₂) *
          (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
            star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) +
        (b₁ * star b₂) * (q.2 l₁ * star (q.2 l₂))) +
        ((a₁ * star b₂) *
            (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ * star (q.2 l₂)) +
         (b₁ * star a₂) *
            (q.2 l₁ * star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))) := by
    funext q; simp only [star_add, star_mul']; ring
  have h1 : Integrable (fun q ↦ (a₁ * star a₂) *
      (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))) ν :=
    ((integrable_euAggregatedChannel_mul_conj L N βmjE Θ Ωm Ψj l₁ l₂).comp_fst _).const_mul _
  have h2 : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (b₁ * star b₂) * (q.2 l₁ * star (q.2 l₂))) ν :=
    (integrable_euNoise_mul_conj L N βmjE Ωm Ψj l₁ l₂).const_mul _
  have h3 : Integrable (fun q ↦ (a₁ * star b₂) *
      (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ * star (q.2 l₂))) ν :=
    (integrable_euAggregated_mul_conj_noise L N βmjE Θ Ωm Ψj l₁ l₂).const_mul _
  have h4 : Integrable (fun q ↦ (b₁ * star a₂) *
      (q.2 l₁ * star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))) ν :=
    (integrable_noise_mul_conj_euAggregated L N βmjE Θ Ωm Ψj l₁ l₂).const_mul _
  rw [hexp, integral_add_four h1 h2 h3 h4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_euAggregated_mul_conj_noise, integral_noise_mul_conj_euAggregated,
    mul_zero, mul_zero, add_zero, add_zero]
  dsimp only [ν]
  have hf := integral_fst_prob (μ := euChannelProductLaw L N βmjE Ωm Ψj)
    (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
    (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ * star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂))
  rw [hf, integral_euAggregatedChannel_mul_conj L N hβ hΩ hΨ Θ l₁ l₂,
    integral_euNoise_mul_conj L N βmjE Ωm Ψj l₁ l₂]
  by_cases hl : l₁ = l₂
  · subst hl; simp only [↓reduceIte, mul_one]; ring
  · simp [hl]

/-- **Second-Order Covariance Matrix of the EU LMMSE Channel Estimate** (`eq:gammaI_APIU`,
Section II.B): under `euChannelProductLaw L N βmjE Ωm Ψj × CN(0, I_L)`,
`∫ q, \hat{g}_{mj}^E(q) l₁ * star (\hat{g}_{mj}^E(q) l₂) = if l₁ = l₂ then γ_{mj}^E else 0`. -/
theorem integral_euChannelEst_mul_conj (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₁ *
          star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₂)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      if l₁ = l₂ then (γmjE : ℂ) else 0 := by
  intro δmj γmjE
  let c : ℂ := (lmmseScale τ ρu δmj : ℂ)
  let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
  have hpt : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₁ *
        star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₂)) =
      fun q ↦ ((c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + c * q.2 l₁) *
        star ((c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + c * q.2 l₂) := by
    funext q; simp only [channelEstimate_apply, star_add, star_mul', c, s]; ring
  rw [hpt, integral_linear_comb_euChannel_mul_conj L N hβ hΩ hΨ Θ (c * s) c (c * s) c l₁ l₂,
    (lmmse_second_order_identities hτ hρ (effectiveEuGain_nonneg hβ hΩ hΨ Θ)).1]

/-- **Second-Order Covariance Matrix of the EU LMMSE Estimation Error** (Section II.B): under
`euChannelProductLaw L N βmjE Ωm Ψj × CN(0, I_L)`,
`∫ q, \tilde{g}_{mj}^E(q) l₁ * star (\tilde{g}_{mj}^E(q) l₂) =
if l₁ = l₂ then δ_{mj} - γ_{mj}^E else 0`. -/
theorem integral_euChannelErr_mul_conj (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₁ *
          star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₂)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      if l₁ = l₂ then ((δmj - γmjE : ℝ) : ℂ) else 0 := by
  intro δmj γmjE
  let c : ℂ := (lmmseScale τ ρu δmj : ℂ)
  let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
  have hpt : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₁ *
        star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₂)) =
      fun q ↦ ((1 - c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + (-c) * q.2 l₁) *
        star ((1 - c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + (-c) * q.2 l₂) := by
    funext q; simp only [channelError_apply, channelEstimate_apply, star_add, star_mul',
      star_sub, star_one, star_neg, c, s]; ring
  rw [hpt, integral_linear_comb_euChannel_mul_conj L N hβ hΩ hΨ Θ
    (1 - c * s) (-c) (1 - c * s) (-c) l₁ l₂,
    (lmmse_second_order_identities hτ hρ (effectiveEuGain_nonneg hβ hΩ hΨ Θ)).2.1]
  simp [δmj, γmjE, Complex.ofReal_sub]

/-- **EU LMMSE Orthogonality Principle** (Section II.B): for all antenna indices `l₁, l₂`, the
cross-covariance between the EU LMMSE channel estimate `\hat{g}_{mj}^E` and the estimation error
`\tilde{g}_{mj}^E` vanishes identically:
`∫ q, \hat{g}_{mj}^E(q) l₁ * star (\tilde{g}_{mj}^E(q) l₂) = 0`. -/
theorem integral_euChannelEst_mul_conj_err (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (l₁ l₂ : Fin L) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₁ *
          star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₂)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) = 0 := by
  intro δmj
  let c : ℂ := (lmmseScale τ ρu δmj : ℂ)
  let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
  have hpt : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₁ *
        star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l₂)) =
      fun q ↦ ((c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + c * q.2 l₁) *
        star ((1 - c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + (-c) * q.2 l₂) := by
    funext q; simp only [channelError_apply, channelEstimate_apply, star_add, star_mul',
      star_sub, star_one, star_neg, c, s]; ring
  rw [hpt, integral_linear_comb_euChannel_mul_conj L N hβ hΩ hΨ Θ
    (c * s) c (1 - c * s) (-c) l₁ l₂,
    (lmmse_second_order_identities hτ hρ (effectiveEuGain_nonneg hβ hΩ hΨ Θ)).2.2,
    ite_self]

private lemma integrable_linear_comb_euChannel_mul_conj (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (a₁ b₁ a₂ b₂ : ℂ) (l₁ l₂ : Fin L) :
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (a₁ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + b₁ * q.2 l₁) *
        star (a₂ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + b₂ * q.2 l₂))
      ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)) := by
  let ν := (euChannelProductLaw L N βmjE Ωm Ψj).prod
    (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
  have hexp : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (a₁ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ + b₁ * q.2 l₁) *
        star (a₂ * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂ + b₂ * q.2 l₂)) =
      fun q ↦ ((a₁ * star a₂) *
          (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
            star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) +
        (b₁ * star b₂) * (q.2 l₁ * star (q.2 l₂))) +
        ((a₁ * star b₂) *
            (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ * star (q.2 l₂)) +
         (b₁ * star a₂) *
            (q.2 l₁ * star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))) := by
    funext q; simp only [star_add, star_mul']; ring
  have h1 : Integrable (fun q ↦ (a₁ * star a₂) *
      (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))) ν :=
    ((integrable_euAggregatedChannel_mul_conj L N βmjE Θ Ωm Ψj l₁ l₂).comp_fst _).const_mul _
  have h2 : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (b₁ * star b₂) * (q.2 l₁ * star (q.2 l₂))) ν :=
    (integrable_euNoise_mul_conj L N βmjE Ωm Ψj l₁ l₂).const_mul _
  have h3 : Integrable (fun q ↦ (a₁ * star b₂) *
      (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ * star (q.2 l₂))) ν :=
    (integrable_euAggregated_mul_conj_noise L N βmjE Θ Ωm Ψj l₁ l₂).const_mul _
  have h4 : Integrable (fun q ↦ (b₁ * star a₂) *
      (q.2 l₁ * star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂))) ν :=
    (integrable_noise_mul_conj_euAggregated L N βmjE Θ Ωm Ψj l₁ l₂).const_mul _
  rw [hexp]; exact (h1.add h2).add (h3.add h4)

/-- **Second-Order Norm Expectation of the EU LMMSE Channel Estimate** (`eq:gammaI_APIU`,
Section II.B): `∫ q, ‖\hat{g}_{mj}^E(q)‖² = L * γ_{mj}^E`. -/
theorem integral_channelNormSq_euChannelEst (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelNormSq (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      (L : ℝ) * γmjE := by
  intro δmj γmjE
  let ν := (euChannelProductLaw L N βmjE Ωm Ψj).prod
    (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
  let c : ℂ := (lmmseScale τ ρu δmj : ℂ)
  let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
  have hc_int (l : Fin L) : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l *
        star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l))
      ν := by
    have hpt_l : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
        channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l *
          star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l)) =
        fun q ↦ ((c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l + c * q.2 l) *
          star ((c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l + c * q.2 l) := by
      funext q; simp only [channelEstimate_apply, star_add, star_mul', c, s]; ring
    rw [hpt_l]
    exact integrable_linear_comb_euChannel_mul_conj L N βmjE Θ Ωm Ψj (c * s) c (c * s) c l l
  let f_est (l : Fin L)
      (q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) : ℝ :=
    (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l *
      star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l)).re
  have hint (l : Fin L) : Integrable (f_est l) ν :=
    Complex.reCLM.integrable_comp (hc_int l)
  have hsum_eq : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2)) =
      fun q ↦ ∑ l : Fin L, f_est l q := by
    funext q; simp only [channelNormSq_def, f_est]
    exact Finset.sum_congr rfl fun _ _ ↦ norm_sq_eq_mul_star_re _
  rw [hsum_eq, integral_finsetSum (f := f_est) Finset.univ fun l _ ↦ hint l]
  have hterm (l : Fin L) : ∫ q, f_est l q ∂ν = γmjE := by
    dsimp only [f_est]
    rw [← RCLike.re_eq_complex_re, integral_re (hc_int l), RCLike.re_eq_complex_re,
      integral_euChannelEst_mul_conj L N hτ hρ hβ hΩ hΨ Θ l l]
    simp only [↓reduceIte, Complex.ofReal_re]
    rfl
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Second-Order Norm Expectation of the EU LMMSE Estimation Error** (Section II.B):
`∫ q, ‖\tilde{g}_{mj}^E(q)‖² = L * (δ_{mj} - γ_{mj}^E)`. -/
theorem integral_channelNormSq_euChannelErr (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelNormSq (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2)
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      (L : ℝ) * (δmj - γmjE) := by
  intro δmj γmjE
  let ν := (euChannelProductLaw L N βmjE Ωm Ψj).prod
    (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
  let c : ℂ := (lmmseScale τ ρu δmj : ℂ)
  let s : ℂ := ((Real.sqrt (τ * ρu) : ℝ) : ℂ)
  have hc_int (l : Fin L) : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l *
        star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l))
      ν := by
    have hpt_l : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
        channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l *
          star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l)) =
        fun q ↦ ((1 - c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l + (-c) * q.2 l) *
          star ((1 - c * s) * euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l + (-c) * q.2 l) := by
      funext q; simp only [channelError_apply, channelEstimate_apply, star_add, star_mul',
        star_sub, star_one, star_neg, c, s]; ring
    rw [hpt_l]
    exact integrable_linear_comb_euChannel_mul_conj L N βmjE Θ Ωm Ψj
      (1 - c * s) (-c) (1 - c * s) (-c) l l
  let f_err (l : Fin L)
      (q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ)) : ℝ :=
    (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l *
      star (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2 l)).re
  have hint (l : Fin L) : Integrable (f_err l) ν :=
    Complex.reCLM.integrable_comp (hc_int l)
  have hsum_eq : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq (channelError τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2)) =
      fun q ↦ ∑ l : Fin L, f_err l q := by
    funext q; simp only [channelNormSq_def, f_err]
    exact Finset.sum_congr rfl fun _ _ ↦ norm_sq_eq_mul_star_re _
  rw [hsum_eq, integral_finsetSum (f := f_err) Finset.univ fun l _ ↦ hint l]
  have hterm (l : Fin L) : ∫ q, f_err l q ∂ν = δmj - γmjE := by
    dsimp only [f_err]
    rw [← RCLike.re_eq_complex_re, integral_re (hc_int l), RCLike.re_eq_complex_re,
      integral_euChannelErr_mul_conj L N hτ hρ hβ hΩ hΨ Θ l l]
    simp only [↓reduceIte, Complex.ofReal_re]
    rfl
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### 2. Exact Fourth-Order EU LMMSE Moments on the True Aggregated Channel -/

private lemma integrable_euChannel_norm_mul_conj_coord (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) (k l : Fin L) :
    Integrable (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 k) *
        euAggregatedChannel Θ r.1 r.2.1 r.2.2 k *
        star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l))
      (euChannelProductLaw L N βmjE Ωm Ψj) := by
  have hg4 (i : Fin L) : MemLp (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 i) 4 (euChannelProductLaw L N βmjE Ωm Ψj) :=
    memLp_euAggregatedChannel_apply L N βmjE Θ Ωm Ψj i 4 (by simp)
  exact (integrable_mul_four_of_memLp_four (hg4 k).star (hg4 k) (hg4 l).star
    (memLp_const 1)).congr (ae_of_all _ fun _ ↦ by simp)

private lemma integrable_noise_norm_mul_coord (L : ℕ) (k l : Fin L) :
    Integrable (fun w : Fin L → ℂ ↦ star (w k) * w k * w l)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) := by
  have hw4 (i : Fin L) : MemLp (fun w : Fin L → ℂ ↦ w i) 4
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) :=
    memLp_apply_properComplexGaussianMeasure 0 1 i 4 (by simp)
  exact (integrable_mul_four_of_memLp_four (hw4 k).star (hw4 k) (hw4 l)
    (memLp_const 1)).congr (ae_of_all _ fun _ ↦ by simp)

private lemma integral_euChannel_dot_noise_zero (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    let ν := (euChannelProductLaw L N βmjE Ωm Ψj).prod
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) *
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) ν ∧
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2) *
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2)) ν ∧
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq q.2 * (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) ν ∧
    (∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) *
          (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re ∂ν = 0) ∧
    (∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2) *
          (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2) ∂ν = 0) ∧
    (∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelNormSq q.2 * (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re ∂ν = 0)
    := by
  intro ν
  let μ_g := euChannelProductLaw L N βmjE Ωm Ψj
  let μ_w := properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  have hg4 (l : Fin L) : MemLp (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
      euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) 4 μ_g :=
    memLp_euAggregatedChannel_apply L N βmjE Θ Ωm Ψj l 4 (by simp)
  have hw4 (l : Fin L) : MemLp (fun w : Fin L → ℂ ↦ w l) 4 μ_w :=
    memLp_apply_properComplexGaussianMeasure 0 1 l 4 (by simp)
  have hint_kl (k l : Fin L) : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k) *
        euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l)) * q.2 l) ν :=
    (integrable_euChannel_norm_mul_conj_coord L N βmjE Θ Ωm Ψj k l).mul_prod
      ((hw4 l).integrable (by norm_num))
  have hsum_c1 : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ∑ k : Fin L, ∑ l : Fin L,
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k) *
          euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l)) * q.2 l) ν :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_kl k l
  have hpt1 : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) *
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) =
      fun q ↦ (∑ k : Fin L, ∑ l : Fin L,
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k) *
          euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l)) * q.2 l).re := by
    funext q
    rw [← Complex.re_ofReal_mul (channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2)),
      ofReal_channelNormSq_eq_dotProduct]
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring_nf)
  have hnorm_g : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) *
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) ν := by
    rw [hpt1]; exact Complex.reCLM.integrable_comp hsum_c1
  have h44 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hint_pair (l₁ l₂ : Fin L) : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁) *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
        ((q.2 l₁ - 0) * (q.2 l₂ - 0))) ν :=
    (((hg4 l₁).star.mul (hg4 l₂).star (hpqr := ⟨h44⟩)).integrable (by norm_num)).mul_prod
      (integrable_mul_sub_properComplexGaussianMeasure 0 1 l₁ l₂)
  have hpt2 : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2) *
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2)) =
      fun q ↦ ∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁) *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
          ((q.2 l₁ - 0) * (q.2 l₂ - 0)) := by
    funext q; simp only [dotProduct, Pi.star_apply, sub_zero, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have h2c : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2) *
        (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2)) ν := by
    rw [hpt2]
    exact integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_pair l₁ l₂
  have hint_lk (l k : Fin L) : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l) *
        (star (q.2 k) * q.2 k * q.2 l)) ν :=
    ((hg4 l).star.integrable (by norm_num)).mul_prod (integrable_noise_norm_mul_coord L k l)
  have hsum_c3 : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ∑ l : Fin L, ∑ k : Fin L,
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l) *
          (star (q.2 k) * q.2 k * q.2 l)) ν :=
    integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ hint_lk l k
  have hpt3 : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq q.2 * (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) =
      fun q ↦ (∑ l : Fin L, ∑ k : Fin L,
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l) *
          (star (q.2 k) * q.2 k * q.2 l)).re := by
    funext q
    rw [← Complex.re_ofReal_mul (channelNormSq q.2), ofReal_channelNormSq_eq_dotProduct]
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring_nf)
  have hnorm_w : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq q.2 * (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) ν := by
    rw [hpt3]; exact Complex.reCLM.integrable_comp hsum_c3
  refine ⟨hnorm_g, h2c, hnorm_w, ?_, ?_, ?_⟩
  · rw [hpt1, ← RCLike.re_eq_complex_re, integral_re hsum_c1, RCLike.re_eq_complex_re,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_kl k l]
    have hz_k (k : Fin L) : ∫ q :
        ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        ∑ l : Fin L, (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k) *
          euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 k *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l)) * q.2 l ∂ν = 0 := by
      rw [integral_finsetSum _ fun l _ ↦ hint_kl k l]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_prod_mul (μ := μ_g) (ν := μ_w)
        (fun r ↦ star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 k) *
          euAggregatedChannel Θ r.1 r.2.1 r.2.2 k *
          star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l))
        (fun w : Fin L → ℂ ↦ w l),
        integral_apply_properComplexGaussianMeasure_zero, mul_zero]
    simp_rw [hz_k]; simp
  · rw [hpt2, integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_pair l₁ l₂]
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
    rw [integral_finsetSum _ fun l₂ _ ↦ hint_pair l₁ l₂]
    refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
    rw [integral_prod_mul (μ := μ_g) (ν := μ_w)
      (fun r ↦ star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁) *
        star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂))
      (fun w : Fin L → ℂ ↦ (w l₁ - 0) * (w l₂ - 0))]
    have hw_zero : ∫ y : Fin L → ℂ, (y l₁ - 0) * (y l₂ - 0) ∂μ_w = 0 :=
      integral_mul_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
        (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef) l₁ l₂
    rw [hw_zero, mul_zero]
  · have hg0 (l : Fin L) :
        ∫ r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
          star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) ∂μ_g = 0 := by
      have hc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((hg4 l).integrable (by norm_num))
      have hg_mean :
          ∫ r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ),
            euAggregatedChannel Θ r.1 r.2.1 r.2.2 l ∂μ_g = 0 := by
        dsimp only [μ_g]
        rw [euChannelProductLaw_def, euDirectChannelLaw_def,
          show (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
              euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) =
            fun r ↦ r.1 l + (r.2.1 *ᵥ (Θ *ᵥ r.2.2)) l by funext r; rfl,
          integral_add ((memLp_apply_properComplexGaussianMeasure 0 ((βmjE : ℂ) • 1) l 1
            (by simp)).integrable le_rfl |>.comp_fst _)
            ((integrable_cascaded_coord_apply L N Θ Ωm Ψj l).comp_snd _),
          integral_fst_prob ((apRisChannelConjLaw L N Ωm).prod (risEuChannelLaw N Ψj))
            (fun h : Fin L → ℂ ↦ h l),
          integral_snd_prob (properComplexGaussianMeasure (0 : Fin L → ℂ) ((βmjE : ℂ) • 1))
            (fun r : Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦ (r.1 *ᵥ (Θ *ᵥ r.2)) l),
          integral_apply_properComplexGaussianMeasure_zero,
          integral_cascaded_coord_apply L N Θ Ωm Ψj l, add_zero]
      change ∫ r, Complex.conjCLE.toContinuousLinearMap
          (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l) ∂μ_g = 0
      rw [hc]
      change star (∫ r, euAggregatedChannel Θ r.1 r.2.1 r.2.2 l ∂μ_g) = 0
      rw [hg_mean, star_zero]
    rw [hpt3, ← RCLike.re_eq_complex_re, integral_re hsum_c3, RCLike.re_eq_complex_re,
      integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ hint_lk l k]
    have hz_l (l : Fin L) : ∫ q :
        ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        ∑ k : Fin L, star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l) *
          (star (q.2 k) * q.2 k * q.2 l) ∂ν = 0 := by
      rw [integral_finsetSum _ fun k _ ↦ hint_lk l k]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_prod_mul (μ := μ_g) (ν := μ_w)
        (fun r ↦ star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l))
        (fun w : Fin L → ℂ ↦ star (w k) * w k * w l), hg0 l, zero_mul]
    simp_rw [hz_l]; simp

private lemma integrable_dotProduct_euChannel_normSq (L N : ℕ) (βmjE : ℝ)
    (Θ Ωm Ψj : Matrix (Fin N) (Fin N) ℂ) :
    Integrable (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ‖star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2‖ ^ 2)
      ((euChannelProductLaw L N βmjE Ωm Ψj).prod
        (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)) := by
  have hpt : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ‖star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2‖ ^ 2) =
      fun q ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
          ((q.2 l₂ - 0) * star (q.2 l₁ - 0))).re := by
    funext q; rw [norm_sq_eq_mul_star_re]
    congr 1; simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, sub_zero,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  rw [hpt]
  exact Complex.reCLM.integrable_comp (integrable_finsetSum _ fun l₁ _ ↦
    integrable_finsetSum _ fun l₂ _ ↦
      (integrable_euAggregatedChannel_mul_conj L N βmjE Θ Ωm Ψj l₁ l₂).mul_prod
        (integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 l₂ l₁))

private lemma integral_dotProduct_euChannel_normSq (L N : ℕ) {βmjE : ℝ} (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        ‖star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2‖ ^ 2
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      (L : ℝ) * effectiveEuGain βmjE Θ Ωm Ψj := by
  let ν := (euChannelProductLaw L N βmjE Ωm Ψj).prod
    (properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
  have hint_pair (l₁ l₂ : Fin L) : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
        ((q.2 l₂ - 0) * star (q.2 l₁ - 0))) ν :=
    (integrable_euAggregatedChannel_mul_conj L N βmjE Θ Ωm Ψj l₁ l₂).mul_prod
      (integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 l₂ l₁)
  have hpt : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ‖star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2‖ ^ 2) =
      fun q ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
          ((q.2 l₂ - 0) * star (q.2 l₁ - 0))).re := by
    funext q; rw [norm_sq_eq_mul_star_re]
    congr 1; simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, sub_zero,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  rw [hpt, ← RCLike.re_eq_complex_re, integral_re (integrable_finsetSum _ fun l₁ _ ↦
      integrable_finsetSum _ fun l₂ _ ↦ hint_pair l₁ l₂),
    RCLike.re_eq_complex_re,
    integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_pair l₁ l₂]
  have hsum : (∑ l₁ : Fin L, ∫ q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
      ∑ l₂ : Fin L, (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
        ((q.2 l₂ - 0) * star (q.2 l₁ - 0)) ∂ν) =
      (L : ℂ) * (effectiveEuGain βmjE Θ Ωm Ψj : ℂ) := by
    have hterm (l₁ : Fin L) : (∫ q :
        ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        ∑ l₂ : Fin L, (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₁ *
          star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2 l₂)) *
          ((q.2 l₂ - 0) * star (q.2 l₁ - 0)) ∂ν) =
        (effectiveEuGain βmjE Θ Ωm Ψj : ℂ) := by
      rw [integral_finsetSum _ fun l₂ _ ↦ hint_pair l₁ l₂, Finset.sum_eq_single l₁]
      · rw [integral_prod_mul (μ := euChannelProductLaw L N βmjE Ωm Ψj)
          (ν := properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
          (fun r ↦ euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
            star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁))
          (fun w : Fin L → ℂ ↦ (w l₁ - 0) * star (w l₁ - 0)),
          integral_euAggregatedChannel_mul_conj L N hβ hΩ hΨ Θ l₁ l₁]
        have hw_one : ∫ y : Fin L → ℂ, (y l₁ - 0) * star (y l₁ - 0)
            ∂properComplexGaussianMeasure (0 : Fin L → ℂ) 1 = 1 := by
          simpa using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
            (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef) l₁ l₁
        rw [hw_one]; simp
      · intro l₂ _ hl₂
        rw [integral_prod_mul (μ := euChannelProductLaw L N βmjE Ωm Ψj)
          (ν := properComplexGaussianMeasure (0 : Fin L → ℂ) 1)
          (fun r ↦ euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₁ *
            star (euAggregatedChannel Θ r.1 r.2.1 r.2.2 l₂))
          (fun w : Fin L → ℂ ↦ (w l₂ - 0) * star (w l₁ - 0)),
          integral_euAggregatedChannel_mul_conj L N hβ hΩ hΨ Θ l₁ l₂,
          ite_eq_right_iff.mpr fun h ↦ (hl₂ h.symm).elim, zero_mul]
      · intro hl₁; exact (hl₁ (Finset.mem_univ _)).elim
    simp_rw [hterm]; simp [Finset.sum_const]
  rw [hsum]; norm_cast

private lemma lmmse_fourth_order_identity {τ ρu δ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hδ : 0 ≤ δ)
    (L : ℝ) (T : ℝ) :
    let c := lmmseScale τ ρu δ
    let s := Real.sqrt (τ * ρu)
    let γ := estVariance τ ρu δ
    (c * s) ^ 4 * (L * (L + 1) * (δ ^ 2 + T)) +
      (c * s) ^ 2 * c ^ 2 * (2 * (L * δ) + 2 * (L * δ * L)) +
      c ^ 4 * (L * (L + 1) * 1 ^ 2) =
      L * (L + 1) * γ ^ 2 + (c * s) ^ 4 * (L * (L + 1) * T) := by
  intro c s γ
  have hsq : Real.sqrt (τ * ρu) ^ 2 = τ * ρu := Real.sq_sqrt (mul_nonneg hτ hρ)
  have hsq4 : Real.sqrt (τ * ρu) ^ 4 = (τ * ρu) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  have hden : τ * ρu * δ + 1 ≠ 0 := by positivity
  have hc_def : lmmseScale τ ρu δ = Real.sqrt (τ * ρu) * δ / (τ * ρu * δ + 1) := rfl
  have h1 : (c * s) ^ 4 * (L * (L + 1) * δ ^ 2) +
      (c * s) ^ 2 * c ^ 2 * (2 * (L * δ) + 2 * (L * δ * L)) +
      c ^ 4 * (L * (L + 1) * 1 ^ 2) = L * (L + 1) * γ ^ 2 := by
    simp only [c, s, γ]; rw [hc_def, estVariance_def]
    field_simp [hden]; rw [hsq, hsq4]; ring
  calc (c * s) ^ 4 * (L * (L + 1) * (δ ^ 2 + T)) +
        (c * s) ^ 2 * c ^ 2 * (2 * (L * δ) + 2 * (L * δ * L)) +
        c ^ 4 * (L * (L + 1) * 1 ^ 2)
      = ((c * s) ^ 4 * (L * (L + 1) * δ ^ 2) +
          (c * s) ^ 2 * c ^ 2 * (2 * (L * δ) + 2 * (L * δ * L)) +
          c ^ 4 * (L * (L + 1) * 1 ^ 2)) + (c * s) ^ 4 * (L * (L + 1) * T) := by ring
    _ = L * (L + 1) * γ ^ 2 + (c * s) ^ 4 * (L * (L + 1) * T) := by rw [h1]

private lemma integrable_channelNormSq_sq_one (L : ℕ) :
    Integrable (fun w : Fin L → ℂ ↦ channelNormSq w ^ 2)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) := by
  have hexp : (fun w : Fin L → ℂ ↦ channelNormSq w ^ 2) =
      fun w ↦ (∑ l₁ : Fin L, ∑ l₂ : Fin L,
        w l₁ * star (w l₁) * w l₂ * star (w l₂)).re := by
    funext w
    have h1 : (channelNormSq w : ℂ) = ∑ l : Fin L, w l * star (w l) := by
      rw [ofReal_channelNormSq_eq_dotProduct]; simp [dotProduct, mul_comm]
    rw [sq, ← Complex.ofReal_re (channelNormSq w * channelNormSq w), Complex.ofReal_mul, h1,
      Finset.sum_mul]
    exact congrArg Complex.re <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  exact Complex.reCLM.integrable_comp (integrable_finsetSum _ fun l₁ _ ↦
    integrable_finsetSum _ fun l₂ _ ↦ integrable_mul_four_of_memLp_four
      (memLp_apply_properComplexGaussianMeasure 0 1 l₁ 4 (by simp))
      (memLp_apply_properComplexGaussianMeasure 0 1 l₁ 4 (by simp)).star
      (memLp_apply_properComplexGaussianMeasure 0 1 l₂ 4 (by simp))
      (memLp_apply_properComplexGaussianMeasure 0 1 l₂ 4 (by simp)).star)

private lemma integral_channelNormSq_sq_one (L : ℕ) :
    ∫ w : Fin L → ℂ, channelNormSq w ^ 2 ∂properComplexGaussianMeasure (0 : Fin L → ℂ) 1 =
      (L : ℝ) * ((L : ℝ) + 1) * 1 ^ 2 := by
  rw [funext fun w : Fin L → ℂ ↦ show channelNormSq w ^ 2 =
    ‖star w ⬝ᵥ ((1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ w)‖ ^ 2 by
    rw [Matrix.one_mulVec, ← ofReal_channelNormSq_eq_dotProduct, Complex.norm_real,
      Real.norm_of_nonneg (channelNormSq_nonneg w)],
    integral_normSq_quadForm_isHermitian_properComplexGaussianMeasure
      Matrix.PosDef.one.posSemidef Matrix.isHermitian_one]
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  have hre : ((L : ℂ)).re = (L : ℝ) := by norm_cast
  rw [hre]; ring

/-- **Exact Fourth-Order Norm Moment of the EU LMMSE Channel Estimate** (Section II.B):
on the true non-Gaussian BD-RIS aggregated channel `g_{mj}^E` and independent pilot noise
`w \sim CN(0, I_L)`,
`∫ q, ‖\hat{g}_{mj}^E(q)‖⁴ = L(L+1)(γ_{mj}^E)² + (lmmseScale τ ρu δ_{mj} √(τ ρu))⁴ L(L+1)`
times `tr(\bar{Θ}_{mj}²)`. The second term captures the exact non-Gaussian quartic excess relative
to an uncorrelated Gaussian surrogate `CN(0, γ_{mj}^E I_L)`. -/
theorem integral_channelNormSq_mul_euChannelEst (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    let c := lmmseScale τ ρu δmj
    let s := Real.sqrt (τ * ρu)
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        channelNormSq (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2) ^
          2
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      (L : ℝ) * ((L : ℝ) + 1) * γmjE ^ 2 +
        (c * s) ^ 4 * ((L : ℝ) * ((L : ℝ) + 1) *
          (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
  intro δmj γmjE c s
  let μ_g := euChannelProductLaw L N βmjE Ωm Ψj
  let μ_w := properComplexGaussianMeasure (0 : Fin L → ℂ) 1
  let ν := μ_g.prod μ_w
  let f_g2 := fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
    (c * s) ^ 4 * channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ^ 2
  let f_gw := fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
    (c * s) ^ 2 * c ^ 2 * (2 * ‖star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2‖ ^ 2 +
      2 * (channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) * channelNormSq q.2))
  let f_w2 := fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
    c ^ 4 * channelNormSq q.2 ^ 2
  let f_rem := fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
    (c * s) ^ 2 * c ^ 2 *
        (2 * ((star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2) *
          (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2)).re) +
      4 * ((c * s) ^ 3 * c *
          (channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) *
            (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) +
        (c * s) * c ^ 3 *
          (channelNormSq q.2 *
            (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re))
  have hdec : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq
        (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2) ^ 2) =
      fun q ↦ (f_g2 q + f_gw q + f_w2 q) + f_rem q := by
    funext q
    let g := euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2
    let w := q.2
    let b := star g ⬝ᵥ w
    have hnorm : channelNormSq (channelEstimate τ ρu δmj g w) =
        (c * s) ^ 2 * channelNormSq g + c ^ 2 * channelNormSq w + 2 * (c * s) * c * b.re := by
      simp only [channelNormSq_def, channelEstimate_apply, dotProduct, Pi.star_apply,
        Complex.re_sum, Finset.mul_sum, b]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl : (lmmseScale τ ρu δmj : ℂ) * (((Real.sqrt (τ * ρu) : ℝ) : ℂ) * g l + w l) =
          (((c * s : ℝ) : ℂ) * g l + (c : ℂ) * w l) := by
        simp only [c, s]; push_cast; ring
      rw [hl]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.im_ofReal_mul, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hb1 : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hb2 : (b * b).re = b.re ^ 2 - b.im ^ 2 := by simp [Complex.mul_re, sq]
    dsimp only [f_g2, f_gw, f_w2, f_rem]; change _ = _; rw [hnorm, hb1, hb2]; ring
  have hint_g2 : Integrable f_g2 ν :=
    ((integrable_channelNormSq_sq_euAggregatedChannel L N hβ hΩ hΨ Θ).comp_fst _).const_mul _
  have hint_dot : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ‖star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2‖ ^ 2) ν :=
    integrable_dotProduct_euChannel_normSq L N βmjE Θ Ωm Ψj
  have hint_prod : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) * channelNormSq q.2) ν :=
    (integrable_channelNormSq_euAggregatedChannel L N βmjE Θ Ωm Ψj).mul_prod
      (integrable_channelNormSq_properComplexGaussian L 1)
  have hint_gw : Integrable f_gw ν :=
    ((hint_dot.const_mul 2).add (hint_prod.const_mul 2)).const_mul _
  have hint_w2 : Integrable f_w2 ν :=
    ((integrable_channelNormSq_sq_one L).comp_snd μ_g).const_mul _
  obtain ⟨hng_int, h2c_int, hnw_int, hng_zero, h2c_zero, hnw_zero⟩ :=
    integral_euChannel_dot_noise_zero L N βmjE Θ Ωm Ψj
  have h2c_re_int : Integrable (fun q :
      ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2 *
        star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) ν := by
    simpa using Complex.reCLM.integrable_comp h2c_int
  have hint_rem : Integrable f_rem ν :=
    ((h2c_re_int.const_mul 2).const_mul _).add
      (((hng_int.const_mul _).add (hnw_int.const_mul _)).const_mul 4)
  have hrem_zero : ∫ q, f_rem q ∂ν = 0 := by
    have hr1 := (h2c_re_int.const_mul 2).const_mul ((c * s) ^ 2 * c ^ 2)
    have hr2a := hng_int.const_mul ((c * s) ^ 3 * c)
    have hr2b := hnw_int.const_mul ((c * s) * c ^ 3)
    have hr2 : Integrable (fun q :
        ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
        4 * ((c * s) ^ 3 * c *
            (channelNormSq (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) *
              (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re) +
          (c * s) * c ^ 3 *
            (channelNormSq q.2 *
              (star (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) ⬝ᵥ q.2).re))) ν :=
      (hr2a.add hr2b).const_mul 4
    dsimp only [f_rem]
    rw [integral_add_two hr1 hr2,
      integral_const_mul, integral_const_mul, ← RCLike.re_eq_complex_re, integral_re h2c_int,
      RCLike.re_eq_complex_re, h2c_zero, Complex.zero_re, mul_zero, mul_zero,
      integral_const_mul, integral_add_two hr2a hr2b,
      integral_const_mul, integral_const_mul, hng_zero, hnw_zero, mul_zero, mul_zero,
      add_zero, mul_zero, add_zero]
  have hg2_val : ∫ q, f_g2 q ∂ν =
      (c * s) ^ 4 * ((L : ℝ) * ((L : ℝ) + 1) *
        (δmj ^ 2 + (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re)) := by
    dsimp only [f_g2, ν]
    rw [integral_const_mul, integral_fst_prob μ_w
      (fun r : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) ↦
        channelNormSq (euAggregatedChannel Θ r.1 r.2.1 r.2.2) ^ 2),
      integral_channelNormSq_sq_euAggregatedChannel L N hβ hΩ hΨ Θ]
  have hgw_val : ∫ q, f_gw q ∂ν =
      (c * s) ^ 2 * c ^ 2 * (2 * ((L : ℝ) * δmj) + 2 * ((L : ℝ) * δmj * (L : ℝ))) := by
    dsimp only [f_gw, ν]
    rw [integral_const_mul, integral_add (hint_dot.const_mul 2) (hint_prod.const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_dotProduct_euChannel_normSq L N hβ hΩ hΨ Θ,
      integral_prod_mul (μ := μ_g) (ν := μ_w)
        (fun r ↦ channelNormSq (euAggregatedChannel Θ r.1 r.2.1 r.2.2))
        (fun w : Fin L → ℂ ↦ channelNormSq w),
      integral_channelNormSq_euAggregatedChannel L N hβ hΩ hΨ Θ,
      integral_channelNormSq_properComplexGaussian L Matrix.PosDef.one.posSemidef,
      Matrix.trace_one, Fintype.card_fin]
    norm_cast
  have hw2_val : ∫ q, f_w2 q ∂ν = c ^ 4 * ((L : ℝ) * ((L : ℝ) + 1) * 1 ^ 2) := by
    dsimp only [f_w2, ν]
    rw [integral_const_mul, integral_snd_prob μ_g (fun w : Fin L → ℂ ↦ channelNormSq w ^ 2),
      integral_channelNormSq_sq_one L]
  rw [hdec, integral_add_four_left hint_g2 hint_gw hint_w2 hint_rem,
    hrem_zero, add_zero, hg2_val, hgw_val, hw2_val]
  exact lmmse_fourth_order_identity hτ hρ (effectiveEuGain_nonneg hβ hΩ hΨ Θ) (L : ℝ)
    (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re

/-- **Squared Inner-Product Moment of the EU LMMSE Channel Estimate**: under
`euChannelProductLaw L N βmjE Ωm Ψj × CN(0, I_L)`, the squared Hermitian inner product norm
`‖star \hat{g}_{mj}^E ⬝ᵥ \hat{g}_{mj}^E‖ ^ 2` equals the exact fourth-order norm moment. -/
theorem integral_normSq_dotProduct_euChannelEst (L N : ℕ) {τ ρu βmjE : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρu) (hβ : 0 ≤ βmjE)
    {Ωm Ψj : Matrix (Fin N) (Fin N) ℂ} (hΩ : Ωm.PosSemidef) (hΨ : Ψj.PosSemidef)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    let δmj := effectiveEuGain βmjE Θ Ωm Ψj
    let γmjE := estVariance τ ρu δmj
    let c := lmmseScale τ ρu δmj
    let s := Real.sqrt (τ * ρu)
    ∫ q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ),
        ‖star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2) ⬝ᵥ
          channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2‖ ^ 2
        ∂(euChannelProductLaw L N βmjE Ωm Ψj).prod
          (properComplexGaussianMeasure (0 : Fin L → ℂ) 1) =
      (L : ℝ) * ((L : ℝ) + 1) * γmjE ^ 2 +
        (c * s) ^ 4 * ((L : ℝ) * ((L : ℝ) + 1) *
          (effectiveCascadedCov Θ Ωm Ψj * effectiveCascadedCov Θ Ωm Ψj).trace.re) := by
  intro δmj γmjE c s
  have hpt : (fun q : ((Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ)) × (Fin L → ℂ) ↦
      ‖star (channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2) ⬝ᵥ
        channelEstimate τ ρu δmj (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2‖ ^ 2) =
      fun q ↦ channelNormSq (channelEstimate τ ρu δmj
        (euAggregatedChannel Θ q.1.1 q.1.2.1 q.1.2.2) q.2) ^ 2 := by
    funext q
    rw [← ofReal_channelNormSq_eq_dotProduct, Complex.norm_real,
      Real.norm_of_nonneg (channelNormSq_nonneg _)]
  rw [hpt]
  exact integral_channelNormSq_mul_euChannelEst L N hτ hρ hβ hΩ hΨ Θ

end Papers.arxiv_2402_00646

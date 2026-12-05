module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v1),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09943.Basic
public import Papers.arxiv_2410_09943.MartingaleAveraging

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries

/-!
# Strong Consistency Theorems for Nlar Learning Rate Estimators

Almost-sure convergence proofs for the three Nlar learning-rate estimators introduced in Section 3
and Appendix B of Ramin Okhrati's *Dynamic Estimation of Learning Rates Using a Non-Linear
Autoregressive Model* (`arXiv:2410.09943v1`):

* `Papers.arxiv_2410_09943.th_main` & `Papers.arxiv_2410_09943.th_main_scalar`:
  Theorem 4 (`\label{th:main}`, proof in `\label{proof:th-main}`), establishing
  `nlarBasicEstimator k' k σ F θ t d ω → γ d` almost surely.
* `Papers.arxiv_2410_09943.th_momentum` & `Papers.arxiv_2410_09943.th_momentum_scalar`:
  Theorem 5 (`\label{th:momentum}`, proof in `\label{proof:th-momentum}`), establishing
  `nlarMomentumEstimator k ζ₀ σ F θ t d ω → γ d` almost surely under dynamic momentum
  `\eqref{eq:mu_update_rule}`, `\eqref{eq:vels}`, and `\eqref{eq:cbd}`.
* `Papers.arxiv_2410_09943.prop_nlarsm` & `Papers.arxiv_2410_09943.prop_nlarsm_scalar`:
  Proposition 7 (`\label{prop:Nlarsm}`, proof in `\label{proof:prop-Nlarsm}`), establishing
  `nlarSimpleMomentumEstimator k ζ₀ F θ t d ω → γ d` almost surely under bounded gradients and
  `\eqref{eq:cbd2}`.

## Main declarations

* `Papers.arxiv_2410_09943.th_main`
* `Papers.arxiv_2410_09943.th_main_scalar`
* `Papers.arxiv_2410_09943.th_momentum`
* `Papers.arxiv_2410_09943.th_momentum_scalar`
* `Papers.arxiv_2410_09943.prop_nlarsm`
* `Papers.arxiv_2410_09943.prop_nlarsm_scalar`

## Source correspondence

* `sections/nlar_aglorithms.tex` & `sections/appendix.tex`:
  - Theorem 4 -> `th_main`, `th_main_scalar`.
  - Theorem 5 -> `th_momentum`,
    `th_momentum_scalar`.
  - Proposition 7 -> `prop_nlarsm`,
    `prop_nlarsm_scalar`.

## Formalization Notes

1. `th_main` and `th_momentum` make explicit the non-vanishing gradient-mapping condition
   `partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0` (`f x ≠ 0` for `x ≠ 0` in scalar form); see
   `README.md#formalization-notes` item 2(a).
2. `th_momentum` and `prop_nlarsm` omit Assumption 1(a), using the momentum update rules
   `HasNlarMomentumUpdate` and `HasNlarSimpleMomentumUpdate`; see `README.md#formalization-notes`
   item 1.
3. `prop_nlarsm` uses non-strict `B' ≤ |F t ω d|` rather than strict `B' < |F t ω d|`, strictly
   generalizing the text so it applies to `lowerClip B' ∘ globalClip b` at `|x| = B'`; see
   `README.md#formalization-notes` item 3.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Shared Surrogates and Denominator Growth Bounds -/

section SharedHelpers

private lemma summable_one_div_succ_sq :
    Summable (fun s : ℕ ↦ (1 : ℝ) / ((s : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.congr fun s ↦ ?_
  push_cast
  ring

private lemma stronglyMeasurable_stepDiff {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {θ : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hθ : StronglyAdapted ℱ (fun t ω ↦ θ t ω d)) (s : ℕ) :
    StronglyMeasurable[ℱ (s + 1)] (stepDiff θ s d) := by
  rw [show stepDiff θ s d = fun ω ↦ θ (s + 1) ω d - θ s ω d from
    funext fun _ ↦ stepDiff_apply ..]
  exact (hθ (s + 1)).sub ((hθ s).mono (ℱ.mono (Nat.le_succ s)))

private noncomputable def velSurrogate {Ω 𝒟 : Type*} (v₀ : Ω → ℝ)
    (ρ F : ℕ → Ω → 𝒟 → ℝ) (γ : ℝ) (d : 𝒟) : ℕ → Ω → ℝ
  | 0 => v₀
  | t + 1 => fun ω ↦ ρ t ω d * velSurrogate v₀ ρ F γ d t ω - γ * F t ω d

private lemma stronglyAdapted_velSurrogate {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {v₀ : Ω → ℝ} {ρ F : ℕ → Ω → 𝒟 → ℝ} {γ : ℝ} {d : 𝒟}
    (hv₀ : StronglyMeasurable[ℱ 0] v₀)
    (hρ : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hF : StronglyAdapted ℱ (fun t ω ↦ F t ω d)) :
    StronglyAdapted ℱ (velSurrogate v₀ ρ F γ d) := by
  intro t
  induction t with
  | zero => exact hv₀
  | succ s ih =>
    have hρs : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ ρ s ω d) :=
      (hρ s).mono (ℱ.mono (Nat.le_succ s))
    have hvs : StronglyMeasurable[ℱ (s + 1)] (velSurrogate v₀ ρ F γ d s) :=
      ih.mono (ℱ.mono (Nat.le_succ s))
    have hFs : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ γ * F s ω d) :=
      ((hF s).mono (ℱ.mono (Nat.le_succ s))).const_mul γ
    exact (hρs.mul hvs).sub hFs

private lemma ae_eq_velSurrogate {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {v ρ F : ℕ → Ω → 𝒟 → ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hv_rec : HasNlarVelocityRecurrence μ v ρ F γ d) (t : ℕ) :
    (fun ω ↦ v t ω d) =ᵐ[μ] velSurrogate (fun ω ↦ v 0 ω d) ρ F (γ d) d t := by
  induction t with
  | zero => exact EventuallyEq.rfl
  | succ s ih =>
    filter_upwards [(hasNlarVelocityRecurrence_iff ..).mp hv_rec s, ih] with ω hrec hprev
    dsimp only [velSurrogate]
    rw [hrec, hprev]

private lemma ae_tendsto_sum_inv_noiseMag_mul_F_mul_noise_zero
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ F c b σ ε : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hnoise_scale : HasNoiseScaleSummable μ ℱ c b F d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ, σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d))
    (hF_nz : ∀ t, ∀ᵐ ω ∂μ, partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0)
    (hε_ae_adp : ∀ s, ∃ η : Ω → ℝ,
      StronglyMeasurable[ℱ (s + 1)] η ∧ (fun ω ↦ ε (s + 1) ω d) =ᵐ[μ] η) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ * F s ω d * ε (s + 1) ω d)
      atTop (𝓝 0) := by
  rw [isNlarNoise_iff] at hε_noise
  rw [hasNoiseScaleSummable_iff] at hnoise_scale
  rcases hε_noise with ⟨hε_meas, hε_L2, hε_int0, hε_var, hε_indep⟩
  rcases hnoise_scale with ⟨hc_adp, _, hc_pos, hFb_le, hcb_sum⟩
  let σ' : ℕ → Ω → ℝ := fun t ω ↦ noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d)
  have hσ'_adp : StronglyAdapted ℱ σ' := fun t ↦
    stronglyMeasurable_noiseMag (hc_adp t)
      (stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s) hL_meas hL_diff t)
      (hF_adp t)
  have hσ_ae : ∀ t, ∀ᵐ ω ∂μ, σ t ω d = σ' t ω := hσ_eq
  let Z : ℕ → Ω → ℝ := fun s ω ↦ (σ' s ω)⁻¹ * F s ω d
  have hZ_adp : StronglyAdapted ℱ Z := fun s ↦ by
    have hinv : StronglyMeasurable[ℱ s] (fun ω ↦ (σ' s ω)⁻¹) :=
      (hσ'_adp s).measurable.inv.stronglyMeasurable
    exact hinv.mul (hF_adp s)
  have hZ_sum : ∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦ (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2) := by
    filter_upwards [ae_all_iff.mpr hc_pos, ae_all_iff.mpr hFb_le,
      ae_all_iff.mpr hF_nz, hcb_sum] with ω hω_c hω_Fb hω_nz hω_sum
    have hsum_bd : Summable (fun s : ℕ ↦
        (1 : ℝ) / ((s : ℝ) + 1) ^ 2 +
          ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d / ((s : ℝ) + 1)) ^ 2) :=
      summable_one_div_succ_sq.add hω_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun s ↦ ?_) hsum_bd
    have hsq_le : (Z (s + 1) ω) ^ 2 ≤ 1 + ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d) ^ 2 :=
      sq_inv_noiseMag_mul_le (hω_c (s + 1)) (hω_Fb (s + 1)) (hω_nz (s + 1))
    calc (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2
        ≤ (1 + ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d) ^ 2) / ((s : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_right hsq_le (sq_nonneg _)
      _ = 1 / ((s : ℝ) + 1) ^ 2 +
            ((c (s + 1) ω d)⁻¹ * b (s + 1) ω d / ((s : ℝ) + 1)) ^ 2 := by
          field_simp
  have hlim_Z := ae_tendsto_inv_mul_sum_adapted_mul_noise_zero
    (ε := fun s ω ↦ ε s ω d)
    hZ_adp hε_meas hε_ae_adp hε_int0 hε_L2 hε_var hε_indep hZ_sum
  filter_upwards [hlim_Z, ae_all_iff.mpr hσ_ae] with ω hω_lim hω_σ
  refine hω_lim.congr fun t ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Z, hω_σ s]

private lemma ae_liminf_inv_noiseMag_mul_F_sq_pos
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {L : (𝒟 → ℝ) → ℝ} {θ F c σ : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hc_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < c t ω d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ, σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d))
    (hF_nz : ∀ t, ∀ᵐ ω ∂μ, partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ c₀ > 0, ∀ᶠ t : ℕ in atTop,
      c₀ ≤ (∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) / (t : ℝ) := by
  rw [isEventuallyNonzeroGrad_iff] at hgrad_nz
  filter_upwards [hgrad_nz, ae_all_iff.mpr hc_pos, ae_all_iff.mpr hσ_eq,
    ae_all_iff.mpr hF_nz] with ω hω_grad hω_c hω_σ hω_nz
  rw [eventually_atTop] at hω_grad
  obtain ⟨T₀, hT₀⟩ := hω_grad
  refine ⟨1 / 2, by norm_num, eventually_atTop.mpr ⟨2 * T₀ + 1, fun t ht ↦ ?_⟩⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := by omega
    exact_mod_cast this
  have hsub : Finset.Ico T₀ (t + 1) ⊆ Finset.range (t + 1) := by
    intro s hs
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
  have hterm : ∀ s ∈ Finset.Ico T₀ (t + 1),
      (1 : ℝ) ≤ ((σ s ω d)⁻¹ * F s ω d) ^ 2 := fun s hs ↦ by
    have hsT : T₀ ≤ s := (Finset.mem_Ico.mp hs).1
    have hg : partialDeriv L d (θ s ω) ≠ 0 := hT₀ s hsT
    have hf : F s ω d ≠ 0 := hω_nz s hg
    rw [hω_σ s]
    exact one_le_sq_inv_noiseMag_mul (hω_c s) hg hf
  have hsum_ge : ((t + 1 - T₀ : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 := by
    calc ((t + 1 - T₀ : ℕ) : ℝ)
        = ∑ _s ∈ Finset.Ico T₀ (t + 1), (1 : ℝ) := by simp
      _ ≤ ∑ s ∈ Finset.Ico T₀ (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hle_half : (t : ℝ) / 2 ≤ ((t + 1 - T₀ : ℕ) : ℝ) := by
    have hnat : T₀ ≤ t + 1 := by omega
    rw [Nat.cast_sub hnat]
    have hT0t : (T₀ : ℝ) ≤ (t : ℝ) / 2 := by
      have : 2 * T₀ ≤ t := by omega
      have hcast : (2 : ℝ) * (T₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
      linarith
    push_cast
    linarith
  rw [le_div_iff₀ ht_pos]
  linarith [hle_half.trans hsum_ge]

end SharedHelpers

/-! ### Theorem 4: Strong Consistency of the Basic Nlar Estimator -/

section Theorem4

/-- Under `HasNlarBasicUpdate`, `IsNlarNoise`, `IsEventuallyNonzeroGrad`, `HasNoiseScaleSummable`,
`HasEstimatorRegularity`, `σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d)` a.s.,
and the non-vanishing mapped-gradient condition `partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0`, the
basic learning-rate estimator `nlarBasicEstimator k' k σ F θ t d ω` converges almost surely to
`γ d` as `t → ∞`. -/
theorem th_main
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ F c b σ k' k ε : ℕ → Ω → 𝒟 → ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hbasic : HasNlarBasicUpdate μ θ F σ ε γ d)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hnoise_scale : HasNoiseScaleSummable μ ℱ c b F d)
    (hest_reg : HasEstimatorRegularity μ ℱ k' k σ F d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ, σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d))
    (hF_nz : ∀ t, ∀ᵐ ω ∂μ, partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ nlarBasicEstimator k' k σ F θ t d ω) atTop (𝓝 (γ d)) := by
  have hc_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < c t ω d :=
    ((hasNoiseScaleSummable_iff ..).mp hnoise_scale).2.2.1
  have hc_adp : StronglyAdapted ℱ (fun t ω ↦ c t ω d) :=
    ((hasNoiseScaleSummable_iff ..).mp hnoise_scale).1
  have hσ_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ t ω d := fun t ↦ by
    filter_upwards [hσ_eq t, hc_pos t, hF_nz t] with ω hω_σ hω_c hω_nz
    rw [hω_σ]
    exact noiseMag_pos hω_c hω_nz
  let σ' : ℕ → Ω → ℝ := fun t ω ↦ noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d)
  have hσ'_adp : StronglyAdapted ℱ σ' := fun t ↦
    stronglyMeasurable_noiseMag (hc_adp t)
      (stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s) hL_meas hL_diff t)
      (hF_adp t)
  have hupd_ae : ∀ s, ∀ᵐ ω ∂μ,
      stepDiff θ s d ω = 0 * 0 - γ d * F s ω d + σ s ω d * ε (s + 1) ω d := fun s ↦ by
    filter_upwards [(hasNlarBasicUpdate_iff ..).mp hbasic s] with ω hω
    simpa [zero_mul, zero_sub] using hω
  have hε_ae_adp : ∀ s, ∃ η : Ω → ℝ,
      StronglyMeasurable[ℱ (s + 1)] η ∧ (fun ω ↦ ε (s + 1) ω d) =ᵐ[μ] η := fun s ↦ by
    let η : Ω → ℝ := fun ω ↦ (σ' s ω)⁻¹ * (stepDiff θ s d ω + γ d * F s ω d)
    have hη_meas : StronglyMeasurable[ℱ (s + 1)] η := by
      have hinv : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (σ' s ω)⁻¹) :=
        ((hσ'_adp s).mono (ℱ.mono (Nat.le_succ s))).measurable.inv.stronglyMeasurable
      have hstep : StronglyMeasurable[ℱ (s + 1)] (stepDiff θ s d) :=
        stronglyMeasurable_stepDiff (hθ_adp d) s
      have hF : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ γ d * F s ω d) :=
        ((hF_adp s).mono (ℱ.mono (Nat.le_succ s))).const_mul (γ d)
      exact hinv.mul (hstep.add hF)
    have hη_ae : (fun ω ↦ ε (s + 1) ω d) =ᵐ[μ] η := by
      filter_upwards [(hasNlarBasicUpdate_iff ..).mp hbasic s,
        hσ_eq s, hσ_pos s] with ω hω hω_σ hω_pos
      have hω_pos' : σ' s ω ≠ 0 := by
        dsimp only [σ']
        rw [← hω_σ]
        exact hω_pos.ne'
      dsimp only [η, σ']
      rw [hω, ← hω_σ]
      field_simp [hω_pos']
      ring
    exact ⟨η, hη_meas, hη_ae⟩
  have hW_lim := ae_tendsto_sum_inv_noiseMag_mul_F_mul_noise_zero
    hL_meas hL_diff hθ_adp hF_adp hε_noise hnoise_scale hσ_eq hF_nz hε_ae_adp
  have hD_liminf := ae_liminf_inv_noiseMag_mul_F_sq_pos hgrad_nz hc_pos hσ_eq hF_nz
  rcases (hasEstimatorRegularity_iff ..).mp hest_reg with ⟨_, _, _, hk'_lim, hk_lim⟩
  filter_upwards [ae_all_iff.mpr hσ_pos, ae_all_iff.mpr hupd_ae, hW_lim, hD_liminf, hk'_lim,
    hk_lim] with ω hω_pos hω_upd hω_W hω_D hω_k' hω_k
  have hB : Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ * F s ω d * ε (s + 1) ω d) / (t : ℝ))
      atTop (𝓝 0) := by
    refine hω_W.congr fun t ↦ ?_
    rw [inv_mul_eq_div]
  have hC : Tendsto (fun t : ℕ ↦ (0 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by simp
  have hratio := tendsto_ratio_of_cesaro_limits (γ := γ d) hω_k' hB hC hω_k
    (fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hω_D
  refine hratio.congr fun t ↦ ?_
  rw [nlarBasicEstimator_eq_decomp k' k σ F (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ε θ γ t d ω
    (fun s _ ↦ (hω_pos s).ne') (fun s _ ↦ hω_upd s)]
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Scalar-function specialization of `th_main`, where `F t ω d = f (partialDeriv L d (θ t ω))` for
a measurable map `f : ℝ → ℝ` satisfying `f x ≠ 0` whenever `x ≠ 0`. -/
theorem th_main_scalar
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ} {f : ℝ → ℝ}
    {θ c b σ k' k ε : ℕ → Ω → 𝒟 → ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hf_meas : Measurable f)
    (hf_nz : ∀ x : ℝ, x ≠ 0 → f x ≠ 0)
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hbasic : HasNlarBasicUpdate μ θ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) σ ε γ d)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hnoise_scale :
      HasNoiseScaleSummable μ ℱ c b (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) d)
    (hest_reg : HasEstimatorRegularity μ ℱ k' k σ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ,
      σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (f (partialDeriv L d (θ t ω)))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ nlarBasicEstimator k' k σ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) θ t d ω)
      atTop (𝓝 (γ d)) := by
  have hF_adp : StronglyAdapted ℱ (fun t ω ↦ f (partialDeriv L d (θ t ω))) := fun t ↦
    (hf_meas.comp (stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s)
      hL_meas hL_diff t).measurable).stronglyMeasurable
  exact th_main hL_meas hL_diff hθ_adp hF_adp hbasic hε_noise hgrad_nz hnoise_scale hest_reg hσ_eq
    (fun _ ↦ Eventually.of_forall fun ω hω ↦ hf_nz _ hω)

end Theorem4

/-! ### Theorem 5: Strong Consistency of the Momentum Nlar Estimator -/

section Theorem5

private lemma exists_stronglyMeasurable_ae_eq_of_momentumUpdate
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ ρ v F c σ ε : ℕ → Ω → 𝒟 → ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hc_adp : StronglyAdapted ℱ (fun t ω ↦ c t ω d))
    (hρ_adp : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hmom_upd : HasNlarMomentumUpdate μ θ ρ v F σ ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ F γ d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ, σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d))
    (hσ_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ t ω d) :
    ∀ s, ∃ η : Ω → ℝ,
      StronglyMeasurable[ℱ (s + 1)] η ∧ (fun ω ↦ ε (s + 1) ω d) =ᵐ[μ] η := fun s ↦ by
  have hσ'_s : StronglyMeasurable[ℱ s]
      (fun ω ↦ noiseMag (c s ω d) (partialDeriv L d (θ s ω)) (F s ω d)) :=
    stronglyMeasurable_noiseMag (hc_adp s)
      (stronglyMeasurable_partialDeriv_comp (fun j d' ↦ hθ_adp d' j) hL_meas hL_diff s)
      (hF_adp s)
  have hv'_adp := stronglyAdapted_velSurrogate hv₀ hρ_adp hF_adp (γ := γ d)
  have hv'_ae := ae_eq_velSurrogate hv_rec s
  let η : Ω → ℝ := fun ω ↦
    (noiseMag (c s ω d) (partialDeriv L d (θ s ω)) (F s ω d))⁻¹ *
      (stepDiff θ s d ω - ρ s ω d * velSurrogate (fun ω ↦ v 0 ω d) ρ F (γ d) d s ω +
        γ d * F s ω d)
  have hη_meas : StronglyMeasurable[ℱ (s + 1)] η := by
    have hinv : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ (noiseMag (c s ω d) (partialDeriv L d (θ s ω)) (F s ω d))⁻¹) :=
      (hσ'_s.mono (ℱ.mono (Nat.le_succ s))).measurable.inv.stronglyMeasurable
    have hstep : StronglyMeasurable[ℱ (s + 1)] (stepDiff θ s d) :=
      stronglyMeasurable_stepDiff (hθ_adp d) s
    have hrv : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ ρ s ω d * velSurrogate (fun ω ↦ v 0 ω d) ρ F (γ d) d s ω) :=
      ((hρ_adp s).mono (ℱ.mono (Nat.le_succ s))).mul
        ((hv'_adp s).mono (ℱ.mono (Nat.le_succ s)))
    have hF : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ γ d * F s ω d) :=
      ((hF_adp s).mono (ℱ.mono (Nat.le_succ s))).const_mul (γ d)
    exact hinv.mul ((hstep.sub hrv).add hF)
  refine ⟨η, hη_meas, ?_⟩
  filter_upwards [(hasNlarMomentumUpdate_iff ..).mp hmom_upd s,
    hσ_eq s, hσ_pos s, hv'_ae] with ω hω hω_σ hω_pos hω_v
  have hne : noiseMag (c s ω d) (partialDeriv L d (θ s ω)) (F s ω d) ≠ 0 := by
    rw [← hω_σ]; exact hω_pos.ne'
  dsimp only [η]
  rw [hω, ← hω_σ, hω_v]
  field_simp [hω_pos.ne']
  ring

private lemma ae_tendsto_momentum_sum_zero
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {σ ρ v F b : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hσ_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ t ω d)
    (hFb_le : ∀ t, ∀ᵐ ω ∂μ, |F t ω d| ≤ |b t ω d|)
    (hmom_decay : HasMomentumDecay μ σ ρ v b d) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ ^ 2 * ρ s ω d * v s ω d * F s ω d) / (t : ℝ))
      atTop (𝓝 0) := by
  rw [hasMomentumDecay_iff] at hmom_decay
  filter_upwards [ae_all_iff.mpr hσ_pos, ae_all_iff.mpr hFb_le, hmom_decay]
    with ω hω_pos hω_Fb hω_cbd
  have hsum_abs : Summable (fun s : ℕ ↦
      |(σ (s + 1) ω d)⁻¹ ^ 2 * ρ (s + 1) ω d * v (s + 1) ω d * F (s + 1) ω d| /
        ((s : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))
      (fun s ↦ ?_) hω_cbd
    have habs : |(σ (s + 1) ω d)⁻¹ ^ 2 * ρ (s + 1) ω d * v (s + 1) ω d * F (s + 1) ω d| ≤
        (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ (s + 1) ω d| * |v (s + 1) ω d| * |b (s + 1) ω d| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_inv, abs_of_pos (hω_pos (s + 1))]
      have hnn : 0 ≤ (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ (s + 1) ω d| * |v (s + 1) ω d| := by positivity
      exact mul_le_mul_of_nonneg_left (hω_Fb (s + 1)) hnn
    exact div_le_div_of_nonneg_right habs (by positivity)
  have hlim := tendsto_inv_mul_sum_range_succ_zero_of_summable_div
    (x := fun s ↦ (σ s ω d)⁻¹ ^ 2 * ρ s ω d * v s ω d * F s ω d) hsum_abs
  exact hlim.congr fun t ↦ inv_mul_eq_div _ _

/-- Under `IsNlarNoise`, `IsEventuallyNonzeroGrad`, `HasNoiseScaleSummable`,
`HasNlarMomentumUpdate`, `HasNlarVelocityRecurrence`, `HasMomentumDecay`, constant `0 < k`, and
`partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0`, `nlarMomentumEstimator k ζ₀ σ F θ t d ω` has strictly
positive denominator at every step and converges almost surely to `γ d` as `t → ∞`. -/
theorem th_momentum
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ ρ v F c b σ ε : ℕ → Ω → 𝒟 → ℝ} {ζ₀ : Ω → 𝒟 → ℝ} {k : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k)
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hρ_adp : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hmom_upd : HasNlarMomentumUpdate μ θ ρ v F σ ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ F γ d)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hnoise_scale : HasNoiseScaleSummable μ ℱ c b F d)
    (hmom_decay : HasMomentumDecay μ σ ρ v b d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ, σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (F t ω d))
    (hF_nz : ∀ t, ∀ᵐ ω ∂μ, partialDeriv L d (θ t ω) ≠ 0 → F t ω d ≠ 0) :
    ∀ᵐ ω ∂μ, (∀ t : ℕ, 0 < k + ∑ s ∈ Finset.range (t + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) ∧
      Tendsto (fun t : ℕ ↦ nlarMomentumEstimator k ζ₀ σ F θ t d ω) atTop (𝓝 (γ d)) := by
  have hc_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < c t ω d :=
    ((hasNoiseScaleSummable_iff ..).mp hnoise_scale).2.2.1
  have hc_adp : StronglyAdapted ℱ (fun t ω ↦ c t ω d) :=
    ((hasNoiseScaleSummable_iff ..).mp hnoise_scale).1
  have hFb_le : ∀ t, ∀ᵐ ω ∂μ, |F t ω d| ≤ |b t ω d| :=
    ((hasNoiseScaleSummable_iff ..).mp hnoise_scale).2.2.2.1
  have hσ_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ t ω d := fun t ↦ by
    filter_upwards [hσ_eq t, hc_pos t, hF_nz t] with ω hω_σ hω_c hω_nz
    rw [hω_σ]
    exact noiseMag_pos hω_c hω_nz
  have hε_ae_adp := exists_stronglyMeasurable_ae_eq_of_momentumUpdate
    hL_meas hL_diff hθ_adp hF_adp hc_adp hρ_adp hv₀ hmom_upd hv_rec hσ_eq hσ_pos
  have hW_lim := ae_tendsto_sum_inv_noiseMag_mul_F_mul_noise_zero
    hL_meas hL_diff hθ_adp hF_adp hε_noise hnoise_scale hσ_eq hF_nz hε_ae_adp
  have hD_liminf := ae_liminf_inv_noiseMag_mul_F_sq_pos hgrad_nz hc_pos hσ_eq hF_nz
  have hC_lim := ae_tendsto_momentum_sum_zero hσ_pos hFb_le hmom_decay
  have hpos_upd : ∀ᵐ ω ∂μ, (∀ s, 0 < σ s ω d) ∧
      ∀ s, stepDiff θ s d ω = ρ s ω d * v s ω d - γ d * F s ω d + σ s ω d * ε (s + 1) ω d :=
    (ae_all_iff.mpr hσ_pos).and (ae_all_iff.mpr ((hasNlarMomentumUpdate_iff ..).mp hmom_upd))
  filter_upwards [hpos_upd, hW_lim, hD_liminf, hC_lim] with ω ⟨hω_pos, hω_upd⟩ hω_W hω_D hC
  refine ⟨fun t ↦ add_pos_of_pos_of_nonneg hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
  have hA : Tendsto (fun t : ℕ ↦ (k * ζ₀ ω d) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hE : Tendsto (fun t : ℕ ↦ k / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB : Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range (t + 1), (σ s ω d)⁻¹ * F s ω d * ε (s + 1) ω d) / (t : ℝ))
      atTop (𝓝 0) :=
    hω_W.congr fun _ ↦ inv_mul_eq_div _ _
  have hratio := tendsto_ratio_of_cesaro_limits (γ := γ d) hA hB hC hE
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hω_D
  exact hratio.congr fun t ↦
    (nlarMomentumEstimator_eq_decomp k ζ₀ σ F ρ v ε θ γ t d ω
      (fun s _ ↦ (hω_pos s).ne') (fun s _ ↦ hω_upd s)).symm

/-- Scalar-function specialization of `th_momentum`, where
`F t ω d = f (partialDeriv L d (θ t ω))` for a measurable map `f : ℝ → ℝ` satisfying `f x ≠ 0`
whenever `x ≠ 0`. -/
theorem th_momentum_scalar
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ} {f : ℝ → ℝ}
    {θ ρ v c b σ ε : ℕ → Ω → 𝒟 → ℝ} {ζ₀ : Ω → 𝒟 → ℝ} {k : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k)
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hf_meas : Measurable f)
    (hf_nz : ∀ x : ℝ, x ≠ 0 → f x ≠ 0)
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hρ_adp : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hmom_upd : HasNlarMomentumUpdate μ θ ρ v (fun t ω d' ↦ f (partialDeriv L d' (θ t ω)))
      σ ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) γ d)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hnoise_scale :
      HasNoiseScaleSummable μ ℱ c b (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) d)
    (hmom_decay : HasMomentumDecay μ σ ρ v b d)
    (hσ_eq : ∀ t, ∀ᵐ ω ∂μ,
      σ t ω d = noiseMag (c t ω d) (partialDeriv L d (θ t ω)) (f (partialDeriv L d (θ t ω)))) :
    ∀ᵐ ω ∂μ, (∀ t : ℕ, 0 < k + ∑ s ∈ Finset.range (t + 1),
        ((σ s ω d)⁻¹ * f (partialDeriv L d (θ s ω))) ^ 2) ∧
      Tendsto
        (fun t : ℕ ↦
          nlarMomentumEstimator k ζ₀ σ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) θ t d ω)
        atTop (𝓝 (γ d)) := by
  have hF_adp : StronglyAdapted ℱ (fun t ω ↦ f (partialDeriv L d (θ t ω))) := fun t ↦
    (hf_meas.comp (stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s)
      hL_meas hL_diff t).measurable).stronglyMeasurable
  exact (th_momentum (F := fun t ω d' ↦ f (partialDeriv L d' (θ t ω)))
    hk hL_meas hL_diff hθ_adp hF_adp hρ_adp hv₀ hmom_upd hv_rec
    hε_noise hgrad_nz hnoise_scale hmom_decay hσ_eq
    (fun _ ↦ Eventually.of_forall fun _ hω ↦ hf_nz _ hω)).mono fun _ h ↦ h

end Theorem5

/-! ### Proposition 7: Strong Consistency of the Simplified Momentum Nlar Estimator -/

section Proposition7

private lemma exists_stronglyMeasurable_ae_eq_of_simpleMomentumUpdate
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ}
    {θ ρ v F σ' ε : ℕ → Ω → 𝒟 → ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hθ_adp : StronglyAdapted ℱ (fun t ω ↦ θ t ω d))
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hσ'_adp : StronglyAdapted ℱ (fun t ω ↦ σ' t ω d))
    (hρ_adp : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hσ'_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ' t ω d)
    (hsimp_upd : HasNlarSimpleMomentumUpdate μ θ ρ v F σ' ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ F γ d) :
    ∀ s, ∃ η : Ω → ℝ,
      StronglyMeasurable[ℱ (s + 1)] η ∧ (fun ω ↦ ε (s + 1) ω d) =ᵐ[μ] η := fun s ↦ by
  have hv'_adp := stronglyAdapted_velSurrogate hv₀ hρ_adp hF_adp (γ := γ d)
  have hv'_ae := ae_eq_velSurrogate hv_rec s
  let η : Ω → ℝ := fun ω ↦
    (σ' s ω d)⁻¹ * (stepDiff θ s d ω - ρ s ω d * velSurrogate (fun ω ↦ v 0 ω d) ρ F (γ d) d s ω +
      γ d * F s ω d)
  have hη_meas : StronglyMeasurable[ℱ (s + 1)] η := by
    have hinv : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ (σ' s ω d)⁻¹) :=
      ((hσ'_adp s).mono (ℱ.mono (Nat.le_succ s))).measurable.inv.stronglyMeasurable
    have hstep : StronglyMeasurable[ℱ (s + 1)] (stepDiff θ s d) :=
      stronglyMeasurable_stepDiff hθ_adp s
    have hrv : StronglyMeasurable[ℱ (s + 1)]
        (fun ω ↦ ρ s ω d * velSurrogate (fun ω ↦ v 0 ω d) ρ F (γ d) d s ω) :=
      ((hρ_adp s).mono (ℱ.mono (Nat.le_succ s))).mul
        ((hv'_adp s).mono (ℱ.mono (Nat.le_succ s)))
    have hF : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ γ d * F s ω d) :=
      ((hF_adp s).mono (ℱ.mono (Nat.le_succ s))).const_mul (γ d)
    exact hinv.mul ((hstep.sub hrv).add hF)
  refine ⟨η, hη_meas, ?_⟩
  filter_upwards [(hasNlarSimpleMomentumUpdate_iff ..).mp hsimp_upd s,
    hσ'_pos s, hv'_ae] with ω hω hω_pos hω_v
  dsimp only [η]
  rw [hω, hω_v]
  field_simp [hω_pos.ne']
  ring

private lemma ae_tendsto_simple_noise_sum_zero
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {F σ' ε : ℕ → Ω → 𝒟 → ℝ} {B' B : ℝ} {d : 𝒟}
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hσ'_adp : StronglyAdapted ℱ (fun t ω ↦ σ' t ω d))
    (hF_bounds : ∀ t, ∀ᵐ ω ∂μ, B' ≤ |F t ω d| ∧ |F t ω d| ≤ B)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hσ'_L2 : ∀ s, MemLp (fun ω ↦ σ' (s + 1) ω d) 2 μ)
    (hσ'_sum : Summable (fun s : ℕ ↦ (∫ ω, (σ' (s + 1) ω d) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2))
    (hε_ae_adp : ∀ s, ∃ η : Ω → ℝ,
      StronglyMeasurable[ℱ (s + 1)] η ∧ (fun ω ↦ ε (s + 1) ω d) =ᵐ[μ] η) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range (t + 1), σ' s ω d * F s ω d * ε (s + 1) ω d) / (t : ℝ))
      atTop (𝓝 0) := by
  rw [isNlarNoise_iff] at hε_noise
  rcases hε_noise with ⟨hε_meas, hε_L2, hε_int0, hε_var, hε_indep⟩
  let Z : ℕ → Ω → ℝ := fun s ω ↦ σ' s ω d * F s ω d
  have hZ_adp : StronglyAdapted ℱ Z := fun s ↦ (hσ'_adp s).mul (hF_adp s)
  have hσ'_ae_sum :
      ∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦ (σ' (s + 1) ω d) ^ 2 / ((s : ℝ) + 1) ^ 2) := by
    let g : ℕ → Ω → ℝ := fun s ω ↦ (σ' (s + 1) ω d) ^ 2 / ((s : ℝ) + 1) ^ 2
    have hg_int : ∀ s, Integrable (g s) μ := fun s ↦
      ((hσ'_L2 s).integrable_sq).div_const (((s : ℝ) + 1) ^ 2)
    have hg_nn : ∀ s, 0 ≤ᵐ[μ] g s := fun s ↦ ae_of_all _ fun _ ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hg_sum : Summable (fun s ↦ ∫ ω, g s ω ∂μ) := by
      simpa only [g, integral_div] using hσ'_sum
    exact ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hg_sum
  have hZ_sum : ∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦ (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2) := by
    filter_upwards [hσ'_ae_sum, ae_all_iff.mpr hF_bounds] with ω hω_sum hω_Fb
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun s ↦ ?_) (hω_sum.mul_left (B ^ 2))
    have hF_sq : (F (s + 1) ω d) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (F (s + 1) ω d)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω_Fb (s + 1)).2 2
    calc (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2
        = (F (s + 1) ω d) ^ 2 * ((σ' (s + 1) ω d) ^ 2 / ((s : ℝ) + 1) ^ 2) := by
          dsimp only [Z]; ring
      _ ≤ B ^ 2 * ((σ' (s + 1) ω d) ^ 2 / ((s : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hF_sq (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hW_lim := ae_tendsto_inv_mul_sum_adapted_mul_noise_zero
    (ε := fun s ω ↦ ε s ω d)
    hZ_adp hε_meas hε_ae_adp hε_int0 hε_L2 hε_var hε_indep hZ_sum
  filter_upwards [hW_lim] with ω hω_W
  refine hω_W.congr fun t ↦ ?_
  simp only [Z, inv_mul_eq_div]

private lemma ae_tendsto_simple_momentum_sum_zero
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ρ v F : ℕ → Ω → 𝒟 → ℝ} {B' B : ℝ} {d : 𝒟}
    (hF_bounds : ∀ t, ∀ᵐ ω ∂μ, B' ≤ |F t ω d| ∧ |F t ω d| ≤ B)
    (hrv_sum : ∀ᵐ ω ∂μ,
      Summable (fun s : ℕ ↦ |ρ (s + 1) ω d * v (s + 1) ω d| / ((s : ℝ) + 1))) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦
      (∑ s ∈ Finset.range (t + 1), ρ s ω d * v s ω d * F s ω d) / (t : ℝ))
      atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr hF_bounds, hrv_sum] with ω hω_Fb hω_rv
  have hsum_abs : Summable (fun s : ℕ ↦
      |ρ (s + 1) ω d * v (s + 1) ω d * F (s + 1) ω d| / ((s : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))
      (fun s ↦ ?_) (hω_rv.mul_left B)
    calc |ρ (s + 1) ω d * v (s + 1) ω d * F (s + 1) ω d| / ((s : ℝ) + 1)
        = |F (s + 1) ω d| * (|ρ (s + 1) ω d * v (s + 1) ω d| / ((s : ℝ) + 1)) := by
          rw [abs_mul]; ring
      _ ≤ B * (|ρ (s + 1) ω d * v (s + 1) ω d| / ((s : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (hω_Fb (s + 1)).2
            (div_nonneg (abs_nonneg _) (by positivity))
  have hlim := tendsto_inv_mul_sum_range_succ_zero_of_summable_div
    (x := fun s ↦ ρ s ω d * v s ω d * F s ω d) hsum_abs
  exact hlim.congr fun t ↦ inv_mul_eq_div _ _

/-- Under `IsNlarNoise`, uniform two-sided bounds `0 < B' ≤ |F t ω d| ≤ B` a.s., positive
`ℱ`-adapted noise scale `σ'`, `HasNlarSimpleMomentumUpdate`, `HasNlarVelocityRecurrence`,
`HasSimpleMomentumDecay`, and constant `0 < k`, `nlarSimpleMomentumEstimator k ζ₀ F θ t d ω` has
strictly positive denominator at every step and converges almost surely to `γ d` as `t → ∞`. -/
theorem prop_nlarsm
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {θ ρ v F σ' ε : ℕ → Ω → 𝒟 → ℝ} {ζ₀ : Ω → 𝒟 → ℝ} {k B' B : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k)
    (hB' : 0 < B')
    (hθ_adp : StronglyAdapted ℱ (fun t ω ↦ θ t ω d))
    (hF_adp : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hσ'_adp : StronglyAdapted ℱ (fun t ω ↦ σ' t ω d))
    (hρ_adp : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hF_bounds : ∀ t, ∀ᵐ ω ∂μ, B' ≤ |F t ω d| ∧ |F t ω d| ≤ B)
    (hσ'_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ' t ω d)
    (hsimp_upd : HasNlarSimpleMomentumUpdate μ θ ρ v F σ' ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ F γ d)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hsimp_decay : HasSimpleMomentumDecay μ σ' ρ v d) :
    ∀ᵐ ω ∂μ, (∀ t : ℕ, 0 < k + ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2) ∧
      Tendsto (fun t : ℕ ↦ nlarSimpleMomentumEstimator k ζ₀ F θ t d ω) atTop (𝓝 (γ d)) := by
  rcases (hasSimpleMomentumDecay_iff ..).mp hsimp_decay with ⟨hσ'_L2, hσ'_sum, hrv_sum⟩
  have hε_ae_adp := exists_stronglyMeasurable_ae_eq_of_simpleMomentumUpdate
    hθ_adp hF_adp hσ'_adp hρ_adp hv₀ hσ'_pos hsimp_upd hv_rec
  have hB_lim := ae_tendsto_simple_noise_sum_zero
    hF_adp hσ'_adp hF_bounds hε_noise hσ'_L2 hσ'_sum hε_ae_adp
  have hC_lim := ae_tendsto_simple_momentum_sum_zero hF_bounds hrv_sum
  have hupd_ae : ∀ s, ∀ᵐ ω ∂μ,
      stepDiff θ s d ω = ρ s ω d * v s ω d - γ d * F s ω d + σ' s ω d * ε (s + 1) ω d :=
    (hasNlarSimpleMomentumUpdate_iff ..).mp hsimp_upd
  filter_upwards [ae_all_iff.mpr hupd_ae, ae_all_iff.mpr hF_bounds, hB_lim, hC_lim]
    with ω hω_upd hω_Fb hB hC
  refine ⟨fun t ↦ add_pos_of_pos_of_nonneg hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
  have hA : Tendsto (fun t : ℕ ↦ (k * ζ₀ ω d) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hE : Tendsto (fun t : ℕ ↦ k / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hD_liminf : ∃ c₀ > 0, ∀ᶠ t : ℕ in atTop,
      c₀ ≤ (∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2) / (t : ℝ) := by
    refine ⟨B' ^ 2, sq_pos_of_pos hB', eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hterm : ∀ s ∈ Finset.range (t + 1), B' ^ 2 ≤ (F s ω d) ^ 2 := fun s _ ↦ by
      rw [← sq_abs (F s ω d)]
      exact pow_le_pow_left₀ hB'.le (hω_Fb s).1 2
    have hsum_ge : ((t : ℝ) + 1) * B' ^ 2 ≤ ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2 := by
      calc ((t : ℝ) + 1) * B' ^ 2
          = ∑ _s ∈ Finset.range (t + 1), B' ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ s ∈ Finset.range (t + 1), (F s ω d) ^ 2 := Finset.sum_le_sum hterm
    have hmul : B' ^ 2 * (t : ℝ) ≤ ((t : ℝ) + 1) * B' ^ 2 := by nlinarith [sq_nonneg B']
    exact (le_div_iff₀ ht_pos).mpr (hmul.trans hsum_ge)
  have hratio := tendsto_ratio_of_cesaro_limits (γ := γ d) hA hB hC hE
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hD_liminf
  exact hratio.congr fun t ↦
    (nlarSimpleMomentumEstimator_eq_decomp k ζ₀ F ρ v σ' ε θ γ t d ω
      (fun s _ ↦ hω_upd s)).symm

/-- Scalar-function specialization of `prop_nlarsm`, where `F t ω d = f (partialDeriv L d (θ t ω))`
for a measurable map `f : ℝ → ℝ` satisfying uniform two-sided bounds `0 < B' ≤ |f x| ≤ B`. -/
theorem prop_nlarsm_scalar
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ} {f : ℝ → ℝ}
    {θ ρ v σ' ε : ℕ → Ω → 𝒟 → ℝ} {ζ₀ : Ω → 𝒟 → ℝ} {k B' B : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k)
    (hB' : 0 < B')
    (hL_meas : Measurable L)
    (hL_diff : ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d u)) (x d))
    (hf_meas : Measurable f)
    (hf_bounds : ∀ x : ℝ, B' ≤ |f x| ∧ |f x| ≤ B)
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hσ'_adp : StronglyAdapted ℱ (fun t ω ↦ σ' t ω d))
    (hρ_adp : StronglyAdapted ℱ (fun t ω ↦ ρ t ω d))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hσ'_pos : ∀ t, ∀ᵐ ω ∂μ, 0 < σ' t ω d)
    (hsimp_upd : HasNlarSimpleMomentumUpdate μ θ ρ v
      (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) σ' ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) γ d)
    (hε_noise : IsNlarNoise μ ℱ ε d)
    (hsimp_decay : HasSimpleMomentumDecay μ σ' ρ v d) :
    ∀ᵐ ω ∂μ, (∀ t : ℕ, 0 < k + ∑ s ∈ Finset.range (t + 1),
        (f (partialDeriv L d (θ s ω))) ^ 2) ∧
      Tendsto
        (fun t : ℕ ↦
          nlarSimpleMomentumEstimator k ζ₀ (fun t ω d' ↦ f (partialDeriv L d' (θ t ω))) θ t d ω)
        atTop (𝓝 (γ d)) := by
  have hF_adp : StronglyAdapted ℱ (fun t ω ↦ f (partialDeriv L d (θ t ω))) := fun t ↦
    (hf_meas.comp (stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s)
      hL_meas hL_diff t).measurable).stronglyMeasurable
  exact (prop_nlarsm (F := fun t ω d' ↦ f (partialDeriv L d' (θ t ω)))
    hk hB' (hθ_adp d) hF_adp hσ'_adp hρ_adp hv₀
    (fun t ↦ Eventually.of_forall fun ω ↦ hf_bounds (partialDeriv L d (θ t ω)))
    hσ'_pos hsimp_upd hv_rec hε_noise hsimp_decay).mono fun _ h ↦ h

end Proposition7

end Papers.arxiv_2410_09943

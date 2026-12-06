module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_17538.ErrorDecomposition

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Papers.arxiv_2410_17538.TechnicalLemmas
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# SpectralDICE Statistical Error Bounds

Formalizes the semi-empirical and fully empirical SpectralDICE Lagrangians and estimator
(`alg:main`, `eq:alg-spectral_dice_estimator`), Lipschitz sensitivity on Remark 1 domains, and
uniform Hoeffding + `TauCeti` covering-number statistical error bounds
(`thm:complexity_statistical_error`) from `arXiv:2410.17538v1` under standard Lean axioms.

## Main declarations

* `semiEmpiricalSpectralDICELagrangian`, `empiricalSpectralDICELagrangian`,
  `spectralDICEEstimator`: empirical SpectralDICE Lagrangians and minimax estimator (`alg:main`).
* `complexity_statistical_error_finite`, `complexity_statistical_error_finite_fullEmpirical`:
  uniform Hoeffding statistical error bounds over finite parameter grids.
* `complexity_statistical_error_uniform_family`, `complexity_statistical_error_closedBall`,
  `complexity_statistical_error_uniform_family_fullEmpirical`: uniform convergence bounds over both
  the candidate family `F` and continuous Remark 1 closed-ball domains via `TauCeti` covering
  numbers.

## Source correspondence & errata

* `sections/03-algorithm.tex`: Algorithm 1 (`alg:main`),
  Remark 2 (`remark:numerical`).
* `sections/A4-analysis.tex`: Lemma 12 (`thm:complexity_statistical_error`) (Errata 3 & 6: repairs
  `log(1/(2*δ))` to `log(2*K/δ)`, sample range to `2*Cpi/(1-γ)`, and adds uniform convergence
  over `(θQ, ωd)` and `F`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_17538

/-! ### Private Measure and Lipschitz Helpers -/

private lemma jointDensity_isProbDensity_st {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {p : α → ℝ} {q : α → α → ℝ} (hp : IsProbDensity ν p)
    (hq_m : Measurable (Function.uncurry q)) (hq : ∀ x, IsProbDensity ν (q x)) :
    IsProbDensity (ν.prod ν) (fun xy ↦ p xy.1 * q xy.1 xy.2) := by
  have hm : Measurable (fun xy : α × α ↦ p xy.1 * q xy.1 xy.2) :=
    (hp.measurable.comp measurable_fst).mul hq_m
  have hnn : ∀ xy : α × α, 0 ≤ p xy.1 * q xy.1 xy.2 :=
    fun xy ↦ mul_nonneg (hp.nonneg _) ((hq _).nonneg _)
  have hlint : ∫⁻ xy, ENNReal.ofReal (p xy.1 * q xy.1 xy.2) ∂(ν.prod ν) = 1 := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp_rw [fun x ↦ show ∫⁻ y, ENNReal.ofReal (p x * q x y) ∂ν = ENNReal.ofReal (p x) from (by
      simp_rw [ENNReal.ofReal_mul (hp.nonneg x)]
      rw [lintegral_const_mul _ (hq x).measurable.ennreal_ofReal,
        (hq x).lintegral_ofReal_eq_one, mul_one])]
    exact hp.lintegral_ofReal_eq_one
  refine ⟨hm, hnn, ENNReal.ofReal_eq_one.mp <| (ofReal_integral_eq_lintegral_ofReal
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hlint ▸ ENNReal.one_lt_top)⟩ (ae_of_all _ hnn)).trans hlint⟩

private lemma bddAbove_image_st {α β : Type*} (f : α → β → ℝ) (s : Set β) {x : α} {B : ℝ}
    (hb : ∀ y ∈ s, |f x y| ≤ B) : BddAbove (f x '' s) :=
  ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hb y hy)⟩

private lemma bddBelow_sSup_st {α β : Type*} (f : α → β → ℝ) (Θ : Set α) (Ω : Set β)
    (hΩ : Ω.Nonempty) {B : ℝ} (hb : ∀ x ∈ Θ, ∀ y ∈ Ω, |f x y| ≤ B) :
    BddBelow ((fun x ↦ sSup (f x '' Ω)) '' Θ) := by
  refine ⟨-B, by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨y₀, hy₀⟩ := hΩ
    exact le_trans (neg_le_of_abs_le (hb x hx y₀ hy₀))
      (le_csSup (bddAbove_image_st f Ω (hb x hx)) ⟨y₀, hy₀, rfl⟩)⟩

private lemma abs_sub_le_one_div_one_sub_st {r q q' γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : 0 ≤ r ∧ r ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1 / (1 - γ)) (hq' : 0 ≤ q' ∧ q' ≤ 1 / (1 - γ)) :
    |r + γ * q' - q| ≤ 1 / (1 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have htop : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [h1.ne']; ring
  exact abs_le.mpr ⟨by linarith [hr.1, hq.2, mul_nonneg hγ₀ hq'.1],
    by linarith [hr.2, hq.1, mul_le_mul_of_nonneg_left hq'.2 hγ₀, htop]⟩

private lemma avg_fin_abs_le {N : ℕ} (hN : 0 < N) {f : Fin N → ℝ} {C : ℝ}
    (h : ∀ i, |f i| ≤ C) : |(N : ℝ)⁻¹ * ∑ i : Fin N, f i| ≤ C := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, f i|
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |f i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C) := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_card_nsmul Finset.univ _ C fun i _ ↦ h i).trans_eq (by
            rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) (by positivity)
    _ = C := by field_simp [(Nat.cast_pos.mpr hN).ne']

/-! ### Empirical Estimators (`alg:main`) and Statistical Error (`thm:complexity_statistical_error`)
-/

section StatisticalError

variable {S A : Type*} {d : ℕ}

/-- Semi-empirical SpectralDICE Lagrangian with exact initial-state expectation and `N` empirical
transition samples `(s, a, s', a')` (`sections/A4-analysis.tex`, lines 108–127). -/
@[nolint defsWithUnderscore]
noncomputable def semiEmpiricalSpectralDICELagrangian [MeasurableSpace S] [MeasurableSpace A]
    (νS : Measure S) (νA : Measure A) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (φ μPi : S × A → FeatureVec d) (N : ℕ) (D : Fin N → (S × A) × (S × A))
    (θQ ωd : FeatureVec d) : ℝ :=
  (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
    (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ωd⟫_ℝ *
      (r (D i).1 + γ * ⟪φ (D i).2, θQ⟫_ℝ - ⟪φ (D i).1, θQ⟫_ℝ)

lemma semiEmpiricalSpectralDICELagrangian_def [MeasurableSpace S] [MeasurableSpace A]
    (νS : Measure S) (νA : Measure A) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (φ μPi : S × A → FeatureVec d) (N : ℕ) (D : Fin N → (S × A) × (S × A))
    (θQ ωd : FeatureVec d) :
    semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φ μPi N D θQ ωd =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ωd⟫_ℝ *
          (r (D i).1 + γ * ⟪φ (D i).2, θQ⟫_ℝ - ⟪φ (D i).1, θQ⟫_ℝ) := by rfl

/-- Fully empirical SpectralDICE Lagrangian using
`M₀` samples from $\mu_0 \otimes \pi$ and `N` transition samples `(s, a, s', a')`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalSpectralDICELagrangian (r : S × A → ℝ) (γ : ℝ)
    (φ μPi : S × A → FeatureVec d) (M₀ : ℕ) (initSamples : Fin M₀ → S × A) (N : ℕ)
    (D : Fin N → (S × A) × (S × A)) (θQ ωd : FeatureVec d) : ℝ :=
  (1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪φ (initSamples j), θQ⟫_ℝ) +
    (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ωd⟫_ℝ *
      (r (D i).1 + γ * ⟪φ (D i).2, θQ⟫_ℝ - ⟪φ (D i).1, θQ⟫_ℝ)

lemma empiricalSpectralDICELagrangian_def (r : S × A → ℝ) (γ : ℝ)
    (φ μPi : S × A → FeatureVec d) (M₀ : ℕ) (initSamples : Fin M₀ → S × A) (N : ℕ)
    (D : Fin N → (S × A) × (S × A)) (θQ ωd : FeatureVec d) :
    empiricalSpectralDICELagrangian r γ φ μPi M₀ initSamples N D θQ ωd =
      (1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪φ (initSamples j), θQ⟫_ℝ) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ωd⟫_ℝ *
          (r (D i).1 + γ * ⟪φ (D i).2, θQ⟫_ℝ - ⟪φ (D i).1, θQ⟫_ℝ) := by rfl

/-- SpectralDICE policy value estimator. -/
@[nolint defsWithUnderscore]
noncomputable def spectralDICEEstimator (r : S × A → ℝ) (γ : ℝ) (φHat μPiHat : S × A → FeatureVec d)
    (M₀ : ℕ) (initSamples : Fin M₀ → S × A) (N : ℕ) (D : Fin N → (S × A) × (S × A))
    (Θ Ω : Set (FeatureVec d)) : ℝ :=
  diceValueOf (empiricalSpectralDICELagrangian r γ φHat μPiHat M₀ initSamples N D) Θ Ω

lemma spectralDICEEstimator_def (r : S × A → ℝ) (γ : ℝ) (φHat μPiHat : S × A → FeatureVec d)
    (M₀ : ℕ) (initSamples : Fin M₀ → S × A) (N : ℕ) (D : Fin N → (S × A) × (S × A))
    (Θ Ω : Set (FeatureVec d)) :
    spectralDICEEstimator r γ φHat μPiHat M₀ initSamples N D Θ Ω =
      diceValueOf (empiricalSpectralDICELagrangian r γ φHat μPiHat M₀ initSamples N D) Θ Ω := by
  rfl

private lemma abs_semiEmpirical_le [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S}
    {νA : Measure A} [SigmaFinite νA] {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π : S → A → ℝ} {φ μPi : S × A → FeatureVec d} {N : ℕ} (hN : 0 < N)
    (D : Fin N → (S × A) × (S × A)) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) {Cpi : ℝ} (hCpi : 0 ≤ Cpi)
    {θQ ωd : FeatureVec d} (hθ : θQ ∈ dicePrimalDomain φ γ) (hω : ωd ∈ diceDualDomain μPi Cpi) :
    |semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φ μPi N D θQ ωd| ≤ 1 + Cpi / (1 - γ) := by
  rw [mem_dicePrimalDomain_iff] at hθ; rw [mem_diceDualDomain_iff] at hω
  let ν := νS.prod νA; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hi0 := hμ₀.compPolicy hπ
  have ht1 : |(1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂ν| ≤ 1 := by
    rw [abs_mul, abs_of_pos h1γ]
    calc (1 - γ) * |∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂ν|
        ≤ (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * (1 / (1 - γ)) ∂ν := mul_le_mul_of_nonneg_left
            ((abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ abs_nonneg _) (hi0.integrable.mul_const _)
              (ae_of_all _ fun sa ↦ by
                dsimp only; rw [abs_mul, abs_of_nonneg (hi0.nonneg sa)]
                exact mul_le_mul_of_nonneg_left
                  ((abs_of_nonneg (hθ sa).1).trans_le (hθ sa).2) (hi0.nonneg sa)))) h1γ.le
      _ = 1 := by rw [integral_mul_const, hi0.integral_eq_one, one_mul]; field_simp [h1γ.ne']
  have ht2 : |(N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ωd⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θQ⟫_ℝ -
      ⟪φ (D i).1, θQ⟫_ℝ)| ≤ Cpi / (1 - γ) :=
    avg_fin_abs_le hN fun i ↦ by
      rw [abs_mul, abs_of_nonneg (hω (D i).1).1]
      exact (mul_le_mul (hω (D i).1).2 (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 (D i).1)
        (hθ (D i).1) (hθ (D i).2)) (abs_nonneg _) hCpi).trans_eq (by ring)
  rw [semiEmpiricalSpectralDICELagrangian_def]; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma abs_empirical_le [MeasurableSpace S] [MeasurableSpace A] {r : S × A → ℝ} {γ : ℝ}
    {φ μPi : S × A → FeatureVec d} {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    (initSamples : Fin M₀ → S × A) (D : Fin N → (S × A) × (S × A)) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Cpi : ℝ} (hCpi : 0 ≤ Cpi) {θQ ωd : FeatureVec d}
    (hθ : θQ ∈ dicePrimalDomain φ γ) (hω : ωd ∈ diceDualDomain μPi Cpi) :
    |empiricalSpectralDICELagrangian r γ φ μPi M₀ initSamples N D θQ ωd| ≤ 1 + Cpi / (1 - γ) := by
  rw [mem_dicePrimalDomain_iff] at hθ; rw [mem_diceDualDomain_iff] at hω
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have ht1 : |(1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪φ (initSamples j), θQ⟫_ℝ)| ≤ 1 := by
    rw [abs_mul, abs_of_pos h1γ]
    calc (1 - γ) * |(M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪φ (initSamples j), θQ⟫_ℝ|
        ≤ (1 - γ) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left (avg_fin_abs_le hM₀ fun j ↦
            (abs_of_nonneg (hθ (initSamples j)).1).trans_le (hθ (initSamples j)).2) h1γ.le
      _ = 1 := by field_simp [h1γ.ne']
  have ht2 : |(N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ωd⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θQ⟫_ℝ -
      ⟪φ (D i).1, θQ⟫_ℝ)| ≤ Cpi / (1 - γ) :=
    avg_fin_abs_le hN fun i ↦ by
      rw [abs_mul, abs_of_nonneg (hω (D i).1).1]
      exact (mul_le_mul (hω (D i).1).2 (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 (D i).1)
        (hθ (D i).1) (hθ (D i).2)) (abs_nonneg _) hCpi).trans_eq (by ring)
  rw [empiricalSpectralDICELagrangian_def]; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma abs_pop_le [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {φ μPi : S × A → FeatureVec d} {Cpi : ℝ} (hP : IsTransitionDensity νS P)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb) (hφ_m : Measurable φ)
    (hμPi_m : Measurable μPi) (hCpi : 0 ≤ Cpi) {θQ ωd : FeatureVec d}
    (hθ : θQ ∈ dicePrimalDomain φ γ) (hω : ωd ∈ diceDualDomain μPi Cpi) :
    |spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd| ≤ 1 + Cpi / (1 - γ) := by
  rw [← candidateSpectralDICELagrangian_eq_spectralDICELagrangian]
  exact abs_candidateSpectralDICELagrangian_le
    (measurable_uncurry_saTransitionDensity hP.1 hπ.1) (saTransitionDensity_isProbDensity hP hπ)
    hr hμ₀ hγ₀ hγ₁ hπ (isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb) hφ_m hμPi_m hCpi hθ hω

private lemma diceValueOf_cover_diff (L : FeatureVec d → FeatureVec d → ℝ)
    {Θ Ω : Set (FeatureVec d)} {Nθ Nω : Finset (FeatureVec d)} (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty)
    (hNθ_sub : (Nθ : Set (FeatureVec d)) ⊆ Θ) (hNω_sub : (Nω : Set (FeatureVec d)) ⊆ Ω)
    {εθ εω Lθ Lω : ℝ} (hcovΘ : ∀ θ ∈ Θ, ∃ θ₀ ∈ Nθ, ‖θ - θ₀‖ ≤ εθ)
    (hcovΩ : ∀ ω ∈ Ω, ∃ ω₀ ∈ Nω, ‖ω - ω₀‖ ≤ εω)
    (hB_unif : ∃ B, ∀ θ ∈ Θ, ∀ ω ∈ Ω, |L θ ω| ≤ B)
    (hlipθ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ω ∈ Ω, |L θ₁ ω - L θ₂ ω| ≤ Lθ * ‖θ₁ - θ₂‖)
    (hlipω : ∀ θ ∈ Θ, ∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, |L θ ω₁ - L θ ω₂| ≤ Lω * ‖ω₁ - ω₂‖)
    (hLθ : 0 ≤ Lθ) (hLω : 0 ≤ Lω) :
    diceValueOf L Θ Ω - diceValueOf L (Nθ : Set (FeatureVec d)) (Nω : Set (FeatureVec d)) ≤
      Lω * εω ∧
    diceValueOf L (Nθ : Set (FeatureVec d)) (Nω : Set (FeatureVec d)) - diceValueOf L Θ Ω ≤
      Lθ * εθ := by
  obtain ⟨B₀, hB₀⟩ := hB_unif
  have hNθ_ne : Nθ.Nonempty := by
    obtain ⟨θ, hθ⟩ := hΘ; obtain ⟨θ₀, hθ₀, _⟩ := hcovΘ θ hθ; exact ⟨θ₀, hθ₀⟩
  have hNω_ne : Nω.Nonempty := by
    obtain ⟨ω, hω⟩ := hΩ; obtain ⟨ω₀, hω₀, _⟩ := hcovΩ ω hω; exact ⟨ω₀, hω₀⟩
  have hBΩ (θ : FeatureVec d) (hθ : θ ∈ Θ) : BddAbove (L θ '' Ω) :=
    bddAbove_image_st L Ω fun ω hω ↦ hB₀ θ hθ ω hω
  have hBNω (θ : FeatureVec d) (hθ : θ ∈ Θ) : BddAbove (L θ '' (Nω : Set (FeatureVec d))) :=
    bddAbove_image_st L (Nω : Set (FeatureVec d)) fun ω hω ↦ hB₀ θ hθ ω (hNω_sub hω)
  have hLΘ : BddBelow ((fun θ ↦ sSup (L θ '' Ω)) '' Θ) :=
    bddBelow_sSup_st L Θ Ω hΩ hB₀
  have hLNθ : BddBelow ((fun θ ↦ sSup (L θ '' (Nω : Set (FeatureVec d)))) '' (Nθ : Set _)) :=
    bddBelow_sSup_st L (Nθ : Set _) (Nω : Set _) hNω_ne.to_set
      fun θ hθ ω hω ↦ hB₀ θ (hNθ_sub hθ) ω (hNω_sub hω)
  rw [diceValueOf_def, diceValueOf_def]
  constructor
  · obtain ⟨θ₁, hθ₁⟩ := hNθ_ne
    refine sub_le_comm.mpr (le_csInf ⟨_, ⟨θ₁, hθ₁, rfl⟩⟩ ?_)
    rintro _ ⟨θ₀, hθ₀, rfl⟩
    have hsup_le : sSup (L θ₀ '' Ω) ≤ sSup (L θ₀ '' (Nω : Set _)) + Lω * εω := by
      refine csSup_le (hΩ.image (L θ₀)) ?_
      rintro _ ⟨ω, hω, rfl⟩
      obtain ⟨ω₀, hω₀, hd⟩ := hcovΩ ω hω
      have h1 := (le_abs_self _).trans ((hlipω θ₀ (hNθ_sub hθ₀) ω hω ω₀ (hNω_sub hω₀)).trans
        (mul_le_mul_of_nonneg_left hd hLω))
      linarith [le_csSup (hBNω θ₀ (hNθ_sub hθ₀)) ⟨ω₀, hω₀, rfl⟩]
    linarith [csInf_le hLΘ ⟨θ₀, hNθ_sub hθ₀, rfl⟩]
  · obtain ⟨θ₁, hθ₁⟩ := hΘ
    refine sub_le_comm.mpr (le_csInf ⟨_, ⟨θ₁, hθ₁, rfl⟩⟩ ?_)
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨θ₀, hθ₀, hd⟩ := hcovΘ θ hθ
    have hsup_le : sSup (L θ₀ '' (Nω : Set _)) ≤ sSup (L θ '' Ω) + Lθ * εθ := by
      refine csSup_le (by obtain ⟨ω₀, hω₀⟩ := hNω_ne; exact ⟨_, ⟨ω₀, hω₀, rfl⟩⟩) ?_
      rintro _ ⟨ω₀, hω₀, rfl⟩
      have h1 := (le_abs_self _).trans ((hlipθ θ₀ (hNθ_sub hθ₀) θ hθ ω₀ (hNω_sub hω₀)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_rev θ₀ θ ▸ hd) hLθ))
      linarith [le_csSup (hBΩ θ hθ) ⟨ω₀, hNω_sub hω₀, rfl⟩]
    linarith [csInf_le hLNθ ⟨θ₀, hθ₀, rfl⟩]

private lemma lipschitz_theta_semi [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S}
    {νA : Measure A} [SigmaFinite νA] {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π : S → A → ℝ} {φ μPi : S × A → FeatureVec d} {N : ℕ} (hN : 0 < N)
    (D : Fin N → (S × A) × (S × A)) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hφ_m : Measurable φ) {Bφ Cpi : ℝ} (hBφ : ∀ sa, ‖φ sa‖ ≤ Bφ)
    (hCpi : 0 ≤ Cpi) {θ₁ θ₂ ω : FeatureVec d} (hω : ω ∈ diceDualDomain μPi Cpi) :
    |semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φ μPi N D θ₁ ω -
        semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φ μPi N D θ₂ ω| ≤
      ((1 - γ + Cpi * (1 + γ)) * Bφ) * ‖θ₁ - θ₂‖ := by
  rw [mem_diceDualDomain_iff] at hω
  let ν := νS.prod νA; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hi0 := hμ₀.compPolicy hπ
  have hd (sa : S × A) : |⟪φ sa, θ₁⟫_ℝ - ⟪φ sa, θ₂⟫_ℝ| ≤ Bφ * ‖θ₁ - θ₂‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBφ sa) (norm_nonneg _))
  have hm_φ (θ : FeatureVec d) : Measurable (fun sa ↦ ⟪φ sa, θ⟫_ℝ) :=
    continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
  have hb_φ (θ : FeatureVec d) (sa : S × A) : |⟪φ sa, θ⟫_ℝ| ≤ max Bφ 0 * ‖θ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hBφ sa).trans (le_max_left Bφ 0)) (norm_nonneg _))
  have hi_θ (θ : FeatureVec d) := hi0.integrable_mul_of_bdd (hm_φ θ) (hb_φ θ)
  have ht1 : |(1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θ₁⟫_ℝ ∂ν -
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θ₂⟫_ℝ ∂ν| ≤
      (1 - γ) * Bφ * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos h1γ, ← integral_sub (hi_θ θ₁) (hi_θ θ₂)]
    refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hi0.integrable.mul_const (Bφ * ‖θ₁ - θ₂‖)) (ae_of_all _ fun sa ↦ by
          dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (hi0.nonneg sa)]
          exact mul_le_mul_of_nonneg_left (hd sa) (hi0.nonneg sa))).trans_eq
        (by rw [integral_mul_const, hi0.integral_eq_one, one_mul]))) h1γ.le |>.trans_eq (by ring)
  have ht2 : |(N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θ₁⟫_ℝ -
      ⟪φ (D i).1, θ₁⟫_ℝ) - (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ *
      ⟪φ (D i).2, θ₂⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ)| ≤ Cpi * (1 + γ) * Bφ * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine avg_fin_abs_le hN fun i ↦ ?_
    rw [show ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θ₁⟫_ℝ - ⟪φ (D i).1, θ₁⟫_ℝ) -
        ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θ₂⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ) =
        ⟪μPi (D i).1, ω⟫_ℝ * (γ * (⟪φ (D i).2, θ₁⟫_ℝ - ⟪φ (D i).2, θ₂⟫_ℝ) -
        (⟪φ (D i).1, θ₁⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ)) by ring, abs_mul, abs_of_nonneg (hω (D i).1).1]
    have hstep : |γ * (⟪φ (D i).2, θ₁⟫_ℝ - ⟪φ (D i).2, θ₂⟫_ℝ) -
        (⟪φ (D i).1, θ₁⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ)| ≤ (1 + γ) * Bφ * ‖θ₁ - θ₂‖ :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_nonneg hγ₀]
        linarith [mul_le_mul_of_nonneg_left (hd (D i).2) hγ₀, hd (D i).1])
    exact (mul_le_mul (hω (D i).1).2 hstep (abs_nonneg _) hCpi).trans_eq (by ring)
  rw [semiEmpiricalSpectralDICELagrangian_def, semiEmpiricalSpectralDICELagrangian_def,
    add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

private lemma lipschitz_omega_semi [MeasurableSpace S] [MeasurableSpace A] {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ} {φ μPi : S × A → FeatureVec d} {νS : Measure S}
    {νA : Measure A} {N : ℕ} (hN : 0 < N) (D : Fin N → (S × A) × (S × A))
    (hr : IsBoundedReward r) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Bμ : ℝ} (hBμ : ∀ sa, ‖μPi sa‖ ≤ Bμ)
    {θ ω₁ ω₂ : FeatureVec d} (hθ : θ ∈ dicePrimalDomain φ γ) :
    |semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φ μPi N D θ ω₁ -
        semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φ μPi N D θ ω₂| ≤
      (Bμ / (1 - γ)) * ‖ω₁ - ω₂‖ := by
  rw [mem_dicePrimalDomain_iff] at hθ
  rw [semiEmpiricalSpectralDICELagrangian_def, semiEmpiricalSpectralDICELagrangian_def,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  refine avg_fin_abs_le hN fun i ↦ ?_
  rw [← sub_mul, ← inner_sub_right, abs_mul]
  exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hBμ (D i).1) (norm_nonneg _))) (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 (D i).1)
    (hθ (D i).1) (hθ (D i).2)) (abs_nonneg _)
    (mul_nonneg ((norm_nonneg (μPi (D i).1)).trans (hBμ (D i).1)) (norm_nonneg _))).trans_eq
    (by ring)

private lemma lipschitz_theta_emp {r : S × A → ℝ} {γ : ℝ} {φ μPi : S × A → FeatureVec d}
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N) (initSamples : Fin M₀ → S × A)
    (D : Fin N → (S × A) × (S × A)) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Bφ Cpi : ℝ}
    (hBφ : ∀ sa, ‖φ sa‖ ≤ Bφ) (hCpi : 0 ≤ Cpi) {θ₁ θ₂ ω : FeatureVec d}
    (hω : ω ∈ diceDualDomain μPi Cpi) :
    |empiricalSpectralDICELagrangian r γ φ μPi M₀ initSamples N D θ₁ ω -
        empiricalSpectralDICELagrangian r γ φ μPi M₀ initSamples N D θ₂ ω| ≤
      ((1 - γ + Cpi * (1 + γ)) * Bφ) * ‖θ₁ - θ₂‖ := by
  rw [mem_diceDualDomain_iff] at hω
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hd (sa : S × A) : |⟪φ sa, θ₁⟫_ℝ - ⟪φ sa, θ₂⟫_ℝ| ≤ Bφ * ‖θ₁ - θ₂‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBφ sa) (norm_nonneg _))
  have ht1 : |(1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪φ (initSamples j), θ₁⟫_ℝ) -
      (1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪φ (initSamples j), θ₂⟫_ℝ)| ≤
      (1 - γ) * Bφ * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos h1γ, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
    exact mul_le_mul_of_nonneg_left (avg_fin_abs_le hM₀ fun j ↦ hd (initSamples j)) h1γ.le
  have ht2 : |(N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θ₁⟫_ℝ -
      ⟪φ (D i).1, θ₁⟫_ℝ) - (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ *
      ⟪φ (D i).2, θ₂⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ)| ≤ Cpi * (1 + γ) * Bφ * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine avg_fin_abs_le hN fun i ↦ ?_
    rw [show ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θ₁⟫_ℝ - ⟪φ (D i).1, θ₁⟫_ℝ) -
        ⟪μPi (D i).1, ω⟫_ℝ * (r (D i).1 + γ * ⟪φ (D i).2, θ₂⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ) =
        ⟪μPi (D i).1, ω⟫_ℝ * (γ * (⟪φ (D i).2, θ₁⟫_ℝ - ⟪φ (D i).2, θ₂⟫_ℝ) -
        (⟪φ (D i).1, θ₁⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ)) by ring, abs_mul, abs_of_nonneg (hω (D i).1).1]
    have hstep : |γ * (⟪φ (D i).2, θ₁⟫_ℝ - ⟪φ (D i).2, θ₂⟫_ℝ) -
        (⟪φ (D i).1, θ₁⟫_ℝ - ⟪φ (D i).1, θ₂⟫_ℝ)| ≤ (1 + γ) * Bφ * ‖θ₁ - θ₂‖ :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_nonneg hγ₀]
        linarith [mul_le_mul_of_nonneg_left (hd (D i).2) hγ₀, hd (D i).1])
    exact (mul_le_mul (hω (D i).1).2 hstep (abs_nonneg _) hCpi).trans_eq (by ring)
  rw [empiricalSpectralDICELagrangian_def, empiricalSpectralDICELagrangian_def, add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

private lemma lipschitz_omega_emp [MeasurableSpace S] [MeasurableSpace A] {r : S × A → ℝ} {γ : ℝ}
    {φ μPi : S × A → FeatureVec d} {M₀ N : ℕ} (hN : 0 < N) (initSamples : Fin M₀ → S × A)
    (D : Fin N → (S × A) × (S × A)) (hr : IsBoundedReward r) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Bμ : ℝ} (hBμ : ∀ sa, ‖μPi sa‖ ≤ Bμ) {θ ω₁ ω₂ : FeatureVec d}
    (hθ : θ ∈ dicePrimalDomain φ γ) :
    |empiricalSpectralDICELagrangian r γ φ μPi M₀ initSamples N D θ ω₁ -
        empiricalSpectralDICELagrangian r γ φ μPi M₀ initSamples N D θ ω₂| ≤
      (Bμ / (1 - γ)) * ‖ω₁ - ω₂‖ := by
  rw [mem_dicePrimalDomain_iff] at hθ
  rw [empiricalSpectralDICELagrangian_def, empiricalSpectralDICELagrangian_def,
    add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  refine avg_fin_abs_le hN fun i ↦ ?_
  rw [← sub_mul, ← inner_sub_right, abs_mul]
  exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hBμ (D i).1) (norm_nonneg _))) (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 (D i).1)
    (hθ (D i).1) (hθ (D i).2)) (abs_nonneg _)
    (mul_nonneg ((norm_nonneg (μPi (D i).1)).trans (hBμ (D i).1)) (norm_nonneg _))).trans_eq
    (by ring)

private lemma lipschitz_theta_pop [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φ μPi : S × A → FeatureVec d}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φ) (hμPi_m : Measurable μPi) {Bφ Cpi : ℝ} (hBφ : ∀ sa, ‖φ sa‖ ≤ Bφ)
    (hCpi : 0 ≤ Cpi) {θ₁ θ₂ ω : FeatureVec d} (hω : ω ∈ diceDualDomain μPi Cpi) :
    |spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θ₁ ω -
        spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θ₂ ω| ≤
      ((1 - γ + Cpi * (1 + γ)) * Bφ) * ‖θ₁ - θ₂‖ := by
  rw [mem_diceDualDomain_iff] at hω
  let ν := νS.prod νA; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hi0 := hμ₀.compPolicy hπ
  let dPib := saOccupancy νS νA P μ₀ γ πb
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hj := jointDensity_isProbDensity_st hdPib (measurable_uncurry_saTransitionDensity hP.1 hπ.1)
    (saTransitionDensity_isProbDensity hP hπ)
  have hd (sa : S × A) : |⟪φ sa, θ₁⟫_ℝ - ⟪φ sa, θ₂⟫_ℝ| ≤ Bφ * ‖θ₁ - θ₂‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBφ sa) (norm_nonneg _))
  have hm_φ (θ : FeatureVec d) : Measurable (fun sa ↦ ⟪φ sa, θ⟫_ℝ) :=
    continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
  have hb_φ (θ : FeatureVec d) (sa : S × A) : |⟪φ sa, θ⟫_ℝ| ≤ max Bφ 0 * ‖θ‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hBφ sa).trans (le_max_left Bφ 0)) (norm_nonneg _))
  have hi_θ (θ : FeatureVec d) := hi0.integrable_mul_of_bdd (hm_φ θ) (hb_φ θ)
  have ht1 : |(1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θ₁⟫_ℝ ∂ν -
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θ₂⟫_ℝ ∂ν| ≤
      (1 - γ) * Bφ * ‖θ₁ - θ₂‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos h1γ, ← integral_sub (hi_θ θ₁) (hi_θ θ₂)]
    refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hi0.integrable.mul_const (Bφ * ‖θ₁ - θ₂‖)) (ae_of_all _ fun sa ↦ by
          dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (hi0.nonneg sa)]
          exact mul_le_mul_of_nonneg_left (hd sa) (hi0.nonneg sa))).trans_eq
        (by rw [integral_mul_const, hi0.integral_eq_one, one_mul]))) h1γ.le |>.trans_eq (by ring)
  have hi_t (θ : FeatureVec d) : Integrable (fun p : (S × A) × (S × A) ↦ (dPib p.1 *
      saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ⟫_ℝ -
      ⟪φ p.1, θ⟫_ℝ))) (ν.prod ν) := by
    have hm : Measurable (fun p : (S × A) × (S × A) ↦ ⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ⟫_ℝ -
        ⟪φ p.1, θ⟫_ℝ)) :=
      ((continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).comp measurable_fst).mul
        (((hr.1.comp measurable_fst).add (((hm_φ θ).comp measurable_snd).const_mul γ)).sub
          ((hm_φ θ).comp measurable_fst))
    refine hj.integrable_mul_of_bdd hm (B := Cpi * (1 + (1 + γ) * (max Bφ 0 * ‖θ‖))) fun p ↦ ?_
    rw [abs_mul, abs_of_nonneg (hω p.1).1]
    exact mul_le_mul (hω p.1).2 ((abs_sub _ _).trans (by
      linarith [abs_add_le (r p.1) (γ * ⟪φ p.2, θ⟫_ℝ), hr.abs_le_one p.1, hb_φ θ p.1,
        mul_le_mul_of_nonneg_left (hb_φ θ p.2) hγ₀,
        (by rw [abs_mul, abs_of_nonneg hγ₀] : |γ * ⟪φ p.2, θ⟫_ℝ| = γ * |⟪φ p.2, θ⟫_ℝ|)]))
      (abs_nonneg _) hCpi
  have ht2 : |∫ p, (dPib p.1 * saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ *
      ⟪φ p.2, θ₁⟫_ℝ - ⟪φ p.1, θ₁⟫_ℝ)) ∂(ν.prod ν) - ∫ p, (dPib p.1 * saTransitionDensity P π p.1
      p.2) * (⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ₂⟫_ℝ - ⟪φ p.1, θ₂⟫_ℝ)) ∂(ν.prod ν)| ≤
      Cpi * (1 + γ) * Bφ * ‖θ₁ - θ₂‖ := by
    rw [← integral_sub (hi_t θ₁) (hi_t θ₂)]
    refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) (hj.integrable.mul_const (Cpi * (1 + γ) * Bφ *
        ‖θ₁ - θ₂‖)) (ae_of_all _ fun p ↦ ?_)).trans_eq
      (by rw [integral_mul_const, hj.integral_eq_one, one_mul]))
    dsimp only
    rw [show (dPib p.1 * saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ *
        ⟪φ p.2, θ₁⟫_ℝ - ⟪φ p.1, θ₁⟫_ℝ)) - (dPib p.1 * saTransitionDensity P π p.1 p.2) *
        (⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ₂⟫_ℝ - ⟪φ p.1, θ₂⟫_ℝ)) =
        (dPib p.1 * saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω⟫_ℝ * (γ * (⟪φ p.2, θ₁⟫_ℝ -
        ⟪φ p.2, θ₂⟫_ℝ) - (⟪φ p.1, θ₁⟫_ℝ - ⟪φ p.1, θ₂⟫_ℝ))) by ring, abs_mul,
      abs_of_nonneg (hj.nonneg p)]
    refine mul_le_mul_of_nonneg_left ?_ (hj.nonneg p)
    rw [abs_mul, abs_of_nonneg (hω p.1).1]
    have hstep : |γ * (⟪φ p.2, θ₁⟫_ℝ - ⟪φ p.2, θ₂⟫_ℝ) - (⟪φ p.1, θ₁⟫_ℝ - ⟪φ p.1, θ₂⟫_ℝ)| ≤
        (1 + γ) * Bφ * ‖θ₁ - θ₂‖ := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg hγ₀]
      linarith [mul_le_mul_of_nonneg_left (hd p.2) hγ₀, hd p.1])
    exact (mul_le_mul (hω p.1).2 hstep (abs_nonneg _) hCpi).trans_eq (by ring)
  rw [spectralDICELagrangian_def, spectralDICELagrangian_def, add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

private lemma lipschitz_omega_pop [MeasurableSpace S] [MeasurableSpace A] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φ μPi : S × A → FeatureVec d}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φ) (hμPi_m : Measurable μPi) {Bμ : ℝ} (hBμ : ∀ sa, ‖μPi sa‖ ≤ Bμ)
    {θ ω₁ ω₂ : FeatureVec d} (hθ : θ ∈ dicePrimalDomain φ γ) :
    |spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θ ω₁ -
        spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θ ω₂| ≤
      (Bμ / (1 - γ)) * ‖ω₁ - ω₂‖ := by
  rw [mem_dicePrimalDomain_iff] at hθ
  let ν := νS.prod νA; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let dPib := saOccupancy νS νA P μ₀ γ πb
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hj := jointDensity_isProbDensity_st hdPib (measurable_uncurry_saTransitionDensity hP.1 hπ.1)
    (saTransitionDensity_isProbDensity hP hπ)
  have hm_φ : Measurable (fun sa ↦ ⟪φ sa, θ⟫_ℝ) :=
    continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
  have hi_w (ω : FeatureVec d) : Integrable (fun p : (S × A) × (S × A) ↦ (dPib p.1 *
      saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ⟫_ℝ -
      ⟪φ p.1, θ⟫_ℝ))) (ν.prod ν) := by
    have hm : Measurable (fun p : (S × A) × (S × A) ↦ ⟪μPi p.1, ω⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ⟫_ℝ -
        ⟪φ p.1, θ⟫_ℝ)) :=
      ((continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).comp measurable_fst).mul
        (((hr.1.comp measurable_fst).add ((hm_φ.comp measurable_snd).const_mul γ)).sub
          (hm_φ.comp measurable_fst))
    refine hj.integrable_mul_of_bdd hm (B := (max Bμ 0 * ‖ω‖) / (1 - γ)) fun p ↦ ?_
    rw [abs_mul]
    exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hBμ p.1).trans (le_max_left Bμ 0)) (norm_nonneg _)))
      (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 p.1) (hθ p.1) (hθ p.2)) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [spectralDICELagrangian_def, spectralDICELagrangian_def, add_sub_add_left_eq_sub,
    ← integral_sub (hi_w ω₁) (hi_w ω₂)]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) (hj.integrable.mul_const ((Bμ / (1 - γ)) * ‖ω₁ - ω₂‖))
    (ae_of_all _ fun p ↦ ?_)).trans_eq (by rw [integral_mul_const, hj.integral_eq_one, one_mul]))
  dsimp only
  rw [show (dPib p.1 * saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω₁⟫_ℝ * (r p.1 + γ *
      ⟪φ p.2, θ⟫_ℝ - ⟪φ p.1, θ⟫_ℝ)) - (dPib p.1 * saTransitionDensity P π p.1 p.2) *
      (⟪μPi p.1, ω₂⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θ⟫_ℝ - ⟪φ p.1, θ⟫_ℝ)) =
      (dPib p.1 * saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ω₁ - ω₂⟫_ℝ * (r p.1 + γ *
      ⟪φ p.2, θ⟫_ℝ - ⟪φ p.1, θ⟫_ℝ)) by rw [inner_sub_right]; ring,
    abs_mul, abs_of_nonneg (hj.nonneg p)]
  refine mul_le_mul_of_nonneg_left ?_ (hj.nonneg p)
  rw [abs_mul]
  exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hBμ p.1) (norm_nonneg _))) (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 p.1) (hθ p.1)
    (hθ p.2)) (abs_nonneg _)
    (mul_nonneg ((norm_nonneg (μPi p.1)).trans (hBμ p.1)) (norm_nonneg _))).trans_eq (by ring)

private lemma uniform_hoeffding_semi_bad_le [MeasurableSpace S] [MeasurableSpace A] {Ωs : Type*}
    [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} (hP : IsTransitionDensity νS P)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb) {Cpi : ℝ} (hCpi : 0 ≤ Cpi)
    {N : ℕ} (hN : 0 < N) {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    (G : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hG_m : ∀ rep ∈ G, Measurable rep.1 ∧ Measurable rep.2)
    (Θ₀ Ω₀ : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Finset (FeatureVec d))
    (hΘ₀ : ∀ rep ∈ G, ∀ θ ∈ Θ₀ rep, θ ∈ dicePrimalDomain rep.1 γ)
    (hΩ₀ : ∀ rep ∈ G, ∀ ω ∈ Ω₀ rep, ω ∈ diceDualDomain rep.2 Cpi)
    {K : ℝ} (hK : 0 < K) (hK_ge : (∑ rep ∈ G, ((Θ₀ rep).card * (Ω₀ rep).card : ℝ)) ≤ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ bad : Set Ωs, MeasurableSet bad ∧ Pm.real bad ≤ δ ∧
      ∀ ωs ∈ badᶜ, ∀ rep ∈ G, ∀ θ ∈ Θ₀ rep, ∀ ω ∈ Ω₀ rep,
        |semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π rep.1 rep.2 N
          (fun i ↦ D i ωs) θ ω -
          spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2 θ ω| ≤
          (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) := by
  let rad := (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ)))
  let bad : Set Ωs := {ωs | ∃ rep ∈ G, ∃ θ ∈ Θ₀ rep, ∃ ω ∈ Ω₀ rep,
    rad < |semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π rep.1 rep.2 N
      (fun i ↦ D i ωs) θ ω - spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2 θ ω|}
  let ν := νS.prod νA; let dPib := saOccupancy νS νA P μ₀ γ πb
  let hj := jointDensity_isProbDensity_st (isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb)
    (measurable_uncurry_saTransitionDensity hP.1 hπ.1) (saTransitionDensity_isProbDensity hP hπ)
  let δ' := δ / K; have hδ' : 0 < δ' := div_pos hδ hK
  have h2d : 2 / δ' = 2 * K / δ := by dsimp [δ']; field_simp [hK.ne', hδ.ne']
  let cell (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (θ ω : FeatureVec d) :
      Set Ωs := {ωs | rad < |semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π rep.1 rep.2 N
        (fun i ↦ D i ωs) θ ω - spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2 θ ω|}
  have hcell (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (hrep : rep ∈ G)
      (θ : FeatureVec d) (hθ : θ ∈ Θ₀ rep) (ω : FeatureVec d) (hω : ω ∈ Ω₀ rep) :
      MeasurableSet (cell rep θ ω) ∧ Pm.real (cell rep θ ω) ≤ δ' := by
    let f : (S × A) × (S × A) → ℝ := fun p ↦ ⟪rep.2 p.1, ω⟫_ℝ * (r p.1 + γ * ⟪rep.1 p.2, θ⟫_ℝ -
      ⟪rep.1 p.1, θ⟫_ℝ)
    have hrm := hG_m rep hrep
    have hf_m : Measurable f := ((continuous_inner.measurable.comp
      (hrm.2.prodMk measurable_const)).comp measurable_fst).mul
      (((hr.1.comp measurable_fst).add ((continuous_inner.measurable.comp
        (hrm.1.prodMk measurable_const)).comp measurable_snd |>.const_mul γ)).sub
        ((continuous_inner.measurable.comp (hrm.1.prodMk measurable_const)).comp measurable_fst))
    have hθd := mem_dicePrimalDomain_iff.mp (hΘ₀ rep hrep θ hθ)
    have hωd := mem_diceDualDomain_iff.mp (hΩ₀ rep hrep ω hω)
    have hf_Icc (p : (S × A) × (S × A)) : f p ∈ Set.Icc (-(Cpi / (1 - γ))) (Cpi / (1 - γ)) := by
      refine abs_le.mp ?_; dsimp [f]; rw [abs_mul, abs_of_nonneg (hωd p.1).1]
      exact (mul_le_mul (hωd p.1).2 (abs_sub_le_one_div_one_sub_st hγ₀ hγ₁ (hr.2 p.1) (hθd p.1)
        (hθd p.2)) (abs_nonneg _) hCpi).trans_eq (by ring)
    have hmean (i : Fin N) : Pm[fun ωs ↦ f (D i ωs)] = ∫ p, (dPib p.1 * saTransitionDensity P π
        p.1 p.2) * f p ∂(ν.prod ν) := by
      rw [← integral_map (hD_m i).aemeasurable hf_m.aestronglyMeasurable, hD_law i,
        integral_densityMeasure hj.measurable hj.nonneg]
    have hc := hoeffding_concentration hN (hD_indep.comp (fun _ ↦ f) fun _ ↦ hf_m)
      (fun i ↦ (hf_m.comp (hD_m i)).aemeasurable)
      (by linarith [div_nonneg hCpi (sub_pos.mpr hγ₁).le])
      (fun i ↦ Eventually.of_forall fun ωs ↦ hf_Icc (D i ωs)) hmean hδ'
    simp only [Function.comp_apply] at hc
    have hwidth : (Cpi / (1 - γ)) - -(Cpi / (1 - γ)) = 2 * Cpi / (1 - γ) := by ring
    have heq : cell rep θ ω = {ωs | rad < |((N : ℝ)⁻¹ * ∑ i : Fin N, f (D i ωs)) -
        ∫ p, (dPib p.1 * saTransitionDensity P π p.1 p.2) * f p ∂(ν.prod ν)|} := by
      ext ωs; simp only [cell, Set.mem_ofPred_eq, semiEmpiricalSpectralDICELagrangian_def,
        spectralDICELagrangian_def, add_sub_add_left_eq_sub, f, dPib, ν]
    have hm : MeasurableSet (cell rep θ ω) := by
      rw [heq]; exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((Finset.measurable_sum Finset.univ fun i _ ↦ hf_m.comp (hD_m i)).const_mul _).sub
          measurable_const))
    have hcomp : (cell rep θ ω)ᶜ = {ωs | |((N : ℝ)⁻¹ * ∑ i : Fin N, f (D i ωs)) -
        ∫ p, (dPib p.1 * saTransitionDensity P π p.1 p.2) * f p ∂(ν.prod ν)| ≤
        (Cpi / (1 - γ) - -(Cpi / (1 - γ))) * Real.sqrt (Real.log (2 / δ') / (2 * (N : ℝ)))} := by
      rw [heq]; ext ωs
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, rad, hwidth, h2d]
    have hsum := (measureReal_add_measureReal_compl₀ (μ := Pm) hm.nullMeasurableSet).trans
      probReal_univ
    rw [hcomp] at hsum; exact ⟨hm, by linarith⟩
  have hbad_eq : bad = ⋃ rep ∈ G, ⋃ θ ∈ Θ₀ rep, ⋃ ω ∈ Ω₀ rep, cell rep θ ω := by
    ext ωs; simp [bad, cell]
  have hm_bad : MeasurableSet bad := by
    rw [hbad_eq]; exact MeasurableSet.biUnion G.countable_toSet fun rep hrep ↦
      MeasurableSet.biUnion (Θ₀ rep).countable_toSet fun θ hθ ↦
        MeasurableSet.biUnion (Ω₀ rep).countable_toSet fun ω hω ↦ (hcell rep hrep θ hθ ω hω).1
  refine ⟨bad, hm_bad, ?_, fun ωs hωs ↦ ?_⟩
  · rw [hbad_eq]
    calc Pm.real (⋃ rep ∈ G, ⋃ θ ∈ Θ₀ rep, ⋃ ω ∈ Ω₀ rep, cell rep θ ω)
        ≤ ∑ rep ∈ G, Pm.real (⋃ θ ∈ Θ₀ rep, ⋃ ω ∈ Ω₀ rep, cell rep θ ω) :=
          measureReal_biUnion_finset_le G _
      _ ≤ ∑ rep ∈ G, ∑ θ ∈ Θ₀ rep, Pm.real (⋃ ω ∈ Ω₀ rep, cell rep θ ω) :=
          Finset.sum_le_sum fun rep _ ↦ measureReal_biUnion_finset_le (Θ₀ rep) _
      _ ≤ ∑ rep ∈ G, ∑ θ ∈ Θ₀ rep, ∑ ω ∈ Ω₀ rep, Pm.real (cell rep θ ω) :=
          Finset.sum_le_sum fun rep _ ↦ Finset.sum_le_sum fun θ _ ↦
            measureReal_biUnion_finset_le (Ω₀ rep) _
      _ ≤ ∑ rep ∈ G, ((Θ₀ rep).card : ℝ) * ((Ω₀ rep).card : ℝ) * δ' :=
          Finset.sum_le_sum fun rep hrep ↦ (Finset.sum_le_sum (g := fun _ ↦
            ((Ω₀ rep).card : ℝ) * δ') fun θ hθ ↦
            (Finset.sum_le_card_nsmul (Ω₀ rep) _ δ' fun ω hω ↦
              (hcell rep hrep θ hθ ω hω).2).trans_eq (by rw [nsmul_eq_mul])).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul]; ring)
      _ = (∑ rep ∈ G, ((Θ₀ rep).card : ℝ) * ((Ω₀ rep).card : ℝ)) * δ' := by rw [← Finset.sum_mul]
      _ ≤ K * δ' := mul_le_mul_of_nonneg_right hK_ge hδ'.le
      _ = δ := by dsimp [δ']; field_simp [hK.ne']
  · simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, rad] at hωs
    push Not at hωs; exact hωs

private lemma uniform_hoeffding_init_bad_le [MeasurableSpace S] [MeasurableSpace A] {Ωs : Type*}
    [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    {νA : Measure A} [SigmaFinite νA] {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hμ₀ : IsProbDensity νS μ₀) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) {M₀ : ℕ} (hM₀ : 0 < M₀)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    (G : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hG_m : ∀ rep ∈ G, Measurable rep.1)
    (Θ₀ : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Finset (FeatureVec d))
    (hΘ₀ : ∀ rep ∈ G, ∀ θ ∈ Θ₀ rep, θ ∈ dicePrimalDomain rep.1 γ)
    {K₁ : ℝ} (hK₁ : 0 < K₁) (hK₁_ge : (∑ rep ∈ G, ((Θ₀ rep).card : ℝ)) ≤ K₁)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ bad : Set Ωs, MeasurableSet bad ∧ Pm.real bad ≤ δ ∧
      ∀ ωs ∈ badᶜ, ∀ rep ∈ G, ∀ θ ∈ Θ₀ rep,
        |(1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪rep.1 (initSeq j ωs), θ⟫_ℝ) -
          (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪rep.1 sa, θ⟫_ℝ ∂(νS.prod νA)| ≤
          Real.sqrt (Real.log (2 * K₁ / δ) / (2 * (M₀ : ℝ))) := by
  let rad := Real.sqrt (Real.log (2 * K₁ / δ) / (2 * (M₀ : ℝ)))
  let bad : Set Ωs := {ωs | ∃ rep ∈ G, ∃ θ ∈ Θ₀ rep,
    rad < |(1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪rep.1 (initSeq j ωs), θ⟫_ℝ) -
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪rep.1 sa, θ⟫_ℝ ∂(νS.prod νA)|}
  let ν := νS.prod νA; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁; have hi0 := hμ₀.compPolicy hπ
  let δ' := δ / K₁; have hδ' : 0 < δ' := div_pos hδ hK₁
  have h2d : 2 / δ' = 2 * K₁ / δ := by dsimp [δ']; field_simp [hK₁.ne', hδ.ne']
  let cell (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (θ : FeatureVec d) :
      Set Ωs := {ωs | rad < |(1 - γ) * ((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, ⟪rep.1 (initSeq j ωs), θ⟫_ℝ) -
        (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪rep.1 sa, θ⟫_ℝ ∂ν|}
  have hcell (rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)) (hrep : rep ∈ G)
      (θ : FeatureVec d) (hθ : θ ∈ Θ₀ rep) :
      MeasurableSet (cell rep θ) ∧ Pm.real (cell rep θ) ≤ δ' := by
    let f : S × A → ℝ := fun sa ↦ (1 - γ) * ⟪rep.1 sa, θ⟫_ℝ
    have hf_m : Measurable f := measurable_const.mul
      (continuous_inner.measurable.comp ((hG_m rep hrep).prodMk measurable_const))
    have hθd := mem_dicePrimalDomain_iff.mp (hΘ₀ rep hrep θ hθ)
    have hf_Icc (sa : S × A) : f sa ∈ Set.Icc 0 1 := by
      refine ⟨mul_nonneg h1γ.le (hθd sa).1,
        (mul_le_mul_of_nonneg_left (hθd sa).2 h1γ.le).trans_eq ?_⟩
      field_simp [h1γ.ne']
    have hmean (j : Fin M₀) : Pm[fun ωs ↦ f (initSeq j ωs)] =
        (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪rep.1 sa, θ⟫_ℝ ∂ν := by
      rw [← integral_map (hI_m j).aemeasurable hf_m.aestronglyMeasurable, hI_law j,
        integral_densityMeasure hi0.measurable hi0.nonneg]
      simp_rw [f, mul_left_comm (μ₀ _ * π _ _)]; rw [integral_const_mul]
    have hc := hoeffding_concentration hM₀ (hI_indep.comp (fun _ ↦ f) fun _ ↦ hf_m)
      (fun j ↦ (hf_m.comp (hI_m j)).aemeasurable) zero_le_one
      (fun j ↦ Eventually.of_forall fun ωs ↦ hf_Icc (initSeq j ωs)) hmean hδ'
    simp only [Function.comp_apply] at hc
    have heq : cell rep θ = {ωs | rad < |((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, f (initSeq j ωs)) -
        ((1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪rep.1 sa, θ⟫_ℝ ∂ν)|} := by
      ext ωs; simp only [cell, Set.mem_ofPred_eq, f, ν, ← Finset.mul_sum, mul_left_comm (1 - γ)]
    have hm : MeasurableSet (cell rep θ) := by
      rw [heq]; exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((Finset.measurable_sum Finset.univ fun j _ ↦ hf_m.comp (hI_m j)).const_mul _).sub
          measurable_const))
    have hcomp : (cell rep θ)ᶜ = {ωs | |((M₀ : ℝ)⁻¹ * ∑ j : Fin M₀, f (initSeq j ωs)) -
        ((1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪rep.1 sa, θ⟫_ℝ ∂ν)| ≤
        (1 - 0) * Real.sqrt (Real.log (2 / δ') / (2 * (M₀ : ℝ)))} := by
      rw [heq]; ext ωs; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, rad, sub_zero,
        one_mul, h2d]
    have hsum := (measureReal_add_measureReal_compl₀ (μ := Pm) hm.nullMeasurableSet).trans
      probReal_univ
    rw [hcomp] at hsum; exact ⟨hm, by linarith⟩
  have hbad_eq : bad = ⋃ rep ∈ G, ⋃ θ ∈ Θ₀ rep, cell rep θ := by ext ωs; simp [bad, cell, ν]
  have hm_bad : MeasurableSet bad := by
    rw [hbad_eq]; exact MeasurableSet.biUnion G.countable_toSet fun rep hrep ↦
      MeasurableSet.biUnion (Θ₀ rep).countable_toSet fun θ hθ ↦ (hcell rep hrep θ hθ).1
  refine ⟨bad, hm_bad, ?_, fun ωs hωs ↦ ?_⟩
  · rw [hbad_eq]
    calc Pm.real (⋃ rep ∈ G, ⋃ θ ∈ Θ₀ rep, cell rep θ)
        ≤ ∑ rep ∈ G, Pm.real (⋃ θ ∈ Θ₀ rep, cell rep θ) := measureReal_biUnion_finset_le G _
      _ ≤ ∑ rep ∈ G, ∑ θ ∈ Θ₀ rep, Pm.real (cell rep θ) :=
          Finset.sum_le_sum fun rep _ ↦ measureReal_biUnion_finset_le (Θ₀ rep) _
      _ ≤ ∑ rep ∈ G, ((Θ₀ rep).card : ℝ) * δ' := Finset.sum_le_sum fun rep hrep ↦
          (Finset.sum_le_card_nsmul (Θ₀ rep) _ δ' fun θ hθ ↦
            (hcell rep hrep θ hθ).2).trans_eq (by rw [nsmul_eq_mul])
      _ = (∑ rep ∈ G, ((Θ₀ rep).card : ℝ)) * δ' := by rw [← Finset.sum_mul]
      _ ≤ K₁ * δ' := mul_le_mul_of_nonneg_right hK₁_ge hδ'.le
      _ = δ := by dsimp [δ']; field_simp [hK₁.ne']
  · simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, rad] at hωs
    push Not at hωs; exact hωs

/-- **Statistical error lemma (`thm:complexity_statistical_error`, finite grid, measurable bad-event
form)**. -/
theorem complexity_statistical_error_finite_bad [MeasurableSpace S] [MeasurableSpace A] {Ωs : Type*}
    [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d} {Cpi : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat) (hCpi : 0 ≤ Cpi)
    {Θ₀ Ω₀ : Finset (FeatureVec d)} (hΘ₀_ne : Θ₀.Nonempty) (hΩ₀_ne : Ω₀.Nonempty)
    (hΘ₀_sub : ∀ θ ∈ Θ₀, θ ∈ dicePrimalDomain φHat γ)
    (hΩ₀_sub : ∀ ω ∈ Ω₀, ω ∈ diceDualDomain μPiHat Cpi) {N : ℕ} (hN : 0 < N)
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ bad : Set Ωs, MeasurableSet bad ∧ Pm.real bad ≤ δ ∧
      ∀ ωs ∈ badᶜ, |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φHat
        μPiHat N (fun i ↦ D i ωs)) (Θ₀ : Set _) (Ω₀ : Set _) - diceValueOf (spectralDICELagrangian
        νS νA P r μ₀ γ π πb φHat μPiHat) (Θ₀ : Set _) (Ω₀ : Set _)| ≤
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * (Θ₀.card : ℝ) * (Ω₀.card : ℝ) / δ) /
          (2 * (N : ℝ))) := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨Set.univ, MeasurableSet.univ, by simpa using hδ1,
      fun _ h ↦ False.elim (by simp at h)⟩
  have hK : 0 < (Θ₀.card : ℝ) * (Ω₀.card : ℝ) := mul_pos (Nat.cast_pos.mpr hΘ₀_ne.card_pos)
    (Nat.cast_pos.mpr hΩ₀_ne.card_pos)
  obtain ⟨bad, hm_bad, hbad_le, hgood⟩ := uniform_hoeffding_semi_bad_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb
    hCpi hN hD_m hD_indep hD_law {(φHat, μPiHat)} (fun _ h ↦ by
      rw [Finset.mem_singleton.mp h]; exact ⟨hφ_m, hμPi_m⟩) (fun _ ↦ Θ₀) (fun _ ↦ Ω₀)
    (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact hΘ₀_sub)
    (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact hΩ₀_sub) hK
    (by simp only [Finset.sum_singleton, le_refl]) hδ
  refine ⟨bad, hm_bad, hbad_le, fun ωs hωs ↦ ?_⟩
  rw [diceValueOf_coe_eq_finset _ hΘ₀_ne hΩ₀_ne, diceValueOf_coe_eq_finset _ hΘ₀_ne hΩ₀_ne]
  refine (min_max_diff_le_finite hΘ₀_ne hΩ₀_ne _ _).trans (Finset.sup'_le _ _ fun ⟨θ, ω⟩ h ↦ ?_)
  obtain ⟨hθ, hω⟩ := Finset.mem_product.mp h
  simpa only [mul_assoc] using hgood ωs hωs (φHat, μPiHat) (Finset.mem_singleton_self _) θ hθ ω hω

/-- **Statistical error lemma (`thm:complexity_statistical_error`, finite parameter grid,
semi-empirical)**: for any nonempty `Θ₀ × Ω₀ ⊆ dicePrimalDomain × diceDualDomain`, uniform
convergence over `Θ₀ × Ω₀` bounds `|hatRho - barRho|` at confidence `1 - δ`. -/
theorem complexity_statistical_error_finite [MeasurableSpace S] [MeasurableSpace A] {Ωs : Type*}
    [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d} {Cpi : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat) (hCpi : 0 ≤ Cpi)
    {Θ₀ Ω₀ : Finset (FeatureVec d)} (hΘ₀_ne : Θ₀.Nonempty) (hΩ₀_ne : Ω₀.Nonempty)
    (hΘ₀_sub : ∀ θ ∈ Θ₀, θ ∈ dicePrimalDomain φHat γ)
    (hΩ₀_sub : ∀ ω ∈ Ω₀, ω ∈ diceDualDomain μPiHat Cpi) {N : ℕ} (hN : 0 < N)
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φHat
      μPiHat N (fun i ↦ D i ωs)) (Θ₀ : Set _) (Ω₀ : Set _) - diceValueOf (spectralDICELagrangian
      νS νA P r μ₀ γ π πb φHat μPiHat) (Θ₀ : Set _) (Ω₀ : Set _)| ≤
      (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * (Θ₀.card : ℝ) * (Ω₀.card : ℝ) / δ) /
        (2 * (N : ℝ)))} := by
  obtain ⟨bad, hm_bad, hbad_le, hgood⟩ := complexity_statistical_error_finite_bad hP hr hμ₀ hγ₀ hγ₁
    hπ hπb hφ_m hμPi_m hCpi hΘ₀_ne hΩ₀_ne hΘ₀_sub hΩ₀_sub hN hD_m hD_indep hD_law hδ
  have hsum := (measureReal_add_measureReal_compl₀ (μ := Pm) hm_bad.nullMeasurableSet).trans
    probReal_univ
  exact (by linarith : 1 - δ ≤ Pm.real badᶜ).trans (measureReal_mono fun ωs hωs ↦ hgood ωs hωs)

/-- **Statistical error lemma (`thm:complexity_statistical_error`, finite grid, fully empirical,
measurable bad-event form)**. -/
theorem complexity_statistical_error_finite_fullEmpirical_bad [MeasurableSpace S]
    [MeasurableSpace A] {Ωs : Type*} [MeasurableSpace Ωs] {Pm : Measure Ωs}
    [IsProbabilityMeasure Pm] {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ}
    {φHat μPiHat : S × A → FeatureVec d} {Cpi : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat) (hCpi : 0 ≤ Cpi)
    {Θ₀ Ω₀ : Finset (FeatureVec d)} (hΘ₀_ne : Θ₀.Nonempty) (hΩ₀_ne : Ω₀.Nonempty)
    (hΘ₀_sub : ∀ θ ∈ Θ₀, θ ∈ dicePrimalDomain φHat γ)
    (hΩ₀_sub : ∀ ω ∈ Ω₀, ω ∈ diceDualDomain μPiHat Cpi) {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ bad : Set Ωs, MeasurableSet bad ∧ Pm.real bad ≤ δ ∧
      ∀ ωs ∈ badᶜ, |spectralDICEEstimator r γ φHat μPiHat M₀ (fun j ↦ initSeq j ωs) N
        (fun i ↦ D i ωs) (Θ₀ : Set _) (Ω₀ : Set _) - diceValueOf (spectralDICELagrangian νS νA P r
        μ₀ γ π πb φHat μPiHat) (Θ₀ : Set _) (Ω₀ : Set _)| ≤
        Real.sqrt (Real.log (4 * (Θ₀.card : ℝ) / δ) / (2 * (M₀ : ℝ))) +
          (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * (Θ₀.card : ℝ) * (Ω₀.card : ℝ) / δ) /
            (2 * (N : ℝ))) := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨Set.univ, MeasurableSet.univ, by simpa using hδ1,
      fun _ h ↦ False.elim (by simp at h)⟩
  have hK₁ : 0 < (Θ₀.card : ℝ) := Nat.cast_pos.mpr hΘ₀_ne.card_pos
  have hK₂ : 0 < (Θ₀.card : ℝ) * (Ω₀.card : ℝ) := mul_pos hK₁ (Nat.cast_pos.mpr hΩ₀_ne.card_pos)
  obtain ⟨bad1, hm1, hb1, hg1⟩ := uniform_hoeffding_init_bad_le hμ₀ hγ₁ hπ hM₀ hI_m hI_indep hI_law
    {(φHat, μPiHat)} (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact hφ_m) (fun _ ↦ Θ₀)
    (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact hΘ₀_sub) hK₁
    (by simp only [Finset.sum_singleton, le_refl]) (half_pos hδ)
  obtain ⟨bad2, hm2, hb2, hg2⟩ := uniform_hoeffding_semi_bad_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb hCpi hN
    hD_m hD_indep hD_law {(φHat, μPiHat)} (fun _ h ↦ by
      rw [Finset.mem_singleton.mp h]; exact ⟨hφ_m, hμPi_m⟩) (fun _ ↦ Θ₀) (fun _ ↦ Ω₀)
    (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact hΘ₀_sub)
    (fun _ h ↦ by rw [Finset.mem_singleton.mp h]; exact hΩ₀_sub) hK₂
    (by simp only [Finset.sum_singleton, le_refl]) (half_pos hδ)
  refine ⟨bad1 ∪ bad2, hm1.union hm2, (measureReal_union_le _ _).trans (by linarith),
    fun ωs hωs ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hωs
  rw [spectralDICEEstimator_def, diceValueOf_coe_eq_finset _ hΘ₀_ne hΩ₀_ne,
    diceValueOf_coe_eq_finset _ hΘ₀_ne hΩ₀_ne]
  refine (min_max_diff_le_finite hΘ₀_ne hΩ₀_ne _ _).trans (Finset.sup'_le _ _ fun ⟨θ, ω⟩ h ↦ ?_)
  obtain ⟨hθ, hω⟩ := Finset.mem_product.mp h
  have h1 := hg1 ωs hωs.1 (φHat, μPiHat) (Finset.mem_singleton_self _) θ hθ
  have h2 := hg2 ωs hωs.2 (φHat, μPiHat) (Finset.mem_singleton_self _) θ hθ ω hω
  rw [show 2 * (Θ₀.card : ℝ) / (δ / 2) = 4 * (Θ₀.card : ℝ) / δ by field_simp; ring] at h1
  rw [show 2 * ((Θ₀.card : ℝ) * (Ω₀.card : ℝ)) / (δ / 2) =
    4 * (Θ₀.card : ℝ) * (Ω₀.card : ℝ) / δ by field_simp; ring] at h2
  rw [empiricalSpectralDICELagrangian_def, spectralDICELagrangian_def, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  simpa only [semiEmpiricalSpectralDICELagrangian_def, spectralDICELagrangian_def,
    add_sub_add_left_eq_sub, mul_assoc] using h2

/-- **Statistical error lemma (`thm:complexity_statistical_error`, finite parameter grid,
fully empirical `alg:main`)**: accounts for both `M₀` initial samples and `N` transition
samples. -/
theorem complexity_statistical_error_finite_fullEmpirical [MeasurableSpace S] [MeasurableSpace A]
    {Ωs : Type*} [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d} {Cpi : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat) (hCpi : 0 ≤ Cpi)
    {Θ₀ Ω₀ : Finset (FeatureVec d)} (hΘ₀_ne : Θ₀.Nonempty) (hΩ₀_ne : Ω₀.Nonempty)
    (hΘ₀_sub : ∀ θ ∈ Θ₀, θ ∈ dicePrimalDomain φHat γ)
    (hΩ₀_sub : ∀ ω ∈ Ω₀, ω ∈ diceDualDomain μPiHat Cpi) {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ φHat μPiHat M₀ (fun j ↦ initSeq j ωs) N
      (fun i ↦ D i ωs) (Θ₀ : Set _) (Ω₀ : Set _) - diceValueOf (spectralDICELagrangian νS νA P r
      μ₀ γ π πb φHat μPiHat) (Θ₀ : Set _) (Ω₀ : Set _)| ≤
      Real.sqrt (Real.log (4 * (Θ₀.card : ℝ) / δ) / (2 * (M₀ : ℝ))) +
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * (Θ₀.card : ℝ) * (Ω₀.card : ℝ) / δ) /
          (2 * (N : ℝ)))} := by
  obtain ⟨bad, hm_bad, hbad_le, hgood⟩ :=
    complexity_statistical_error_finite_fullEmpirical_bad hP hr hμ₀ hγ₀ hγ₁ hπ hπb hφ_m hμPi_m
      hCpi hΘ₀_ne hΩ₀_ne hΘ₀_sub hΩ₀_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law hδ
  have hsum := (measureReal_add_measureReal_compl₀ (μ := Pm) hm_bad.nullMeasurableSet).trans
    probReal_univ
  exact (by linarith : 1 - δ ≤ Pm.real badᶜ).trans (measureReal_mono fun ωs hωs ↦ hgood ωs hωs)

private lemma exists_covering_pair_closedBall {d N : ℕ} (hN : 0 < N) {γ Rθ Rω : ℝ} (hγ₁ : γ < 1)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) {Θ Ω : Set (FeatureVec d)} (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty)
    (hΘ_ball : Θ ⊆ Metric.closedBall (0 : FeatureVec d) Rθ)
    (hΩ_ball : Ω ⊆ Metric.closedBall (0 : FeatureVec d) Rω) :
    ∃ (Nθ Nω : Finset (FeatureVec d)),
      (Nθ : Set (FeatureVec d)) ⊆ Θ ∧ (Nω : Set (FeatureVec d)) ⊆ Ω ∧
      Nθ.Nonempty ∧ Nω.Nonempty ∧
      (∀ θ ∈ Θ, ∃ θ₀ ∈ Nθ, ‖θ - θ₀‖ ≤ 1 / Real.sqrt N) ∧
      (∀ ω ∈ Ω, ∃ ω₀ ∈ Nω, ‖ω - ω₀‖ ≤ (1 - γ) / Real.sqrt N) ∧
      (Nθ.card : ℝ) ≤ (1 + 2 * Rθ * Real.sqrt N) ^ d ∧
      (Nω.card : ℝ) ≤ (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d := by
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let rθ : ℝ≥0 := Real.toNNReal Rθ; let rω : ℝ≥0 := Real.toNNReal Rω
  let εθ : ℝ≥0 := (Real.toNNReal (Real.sqrt N))⁻¹
  let εω : ℝ≥0 := Real.toNNReal (1 - γ) / Real.toNNReal (Real.sqrt N)
  have hεθ : εθ ≠ 0 := inv_ne_zero (Real.toNNReal_pos.mpr hsq).ne'
  have hεω : εω ≠ 0 := div_ne_zero (Real.toNNReal_pos.mpr h1γ).ne'
    (Real.toNNReal_pos.mpr hsq).ne'
  obtain ⟨Nθ, hNθ_sub, hcovΘ, hcardΘ⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall hεθ
    (show Θ ⊆ Metric.closedBall (0 : FeatureVec d) rθ by simpa [rθ, hRθ] using hΘ_ball)
  obtain ⟨Nω, hNω_sub, hcovΩ, hcardΩ⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall hεω
    (show Ω ⊆ Metric.closedBall (0 : FeatureVec d) rω by simpa [rω, hRω] using hΩ_ball)
  have hNθ_ne : Nθ.Nonempty := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcovΘ
    obtain ⟨θ, hθ⟩ := hΘ; have ht := hcovΘ hθ
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at ht
    obtain ⟨θ₀, hθ₀, _⟩ := ht; exact ⟨θ₀, hθ₀⟩
  have hNω_ne : Nω.Nonempty := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcovΩ
    obtain ⟨ω, hω⟩ := hΩ; have ht := hcovΩ hω
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at ht
    obtain ⟨ω₀, hω₀, _⟩ := ht; exact ⟨ω₀, hω₀⟩
  have hεθ_coe : (εθ : ℝ) = 1 / Real.sqrt N := by simp [εθ, hsq.le, one_div]
  have hεω_coe : (εω : ℝ) = (1 - γ) / Real.sqrt N := by simp [εω, h1γ.le, hsq.le]
  have hrθ_coe : (rθ : ℝ) = Rθ := Real.coe_toNNReal _ hRθ
  have hrω_coe : (rω : ℝ) = Rω := Real.coe_toNNReal _ hRω
  rw [finrank_euclideanSpace_fin, hrθ_coe, hεθ_coe] at hcardΘ
  rw [finrank_euclideanSpace_fin, hrω_coe, hεω_coe] at hcardΩ
  refine ⟨Nθ, Nω, hNθ_sub, hNω_sub, hNθ_ne, hNω_ne, ?_, ?_, ?_⟩
  · intro θ hθ; rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcovΘ
    have ht := hcovΘ hθ; simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at ht
    obtain ⟨θ₀, hθ₀, hball⟩ := ht
    exact ⟨θ₀, hθ₀, by simpa [dist_eq_norm, hεθ_coe] using hball⟩
  · intro ω hω; rw [Metric.isCover_iff_subset_iUnion_closedBall] at hcovΩ
    have ht := hcovΩ hω; simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at ht
    obtain ⟨ω₀, hω₀, hball⟩ := ht
    exact ⟨ω₀, hω₀, by simpa [dist_eq_norm, hεω_coe] using hball⟩
  · refine ⟨hcardΘ.trans_eq ?_, hcardΩ.trans_eq ?_⟩ <;> congr 2 <;>
      [field_simp [hsq.ne']; field_simp [hsq.ne', h1γ.ne']]

private lemma exists_family_covering_closedBall {d N : ℕ} {S A : Type*} (hN : 0 < N)
    {γ Rθ Rω : ℝ} (hγ₁ : γ < 1) (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_ball : ∀ rep ∈ F, Θ rep ⊆ Metric.closedBall (0 : FeatureVec d) Rθ)
    (hΩ_ball : ∀ rep ∈ F, Ω rep ⊆ Metric.closedBall (0 : FeatureVec d) Rω) :
    ∃ Nθ Nω : ((S × A → FeatureVec d) × (S × A → FeatureVec d)) → Finset (FeatureVec d),
      ∀ rep ∈ F,
        (Nθ rep : Set (FeatureVec d)) ⊆ Θ rep ∧ (Nω rep : Set (FeatureVec d)) ⊆ Ω rep ∧
        (Nθ rep).Nonempty ∧ (Nω rep).Nonempty ∧
        (∀ θ ∈ Θ rep, ∃ θ₀ ∈ Nθ rep, ‖θ - θ₀‖ ≤ 1 / Real.sqrt N) ∧
        (∀ ω ∈ Ω rep, ∃ ω₀ ∈ Nω rep, ‖ω - ω₀‖ ≤ (1 - γ) / Real.sqrt N) ∧
        ((Nθ rep).card : ℝ) ≤ (1 + 2 * Rθ * Real.sqrt N) ^ d ∧
        ((Nω rep).card : ℝ) ≤ (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d := by
  classical
  refine ⟨fun rep ↦ if h : rep ∈ F then (exists_covering_pair_closedBall hN hγ₁ hRθ hRω
      (hΘ_ne rep h) (hΩ_ne rep h) (hΘ_ball rep h) (hΩ_ball rep h)).choose else ∅,
    fun rep ↦ if h : rep ∈ F then (exists_covering_pair_closedBall hN hγ₁ hRθ hRω
      (hΘ_ne rep h) (hΩ_ne rep h) (hΘ_ball rep h) (hΩ_ball rep h)).choose_spec.choose else ∅,
    fun rep hrep ↦ ?_⟩
  simpa [hrep] using (exists_covering_pair_closedBall hN hγ₁ hRθ hRω (hΘ_ne rep hrep)
    (hΩ_ne rep hrep) (hΘ_ball rep hrep) (hΩ_ball rep hrep)).choose_spec.choose_spec

/-- **Uniform statistical error over continuous Remark 1 closed-ball domains AND every candidate
in `F` (`thm:complexity_statistical_error`, measurable bad-event form)**. -/
theorem complexity_statistical_error_uniform_family_bad [MeasurableSpace S] [MeasurableSpace A]
    {Ωs : Type*} [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {Cpi Rθ Rω Bφ Bμ : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hCpi : 0 ≤ Cpi) (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d))) (hF_ne : F.Nonempty)
    (hF_m : ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {N : ℕ} (hN : 0 < N) {D : Fin N → Ωs → (S × A) × (S × A)}
    (hD_m : ∀ i, Measurable (D i)) (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    let K := (F.card : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
      (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
    ∃ bad : Set Ωs, MeasurableSet bad ∧ Pm.real bad ≤ δ ∧
      ∀ ωs ∈ badᶜ, ∀ rep ∈ F, |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π
        rep.1 rep.2 N (fun i ↦ D i ωs)) (Θ rep) (Ω rep) - diceValueOf (spectralDICELagrangian νS νA
        P r μ₀ γ π πb rep.1 rep.2) (Θ rep) (Ω rep)| ≤
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) +
          2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
  classical
  intro K
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨Set.univ, MeasurableSet.univ, by simpa using hδ1,
      fun _ h ↦ False.elim (by simp at h)⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1γ_nn : 0 ≤ 1 - γ := h1γ.le
  obtain ⟨Nθ, Nω, hcov⟩ := exists_family_covering_closedBall hN hγ₁ hRθ hRω F Θ Ω hΘ_ne hΩ_ne
    (fun rep h ↦ (hΘ_sub rep h).trans Set.inter_subset_right)
    (fun rep h ↦ (hΩ_sub rep h).trans Set.inter_subset_right)
  have hFc : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
  have hR1 : 0 < 1 + 2 * Rθ * Real.sqrt N := by positivity
  have hR2 : 0 < 1 + 2 * Rω * Real.sqrt N / (1 - γ) := by positivity
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_ge : ∑ rep ∈ F, ((Nθ rep).card : ℝ) * ((Nω rep).card : ℝ) ≤ K :=
    (Finset.sum_le_sum fun rep hrep ↦ by
      have hc := (hcov rep hrep).2.2.2.2.2.2
      exact mul_le_mul hc.1 hc.2 (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  obtain ⟨bad, hm_bad, hbad_le, hgood⟩ := uniform_hoeffding_semi_bad_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb
    hCpi hN hD_m hD_indep hD_law F hF_m Nθ Nω
    (fun rep hrep θ hθ ↦ ((hΘ_sub rep hrep) ((hcov rep hrep).1 hθ)).1)
    (fun rep hrep ω hω ↦ ((hΩ_sub rep hrep) ((hcov rep hrep).2.1 hω)).1) hK_pos hK_ge hδ
  refine ⟨bad, hm_bad, hbad_le, fun ωs hωs rep hrep ↦ ?_⟩
  obtain ⟨hNθ_sub, hNω_sub, hNθ_ne, hNω_ne, hcovΘ, hcovΩ, _⟩ := hcov rep hrep
  have hΘ_pr (θ : FeatureVec d) (hθ : θ ∈ Θ rep) := ((hΘ_sub rep hrep) hθ).1
  have hΩ_du (ω : FeatureVec d) (hω : ω ∈ Ω rep) := ((hΩ_sub rep hrep) hω).1
  have hLθ : 0 ≤ (1 - γ + Cpi * (1 + γ)) * Bφ := by positivity
  have hLω : 0 ≤ Bμ / (1 - γ) := by positivity
  have hds := diceValueOf_cover_diff
    (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π rep.1 rep.2 N (fun i ↦ D i ωs))
    (hΘ_ne rep hrep) (hΩ_ne rep hrep) hNθ_sub hNω_sub hcovΘ hcovΩ
    ⟨1 + Cpi / (1 - γ), fun θ hθ ω hω ↦ abs_semiEmpirical_le hN (fun i ↦ D i ωs) hr hμ₀
      hγ₀ hγ₁ hπ hCpi (hΘ_pr θ hθ) (hΩ_du ω hω)⟩
    (fun θ₁ _ θ₂ _ ω hω ↦ lipschitz_theta_semi hN (fun i ↦ D i ωs) hμ₀ hγ₀ hγ₁ hπ
      (hF_m rep hrep).1 (hF_bdd rep hrep).1 hCpi (hΩ_du ω hω))
    (fun θ hθ ω₁ _ ω₂ _ ↦ lipschitz_omega_semi hN (fun i ↦ D i ωs) hr hγ₀ hγ₁
      (hF_bdd rep hrep).2 (hΘ_pr θ hθ)) hLθ hLω
  have hdp := diceValueOf_cover_diff
    (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2)
    (hΘ_ne rep hrep) (hΩ_ne rep hrep) hNθ_sub hNω_sub hcovΘ hcovΩ
    ⟨1 + Cpi / (1 - γ), fun θ hθ ω hω ↦ abs_pop_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb
      (hF_m rep hrep).1 (hF_m rep hrep).2 hCpi (hΘ_pr θ hθ) (hΩ_du ω hω)⟩
    (fun θ₁ _ θ₂ _ ω hω ↦ lipschitz_theta_pop hP hr hμ₀ hγ₀ hγ₁ hπ hπb (hF_m rep hrep).1
      (hF_m rep hrep).2 (hF_bdd rep hrep).1 hCpi (hΩ_du ω hω))
    (fun θ hθ ω₁ _ ω₂ _ ↦ lipschitz_omega_pop hP hr hμ₀ hγ₀ hγ₁ hπ hπb (hF_m rep hrep).1
      (hF_m rep hrep).2 (hF_bdd rep hrep).2 (hΘ_pr θ hθ)) hLθ hLω
  have hfin : |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π rep.1 rep.2 N
      (fun i ↦ D i ωs)) (Nθ rep : Set _) (Nω rep : Set _) - diceValueOf
      (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) (Nθ rep : Set _)
      (Nω rep : Set _)| ≤
      (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) := by
    rw [diceValueOf_coe_eq_finset _ hNθ_ne hNω_ne, diceValueOf_coe_eq_finset _ hNθ_ne hNω_ne]
    refine (min_max_diff_le_finite hNθ_ne hNω_ne _ _).trans (Finset.sup'_le _ _ fun ⟨θ, ω⟩ h ↦ ?_)
    obtain ⟨hθ, hω⟩ := Finset.mem_product.mp h
    simpa only [mul_assoc] using hgood ωs hωs rep hrep θ hθ ω hω
  have hsum_lip : ((1 - γ + Cpi * (1 + γ)) * Bφ) * (1 / Real.sqrt N) + (Bμ / (1 - γ)) *
      ((1 - γ) / Real.sqrt N) = (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
    field_simp [h1γ.ne']
  calc |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π rep.1 rep.2 N
          (fun i ↦ D i ωs)) (Θ rep) (Ω rep) - diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π
          πb rep.1 rep.2) (Θ rep) (Ω rep)|
      ≤ (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) +
          (((1 - γ + Cpi * (1 + γ)) * Bφ) * (1 / Real.sqrt N) +
            (Bμ / (1 - γ)) * ((1 - γ) / Real.sqrt N)) :=
        abs_sub_le_iff.mpr ⟨by linarith [hds.1, hdp.2, (abs_sub_le_iff.mp hfin).1],
          by linarith [hds.2, hdp.1, (abs_sub_le_iff.mp hfin).2]⟩
    _ = (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) +
          (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by rw [hsum_lip]
    _ ≤ (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) +
          2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
        linarith [show 0 ≤ (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) by positivity]

/-- **Uniform statistical error over continuous Remark 1 closed-ball domains AND every candidate
in `F` (`thm:complexity_statistical_error`, uniform-family covering-number repair)**: yields
$\tilde{O}(\sqrt{(d\log N + \log(|F|/\delta)) / N})$ without sample splitting. -/
theorem complexity_statistical_error_uniform_family [MeasurableSpace S] [MeasurableSpace A]
    {Ωs : Type*} [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {Cpi Rθ Rω Bφ Bμ : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hCpi : 0 ≤ Cpi) (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d))) (hF_ne : F.Nonempty)
    (hF_m : ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {N : ℕ} (hN : 0 < N) {D : Fin N → Ωs → (S × A) × (S × A)}
    (hD_m : ∀ i, Measurable (D i)) (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    let K := (F.card : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
      (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
    1 - δ ≤ Pm.real {ωs | ∀ rep ∈ F, |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ
      π rep.1 rep.2 N (fun i ↦ D i ωs)) (Θ rep) (Ω rep) - diceValueOf (spectralDICELagrangian νS νA
      P r μ₀ γ π πb rep.1 rep.2) (Θ rep) (Ω rep)| ≤
      (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) +
        2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N)} := by
  obtain ⟨bad, hm_bad, hbad_le, hgood⟩ := complexity_statistical_error_uniform_family_bad hP hr hμ₀
    hγ₀ hγ₁ hπ hπb hCpi hRθ hRω hBφ0 hBμ0 F hF_ne hF_m hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub
    hN hD_m hD_indep hD_law hδ
  have hsum := (measureReal_add_measureReal_compl₀ (μ := Pm) hm_bad.nullMeasurableSet).trans
    probReal_univ
  exact (by linarith : 1 - δ ≤ Pm.real badᶜ).trans (measureReal_mono fun ωs hωs ↦ hgood ωs hωs)

/-- **Statistical error lemma (`thm:complexity_statistical_error`, single-representation closed-ball
specialization)**: obtained by taking `F = {rep}` in
`complexity_statistical_error_uniform_family`. -/
theorem complexity_statistical_error_closedBall [MeasurableSpace S] [MeasurableSpace A] {Ωs : Type*}
    [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
    [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d}
    {Cpi Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat)
    (hCpi : 0 ≤ Cpi) (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ : ∀ sa, ‖φHat sa‖ ≤ Bφ)
    (hBμ : ∀ sa, ‖μPiHat sa‖ ≤ Bμ) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ) {Θ Ω : Set (FeatureVec d)}
    (hΘ_ne : Θ.Nonempty) (hΩ_ne : Ω.Nonempty)
    (hΘ_sub : Θ ⊆ dicePrimalDomain φHat γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : Ω ⊆ diceDualDomain μPiHat Cpi ∩ Metric.closedBall 0 Rω) {N : ℕ} (hN : 0 < N)
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    let K := (1 + 2 * Rθ * Real.sqrt N) ^ d * (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d
    1 - δ ≤ Pm.real {ωs | |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π φHat
      μPiHat N (fun i ↦ D i ωs)) Θ Ω - diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb
      φHat μPiHat) Θ Ω| ≤
      (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (2 * K / δ) / (2 * (N : ℝ))) +
        2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N)} := by
  classical
  have h := complexity_statistical_error_uniform_family hP hr hμ₀ hγ₀ hγ₁ hπ hπb hCpi hRθ hRω hBφ0
    hBμ0 {(φHat, μPiHat)} (Finset.singleton_nonempty _)
    (fun _ hr' ↦ by rw [Finset.mem_singleton.mp hr']; exact ⟨hφ_m, hμPi_m⟩)
    (fun _ hr' ↦ by rw [Finset.mem_singleton.mp hr']; exact ⟨hBφ, hBμ⟩) (fun _ ↦ Θ) (fun _ ↦ Ω)
    (fun _ _ ↦ hΘ_ne) (fun _ _ ↦ hΩ_ne)
    (fun _ hr' ↦ by rw [Finset.mem_singleton.mp hr']; exact hΘ_sub)
    (fun _ hr' ↦ by rw [Finset.mem_singleton.mp hr']; exact hΩ_sub) hN hD_m hD_indep hD_law hδ
  refine h.trans (measureReal_mono fun ωs hωs ↦ ?_)
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul, Set.mem_ofPred_eq] using
    hωs (φHat, μPiHat) (Finset.mem_singleton_self _)

/-- **Fully empirical uniform statistical error over `F` and continuous Remark 1 closed balls
(`thm:complexity_statistical_error`, measurable bad-event form)**. -/
theorem complexity_statistical_error_uniform_family_fullEmpirical_bad [MeasurableSpace S]
    [MeasurableSpace A] {Ωs : Type*} [MeasurableSpace Ωs] {Pm : Measure Ωs}
    [IsProbabilityMeasure Pm] {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ}
    {Cpi Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hCpi : 0 ≤ Cpi) (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ)
    (hBμ0 : 0 ≤ Bμ) (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF_ne : F.Nonempty) (hF_m : ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    let K₁ := (F.card : ℝ) * (1 + 2 * Rθ * Real.sqrt N) ^ d
    let K₂ := (F.card : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
      (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
    ∃ bad : Set Ωs, MeasurableSet bad ∧ Pm.real bad ≤ δ ∧
      ∀ ωs ∈ badᶜ, ∀ rep ∈ F, |spectralDICEEstimator r γ rep.1 rep.2 M₀
        (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ rep) (Ω rep) -
        diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) (Θ rep) (Ω rep)| ≤
        Real.sqrt (Real.log (4 * K₁ / δ) / (2 * (M₀ : ℝ))) +
          (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K₂ / δ) / (2 * (N : ℝ))) +
          2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
  classical
  intro K₁ K₂
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨Set.univ, MeasurableSet.univ, by simpa using hδ1,
      fun _ h ↦ False.elim (by simp at h)⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1γ_nn : 0 ≤ 1 - γ := h1γ.le
  obtain ⟨Nθ, Nω, hcov⟩ := exists_family_covering_closedBall hN hγ₁ hRθ hRω F Θ Ω hΘ_ne hΩ_ne
    (fun rep h ↦ (hΘ_sub rep h).trans Set.inter_subset_right)
    (fun rep h ↦ (hΩ_sub rep h).trans Set.inter_subset_right)
  have hFc : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
  have hR1 : 0 < 1 + 2 * Rθ * Real.sqrt N := by positivity
  have hR2 : 0 < 1 + 2 * Rω * Real.sqrt N / (1 - γ) := by positivity
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hK₁_ge : ∑ rep ∈ F, ((Nθ rep).card : ℝ) ≤ K₁ :=
    (Finset.sum_le_sum fun rep hrep ↦ (hcov rep hrep).2.2.2.2.2.2.1).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hK₂_ge : ∑ rep ∈ F, ((Nθ rep).card : ℝ) * ((Nω rep).card : ℝ) ≤ K₂ :=
    (Finset.sum_le_sum fun rep hrep ↦ by
      have hc := (hcov rep hrep).2.2.2.2.2.2
      exact mul_le_mul hc.1 hc.2 (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  obtain ⟨bad1, hm1, hb1, hg1⟩ := uniform_hoeffding_init_bad_le hμ₀ hγ₁ hπ hM₀ hI_m hI_indep hI_law
    F (fun rep hrep ↦ (hF_m rep hrep).1) Nθ
    (fun rep hrep θ hθ ↦ ((hΘ_sub rep hrep) ((hcov rep hrep).1 hθ)).1) hK₁_pos hK₁_ge
    (half_pos hδ)
  obtain ⟨bad2, hm2, hb2, hg2⟩ := uniform_hoeffding_semi_bad_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb hCpi hN
    hD_m hD_indep hD_law F hF_m Nθ Nω
    (fun rep hrep θ hθ ↦ ((hΘ_sub rep hrep) ((hcov rep hrep).1 hθ)).1)
    (fun rep hrep ω hω ↦ ((hΩ_sub rep hrep) ((hcov rep hrep).2.1 hω)).1) hK₂_pos hK₂_ge
    (half_pos hδ)
  refine ⟨bad1 ∪ bad2, hm1.union hm2, (measureReal_union_le _ _).trans (by linarith),
    fun ωs hωs rep hrep ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hωs
  obtain ⟨hNθ_sub, hNω_sub, hNθ_ne, hNω_ne, hcovΘ, hcovΩ, _⟩ := hcov rep hrep
  have hΘ_pr (θ : FeatureVec d) (hθ : θ ∈ Θ rep) := ((hΘ_sub rep hrep) hθ).1
  have hΩ_du (ω : FeatureVec d) (hω : ω ∈ Ω rep) := ((hΩ_sub rep hrep) hω).1
  have hLθ : 0 ≤ (1 - γ + Cpi * (1 + γ)) * Bφ := by positivity
  have hLω : 0 ≤ Bμ / (1 - γ) := by positivity
  have hde := diceValueOf_cover_diff
    (empiricalSpectralDICELagrangian r γ rep.1 rep.2 M₀ (fun j ↦ initSeq j ωs) N
      (fun i ↦ D i ωs))
    (hΘ_ne rep hrep) (hΩ_ne rep hrep) hNθ_sub hNω_sub hcovΘ hcovΩ
    ⟨1 + Cpi / (1 - γ), fun θ hθ ω hω ↦ abs_empirical_le hM₀ hN (fun j ↦ initSeq j ωs)
      (fun i ↦ D i ωs) hr hγ₀ hγ₁ hCpi (hΘ_pr θ hθ) (hΩ_du ω hω)⟩
    (fun θ₁ _ θ₂ _ ω hω ↦ lipschitz_theta_emp hM₀ hN (fun j ↦ initSeq j ωs) (fun i ↦ D i ωs)
      hγ₀ hγ₁ (hF_bdd rep hrep).1 hCpi (hΩ_du ω hω))
    (fun θ hθ ω₁ _ ω₂ _ ↦ lipschitz_omega_emp hN (fun j ↦ initSeq j ωs) (fun i ↦ D i ωs) hr
      hγ₀ hγ₁ (hF_bdd rep hrep).2 (hΘ_pr θ hθ)) hLθ hLω
  have hdp := diceValueOf_cover_diff
    (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2)
    (hΘ_ne rep hrep) (hΩ_ne rep hrep) hNθ_sub hNω_sub hcovΘ hcovΩ
    ⟨1 + Cpi / (1 - γ), fun θ hθ ω hω ↦ abs_pop_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb
      (hF_m rep hrep).1 (hF_m rep hrep).2 hCpi (hΘ_pr θ hθ) (hΩ_du ω hω)⟩
    (fun θ₁ _ θ₂ _ ω hω ↦ lipschitz_theta_pop hP hr hμ₀ hγ₀ hγ₁ hπ hπb (hF_m rep hrep).1
      (hF_m rep hrep).2 (hF_bdd rep hrep).1 hCpi (hΩ_du ω hω))
    (fun θ hθ ω₁ _ ω₂ _ ↦ lipschitz_omega_pop hP hr hμ₀ hγ₀ hγ₁ hπ hπb (hF_m rep hrep).1
      (hF_m rep hrep).2 (hF_bdd rep hrep).2 (hΘ_pr θ hθ)) hLθ hLω
  have hfin : |diceValueOf (empiricalSpectralDICELagrangian r γ rep.1 rep.2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs)) (Nθ rep : Set _) (Nω rep : Set _) - diceValueOf
      (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) (Nθ rep : Set _)
      (Nω rep : Set _)| ≤ Real.sqrt (Real.log (4 * K₁ / δ) / (2 * (M₀ : ℝ))) +
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K₂ / δ) / (2 * (N : ℝ))) := by
    rw [diceValueOf_coe_eq_finset _ hNθ_ne hNω_ne, diceValueOf_coe_eq_finset _ hNθ_ne hNω_ne]
    refine (min_max_diff_le_finite hNθ_ne hNω_ne _ _).trans (Finset.sup'_le _ _ fun ⟨θ, ω⟩ h ↦ ?_)
    obtain ⟨hθ, hω⟩ := Finset.mem_product.mp h
    have h1 := hg1 ωs hωs.1 rep hrep θ hθ; have h2 := hg2 ωs hωs.2 rep hrep θ hθ ω hω
    rw [show 2 * K₁ / (δ / 2) = 4 * K₁ / δ by field_simp; ring] at h1
    rw [show 2 * K₂ / (δ / 2) = 4 * K₂ / δ by field_simp; ring] at h2
    rw [empiricalSpectralDICELagrangian_def, spectralDICELagrangian_def, add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    simpa only [semiEmpiricalSpectralDICELagrangian_def, spectralDICELagrangian_def,
      add_sub_add_left_eq_sub, mul_assoc] using h2
  have hsum_lip : ((1 - γ + Cpi * (1 + γ)) * Bφ) * (1 / Real.sqrt N) + (Bμ / (1 - γ)) *
      ((1 - γ) / Real.sqrt N) = (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
    field_simp [h1γ.ne']
  rw [spectralDICEEstimator_def]
  calc |diceValueOf (empiricalSpectralDICELagrangian r γ rep.1 rep.2 M₀ (fun j ↦ initSeq j ωs) N
          (fun i ↦ D i ωs)) (Θ rep) (Ω rep) - diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π
          πb rep.1 rep.2) (Θ rep) (Ω rep)|
      ≤ Real.sqrt (Real.log (4 * K₁ / δ) / (2 * (M₀ : ℝ))) +
          (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K₂ / δ) / (2 * (N : ℝ))) +
          (((1 - γ + Cpi * (1 + γ)) * Bφ) * (1 / Real.sqrt N) +
            (Bμ / (1 - γ)) * ((1 - γ) / Real.sqrt N)) :=
        abs_sub_le_iff.mpr ⟨by linarith [hde.1, hdp.2, (abs_sub_le_iff.mp hfin).1],
          by linarith [hde.2, hdp.1, (abs_sub_le_iff.mp hfin).2]⟩
    _ = Real.sqrt (Real.log (4 * K₁ / δ) / (2 * (M₀ : ℝ))) +
          (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K₂ / δ) / (2 * (N : ℝ))) +
          (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by rw [hsum_lip]
    _ ≤ Real.sqrt (Real.log (4 * K₁ / δ) / (2 * (M₀ : ℝ))) +
          (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K₂ / δ) / (2 * (N : ℝ))) +
          2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
        linarith [show 0 ≤ (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) by positivity]

/-- **Fully empirical uniform statistical error over `F` and continuous Remark 1 closed balls
(`thm:complexity_statistical_error`, `alg:main` form)**. -/
theorem complexity_statistical_error_uniform_family_fullEmpirical [MeasurableSpace S]
    [MeasurableSpace A] {Ωs : Type*} [MeasurableSpace Ωs] {Pm : Measure Ωs}
    [IsProbabilityMeasure Pm] {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ}
    {Cpi Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hCpi : 0 ≤ Cpi) (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ)
    (hBμ0 : 0 ≤ Bμ) (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF_ne : F.Nonempty) (hF_m : ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    let K₁ := (F.card : ℝ) * (1 + 2 * Rθ * Real.sqrt N) ^ d
    let K₂ := (F.card : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
      (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
    1 - δ ≤ Pm.real {ωs | ∀ rep ∈ F, |spectralDICEEstimator r γ rep.1 rep.2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ rep) (Ω rep) -
      diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) (Θ rep) (Ω rep)| ≤
      Real.sqrt (Real.log (4 * K₁ / δ) / (2 * (M₀ : ℝ))) +
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K₂ / δ) / (2 * (N : ℝ))) +
        2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N)} := by
  obtain ⟨bad, hm_bad, hbad_le, hgood⟩ :=
    complexity_statistical_error_uniform_family_fullEmpirical_bad hP hr hμ₀ hγ₀ hγ₁ hπ hπb hCpi hRθ
      hRω hBφ0 hBμ0 F hF_ne hF_m hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep
      hI_law hD_m hD_indep hD_law hδ
  have hsum := (measureReal_add_measureReal_compl₀ (μ := Pm) hm_bad.nullMeasurableSet).trans
    probReal_univ
  exact (by linarith : 1 - δ ≤ Pm.real badᶜ).trans (measureReal_mono fun ωs hωs ↦ hgood ωs hωs)

end StatisticalError

end Papers.arxiv_2410_17538

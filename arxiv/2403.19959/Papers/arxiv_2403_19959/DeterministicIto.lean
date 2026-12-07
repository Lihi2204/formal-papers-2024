module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Deterministic-Integrand Itô Integrals and Bivariate Gaussian Conditioning

Foundational Gaussian and moment infrastructure for deterministic-integrand Brownian Itô
integrals `∫_{t₀}^t E(s) dW_s` and bivariate Gaussian conditional distributions supporting
Section 2 (Lemma 1 and Lemma 2) of Adjibi et al., *Exact Solutions of
Stochastic Burgers-KdV Equation with Variable Coefficients* (`arXiv:2403.19959v1`).

## Main declarations

* `Papers.arxiv_2403_19959.brownianIntegrable_deterministic_of_measurable_bdd`,
  `Papers.arxiv_2403_19959.brownianIntegrable_deterministic`,
  `Papers.arxiv_2403_19959.locallyBounded_of_continuous`
* `Papers.arxiv_2403_19959.deterministicItoIntegral`,
  `Papers.arxiv_2403_19959.integral_deterministicItoIntegral`,
  `Papers.arxiv_2403_19959.integral_mul_deterministicItoIntegral`,
  `Papers.arxiv_2403_19959.variance_deterministicItoIntegral`,
  `Papers.arxiv_2403_19959.covariance_deterministicItoIntegral_brownian`,
  `Papers.arxiv_2403_19959.covariance_indep_deterministicItoIntegral`
* `Papers.arxiv_2403_19959.hasGaussianLaw_init_prod_deterministicIto_finset`,
  `Papers.arxiv_2403_19959.hasGaussianLaw_itoIntegral_deterministic_finset`,
  `Papers.arxiv_2403_19959.isGaussianProcess_itoIntegral_deterministic`,
  `Papers.arxiv_2403_19959.isGaussianProcess_deterministicItoIntegral`,
  `Papers.arxiv_2403_19959.hasGaussianLaw_brownian_prod_deterministicItoIntegral`
* `Papers.arxiv_2403_19959.condDistrib_gaussianReal_of_jointGaussian`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`, Section 2):
  Gaussian process, moment, covariance, and conditional-law prerequisites for Lemma 1
  (lines 203–228) and Lemma 2 (lines 261–307).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19959

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

/-! ### Section 1: Deterministic-Integrand Itô Integral API -/

section DeterministicIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Every continuous function on `ℝ≥0` is bounded on `(0, T]` for every `T : ℝ≥0`. -/
theorem locallyBounded_of_continuous {E : ℝ≥0 → ℝ} (hE : Continuous E) :
    ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C := fun T ↦ by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hE.continuousOn
  exact ⟨C, fun t ht ↦ hC t (Ioc_subset_Icc_self ht)⟩

private lemma intervalIntegrable_toNNReal_of_measurable_bdd {E : ℝ≥0 → ℝ}
    (hE : Measurable E) (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C)
    (a b : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ E s.toNNReal) volume (a : ℝ) (b : ℝ) := by
  obtain ⟨C, hC⟩ := hE_bdd (max a b)
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc (a : ℝ) (b : ℝ))) := ⟨by simp⟩
  refine (integrable_const (max C 0)).mono'
    ((hE.comp measurable_real_toNNReal).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  have hs_pos : 0 < s := by
    rcases mem_uIoc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact a.coe_nonneg.trans_lt h1
    · exact b.coe_nonneg.trans_lt h1
  have hs_le : s ≤ ((max a b : ℝ≥0) : ℝ) := by
    rcases mem_uIoc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.trans (NNReal.coe_le_coe.mpr (le_max_right a b))
    · exact h2.trans (NNReal.coe_le_coe.mpr (le_max_left a b))
  have hs_mem : s.toNNReal ∈ Ioc 0 (max a b) :=
    ⟨Real.toNNReal_pos.mpr hs_pos, Real.toNNReal_le_iff_le_coe.mpr hs_le⟩
  simpa [Real.norm_eq_abs] using (hC s.toNNReal hs_mem).trans (le_max_left C 0)

/-- A measurable deterministic integrand bounded on `(0, T]` for every `T : ℝ≥0` belongs to
`TauCeti.BrownianIntegrable`. -/
theorem brownianIntegrable_deterministic_of_measurable_bdd [IsFiniteMeasure P]
    {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hbdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ E t) where
  isStronglyPredictable := (hE.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  memLp T := by
    obtain ⟨C, hC⟩ := hbdd T
    have hpred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ E t) :=
      (hE.comp ℱ.measurable_fst_predictable).stronglyMeasurable
    have hasm : AEStronglyMeasurable (Function.uncurry fun t (_ : Ω) ↦ E t)
        (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hae_fst : ∀ᵐ t ∂((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)),
        t ∈ Ioc 0 T := by
      rw [NNReal.comap_volume_restrict_Ioc T, ← nnvolume_def]
      exact ae_restrict_mem measurableSet_Ioc
    refine MemLp.of_bound hasm (max C 0) ((Measure.quasiMeasurePreserving_fst.ae hae_fst).mono
      fun p hp ↦ ?_)
    change |E p.1| ≤ max C 0
    exact (hC p.1 hp).trans (le_max_left C 0)

/-- Every continuous deterministic function `E : ℝ≥0 → ℝ` belongs to
`TauCeti.BrownianIntegrable`. -/
theorem brownianIntegrable_deterministic [IsFiniteMeasure P] {E : ℝ≥0 → ℝ} (hE : Continuous E) :
    BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ E t) :=
  brownianIntegrable_deterministic_of_measurable_bdd hE.measurable (locallyBounded_of_continuous hE)

/-- Deterministic-integrand Itô stochastic integral `∫_{t₀}^t E(s) dW_s`, defined as the
increment `hW.itoIntegral (fun s _ ↦ E s) t ω - hW.itoIntegral (fun s _ ↦ E s) t₀ ω`. -/
@[nolint defsWithUnderscore]
def deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (E : ℝ≥0 → ℝ) (t₀ t : ℝ≥0) (ω : Ω) : ℝ :=
  hW.itoIntegral (fun s _ ↦ E s) t ω - hW.itoIntegral (fun s _ ↦ E s) t₀ ω

/-- Unapplied definitional equality for `deterministicItoIntegral`. -/
theorem deterministicItoIntegral_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (E : ℝ≥0 → ℝ) (t₀ : ℝ≥0) :
    deterministicItoIntegral hW E t₀ =
      fun t ω ↦ hW.itoIntegral (fun s _ ↦ E s) t ω - hW.itoIntegral (fun s _ ↦ E s) t₀ ω := by rfl

/-- Pointwise increment formula for `deterministicItoIntegral`. -/
theorem deterministicItoIntegral_apply (hW : IsFilteredPreBrownianReal ℱ W P)
    (E : ℝ≥0 → ℝ) (t₀ t : ℝ≥0) (ω : Ω) :
    deterministicItoIntegral hW E t₀ t ω =
      hW.itoIntegral (fun s _ ↦ E s) t ω - hW.itoIntegral (fun s _ ↦ E s) t₀ ω := by rfl

/-- At `t = t₀`, `deterministicItoIntegral` vanishes identically. -/
@[simp]
theorem deterministicItoIntegral_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (E : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    deterministicItoIntegral hW E t₀ t₀ ω = 0 :=
  sub_self _

/-- Additivity of `deterministicItoIntegral` over adjacent time intervals. -/
theorem deterministicItoIntegral_add_adjacent (hW : IsFilteredPreBrownianReal ℱ W P)
    (E : ℝ≥0 → ℝ) (t₀ t₁ t₂ : ℝ≥0) (ω : Ω) :
    deterministicItoIntegral hW E t₀ t₁ ω + deterministicItoIntegral hW E t₁ t₂ ω =
      deterministicItoIntegral hW E t₀ t₂ ω := by
  dsimp only [deterministicItoIntegral]; ring

/-- Starting at `t₀ = 0`, `deterministicItoIntegral hW E 0` is strongly predictable on `ℱ`. -/
theorem isStronglyPredictable_deterministicItoIntegral_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) :
    IsStronglyPredictable ℱ (deterministicItoIntegral hW E 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE hE_bdd
  have hpred := hW.isStronglyPredictable_itoIntegral hc hbi
  have h0_pred : IsStronglyPredictable ℱ (fun _ ω ↦ hW.itoIntegral (fun s _ ↦ E s) 0 ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr
      (hpred.stronglyAdapted 0)).isStronglyPredictable
  exact hpred.sub h0_pred

/-- Almost every sample path `t ↦ deterministicItoIntegral hW E t₀ t ω` is continuous. -/
theorem ae_continuous_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (t₀ : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ deterministicItoIntegral hW E t₀ t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE hE_bdd
  exact (hW.ae_continuous_itoIntegral hc hbi).mono fun _ hω ↦ hω.sub continuous_const

/-- `deterministicItoIntegral hW E t₀ t` belongs to `L²(P)`. -/
theorem memLp_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (t₀ t : ℝ≥0) :
    MemLp (deterministicItoIntegral hW E t₀ t) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE hE_bdd
  exact (hW.memLp_itoIntegral hc hbi t).sub (hW.memLp_itoIntegral hc hbi t₀)

/-- `deterministicItoIntegral hW E t₀ t` is `P`-integrable. -/
theorem integrable_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (t₀ t : ℝ≥0) :
    Integrable (deterministicItoIntegral hW E t₀ t) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t).integrable one_le_two

/-- Every deterministic-integrand Itô integral has expectation zero. -/
theorem integral_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (t₀ t : ℝ≥0) :
    ∫ ω, deterministicItoIntegral hW E t₀ t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE hE_bdd
  dsimp only [deterministicItoIntegral]
  rw [integral_sub ((hW.memLp_itoIntegral hc hbi t).integrable one_le_two)
      ((hW.memLp_itoIntegral hc hbi t₀).integrable one_le_two),
    hW.integral_itoIntegral_eq_zero hc hbi t,
    hW.integral_itoIntegral_eq_zero hc hbi t₀, sub_zero]

private lemma integral_itoIntegral_mul_martingale_sub_eq_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    ∫ ω, hW.itoIntegral H t₀ ω * (hW.itoIntegral K t ω - hW.itoIntegral K t₀ ω) ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M₁ := hW.itoIntegral H t₀; let M₂ := hW.itoIntegral K
  have hM₂ := hW.martingale_itoIntegral hc hK
  have hS : MemLp M₁ 2 P := hW.memLp_itoIntegral hc hH t₀
  have hD : MemLp (M₂ t - M₂ t₀) 2 P :=
    (hW.memLp_itoIntegral hc hK t).sub (hW.memLp_itoIntegral hc hK t₀)
  have hD0 : P[M₂ t - M₂ t₀ | ℱ t₀] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ t₀) (hM₂.integrable t) (hM₂.integrable t₀),
      hM₂.condExp_ae_eq ht] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le t₀) (hM₂.stronglyAdapted t₀) (hM₂.integrable t₀)] at h1
    dsimp [M₂] at h1 ⊢; linarith
  have hpull : P[M₁ * (M₂ t - M₂ t₀) | ℱ t₀] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ t₀)
        ((hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted t₀)
        (hS.integrable_mul hD) ((hM₂.integrable t).sub (hM₂.integrable t₀)), hD0] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  exact (integral_condExp (ℱ.le t₀)).symm.trans ((integral_congr_ae hpull).trans (by simp))

/-- Itô covariance identity for two deterministic-integrand Itô integrals on `[t₀, t]`. -/
theorem integral_mul_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E₁ E₂ : ℝ≥0 → ℝ}
    (hE₁ : Measurable E₁) (hE₁_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E₁ t| ≤ C)
    (hE₂ : Measurable E₂) (hE₂_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E₂ t| ≤ C)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    ∫ ω, deterministicItoIntegral hW E₁ t₀ t ω * deterministicItoIntegral hW E₂ t₀ t ω ∂P =
      ∫ s in (t₀ : ℝ)..(t : ℝ), E₁ s.toNNReal * E₂ s.toNNReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE₁ hE₁_bdd
  have h2 := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE₂ hE₂_bdd
  let M₁ := hW.itoIntegral (fun s _ ↦ E₁ s); let M₂ := hW.itoIntegral (fun s _ ↦ E₂ s)
  have hM₁_t := hW.memLp_itoIntegral hc h1 t; have hM₁_t₀ := hW.memLp_itoIntegral hc h1 t₀
  have hM₂_t := hW.memLp_itoIntegral hc h2 t; have hM₂_t₀ := hW.memLp_itoIntegral hc h2 t₀
  have h_orth1 : ∫ ω, M₁ t₀ ω * (M₂ t ω - M₂ t₀ ω) ∂P = 0 :=
    integral_itoIntegral_mul_martingale_sub_eq_zero hW hc h1 h2 ht
  have h_orth2 : ∫ ω, (M₁ t ω - M₁ t₀ ω) * M₂ t₀ ω ∂P = 0 :=
    (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)).trans
      (integral_itoIntegral_mul_martingale_sub_eq_zero hW hc h2 h1 ht)
  have h_id : (fun ω ↦ deterministicItoIntegral hW E₁ t₀ t ω *
      deterministicItoIntegral hW E₂ t₀ t ω) =
      ((M₁ t * M₂ t - M₁ t₀ * M₂ t₀) -
        (M₁ t₀ * (M₂ t - M₂ t₀) + (M₁ t - M₁ t₀) * M₂ t₀)) := by
    ext ω; dsimp [deterministicItoIntegral, M₁, M₂]; ring
  rw [h_id, integral_sub' ((hM₁_t.integrable_mul hM₂_t).sub (hM₁_t₀.integrable_mul hM₂_t₀))
      ((hM₁_t₀.integrable_mul (hM₂_t.sub hM₂_t₀)).add ((hM₁_t.sub hM₁_t₀).integrable_mul hM₂_t₀)),
    integral_sub' (hM₁_t.integrable_mul hM₂_t) (hM₁_t₀.integrable_mul hM₂_t₀),
    integral_add' (hM₁_t₀.integrable_mul (hM₂_t.sub hM₂_t₀))
      ((hM₁_t.sub hM₁_t₀).integrable_mul hM₂_t₀)]
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [h_orth1, h_orth2, add_zero, sub_zero,
    hW.integral_mul_itoIntegral hc h1 h2 t, hW.integral_mul_itoIntegral hc h1 h2 t₀,
    integral_prod (fun p : ℝ≥0 × Ω ↦ E₁ p.1 * E₂ p.1)
      ((h1.memLp_timeMeasure t).integrable_mul (h2.memLp_timeMeasure t)),
    integral_prod (fun p : ℝ≥0 × Ω ↦ E₁ p.1 * E₂ p.1)
      ((h1.memLp_timeMeasure t₀).integrable_mul (h2.memLp_timeMeasure t₀))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_timeMeasure_eq_setIntegral]
  have hprod_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |E₁ s * E₂ s| ≤ C := fun T ↦ by
    obtain ⟨C₁, hC₁⟩ := hE₁_bdd T; obtain ⟨C₂, hC₂⟩ := hE₂_bdd T
    refine ⟨max C₁ 0 * max C₂ 0, fun s hs ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hC₁ s hs).trans (le_max_left _ _)) ((hC₂ s hs).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hint : ∀ a b : ℝ≥0,
      IntervalIntegrable (fun s : ℝ ↦ E₁ s.toNNReal * E₂ s.toNNReal) volume (a : ℝ) (b : ℝ) :=
    fun a b ↦ intervalIntegrable_toNNReal_of_measurable_bdd (hE₁.mul hE₂) hprod_bdd a b
  rw [← intervalIntegral.integral_of_le t.coe_nonneg,
    ← intervalIntegral.integral_of_le t₀.coe_nonneg,
    ← NNReal.coe_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₀) (hint t₀ t)]
  ring

/-- Variance of a deterministic-integrand Itô integral on `[t₀, t]`. -/
theorem variance_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    Var[deterministicItoIntegral hW E t₀ t; P] = ∫ s in (t₀ : ℝ)..(t : ℝ), (E s.toNNReal) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [variance_eq_integral (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t).aemeasurable,
    integral_deterministicItoIntegral hW hc hE hE_bdd t₀ t]
  simp_rw [sub_zero, sq]
  exact integral_mul_deterministicItoIntegral hW hc hE hE_bdd hE hE_bdd ht

/-- Covariance between `deterministicItoIntegral hW E t₀ t` and `W t` for `t₀ ≤ t`. -/
theorem covariance_deterministicItoIntegral_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    cov[deterministicItoIntegral hW E t₀ t, W t; P] = ∫ s in (t₀ : ℝ)..(t : ℝ), E s.toNNReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc1 : Continuous (fun _ : ℝ≥0 ↦ (1 : ℝ)) := continuous_const
  have hb1 : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |(1 : ℝ)| ≤ C :=
    locallyBounded_of_continuous hc1
  have h1 := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hc1
  have hE_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE hE_bdd
  have hW_eq : W t =ᵐ[P] deterministicItoIntegral hW (fun _ ↦ 1) 0 t := by
    filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval t,
      hW.itoIntegral_zero_ae_eq hc h1] with ω h1ω h0ω
    change W t ω = hW.itoIntegral (fun _ _ ↦ 1) t ω - hW.itoIntegral (fun _ _ ↦ 1) 0 ω
    have h1_eq : (1 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ (1 : ℝ) := rfl
    rw [h1_eq] at h1ω; rw [h1ω, h0ω, Pi.zero_apply, sub_zero]
  have hsplit : deterministicItoIntegral hW (fun _ ↦ 1) 0 t =
      deterministicItoIntegral hW (fun _ ↦ 1) 0 t₀ +
        deterministicItoIntegral hW (fun _ ↦ 1) t₀ t :=
    funext fun ω ↦ (deterministicItoIntegral_add_adjacent hW (fun _ ↦ 1) 0 t₀ t ω).symm
  have hW_lp : MemLp (W t) 2 P := (hW.hasLaw_eval t).hasGaussianLaw.memLp_two
  have hcov_congr : cov[deterministicItoIntegral hW E t₀ t, W t; P] =
      cov[deterministicItoIntegral hW E t₀ t, deterministicItoIntegral hW (fun _ ↦ 1) 0 t; P] := by
    rw [covariance_eq_sub (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t) hW_lp,
      covariance_eq_sub (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t)
        (memLp_deterministicItoIntegral hW hc measurable_const hb1 0 t),
      integral_deterministicItoIntegral hW hc hE hE_bdd t₀ t,
      zero_mul, sub_zero, zero_mul, sub_zero]
    exact integral_congr_ae (hW_eq.mono fun ω hω ↦ by simp only [Pi.mul_apply, hω])
  rw [hcov_congr, hsplit,
    covariance_add_right (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t)
      (memLp_deterministicItoIntegral hW hc measurable_const hb1 0 t₀)
      (memLp_deterministicItoIntegral hW hc measurable_const hb1 t₀ t),
    covariance_eq_sub (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t)
      (memLp_deterministicItoIntegral hW hc measurable_const hb1 0 t₀),
    covariance_eq_sub (memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t)
      (memLp_deterministicItoIntegral hW hc measurable_const hb1 t₀ t),
    integral_deterministicItoIntegral hW hc hE hE_bdd t₀ t, zero_mul, sub_zero, zero_mul, sub_zero]
  have horth0 : ∫ ω, deterministicItoIntegral hW E t₀ t ω *
      deterministicItoIntegral hW (fun _ ↦ 1) 0 t₀ ω ∂P = 0 := by
    have hae : (fun ω ↦ deterministicItoIntegral hW E t₀ t ω *
        deterministicItoIntegral hW (fun _ ↦ 1) 0 t₀ ω) =ᵐ[P]
        fun ω ↦ hW.itoIntegral (fun _ _ ↦ (1 : ℝ)) t₀ ω *
          (hW.itoIntegral (fun s _ ↦ E s) t ω - hW.itoIntegral (fun s _ ↦ E s) t₀ ω) := by
      filter_upwards [hW.itoIntegral_zero_ae_eq hc h1] with ω hω
      dsimp only [deterministicItoIntegral]; rw [hω, Pi.zero_apply, sub_zero, mul_comm]
    rw [integral_congr_ae hae]
    exact integral_itoIntegral_mul_martingale_sub_eq_zero hW hc h1 hE_bi ht
  change (∫ ω, (deterministicItoIntegral hW E t₀ t *
      deterministicItoIntegral hW (fun _ ↦ 1) 0 t₀) ω ∂P) +
    (∫ ω, (deterministicItoIntegral hW E t₀ t *
      deterministicItoIntegral hW (fun _ ↦ 1) t₀ t) ω ∂P) = _
  simp only [Pi.mul_apply, horth0, zero_add]
  have hmul := integral_mul_deterministicItoIntegral hW hc hE hE_bdd measurable_const hb1 ht
  simpa only [mul_one] using hmul

end DeterministicIto

/-! ### Section 2: Joint Gaussianity & 2D Gaussian Conditional Distribution -/

section GaussianConditional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Translating a Gaussian random vector by a deterministic constant preserves `HasGaussianLaw`. -/
theorem hasGaussianLaw_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Y : Ω → E} (hY : HasGaussianLaw Y P) (c : E) :
    HasGaussianLaw (fun ω ↦ Y ω + c) P where
  aemeasurable := hY.aemeasurable.add_const c
  isGaussian_map := by
    have := hY.isGaussian_map
    change IsGaussian (P.map ((· + c) ∘ Y))
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    exact inferInstance

/-- Expectation `P[W t] = 0` of a filtered Brownian motion at any time `t`. -/
theorem integral_brownian_eval (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0) :
    P[W t] = 0 := by
  have := (hW.hasLaw_eval t).isProbabilityMeasure
  have hm := integral_map (hW.hasLaw_eval t).aemeasurable
    (measurable_id' (α := ℝ)).aestronglyMeasurable
  rw [(hW.hasLaw_eval t).map_eq, integral_id_gaussianReal] at hm
  exact hm.symm

/-- Variance `Var[W t; P] = t` of a filtered Brownian motion at any time `t`. -/
theorem variance_brownian_eval (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0) :
    Var[W t; P] = (t : ℝ) := by
  rw [← variance_id_map (hW.hasLaw_eval t).aemeasurable, (hW.hasLaw_eval t).map_eq,
     variance_id_gaussianReal]

private lemma abs_integral_le_eLpNorm_two [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 2 P) : |P[f]| ≤ (eLpNorm f 2 P).toReal :=
  (norm_integral_le_integral_norm f).trans (by
    have hnn : 0 ≤ ∫ x, ‖f x‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [← ENNReal.toReal_ofReal hnn,
      ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable one_le_two),
      ← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))

private lemma integral_sq_eq_eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h1 := hf.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    RCLike.ofReal_real_eq_id, id_eq] at h1
  have hnn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
    rw [← Real.eNorm_eq_ofReal hnn, ← h1, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  rw [← ENNReal.toReal_ofReal hnn, h2, ENNReal.toReal_pow]

private noncomputable def dyadicDetGrid (T : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  min ((j : ℝ≥0) * T / 2 ^ m) T

private lemma dyadicDetGrid_mono (T : ℝ≥0) (m : ℕ) :
    MonotoneOn (dyadicDetGrid T m) (Set.Iic (2 ^ m)) := fun _ _ _ _ hij ↦
  min_le_min_right T (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le)

private lemma tendsto_simpleHolding_deterministic {E : ℝ≥0 → ℝ} (hE : Continuous E) (T : ℝ≥0)
    {u : ℝ≥0} (hu : u ∈ Ioc 0 T) (ω : Ω) :
    Tendsto (fun m ↦ simpleHolding (dyadicDetGrid T m) (2 ^ m)
      (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) u ω) atTop (𝓝 (E u)) := by
  have hu_pos : (0 : ℝ) < u := NNReal.coe_pos.mpr hu.1
  have hT_pos : (0 : ℝ) < T := hu_pos.trans_le (NNReal.coe_le_coe.mpr hu.2)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hE_at⟩ := Metric.continuousAt_iff.mp (hE.continuousAt (x := u)) ε hε
  have htend : Tendsto (fun m : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa [one_div_pow, div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (T : ℝ)
  filter_upwards [htend.eventually (Iio_mem_nhds hδ)] with m hm
  let x : ℝ := (u : ℝ) / (T : ℝ) * (2 : ℝ) ^ m
  have hx_pos : 0 < x := mul_pos (div_pos hu_pos hT_pos) (by positivity)
  have hx_le : x ≤ (2 : ℝ) ^ m := by
    have : (u : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hT_pos).mpr (NNReal.coe_le_coe.mpr hu.2)
    calc x = (u : ℝ) / (T : ℝ) * (2 : ℝ) ^ m := rfl
      _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (2 : ℝ) ^ m := one_mul _
  have hceil_pos : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx_pos
  have hceil_le : ⌈x⌉₊ ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
  let j : ℕ := ⌈x⌉₊ - 1
  have hj_lt : j < 2 ^ m := by omega
  have hceil_eq : ⌈x⌉₊ = j + 1 := (Nat.sub_add_cancel hceil_pos).symm
  have hceil_bounds := (Nat.ceil_eq_iff (a := x) (n := j + 1) (by omega)).mp hceil_eq
  have hj_le_T : (j : ℝ≥0) * T / 2 ^ m ≤ T := by
    rw [div_le_iff₀ (by positivity), mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) zero_le
  have hj1_le_T : ((j + 1 : ℕ) : ℝ≥0) * T / 2 ^ m ≤ T := by
    rw [div_le_iff₀ (by positivity), mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hceil_eq ▸ hceil_le)) zero_le
  have hmem_Ioc : u ∈ Ioc (dyadicDetGrid T m j) (dyadicDetGrid T m (j + 1)) := by
    simp only [dyadicDetGrid, min_eq_left hj_le_T, min_eq_left hj1_le_T, Set.mem_Ioc,
      ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have hcb1 : (j : ℝ) < (u : ℝ) / (T : ℝ) * (2 : ℝ) ^ m := by
        simpa [Nat.add_sub_cancel] using hceil_bounds.1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hT_pos] at hcb1
      linarith
    · rw [le_div_iff₀ (by positivity)]
      have hcb2 : (u : ℝ) / (T : ℝ) * (2 : ℝ) ^ m ≤ ((j + 1 : ℕ) : ℝ) := hceil_bounds.2
      rw [div_mul_eq_mul_div, div_le_iff₀ hT_pos] at hcb2
      linarith
  rw [simpleHolding_of_mem_Ioc (dyadicDetGrid_mono T m) hj_lt hmem_Ioc]
  refine hE_at ?_
  rw [dist_comm, NNReal.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hmem_Ioc.1.le))]
  have hstep : (dyadicDetGrid T m (j + 1) : ℝ) - (dyadicDetGrid T m j : ℝ) =
      (T : ℝ) / (2 : ℝ) ^ m := by
    rw [dyadicDetGrid, dyadicDetGrid, min_eq_left hj1_le_T, min_eq_left hj_le_T]
    push_cast
    ring
  linarith [NNReal.coe_le_coe.mpr hmem_Ioc.2]

private lemma tendsto_simpleGains_deterministic {E : ℝ≥0 → ℝ} (hE : Continuous E)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) :
    Tendsto (fun m ↦ eLpNorm (simpleGains (dyadicDetGrid T m) (2 ^ m)
      (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) W T -
      hW.itoIntegral (fun s _ ↦ E s) T) 2 P) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hE
  refine (hW.isBrownianItoIntegral_itoIntegral hc hbi).tendsto_simpleGains T
    (fun m ↦ 2 ^ m) (dyadicDetGrid T) (fun m j _ ↦ E (dyadicDetGrid T m j))
    (dyadicDetGrid_mono T) (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ memLp_const _) ?_
  by_cases hT : T = 0
  · subst hT; simp [timeMeasure_zero]
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hE.continuousOn
  have hhold_lp (m : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ simpleHolding (dyadicDetGrid T m) (2 ^ m)
      (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2 - E p.1) 2 ((timeMeasure T).prod P) :=
     ((brownianIntegrable_simpleHolding (P := P) (ℱ := ℱ) (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ memLp_const _)).memLp_timeMeasure T).sub (hbi.memLp_timeMeasure T)
  have hsq_tendsto : Tendsto (fun m ↦ ∫ p : ℝ≥0 × Ω, (simpleHolding (dyadicDetGrid T m) (2 ^ m)
      (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2 - E p.1) ^ 2 ∂((timeMeasure T).prod P))
      atTop (𝓝 0) := by
    rw [← integral_zero (μ := (timeMeasure T).prod P) (ℝ≥0 × Ω) ℝ]
    have hae_Ioc : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc 0 T := by
      refine Measure.quasiMeasurePreserving_fst.ae ?_
      rw [timeMeasure_def, ← nnvolume_def]; exact ae_restrict_mem measurableSet_Ioc
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * max C 0) ^ 2)
      (fun m ↦ ((hhold_lp m).aestronglyMeasurable.pow 2)) (integrable_const _)
      (fun m ↦ hae_Ioc.mono fun p hp ↦ ?_) (hae_Ioc.mono fun p hp ↦ ?_)
    · change ‖(simpleHolding (dyadicDetGrid T m) (2 ^ m)
        (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2 - E p.1) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb1 : |simpleHolding (dyadicDetGrid T m) (2 ^ m)
          (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2| ≤ max C 0 := by
        simp only [simpleHolding_def]
        by_cases hex : ∃ j ∈ Finset.range (2 ^ m),
            p.1 ∈ Ioc (dyadicDetGrid T m j) (dyadicDetGrid T m (j + 1))
        · obtain ⟨j₀, hj₀, hmem₀⟩ := hex
          have hj₀_lt : j₀ < 2 ^ m := Finset.mem_range.mp hj₀
          rw [Finset.sum_eq_single j₀
            (fun j hj hne' ↦ indicator_of_notMem (fun hmem ↦ hne' (by
              have hj_lt' : j < 2 ^ m := Finset.mem_range.mp hj
              rcases lt_or_gt_of_ne hne' with hlt | hgt
              · exact absurd hmem₀.1 (not_lt_of_ge (hmem.2.trans
                  (dyadicDetGrid_mono T m
                    (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hlt).trans hj₀_lt.le))
                    (Set.mem_Iic.mpr hj₀_lt.le) (Nat.succ_le_of_lt hlt))))
              · exact absurd hmem.1 (not_lt_of_ge (hmem₀.2.trans
                  (dyadicDetGrid_mono T m
                    (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hgt).trans hj_lt'.le))
                    (Set.mem_Iic.mpr hj_lt'.le) (Nat.succ_le_of_lt hgt)))))) _)
            (fun hc' ↦ absurd hj₀ hc'), indicator_of_mem hmem₀]
          exact (hC _ ⟨zero_le, min_le_right _ T⟩).trans (le_max_left C 0)
        · push Not at hex
          rw [Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hex j hj) _, abs_zero]
          exact le_max_right C 0
      have hb2 : |E p.1| ≤ max C 0 := (hC p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left C 0)
      exact (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
    · have ht0 := (tendsto_simpleHolding_deterministic hE T hp p.2).sub
        (tendsto_const_nhds (x := E p.1))
      rw [sub_self] at ht0
      have ht2 := ht0.pow 2
      simpa only [zero_pow two_ne_zero] using ht2
  have h_eq (m : ℕ) : eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (dyadicDetGrid T m) (2 ^ m)
      (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2 - E p.1) 2 ((timeMeasure T).prod P) =
      ENNReal.ofReal (√(∫ p : ℝ≥0 × Ω, (simpleHolding (dyadicDetGrid T m) (2 ^ m)
        (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2 - E p.1) ^ 2
        ∂((timeMeasure T).prod P))) := by
    rw [integral_sq_eq_eLpNorm_two_sq (hhold_lp m), Real.sqrt_sq ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hhold_lp m).eLpNorm_ne_top]
  simp_rw [h_eq]
  have ht_sqrt : Tendsto (fun m ↦ √(∫ p : ℝ≥0 × Ω, (simpleHolding (dyadicDetGrid T m) (2 ^ m)
      (fun j (_ : Ω) ↦ E (dyadicDetGrid T m j)) p.1 p.2 - E p.1) ^ 2
      ∂((timeMeasure T).prod P))) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rwa [Real.sqrt_zero] at hcomp
  simpa using ENNReal.tendsto_ofReal ht_sqrt

private lemma tendsto_covariance_right_of_tendsto_eLpNorm_two [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {Ym : ℕ → Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hYm : ∀ m, MemLp (Ym m) 2 P)
    (hconv : Tendsto (fun m ↦ eLpNorm (Ym m - Y) 2 P) atTop (𝓝 0)) :
    Tendsto (fun m ↦ cov[X, Ym m; P]) atTop (𝓝 cov[X, Y; P]) := by
  have hreal : Tendsto (fun m ↦ (eLpNorm (Ym m - Y) 2 P).toReal) atTop (𝓝 0) :=
    ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hconv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hreal.const_mul (2 * (eLpNorm X 2 P).toReal))
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [← covariance_sub_right hX (hYm m) hY, Real.norm_eq_abs,
    covariance_eq_sub hX ((hYm m).sub hY)]
  have h2_eq : ENNReal.ofReal 2 = 2 := by norm_num
  have hX' : MemLp X (ENNReal.ofReal 2) P := h2_eq.symm ▸ hX
  have hD' : MemLp (Ym m - Y) (ENNReal.ofReal 2) P := h2_eq.symm ▸ (hYm m).sub hY
  have hmul : ∫ ω, |(X * (Ym m - Y)) ω| ∂P ≤
      (eLpNorm X 2 P).toReal * (eLpNorm (Ym m - Y) 2 P).toReal := by
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hX' hD'
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, integral_sq_eq_eLpNorm_two_sq hX,
      integral_sq_eq_eLpNorm_two_sq ((hYm m).sub hY)] at hh
    have hx_pow : ((eLpNorm X 2 P).toReal ^ 2) ^ (1 / (2 : ℝ)) = (eLpNorm X 2 P).toReal := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
    have hd_pow :
        ((eLpNorm (Ym m - Y) 2 P).toReal ^ 2) ^ (1 / (2 : ℝ)) =
          (eLpNorm (Ym m - Y) 2 P).toReal := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [hx_pow, hd_pow] at hh
    simpa only [Pi.mul_apply, abs_mul] using hh
  have hprod : |P[X] * P[Ym m - Y]| ≤
      (eLpNorm X 2 P).toReal * (eLpNorm (Ym m - Y) 2 P).toReal := by
    rw [abs_mul]; exact mul_le_mul (abs_integral_le_eLpNorm_two hX)
      (abs_integral_le_eLpNorm_two ((hYm m).sub hY)) (abs_nonneg _) ENNReal.toReal_nonneg
  have habs_int : |P[X * (Ym m - Y)]| ≤ ∫ ω, |(X * (Ym m - Y)) ω| ∂P :=
    abs_integral_le_integral_abs
  have htri : |P[X * (Ym m - Y)] - P[X] * P[Ym m - Y]| ≤
      |P[X * (Ym m - Y)]| + |P[X] * P[Ym m - Y]| := abs_sub _ _
  linarith

private lemma exists_seq_continuous_tendsto_itoIntegral_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (T : ℝ≥0) :
    ∃ Em : ℕ → ℝ≥0 → ℝ, (∀ m, Continuous (Em m)) ∧
      ∀ s : ℝ≥0, s ≤ T →
        Tendsto (fun m ↦ eLpNorm (hW.itoIntegral (fun r _ ↦ Em m r) s -
          hW.itoIntegral (fun r _ ↦ E r) s) 2 P) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hE_bdd T
  let f : ℝ → ℝ := Set.indicator (Ioc 0 (T : ℝ)) (fun r ↦ E r.toNNReal)
  have hf_meas : Measurable f := (hE.comp measurable_real_toNNReal).indicator measurableSet_Ioc
  have : IsFiniteMeasure (volume.restrict (Ioc 0 (T : ℝ))) := ⟨by simp⟩
  have hf_sub : MemLp (fun r : ℝ ↦ E r.toNNReal) 2 (volume.restrict (Ioc 0 (T : ℝ))) := by
    refine MemLp.of_bound (hE.comp measurable_real_toNNReal).aestronglyMeasurable (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r.toNNReal ∈ Ioc 0 T :=
      ⟨Real.toNNReal_pos.mpr hr.1, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    simpa [Real.norm_eq_abs] using (hC r.toNNReal hr_mem).trans (le_max_left C 0)
  have hf_lp : MemLp f 2 volume := by
    rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    exact hf_sub.eLpNorm_lt_top
  have hstep (m : ℕ) : ∃ g : ℝ → ℝ, Continuous g ∧
      eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    obtain ⟨g, -, hle, hg_cont, -⟩ := hf_lp.exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ε := ENNReal.ofReal (1 / ((m : ℝ) + 1))) (by positivity)
    exact ⟨g, hg_cont, hle⟩
  choose gm hgm_cont hgm_le using hstep
  refine ⟨fun m t ↦ gm m (t : ℝ), fun m ↦ (hgm_cont m).comp NNReal.continuous_coe, fun s hs ↦ ?_⟩
  have hE_bi := brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P) hE hE_bdd
  have hbound (m : ℕ) : eLpNorm (hW.itoIntegral (fun r _ ↦ gm m (r : ℝ)) s -
      hW.itoIntegral (fun r _ ↦ E r) s) 2 P ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    have hEm_cont : Continuous (fun r : ℝ≥0 ↦ gm m (r : ℝ)) :=
      (hgm_cont m).comp NNReal.continuous_coe
    have hEm_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P) hEm_cont
    have hdiff_bi : BrownianIntegrable ℱ P (fun r _ ↦ gm m (r : ℝ) - E r) := hEm_bi.sub hE_bi
    have hae : hW.itoIntegral (fun r _ ↦ gm m (r : ℝ)) s - hW.itoIntegral (fun r _ ↦ E r) s =ᵐ[P]
        hW.itoIntegral (fun r _ ↦ gm m (r : ℝ) - E r) s :=
      ((hW.itoIntegral_sub_indist hc hEm_bi hE_bi).ae_eq_eval s).symm
    rw [eLpNorm_congr_ae hae]
    have hdiff_lp := hW.memLp_itoIntegral hc hdiff_bi s
    have hint_P : ∫ ω, (hW.itoIntegral (fun r _ ↦ gm m (r : ℝ) - E r) s ω) ^ 2 ∂P =
        ∫ r in Ioc (0 : ℝ) (s : ℝ), (f r - gm m r) ^ 2 ∂volume := by
      simp_rw [sq]
      rw [hW.integral_mul_itoIntegral hc hdiff_bi hdiff_bi s,
        integral_prod (fun p : ℝ≥0 × Ω ↦ (gm m (p.1 : ℝ) - E p.1) * (gm m (p.1 : ℝ) - E p.1))
          ((hdiff_bi.memLp_timeMeasure s).integrable_mul (hdiff_bi.memLp_timeMeasure s))]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_timeMeasure_eq_setIntegral]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hrT : r ∈ Ioc 0 (T : ℝ) := ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hs)⟩
      simp only [f, indicator_of_mem hrT, Real.coe_toNNReal r hr.1.le]
      ring
    have hfg_lp : MemLp (f - gm m) 2 volume := (hgm_le m).trans_lt ENNReal.ofReal_lt_top
    have hfg_int : Integrable (fun r : ℝ ↦ (f r - gm m r) ^ 2) volume := hfg_lp.integrable_sq
    have hle_real : (eLpNorm (hW.itoIntegral (fun r _ ↦ gm m (r : ℝ) - E r) s) 2 P).toReal ≤
        1 / ((m : ℝ) + 1) := by
      have hsq_le :
          (eLpNorm (hW.itoIntegral (fun r _ ↦ gm m (r : ℝ) - E r) s) 2 P).toReal ^ 2 ≤
            (1 / ((m : ℝ) + 1)) ^ 2 := by
        rw [← integral_sq_eq_eLpNorm_two_sq hdiff_lp, hint_P]
        calc ∫ r in Ioc (0 : ℝ) (s : ℝ), (f r - gm m r) ^ 2 ∂volume
            ≤ ∫ r, (f r - gm m r) ^ 2 ∂volume :=
              setIntegral_le_integral hfg_int (.of_forall fun _ ↦ sq_nonneg _)
          _ = (eLpNorm (f - gm m) 2 volume).toReal ^ 2 :=
              integral_sq_eq_eLpNorm_two_sq hfg_lp
          _ ≤ (ENNReal.ofReal (1 / ((m : ℝ) + 1))).toReal ^ 2 :=
              pow_le_pow_left₀ ENNReal.toReal_nonneg
                (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgm_le m)) 2
          _ = (1 / ((m : ℝ) + 1)) ^ 2 := by rw [ENNReal.toReal_ofReal (by positivity)]
      exact (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).mp hsq_le
    rw [← ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hle_real
  have ht0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun _ ↦ zero_le) hbound

private lemma covariance_indep_deterministicItoIntegral_continuous
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {E : ℝ≥0 → ℝ} (hE : Continuous E)
    {X₀ : Ω → ℝ} (hX₀_lp : MemLp X₀ 2 P) (hX₀_indep : IndepFun X₀ (fun ω s ↦ W s ω) P)
    (t₀ t : ℝ≥0) :
    cov[X₀, deterministicItoIntegral hW E t₀ t; P] = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hI_lp : MemLp (deterministicItoIntegral hW E t₀ t) 2 P :=
    memLp_deterministicItoIntegral hW hc hE.measurable (locallyBounded_of_continuous hE) t₀ t
  let G (m : ℕ) (ω : Ω) : ℝ :=
    simpleGains (dyadicDetGrid t m) (2 ^ m) (fun j _ ↦ E (dyadicDetGrid t m j)) W t ω -
      simpleGains (dyadicDetGrid t₀ m) (2 ^ m) (fun j _ ↦ E (dyadicDetGrid t₀ m j)) W t₀ ω
  have hInd_G (m : ℕ) : IndepFun X₀ (G m) P := by
    let φ : (ℝ≥0 → ℝ) → ℝ := fun w ↦
      (∑ j ∈ Finset.range (2 ^ m), E (dyadicDetGrid t m j) *
        (w (min (dyadicDetGrid t m (j + 1)) t) - w (min (dyadicDetGrid t m j) t))) -
      (∑ j ∈ Finset.range (2 ^ m), E (dyadicDetGrid t₀ m j) *
        (w (min (dyadicDetGrid t₀ m (j + 1)) t₀) - w (min (dyadicDetGrid t₀ m j) t₀)))
    have hφ_m : Measurable φ := by fun_prop
    have hG_eq : G m = φ ∘ fun ω s ↦ W s ω := by
      ext ω; simp [G, φ, simpleGains_def]
    rw [hG_eq]; exact hX₀_indep.comp measurable_id hφ_m
  have hG_lp (m : ℕ) : MemLp (G m) 2 P :=
    (hW.memLp_simpleGains (dyadicDetGrid_mono t m) (fun _ _ ↦ stronglyMeasurable_const)
      (fun _ _ ↦ memLp_const _) t).sub
      (hW.memLp_simpleGains (dyadicDetGrid_mono t₀ m) (fun _ _ ↦ stronglyMeasurable_const)
        (fun _ _ ↦ memLp_const _) t₀)
  have hG_conv : Tendsto (fun m ↦ eLpNorm (G m - deterministicItoIntegral hW E t₀ t) 2 P)
      atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun m ↦
        eLpNorm (simpleGains (dyadicDetGrid t m) (2 ^ m)
          (fun j _ ↦ E (dyadicDetGrid t m j)) W t -
          hW.itoIntegral (fun s _ ↦ E s) t) 2 P +
        eLpNorm (simpleGains (dyadicDetGrid t₀ m) (2 ^ m)
          (fun j _ ↦ E (dyadicDetGrid t₀ m j)) W t₀ -
          hW.itoIntegral (fun s _ ↦ E s) t₀) 2 P) atTop (𝓝 0) := by
      simpa using (tendsto_simpleGains_deterministic hE hW hc t).add
        (tendsto_simpleGains_deterministic hE hW hc t₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
      (fun _ ↦ zero_le) fun m ↦ ?_
    have heq : G m - deterministicItoIntegral hW E t₀ t =
        (simpleGains (dyadicDetGrid t m) (2 ^ m) (fun j _ ↦ E (dyadicDetGrid t m j)) W t -
          hW.itoIntegral (fun s _ ↦ E s) t) -
        (simpleGains (dyadicDetGrid t₀ m) (2 ^ m) (fun j _ ↦ E (dyadicDetGrid t₀ m j)) W t₀ -
          hW.itoIntegral (fun s _ ↦ E s) t₀) := by
      ext ω; simp [G, deterministicItoIntegral]; ring
    rw [heq]; exact eLpNorm_sub_le one_le_two
  exact tendsto_nhds_unique
    ((tendsto_covariance_right_of_tendsto_eLpNorm_two hX₀_lp hI_lp hG_lp hG_conv).congr
      fun m ↦ (hInd_G m).covariance_eq_zero hX₀_lp (hG_lp m)) tendsto_const_nhds

/-- Any `L²` random variable `X₀` independent of the Brownian path `W` has zero covariance with
`deterministicItoIntegral hW E t₀ t`. -/
theorem covariance_indep_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C)
    {X₀ : Ω → ℝ} (hX₀_lp : MemLp X₀ 2 P) (hX₀_indep : IndepFun X₀ (fun ω s ↦ W s ω) P)
    (t₀ t : ℝ≥0) :
    cov[X₀, deterministicItoIntegral hW E t₀ t; P] = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Em, hEm_cont, hEm_conv⟩ :=
    exists_seq_continuous_tendsto_itoIntegral_le hW hc hE hE_bdd (max t₀ t)
  have hI_lp : MemLp (deterministicItoIntegral hW E t₀ t) 2 P :=
    memLp_deterministicItoIntegral hW hc hE hE_bdd t₀ t
  have hYm_lp (m : ℕ) : MemLp (deterministicItoIntegral hW (Em m) t₀ t) 2 P :=
    memLp_deterministicItoIntegral hW hc (hEm_cont m).measurable
      (locallyBounded_of_continuous (hEm_cont m)) t₀ t
  have hconv : Tendsto (fun m ↦ eLpNorm (deterministicItoIntegral hW (Em m) t₀ t -
      deterministicItoIntegral hW E t₀ t) 2 P) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun m ↦
        eLpNorm (hW.itoIntegral (fun r _ ↦ Em m r) t - hW.itoIntegral (fun r _ ↦ E r) t) 2 P +
        eLpNorm (hW.itoIntegral (fun r _ ↦ Em m r) t₀ - hW.itoIntegral (fun r _ ↦ E r) t₀) 2 P)
        atTop (𝓝 0) := by
      simpa using (hEm_conv t (le_max_right t₀ t)).add (hEm_conv t₀ (le_max_left t₀ t))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
      (fun _ ↦ zero_le) fun m ↦ ?_
    have heq : deterministicItoIntegral hW (Em m) t₀ t - deterministicItoIntegral hW E t₀ t =
        (hW.itoIntegral (fun r _ ↦ Em m r) t - hW.itoIntegral (fun r _ ↦ E r) t) -
        (hW.itoIntegral (fun r _ ↦ Em m r) t₀ - hW.itoIntegral (fun r _ ↦ E r) t₀) := by
      ext ω; simp [deterministicItoIntegral]; ring
    rw [heq]; exact eLpNorm_sub_le one_le_two
  exact tendsto_nhds_unique
    ((tendsto_covariance_right_of_tendsto_eLpNorm_two hX₀_lp hI_lp hYm_lp hconv).congr fun m ↦
      covariance_indep_deterministicItoIntegral_continuous hW hc (hEm_cont m) hX₀_lp
        hX₀_indep t₀ t)
    tendsto_const_nhds

private lemma tendsto_finset_sum_ennreal_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGaussianLaw_of_tendsto_eLpNorm_two {ι : Type*} [Finite ι]
    {X : ℕ → Ω → (ι → ℝ)} {Y : Ω → (ι → ℝ)} [IsProbabilityMeasure P]
    (hX : ∀ m, HasGaussianLaw (X m) P) (hY : AEMeasurable Y P)
    (hX_lp : ∀ m i, MemLp (fun ω ↦ X m ω i) 2 P) (hY_lp : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hconv : ∀ i, Tendsto (fun m ↦ eLpNorm (fun ω ↦ X m ω i - Y ω i) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw Y P := by
  classical
  let _ := Fintype.ofFinite ι
  let e : (ι → ℝ) ≃L[ℝ] PiLp 2 (fun _ : ι ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let e_inv : PiLp 2 (fun _ : ι ↦ ℝ) →L[ℝ] (ι → ℝ) := e.symm.toContinuousLinearMap
  suffices hE : HasGaussianLaw (e ∘ Y) P by
    exact (hE.map_of_measurable e_inv (by fun_prop)).congr (.of_forall fun _ ↦ rfl)
  rw [hasGaussianLaw_iff_charFun_map_eq (e.continuous.measurable.comp_aemeasurable hY)]
  intro u
  let Zm (m : ℕ) (ω : Ω) : ℝ := ⟪u, e (X m ω)⟫
  let Z (ω : Ω) : ℝ := ⟪u, e (Y ω)⟫
  have hZm_eq (m : ℕ) (ω : Ω) : Zm m ω = ∑ i : ι, u.ofLp i * X m ω i := by
    simp [Zm, e, PiLp.inner_apply, mul_comm]
  have hZ_eq (ω : Ω) : Z ω = ∑ i : ι, u.ofLp i * Y ω i := by
    simp [Z, e, PiLp.inner_apply, mul_comm]
  have hZm_lp (m : ℕ) : MemLp (Zm m) 2 P := by
    rw [show Zm m = fun ω ↦ ∑ i : ι, u.ofLp i * X m ω i from funext (hZm_eq m)]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hX_lp m i).const_mul _
  have hZ_lp : MemLp Z 2 P := by
    rw [show Z = fun ω ↦ ∑ i : ι, u.ofLp i * Y ω i from funext hZ_eq]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hY_lp i).const_mul _
  have hdiff_lp (m : ℕ) : MemLp (Zm m - Z) 2 P := (hZm_lp m).sub hZ_lp
  have hdiff_norm : Tendsto (fun m ↦ eLpNorm (Zm m - Z) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finset_sum_ennreal_zero Finset.univ fun i _ ↦ by
        simpa using ENNReal.Tendsto.const_mul (hconv i) (Or.inr (eNorm_ne_top (x := u.ofLp i))))
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hsub_eq : Zm m - Z = ∑ i : ι, fun ω ↦ u.ofLp i * (X m ω i - Y ω i) := by
      ext ω; simp only [Pi.sub_apply, Finset.sum_apply, hZm_eq, hZ_eq, ← Finset.sum_sub_distrib,
        mul_sub]
    rw [hsub_eq]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [show (fun ω ↦ u.ofLp i * (X m ω i - Y ω i)) = u.ofLp i • fun ω ↦ X m ω i - Y ω i by
      ext; simp [smul_eq_mul], eLpNorm_const_smul]
  have hdiff_real : Tendsto (fun m ↦ (eLpNorm (Zm m - Z) 2 P).toReal) atTop (𝓝 0) :=
    ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hdiff_norm
  have hmean : Tendsto (fun m ↦ P[Zm m]) atTop (𝓝 P[Z]) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_real
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [← integral_sub ((hZm_lp m).integrable one_le_two) (hZ_lp.integrable one_le_two)]
    exact abs_integral_le_eLpNorm_two (hdiff_lp m)
  have hvar : Tendsto (fun m ↦ Var[Zm m; P]) atTop (𝓝 Var[Z; P]) := by
    have hvar_eq (m : ℕ) : Var[Zm m; P] =
        Var[Z; P] + 2 * cov[Z, Zm m - Z; P] + Var[Zm m - Z; P] := by
      have hZ_add : Zm m = Z + (Zm m - Z) := by ext ω; simp
      conv_lhs => rw [hZ_add]
      exact variance_add hZ_lp (hdiff_lp m)
    simp_rw [hvar_eq]
    have hcov_tend : Tendsto (fun m ↦ cov[Z, Zm m - Z; P]) atTop (𝓝 0) := by
      have h0 : cov[Z, (0 : Ω → ℝ); P] = 0 := covariance_zero_right
      rw [← h0]
      exact tendsto_covariance_right_of_tendsto_eLpNorm_two hZ_lp (memLp_const 0)
        hdiff_lp (by simpa only [sub_zero] using hdiff_norm)
    have hvD_tend : Tendsto (fun m ↦ Var[Zm m - Z; P]) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdiff_real.pow 2) (fun _ ↦ variance_nonneg _ _) fun m ↦ ?_
      rw [variance_eq_sub (hdiff_lp m)]
      have hsq : P[(Zm m - Z) ^ 2] = (eLpNorm (Zm m - Z) 2 P).toReal ^ 2 :=
        integral_sq_eq_eLpNorm_two_sq (hdiff_lp m)
      linarith [sq_nonneg P[Zm m - Z]]
    simpa using (tendsto_const_nhds.add (hcov_tend.const_mul 2)).add hvD_tend
  have hcf_rhs : Tendsto (fun m ↦ charFun (P.map (e ∘ X m)) u) atTop
      (𝓝 (Complex.exp ((P[Z] : ℝ) * Complex.I - Var[Z; P] / 2))) := by
    have heq (m : ℕ) : charFun (P.map (e ∘ X m)) u =
        Complex.exp ((P[Zm m] : ℝ) * Complex.I - Var[Zm m; P] / 2) :=
      ((hX m).map e.toContinuousLinearMap).charFun_map_eq u
    simp_rw [heq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hmean).mul tendsto_const_nhds).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar).div_const 2))
  have hcf_lhs : Tendsto (fun m ↦ charFun (P.map (e ∘ X m)) u) atTop
      (𝓝 (charFun (P.map (e ∘ Y)) u)) := by
    refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    have htim : TendstoInMeasure P (fun k ↦ Zm (φ k)) atTop Z :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hdiff_norm.comp hφ)
    obtain ⟨ψ, _, hae⟩ := htim.exists_seq_tendsto_ae
    refine ⟨ψ, ?_⟩
    have hcf_eq (k : ℕ) : charFun (P.map (e ∘ X (φ (ψ k)))) u =
        ∫ ω, Complex.exp ((Zm (φ (ψ k)) ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map
        (e.continuous.measurable.comp_aemeasurable (hX (φ (ψ k))).aemeasurable)
        (by fun_prop)]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        simp only [Function.comp_apply, real_inner_comm u, Zm])
    have hcf_lim : charFun (P.map (e ∘ Y)) u =
        ∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map
        (e.continuous.measurable.comp_aemeasurable hY) (by fun_prop)]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        simp only [Function.comp_apply, real_inner_comm u, Z])
    simp_rw [hcf_eq, hcf_lim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ by have := (hZm_lp (φ (ψ k))).aestronglyMeasurable; fun_prop)
      (integrable_const 1) (fun _ ↦ .of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (hae.mono fun _ hω ↦ Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hω).mul tendsto_const_nhds))
  exact tendsto_nhds_unique hcf_lhs hcf_rhs

private lemma hasGaussianLaw_init_prod_deterministicIto_finset_continuous {ι : Type*} [Finite ι]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P)
    (E : ι → ℝ≥0 → ℝ) (hE : ∀ i, Continuous (E i)) (t : ι → ℝ≥0) :
    HasGaussianLaw (fun ω ↦ (X₀ ω, fun i : ι ↦ hW.itoIntegral (fun s _ ↦ E i s) (t i) ω)) P := by
  classical
  let _ := Fintype.ofFinite ι
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let G (m : ℕ) (ω : Ω) (i : ι) : ℝ :=
    simpleGains (dyadicDetGrid (t i) m) (2 ^ m) (fun j _ ↦ E i (dyadicDetGrid (t i) m j)) W (t i) ω
  have hXG_gauss (m : ℕ) : HasGaussianLaw (fun ω ↦ (X₀ ω, G m ω)) P := by
    let S : Finset ℝ≥0 := Finset.univ.biUnion fun i : ι ↦
      (Finset.range (2 ^ m + 1)).image fun j ↦ min (dyadicDetGrid (t i) m j) (t i)
    have hInd_S : IndepFun X₀ (fun ω ↦ S.restrict (W · ω)) P :=
      hX₀_indep.comp measurable_id (Measurable.of_eval fun s : S ↦ measurable_pi_apply s.1)
    have hjoint := hInd_S.hasGaussianLaw hX₀.hasGaussianLaw
      (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw S)
    have hmem_S (i : ι) (k : ℕ) (hk : k < 2 ^ m + 1) :
        min (dyadicDetGrid (t i) m k) (t i) ∈ S :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
    let L : (ℝ × (S → ℝ)) →L[ℝ] (ℝ × (ι → ℝ)) :=
      (ContinuousLinearMap.fst ℝ ℝ (S → ℝ)).prod
        { toFun p i := ∑ j ∈ Finset.attach (Finset.range (2 ^ m)),
            E i (dyadicDetGrid (t i) m j.1) *
              (p.2 ⟨min (dyadicDetGrid (t i) m (j.1 + 1)) (t i),
                  hmem_S i (j.1 + 1) (Nat.succ_lt_succ (Finset.mem_range.mp j.2))⟩ -
               p.2 ⟨min (dyadicDetGrid (t i) m j.1) (t i),
                  hmem_S i j.1 (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩)
          map_add' p q := by
            ext i; simp only [Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          map_smul' c p := by
            ext i; simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }
    refine (hjoint.map L).congr (.of_forall fun ω ↦ ?_)
    ext
    · rfl
    · rename_i i
      dsimp only [Function.comp_apply, L, G]
      rw [simpleGains_def, ← Finset.sum_attach (Finset.range (2 ^ m))]
      rfl
  let Y_full (ω : Ω) : Option ι → ℝ
    | none => X₀ ω
    | some i => hW.itoIntegral (fun s _ ↦ E i s) (t i) ω
  let X_full (m : ℕ) (ω : Ω) : Option ι → ℝ
    | none => X₀ ω
    | some i => G m ω i
  have hX_full_gauss (m : ℕ) : HasGaussianLaw (X_full m) P := by
    let e_opt : (ℝ × (ι → ℝ)) →L[ℝ] (Option ι → ℝ) :=
      { toFun p | none => p.1 | some i => p.2 i
        map_add' p q := by ext x; cases x <;> rfl
        map_smul' c p := by ext x; cases x <;> rfl
        cont := continuous_pi fun x ↦ by cases x <;> fun_prop }
    exact ((hXG_gauss m).map e_opt).congr (.of_forall fun ω ↦ by ext x; cases x <;> rfl)
  have hY_full_aem : AEMeasurable Y_full P :=
    aemeasurable_pi_iff.mpr fun x ↦ by
      cases x with
      | none => exact hX₀.aemeasurable
      | some i => exact (hW.memLp_itoIntegral hc
          (brownianIntegrable_deterministic (ℱ := ℱ) (P := P) (hE i)) (t i)).aemeasurable
  have hX_full_lp (m : ℕ) (x : Option ι) : MemLp (fun ω ↦ X_full m ω x) 2 P := by
    cases x with
    | none => exact hX₀.hasGaussianLaw.memLp_two
    | some i =>
      dsimp only [X_full, G]
      exact hW.memLp_simpleGains (dyadicDetGrid_mono (t i) m)
        (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const _) (t i)
  have hY_full_lp (x : Option ι) : MemLp (fun ω ↦ Y_full ω x) 2 P := by
    cases x with
    | none => exact hX₀.hasGaussianLaw.memLp_two
    | some i =>
      dsimp only [Y_full]
      exact hW.memLp_itoIntegral hc
        (brownianIntegrable_deterministic (ℱ := ℱ) (P := P) (hE i)) (t i)
  have hXY_conv (x : Option ι) :
      Tendsto (fun m ↦ eLpNorm (fun ω ↦ X_full m ω x - Y_full ω x) 2 P) atTop (𝓝 0) := by
    cases x with
    | none => simp [X_full, Y_full]
    | some i => exact tendsto_simpleGains_deterministic (hE i) hW hc (t i)
  have hY_full : HasGaussianLaw Y_full P :=
    hasGaussianLaw_of_tendsto_eLpNorm_two hX_full_gauss hY_full_aem hX_full_lp hY_full_lp hXY_conv
  let π : (Option ι → ℝ) →L[ℝ] (ℝ × (ι → ℝ)) :=
    { toFun f := (f none, fun i ↦ f (some i))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact hY_full.map π

/-- An independent Gaussian initial condition `X₀` and any finite tuple of deterministic-integrand
Itô integrals are jointly Gaussian. -/
theorem hasGaussianLaw_init_prod_deterministicIto_finset {ι : Type*} [Finite ι]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {x₀ : ℝ} {σ₀sq : ℝ≥0} (hX₀ : HasLaw X₀ (gaussianReal x₀ σ₀sq) P)
    (hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P)
    (E : ι → ℝ≥0 → ℝ) (hE : ∀ i, Measurable (E i))
    (hE_bdd : ∀ i, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |E i s| ≤ C) (t : ι → ℝ≥0) :
    HasGaussianLaw (fun ω ↦ (X₀ ω, fun i : ι ↦ hW.itoIntegral (fun s _ ↦ E i s) (t i) ω)) P := by
  classical
  let _ := Fintype.ofFinite ι
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have happrox (i : ι) :=
    exists_seq_continuous_tendsto_itoIntegral_le hW hc (hE i) (hE_bdd i) (t i)
  choose Em hEm_cont hEm_conv using happrox
  let Y_full (ω : Ω) : Option ι → ℝ
    | none => X₀ ω
    | some i => hW.itoIntegral (fun s _ ↦ E i s) (t i) ω
  let X_full (m : ℕ) (ω : Ω) : Option ι → ℝ
    | none => X₀ ω
    | some i => hW.itoIntegral (fun s _ ↦ Em i m s) (t i) ω
  have hX_full_gauss (m : ℕ) : HasGaussianLaw (X_full m) P := by
    have hXG := hasGaussianLaw_init_prod_deterministicIto_finset_continuous hW hc hX₀ hX₀_indep
      (fun i ↦ Em i m) (fun i ↦ hEm_cont i m) t
    let e_opt : (ℝ × (ι → ℝ)) →L[ℝ] (Option ι → ℝ) :=
      { toFun p | none => p.1 | some i => p.2 i
        map_add' p q := by ext x; cases x <;> rfl
        map_smul' c p := by ext x; cases x <;> rfl
        cont := continuous_pi fun x ↦ by cases x <;> fun_prop }
    exact (hXG.map e_opt).congr (.of_forall fun ω ↦ by ext x; cases x <;> rfl)
  have hY_full_aem : AEMeasurable Y_full P :=
    aemeasurable_pi_iff.mpr fun x ↦ by
      cases x with
      | none => exact hX₀.aemeasurable
      | some i => exact (hW.memLp_itoIntegral hc
          (brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P)
            (hE i) (hE_bdd i)) (t i)).aemeasurable
  have hX_full_lp (m : ℕ) (x : Option ι) : MemLp (fun ω ↦ X_full m ω x) 2 P := by
    cases x with
    | none => exact hX₀.hasGaussianLaw.memLp_two
    | some i =>
      exact hW.memLp_itoIntegral hc
        (brownianIntegrable_deterministic (ℱ := ℱ) (P := P) (hEm_cont i m)) (t i)
  have hY_full_lp (x : Option ι) : MemLp (fun ω ↦ Y_full ω x) 2 P := by
    cases x with
    | none => exact hX₀.hasGaussianLaw.memLp_two
    | some i =>
      exact hW.memLp_itoIntegral hc
        (brownianIntegrable_deterministic_of_measurable_bdd (ℱ := ℱ) (P := P)
          (hE i) (hE_bdd i)) (t i)
  have hXY_conv (x : Option ι) :
      Tendsto (fun m ↦ eLpNorm (fun ω ↦ X_full m ω x - Y_full ω x) 2 P) atTop (𝓝 0) := by
    cases x with
    | none => simp [X_full, Y_full]
    | some i => exact hEm_conv i (t i) le_rfl
  have hY_full : HasGaussianLaw Y_full P :=
    hasGaussianLaw_of_tendsto_eLpNorm_two hX_full_gauss hY_full_aem hX_full_lp hY_full_lp hXY_conv
  let π : (Option ι → ℝ) →L[ℝ] (ℝ × (ι → ℝ)) :=
    { toFun f := (f none, fun i ↦ f (some i))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact hY_full.map π

/-- Any finite tuple of deterministic-integrand Itô integrals is jointly Gaussian. -/
theorem hasGaussianLaw_itoIntegral_deterministic_finset {ι : Type*} [Finite ι]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (E : ι → ℝ≥0 → ℝ) (hE : ∀ i, Measurable (E i))
    (hE_bdd : ∀ i, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |E i s| ≤ C) (t : ι → ℝ≥0) :
    HasGaussianLaw (fun ω (i : ι) ↦ hW.itoIntegral (fun s _ ↦ E i s) (t i) ω) P := by
  classical
  let _ := Fintype.ofFinite ι
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0 : HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 0) P :=
    ⟨aemeasurable_const, by
      rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]⟩
  exact (hasGaussianLaw_init_prod_deterministicIto_finset hW hc h0
    (indepFun_const_left (0 : ℝ) (fun ω t ↦ W t ω)) E hE hE_bdd t).snd

/-- A deterministic-integrand Itô integral process is a Gaussian process. -/
theorem isGaussianProcess_itoIntegral_deterministic (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) :
    IsGaussianProcess (hW.itoIntegral (fun s _ ↦ E s)) P where
  hasGaussianLaw I :=
    hasGaussianLaw_itoIntegral_deterministic_finset hW hc (fun _ : I ↦ E) (fun _ ↦ hE)
      (fun _ ↦ hE_bdd) (fun i ↦ i.1)

/-- The increment process `t ↦ deterministicItoIntegral hW E t₀ t` is a Gaussian process. -/
theorem isGaussianProcess_deterministicItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (t₀ : ℝ≥0) :
    IsGaussianProcess (deterministicItoIntegral hW E t₀) P where
  hasGaussianLaw I := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    have hfam := hasGaussianLaw_itoIntegral_deterministic_finset (ι := I × Bool) hW hc
      (fun _ ↦ E) (fun _ ↦ hE) (fun _ ↦ hE_bdd) (fun p ↦ bif p.2 then p.1.1 else t₀)
    let K : ((I × Bool) → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := x (i, true) - x (i, false)
        map_add' x y := by ext i; simp; ring
        map_smul' c x := by ext i; simp; ring }
    exact hfam.map K

/-- `(W t, deterministicItoIntegral hW E t₀ t)` is jointly Gaussian. -/
theorem hasGaussianLaw_brownian_prod_deterministicItoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ C) (t₀ t : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ (W t ω, deterministicItoIntegral hW E t₀ t ω)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let E_fam : Fin 3 → ℝ≥0 → ℝ := ![fun _ ↦ 1, E, E]
  let t_fam : Fin 3 → ℝ≥0 := ![t, t, t₀]
  have hE_fam : ∀ i : Fin 3, Measurable (E_fam i) := fun i ↦ by
    fin_cases i
    · exact measurable_const
    · exact hE
    · exact hE
  have hE_fam_bdd : ∀ i : Fin 3, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |E_fam i s| ≤ C := fun i ↦ by
    fin_cases i
    · exact locallyBounded_of_continuous continuous_const
    · exact hE_bdd
    · exact hE_bdd
  have h3 := hasGaussianLaw_itoIntegral_deterministic_finset hW hc E_fam hE_fam hE_fam_bdd t_fam
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
    { toFun x := (x 0, x 1 - x 2)
      map_add' x y := by ext <;> simp; ring
      map_smul' c x := by ext <;> simp; ring }
  refine (h3.map L).congr ?_
  filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω h1ω
  have h1_eq : (1 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ (1 : ℝ) := rfl
  rw [h1_eq] at h1ω
  exact Prod.ext h1ω rfl

/-- **2D Gaussian conditional distribution**: if `(W_t, Y)` is jointly Gaussian with `P[W_t] = 0`,
`Var[W_t; P] = v_W > 0`, `P[Y] = μ_Y`, `Var[Y; P] = v_Y`, and `cov[Y, W_t; P] = c`, then the
conditional distribution of `Y` given `W_t = w` is `N(μ_Y + w c / v_W, v_Y - c² / v_W)`. -/
theorem condDistrib_gaussianReal_of_jointGaussian [IsFiniteMeasure P] {W_t Y : Ω → ℝ}
    (hWY : HasGaussianLaw (fun ω ↦ (W_t ω, Y ω)) P)
    (hmW : P[W_t] = 0) {v_W : ℝ} (hvW : Var[W_t; P] = v_W) (hvW_pos : 0 < v_W)
    {μ_Y v_Y c : ℝ} (hmY : P[Y] = μ_Y) (hvY : Var[Y; P] = v_Y) (hc : cov[Y, W_t; P] = c) :
    ProbabilityTheory.condDistrib Y W_t P =ᵐ[P.map W_t]
      fun w ↦ ProbabilityTheory.gaussianReal (μ_Y + w * c / v_W) (v_Y - c ^ 2 / v_W).toNNReal := by
  have := hWY.isProbabilityMeasure
  have hW_lp : MemLp W_t 2 P := hWY.fst.memLp_two
  have hY_lp : MemLp Y 2 P := hWY.snd.memLp_two
  have hvW_ne : v_W ≠ 0 := hvW_pos.ne'
  let α : ℝ := c / v_W
  let R : Ω → ℝ := fun ω ↦ Y ω - μ_Y - α * W_t ω
  have hWR : HasGaussianLaw (fun ω ↦ (W_t ω, R ω)) P := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ContinuousLinearMap.fst ℝ ℝ ℝ |>.prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ - α • ContinuousLinearMap.fst ℝ ℝ ℝ)
    have heq : (fun ω ↦ (W_t ω, R ω)) = fun ω ↦ L (W_t ω, Y ω) + (0, -μ_Y) := by
      ext ω <;> simp [L, R]; ring
    rw [heq]; exact hasGaussianLaw_add_const (hWY.map L) (0, -μ_Y)
  have hcov_WR : cov[W_t, R; P] = 0 := by
    have h1 : R = (Y - fun _ ↦ μ_Y) - fun ω ↦ α * W_t ω := by ext ω; simp [R]
    rw [h1, covariance_sub_right hW_lp (hY_lp.sub (memLp_const μ_Y)) (hW_lp.const_mul α)]
    change cov[W_t, fun ω ↦ Y ω - μ_Y; P] - cov[W_t, fun ω ↦ α * W_t ω; P] = 0
    rw [covariance_sub_const_right (hY_lp.integrable one_le_two) μ_Y,
      covariance_const_mul_right, covariance_comm W_t Y, covariance_self hW_lp.aemeasurable,
      hc, hvW]
    dsimp [α]; field_simp; ring
  have hIndep : IndepFun W_t R P := hWR.indepFun_of_covariance_eq_zero hcov_WR
  have hmR : P[R] = 0 := by
    have h1 : R = (Y - fun _ ↦ μ_Y) - fun ω ↦ α * W_t ω := rfl
    rw [h1, integral_sub' ((hY_lp.integrable one_le_two).sub (integrable_const μ_Y))
        ((hW_lp.integrable one_le_two).const_mul α),
      integral_sub' (hY_lp.integrable one_le_two) (integrable_const μ_Y),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hmY, hmW]
    ring
  have hvR : Var[R; P] = v_Y - c ^ 2 / v_W := by
    have h1 : R = fun ω ↦ ((Y - fun ω' ↦ α * W_t ω') ω) - μ_Y := by ext ω; simp [R]; ring
    rw [h1, variance_sub_const ((hY_lp.sub (hW_lp.const_mul α)).aestronglyMeasurable) μ_Y,
      variance_sub hY_lp (hW_lp.const_mul α),
      covariance_const_mul_right, variance_const_mul, hvY, hvW, hc]
    dsimp [α]; field_simp; ring
  have hR_law : P.map R = gaussianReal 0 (v_Y - c ^ 2 / v_W).toNNReal := by
    rw [hWR.snd.map_eq_gaussianReal, hmR, hvR]
  let κ : Kernel ℝ ℝ :=
    { toFun w := (P.map R).map (fun r ↦ μ_Y + w * c / v_W + r)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have h_eval (w : ℝ) : ((P.map R).map (fun r ↦ μ_Y + w * c / v_W + r)) s =
            ∫⁻ r, (s.preimage (fun r' ↦ μ_Y + w * c / v_W + r')).indicator 1 r ∂(P.map R) := by
          have hm1 : Measurable (fun r : ℝ ↦ μ_Y + w * c / v_W + r) := by fun_prop
          rw [Measure.map_apply hm1 hs, ← lintegral_indicator_one (hs.preimage hm1)]
        simp_rw [h_eval]
        have hm_prod : Measurable fun p : ℝ × ℝ ↦ μ_Y + p.1 * c / v_W + p.2 := by fun_prop
        exact (measurable_one.indicator (hs.preimage hm_prod)).lintegral_prod_right' }
  have _ : IsMarkovKernel κ := ⟨fun w ↦ by dsimp [κ]; infer_instance⟩
  have hcomp : P.map (fun ω ↦ (W_t ω, Y ω)) = P.map W_t ⊗ₘ κ := by
    ext s hs
    have hprod_eq : P.map (fun ω ↦ (W_t ω, R ω)) = (P.map W_t).prod (P.map R) :=
      (indepFun_iff_map_prod_eq_prod_map_map hWY.fst.aemeasurable hWR.snd.aemeasurable).mp hIndep
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, μ_Y + p.1 * c / v_W + p.2)
    have hφ_meas : Measurable φ := by fun_prop
    have hφ_comp : (fun ω ↦ (W_t ω, Y ω)) = φ ∘ fun ω ↦ (W_t ω, R ω) := by
      ext ω <;> simp [φ, R, α, mul_div_assoc]; ring
    rw [hφ_comp, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hWR.aemeasurable,
      Measure.map_apply hφ_meas hs, hprod_eq,
      Measure.prod_apply (hs.preimage hφ_meas), Measure.compProd_apply hs]
    refine lintegral_congr fun w ↦ ?_
    dsimp [κ]
    have hm1 : Measurable (fun r : ℝ ↦ μ_Y + w * c / v_W + r) := by fun_prop
    rw [Measure.map_apply hm1 (measurable_prodMk_left hs)]; rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd
    hWY.fst.aemeasurable hWY.snd.aemeasurable hcomp] with w hw
  rw [hw]; dsimp [κ]; rw [hR_law, gaussianReal_map_const_add, zero_add]

end GaussianConditional

end Papers.arxiv_2403_19959
end
end

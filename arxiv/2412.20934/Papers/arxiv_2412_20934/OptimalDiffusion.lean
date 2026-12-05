module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20934.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Optimal Diffusion Processes: Main Optimality Theorem and Structural Lemmas

This module formalizes the main optimality theorem, linear-drift characterization, and structural
lemmas of Saber Jafarizadeh, "Optimal Diffusion Processes" (`arXiv:2412.20934v1`,
`Diffusion_Process_ArXiv_Format.tex`, Section 4 and Appendix A), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Section 4**: `optimalRate`, `optimalRelaxationTime`,
  `optimalEigenfn`, `optimalDrift`, `optimalVarianceFn`, `optimalVolatility`,
  `optimalVarianceFn_eq_cdf_formula`, `spectralGap_le_optimalRate`,
  `weighted_poincare_optimalVarianceFn`, `optimal_eigenmode_unique`,
  `spectralGap_optimalVolatility`, `optimal_diffusion_theorem`, and `isOptimal_of_linear_drift`.
* **Section 4, Lemma 1 (`\label{eq:201803031597}`–`\label{eq:201803031622}`)**: `mixtureDensity`,
  `isStationaryDensityOn_mixture`, `cdfOn_mixture`, `firstMoment_mixture`,
  `stationaryVariance_mixture_eq`, `stationaryVariance_mixture_ge`,
  `optimalRelaxationTime_concave`, and `optimalRate_convex`.
* **Section 4, Lemma 2**: `optimalVarianceFn_mul_pi_eq_left`,
  `optimalVarianceFn_mul_pi_eq_neg_right`, `optimalVarianceFn_pos`, boundary flux vanishing,
  `hasDerivAt_optimalVarianceFn_mul_pi`, and `continuousOn_optimalVolatility`.
* **Section 4, Lemma 3**: `integrableOn_optimalVarianceFn_mul_pi`,
  `integral_optimalVarianceFn_mul_pi`, and `averageVariance_optimalVolatility`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2412_20934

section OptimalDefinitions

/-- Optimal convergence rate $\lambda_1^* = \frac{\widehat{\sigma}^2}{2(m_2 - m_1^2)}$. -/
noncomputable def optimalRate (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) : ℝ :=
  σ_hat_sq / (2 * stationaryVariance x₁ x₂ π)

/-- Definitional equation for `optimalRate`. -/
lemma optimalRate_def (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) :
    optimalRate x₁ x₂ π σ_hat_sq = σ_hat_sq / (2 * stationaryVariance x₁ x₂ π) := rfl

/-- Strict positivity of `optimalRate` for positive average variance. -/
theorem optimalRate_pos {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    0 < optimalRate x₁ x₂ π σ_hat_sq :=
  div_pos hσ (mul_pos two_pos (stationaryVariance_pos hπ))

/-- Optimal relaxation time $\tau^* = \frac{2(m_2 - m_1^2)}{\widehat{\sigma}^2}$. -/
noncomputable def optimalRelaxationTime (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) : ℝ :=
  2 * stationaryVariance x₁ x₂ π / σ_hat_sq

/-- Definitional equation for `optimalRelaxationTime`. -/
lemma optimalRelaxationTime_def (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) :
    optimalRelaxationTime x₁ x₂ π σ_hat_sq = 2 * stationaryVariance x₁ x₂ π / σ_hat_sq := rfl

/-- Strict positivity of `optimalRelaxationTime` for positive average variance. -/
theorem optimalRelaxationTime_pos {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    0 < optimalRelaxationTime x₁ x₂ π σ_hat_sq :=
  div_pos (mul_pos two_pos (stationaryVariance_pos hπ)) hσ

/-- Reciprocal relation $\tau^* = (\lambda_1^*)^{-1}$. -/
theorem optimalRelaxationTime_eq_inv_optimalRate (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) :
    optimalRelaxationTime x₁ x₂ π σ_hat_sq = (optimalRate x₁ x₂ π σ_hat_sq)⁻¹ := by
  rw [optimalRelaxationTime_def, optimalRate_def, inv_div]

/-- Optimal first eigenfunction $\phi_1^*(x) = \frac{x - m_1}{\sqrt{m_2 - m_1^2}}$. -/
noncomputable def optimalEigenfn (x₁ x₂ : EReal) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - firstMoment x₁ x₂ π) / Real.sqrt (stationaryVariance x₁ x₂ π)

/-- Definitional function equality for `optimalEigenfn`. -/
lemma optimalEigenfn_def (x₁ x₂ : EReal) (π : ℝ → ℝ) : optimalEigenfn x₁ x₂ π =
    fun x ↦ (x - firstMoment x₁ x₂ π) / Real.sqrt (stationaryVariance x₁ x₂ π) := rfl

/-- Pointwise evaluation of `optimalEigenfn`. -/
@[simp, grind =] lemma optimalEigenfn_apply (x₁ x₂ : EReal) (π : ℝ → ℝ) (x : ℝ) :
    optimalEigenfn x₁ x₂ π x =
      (x - firstMoment x₁ x₂ π) / Real.sqrt (stationaryVariance x₁ x₂ π) := rfl

/-- Optimal linear drift $\mu^*(x) = \frac{\widehat{\sigma}^2 (m_1 - x)}{2(m_2 - m_1^2)}$. -/
noncomputable def optimalDrift (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) (x : ℝ) : ℝ :=
  σ_hat_sq * (firstMoment x₁ x₂ π - x) / (2 * stationaryVariance x₁ x₂ π)

/-- Definitional function equality for `optimalDrift`. -/
lemma optimalDrift_def (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) : optimalDrift x₁ x₂ π σ_hat_sq =
    fun x ↦ σ_hat_sq * (firstMoment x₁ x₂ π - x) / (2 * stationaryVariance x₁ x₂ π) := rfl

/-- Pointwise evaluation of `optimalDrift`. -/
@[simp, grind =] lemma optimalDrift_apply (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) (x : ℝ) :
    optimalDrift x₁ x₂ π σ_hat_sq x =
      σ_hat_sq * (firstMoment x₁ x₂ π - x) / (2 * stationaryVariance x₁ x₂ π) := rfl

/-- Optimal variance function
$V^*(x) = \frac{1}{\pi(x)} \int_{x_1}^x \frac{\widehat{\sigma}^2 (m_1 - z)}{2(m_2 - m_1^2)}
\pi(z)\,\mathrm{d}z$. -/
noncomputable def optimalVarianceFn (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) (x : ℝ) : ℝ :=
  (1 / π x) * ∫ z in openInterval x₁ (x : EReal),
    (σ_hat_sq * (firstMoment x₁ x₂ π - z) / (2 * stationaryVariance x₁ x₂ π)) * π z

/-- Definitional function equality for `optimalVarianceFn`. -/
lemma optimalVarianceFn_def (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) :
    optimalVarianceFn x₁ x₂ π σ_hat_sq = fun x ↦ (1 / π x) * ∫ z in openInterval x₁ (x : EReal),
      (σ_hat_sq * (firstMoment x₁ x₂ π - z) / (2 * stationaryVariance x₁ x₂ π)) * π z := rfl

/-- Pointwise evaluation of `optimalVarianceFn`. -/
@[simp, grind =] lemma optimalVarianceFn_apply (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq x : ℝ) :
    optimalVarianceFn x₁ x₂ π σ_hat_sq x = (1 / π x) * ∫ z in openInterval x₁ (x : EReal),
      (σ_hat_sq * (firstMoment x₁ x₂ π - z) / (2 * stationaryVariance x₁ x₂ π)) * π z := rfl

/-- Optimal volatility function $\sigma^*(x) = \sqrt{2 V^*(x)}$. -/
noncomputable def optimalVolatility (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * optimalVarianceFn x₁ x₂ π σ_hat_sq x)

/-- Definitional function equality for `optimalVolatility`. -/
lemma optimalVolatility_def (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq : ℝ) :
    optimalVolatility x₁ x₂ π σ_hat_sq =
      fun x ↦ Real.sqrt (2 * optimalVarianceFn x₁ x₂ π σ_hat_sq x) := rfl

/-- Pointwise evaluation of `optimalVolatility`. -/
@[simp, grind =] lemma optimalVolatility_apply (x₁ x₂ : EReal) (π : ℝ → ℝ) (σ_hat_sq x : ℝ) :
    optimalVolatility x₁ x₂ π σ_hat_sq x =
      Real.sqrt (2 * optimalVarianceFn x₁ x₂ π σ_hat_sq x) := rfl

end OptimalDefinitions

section VarianceFormulasAndPositivity

private lemma openInterval_sub_left {x₁ x₂ : EReal} {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    openInterval x₁ (x : EReal) ⊆ openInterval x₁ x₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans hx.2⟩

private lemma openInterval_sub_right {x₁ x₂ : EReal} {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    openInterval (x : EReal) x₂ ⊆ openInterval x₁ x₂ :=
  fun _ hz ↦ ⟨hx.1.trans hz.1, hz.2⟩

private lemma openInterval_union_split {x₁ x₂ : EReal} {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    openInterval x₁ (x : EReal) ∪ openInterval (x : EReal) x₂ = openInterval x₁ x₂ \ {x} := by
  ext z; simp only [Set.mem_union, mem_openInterval, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx.2⟩, (EReal.coe_lt_coe_iff.mp h2).ne⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans h1, h2⟩, (EReal.coe_lt_coe_iff.mp h1).ne'⟩),
    fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨h1, EReal.coe_lt_coe h⟩)
      (fun h ↦ Or.inr ⟨EReal.coe_lt_coe h, h2⟩)⟩

private lemma setIntegral_openInterval_split {x₁ x₂ : EReal} {g : ℝ → ℝ}
    (hg : IntegrableOn g (openInterval x₁ x₂)) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    ∫ z in openInterval x₁ x₂, g z =
      (∫ z in openInterval x₁ (x : EReal), g z) + ∫ z in openInterval (x : EReal) x₂, g z := by
  have hdisj : Disjoint (openInterval x₁ (x : EReal)) (openInterval (x : EReal) x₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (EReal.coe_lt_coe_iff.mp h2.1).le (EReal.coe_lt_coe_iff.mp h1.2)
  rw [← setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton x)),
    ← openInterval_union_split hx, setIntegral_union hdisj
      (measurableSet_openInterval (x : EReal) x₂) (hg.mono_set (openInterval_sub_left hx))
      (hg.mono_set (openInterval_sub_right hx))]

private lemma setIntegral_pos_of_pos_on_openInterval {a b : EReal} (hab : a < b) {f : ℝ → ℝ}
    (hint : IntegrableOn f (openInterval a b)) (hpos : ∀ x ∈ openInterval a b, 0 < f x) :
    0 < ∫ x in openInterval a b, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_openInterval a b) fun x hx ↦ (hpos x hx).le) hint]
  exact lt_of_lt_of_le (volume_openInterval_pos hab)
    (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr (hpos x hx).ne', hx⟩)

private lemma integrableOn_and_integral_of_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} {c : ℝ}
    (haesm : AEStronglyMeasurable f (μ.restrict s)) (hf : ∀ x ∈ s, 0 ≤ f x) (hc : 0 ≤ c)
    (hl : ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) :
    IntegrableOn f s μ ∧ ∫ x in s, f x ∂μ = c := by
  have hint : IntegrableOn f s μ := ⟨haesm, by
    rw [HasFiniteIntegral, setLIntegral_congr_fun hs fun x hx ↦ Real.eNorm_eq_ofReal (hf x hx), hl]
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hs hf) hc).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hs hf), hl]

private lemma lintegral_setIntegral_swap_ofReal {I : Set ℝ} (hI : MeasurableSet I)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {f w : ℝ → ℝ} {s : ℝ → Set ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ z ∈ I, 0 ≤ f z) (hf_int : IntegrableOn f I)
    (hw_nn : ∀ z ∈ I, 0 ≤ w z) (hwf_int : IntegrableOn (fun z ↦ w z * f z) I)
    (hsL : ∀ y ∈ I, I ∩ Prod.mk y ⁻¹' S = s y)
    (hsR : ∀ z ∈ I, volume (I ∩ (fun y ↦ (y, z)) ⁻¹' S) = ENNReal.ofReal (w z)) :
    ∫⁻ y in I, ENNReal.ofReal (∫ z in s y, f z) = ENNReal.ofReal (∫ z in I, w z * f z) := by
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (f p.2)
  have hF : Measurable F :=
    (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_snd)).indicator hS
  have hL : ∫⁻ y in I, ENNReal.ofReal (∫ z in s y, f z) = ∫⁻ y in I, ∫⁻ z in I, F (y, z) :=
    setLIntegral_congr_fun hI fun y hy ↦ by
      have hsm : MeasurableSet (Prod.mk y ⁻¹' S) :=
        hS.preimage (measurable_const.prodMk measurable_id)
      have hsub : s y ⊆ I := hsL y hy ▸ Set.inter_subset_left
      rw [ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set hsub)
          (ae_restrict_of_forall_mem (hsL y hy ▸ hI.inter hsm) fun z hz ↦ hf_nn z (hsub hz)),
        show (fun z ↦ F (y, z)) = (Prod.mk y ⁻¹' S).indicator (fun z ↦ ENNReal.ofReal (f z)) from
          funext fun z ↦ by by_cases hz : (y, z) ∈ S <;> simp [F, hz],
        lintegral_indicator hsm, Measure.restrict_restrict hsm, Set.inter_comm, hsL y hy]
  have hR : ∫⁻ z in I, ∫⁻ y in I, F (y, z) = ∫⁻ z in I, ENNReal.ofReal (w z * f z) :=
    setLIntegral_congr_fun hI fun z hz ↦ by
      have hsm : MeasurableSet ((fun y ↦ (y, z)) ⁻¹' S) :=
        hS.preimage (measurable_id.prodMk measurable_const)
      rw [show (fun y ↦ F (y, z)) =
            ((fun y ↦ (y, z)) ⁻¹' S).indicator (fun _ ↦ ENNReal.ofReal (f z)) from
          funext fun y ↦ by by_cases hy : (y, z) ∈ S <;> simp [F, hy],
        lintegral_indicator hsm, Measure.restrict_restrict hsm, Set.inter_comm, lintegral_const,
        Measure.restrict_apply_univ, hsR z hz, ← ENNReal.ofReal_mul (hf_nn z hz), mul_comm]
  rw [hL, lintegral_lintegral_swap (f := fun y z ↦ F (y, z)) hF.aemeasurable, hR,
    ← ofReal_integral_eq_lintegral_ofReal hwf_int
      (ae_restrict_of_forall_mem hI fun z hz ↦ mul_nonneg (hw_nn z hz) (hf_nn z hz))]

private lemma lintegral_setIntegral_left {a : EReal} {b : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ z ∈ openInterval a (b : EReal), 0 ≤ f z)
    (hf_int : IntegrableOn f (openInterval a (b : EReal)))
    (hbf_int : IntegrableOn (fun z ↦ (b - z) * f z) (openInterval a (b : EReal))) :
    ∫⁻ y in openInterval a (b : EReal), ENNReal.ofReal (∫ z in openInterval a (y : EReal), f z) =
      ENNReal.ofReal (∫ z in openInterval a (b : EReal), (b - z) * f z) :=
  lintegral_setIntegral_swap_ofReal (measurableSet_openInterval a (b : EReal))
    (isOpen_lt continuous_snd continuous_fst).measurableSet hf_meas hf_nn hf_int
    (fun _ hz ↦ sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hz.2).le) hbf_int
    (fun y hy ↦ Set.ext fun _ ↦ ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, EReal.coe_lt_coe h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hy.2⟩, EReal.coe_lt_coe_iff.mp h2⟩⟩)
    (fun z hz ↦ by
      rw [show openInterval a (b : EReal) ∩ (fun y ↦ (y, z)) ⁻¹' {p : ℝ × ℝ | p.2 < p.1} =
          Set.Ioo z b from Set.ext fun _ ↦ ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, EReal.coe_lt_coe_iff.mp h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨hz.1.trans (EReal.coe_lt_coe h1), EReal.coe_lt_coe h2⟩, h1⟩⟩,
        Real.volume_Ioo])

private lemma lintegral_setIntegral_right {a : ℝ} {b : EReal} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ z ∈ openInterval (a : EReal) b, 0 ≤ f z)
    (hf_int : IntegrableOn f (openInterval (a : EReal) b))
    (haf_int : IntegrableOn (fun z ↦ (z - a) * f z) (openInterval (a : EReal) b)) :
    ∫⁻ y in openInterval (a : EReal) b, ENNReal.ofReal (∫ z in openInterval (y : EReal) b, f z) =
      ENNReal.ofReal (∫ z in openInterval (a : EReal) b, (z - a) * f z) :=
  lintegral_setIntegral_swap_ofReal (measurableSet_openInterval (a : EReal) b)
    (isOpen_lt continuous_fst continuous_snd).measurableSet hf_meas hf_nn hf_int
    (fun _ hz ↦ sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hz.1).le) haf_int
    (fun y hy ↦ Set.ext fun _ ↦ ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨EReal.coe_lt_coe h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨hy.1.trans h1, h2⟩, EReal.coe_lt_coe_iff.mp h1⟩⟩)
    (fun z hz ↦ by
      rw [show openInterval (a : EReal) b ∩ (fun y ↦ (y, z)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2} =
          Set.Ioo a z from Set.ext fun _ ↦ ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨EReal.coe_lt_coe_iff.mp h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨EReal.coe_lt_coe h1, (EReal.coe_lt_coe h2).trans hz.2⟩, h2⟩⟩,
        Real.volume_Ioo])

private noncomputable def steinKernel (x₁ x₂ : EReal) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in openInterval x₁ (x : EReal), (firstMoment x₁ x₂ π - z) * π z

private lemma integrableOn_sub_mul_pi {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (c : ℝ) :
    IntegrableOn (fun z ↦ (c - z) * π z) (openInterval x₁ x₂) := by
  rw [show (fun z ↦ (c - z) * π z) = fun z ↦ c * π z - z * π z from funext fun _ ↦ by ring]
  exact (hπ.integrableOn_pi.const_mul c).sub (integrableOn_id_mul_density hπ)

private lemma integrableOn_id_sub_mul_pi {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (c : ℝ) :
    IntegrableOn (fun z ↦ (z - c) * π z) (openInterval x₁ x₂) :=
  (integrableOn_sub_mul_pi hπ c).neg.congr_fun (fun _ _ ↦ by dsimp; ring)
    (measurableSet_openInterval x₁ x₂)

private lemma hasDerivAt_steinKernel {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    HasDerivAt (steinKernel x₁ x₂ π) ((firstMoment x₁ x₂ π - x) * π x) x :=
  hasDerivAt_setIntegral_openInterval (g := fun z ↦ (firstMoment x₁ x₂ π - z) * π z)
    ((continuousOn_const.sub continuousOn_id).mul hπ.continuousOn_pi)
    (integrableOn_sub_mul_pi hπ (firstMoment x₁ x₂ π)) hx

private lemma integrableOn_sub_sq_mul_pi {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    IntegrableOn (fun z ↦ (z - firstMoment x₁ x₂ π) ^ 2 * π z) (openInterval x₁ x₂) := by
  set m₁ := firstMoment x₁ x₂ π
  rw [show (fun z ↦ (z - m₁) ^ 2 * π z) =
    fun z ↦ (z ^ 2 * π z - (2 * m₁) * (z * π z)) + m₁ ^ 2 * π z by ext z; ring]
  exact (hπ.integrableOn_sq_mul_pi.sub ((integrableOn_id_mul_density hπ).const_mul (2 * m₁))).add
    (hπ.integrableOn_pi.const_mul (m₁ ^ 2))

private lemma integral_sub_firstMoment_mul_pi_eq_zero {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    ∫ z in openInterval x₁ x₂, (firstMoment x₁ x₂ π - z) * π z = 0 := by
  rw [show (fun z ↦ (firstMoment x₁ x₂ π - z) * π z) =
      fun z ↦ firstMoment x₁ x₂ π * π z - z * π z by ext z; ring,
    integral_sub (hπ.integrableOn_pi.const_mul _) (integrableOn_id_mul_density hπ),
    integral_const_mul, hπ.integral_eq_one, mul_one, ← firstMoment_def, sub_self]

private lemma steinKernel_eq_right {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    steinKernel x₁ x₂ π x =
      ∫ z in openInterval (x : EReal) x₂, (z - firstMoment x₁ x₂ π) * π z := by
  have hsplit := setIntegral_openInterval_split
    (integrableOn_sub_mul_pi hπ (firstMoment x₁ x₂ π)) hx
  rw [integral_sub_firstMoment_mul_pi_eq_zero hπ] at hsplit
  have hneg : ∫ z in openInterval (x : EReal) x₂, (z - firstMoment x₁ x₂ π) * π z =
      -∫ z in openInterval (x : EReal) x₂, (firstMoment x₁ x₂ π - z) * π z := by
    rw [← integral_neg]
    exact setIntegral_congr_fun (measurableSet_openInterval (x : EReal) x₂) fun _ _ ↦ by ring
  rw [steinKernel, hneg]; linarith

private lemma steinKernel_pos {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    0 < steinKernel x₁ x₂ π x := by
  rcases le_total x (firstMoment x₁ x₂ π) with hxm | hmx
  · exact setIntegral_pos_of_pos_on_openInterval hx.1
      ((integrableOn_sub_mul_pi hπ (firstMoment x₁ x₂ π)).mono_set (openInterval_sub_left hx))
      fun z hz ↦ mul_pos (by linarith [EReal.coe_lt_coe_iff.mp hz.2])
        (hπ.pos_on z (openInterval_sub_left hx hz))
  · rw [steinKernel_eq_right hπ hx]
    exact setIntegral_pos_of_pos_on_openInterval hx.2
      ((integrableOn_id_sub_mul_pi hπ (firstMoment x₁ x₂ π)).mono_set (openInterval_sub_right hx))
      fun z hz ↦ mul_pos (by linarith [EReal.coe_lt_coe_iff.mp hz.1])
        (hπ.pos_on z (openInterval_sub_right hx hz))

private lemma optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel {x₁ x₂ : EReal} {π : ℝ → ℝ}
    {σ_hat_sq : ℝ} (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x =
      optimalRate x₁ x₂ π σ_hat_sq * steinKernel x₁ x₂ π x := by
  rw [optimalVarianceFn_apply, one_div, mul_comm (π x)⁻¹, mul_assoc,
    inv_mul_cancel₀ (hπ.pos_on x hx).ne', mul_one, optimalRate_def, steinKernel,
    ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_openInterval x₁ (x : EReal)) fun _ _ ↦ by ring

private lemma integrableOn_cdfOn_and_integral {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    IntegrableOn (cdfOn x₁ π) (openInterval x₁ (x : EReal)) ∧
      ∫ y in openInterval x₁ (x : EReal), cdfOn x₁ π y =
        ∫ z in openInterval x₁ (x : EReal), (x - z) * π z := by
  have hcont : ContinuousOn (cdfOn x₁ π) (openInterval x₁ (x : EReal)) := fun y hy ↦
    (hasDerivAt_cdfOn hπ (openInterval_sub_left hx hy)).continuousAt.continuousWithinAt
  exact integrableOn_and_integral_of_lintegral_ofReal (measurableSet_openInterval x₁ (x : EReal))
    (hcont.aestronglyMeasurable (measurableSet_openInterval x₁ (x : EReal)))
    (fun y _ ↦ setIntegral_nonneg (measurableSet_openInterval x₁ (y : EReal)) fun _ _ ↦
      hπ.nonneg _)
    (setIntegral_nonneg (measurableSet_openInterval x₁ (x : EReal)) fun z hz ↦
      mul_nonneg (sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hz.2).le) (hπ.nonneg z))
    (lintegral_setIntegral_left (f := π)
      (measurable_of_continuousOn_open_of_eq_zero_off (isOpen_openInterval x₁ x₂)
        hπ.continuousOn_pi hπ.eq_zero_off)
      (fun _ _ ↦ hπ.nonneg _) (hπ.integrableOn_pi.mono_set (openInterval_sub_left hx))
      ((integrableOn_sub_mul_pi hπ x).mono_set (openInterval_sub_left hx)))

/-- Integrability of the cumulative distribution function $\Pi$ on $(x_1, x)$ for every interior
point $x \in (x_1, x_2)$. -/
theorem integrableOn_cdfOn_left {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    IntegrableOn (cdfOn x₁ π) (openInterval x₁ (x : EReal)) :=
  (integrableOn_cdfOn_and_integral hπ hx).1

/-- Equivalence between the integral formula and the cumulative-distribution formula for the
optimal variance function on $(x_1, x_2)$. -/
theorem optimalVarianceFn_eq_cdf_formula {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    optimalVarianceFn x₁ x₂ π σ_hat_sq x =
      (1 / π x) * ((σ_hat_sq / (2 * stationaryVariance x₁ x₂ π)) *
        ((firstMoment x₁ x₂ π - x) * cdfOn x₁ π x +
          ∫ z in openInterval x₁ (x : EReal), cdfOn x₁ π z)) := by
  have hsum : (firstMoment x₁ x₂ π - x) * cdfOn x₁ π x +
      ∫ z in openInterval x₁ (x : EReal), cdfOn x₁ π z =
      ∫ z in openInterval x₁ (x : EReal), (firstMoment x₁ x₂ π - z) * π z := by
    rw [(integrableOn_cdfOn_and_integral hπ hx).2, cdfOn_apply, ← integral_const_mul,
      ← integral_add ((hπ.integrableOn_pi.mono_set (openInterval_sub_left hx)).const_mul _)
        ((integrableOn_sub_mul_pi hπ x).mono_set (openInterval_sub_left hx))]
    exact setIntegral_congr_fun (measurableSet_openInterval x₁ (x : EReal)) fun _ _ ↦ by ring
  rw [optimalVarianceFn_apply, hsum]; congr 1; rw [← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_openInterval x₁ (x : EReal)) fun _ _ ↦ by ring

/-- Left cumulative integral representation $V^*(x)\pi(x) = \int_{x_1}^x \mu^*(z)\pi(z)\,
\mathrm{d}z$ on $(x_1, x_2)$. -/
theorem optimalVarianceFn_mul_pi_eq_left {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x =
      ∫ z in openInterval x₁ (x : EReal), optimalDrift x₁ x₂ π σ_hat_sq z * π z := by
  rw [optimalVarianceFn_apply, one_div, mul_comm (π x)⁻¹, mul_assoc,
    inv_mul_cancel₀ (hπ.pos_on x hx).ne', mul_one]; rfl

/-- Right tail integral representation $V^*(x)\pi(x) = -\int_x^{x_2} \mu^*(z)\pi(z)\,
\mathrm{d}z$ on $(x_1, x_2)$. -/
theorem optimalVarianceFn_mul_pi_eq_neg_right {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x =
      -∫ z in openInterval (x : EReal) x₂, optimalDrift x₁ x₂ π σ_hat_sq z * π z := by
  rw [optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx, steinKernel_eq_right hπ hx,
    optimalRate_def, ← integral_const_mul, ← integral_neg]
  exact setIntegral_congr_fun (measurableSet_openInterval (x : EReal) x₂) fun _ _ ↦ by
    rw [optimalDrift_apply]; ring

/-- Strict positivity of $V^*(x) > 0$ on $(x_1, x_2)$ for $\widehat{\sigma}^2 > 0$. -/
theorem optimalVarianceFn_pos {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    0 < optimalVarianceFn x₁ x₂ π σ_hat_sq x :=
  pos_of_mul_pos_left (by
    rw [optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx]
    exact mul_pos (optimalRate_pos hπ hσ) (steinKernel_pos hπ hx)) (hπ.pos_on x hx).le

/-- Nonnegativity of $V^*(x) \ge 0$ on $(x_1, x_2)$ for $\widehat{\sigma}^2 \ge 0$. -/
theorem optimalVarianceFn_nonneg {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 ≤ σ_hat_sq)
    {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    0 ≤ optimalVarianceFn x₁ x₂ π σ_hat_sq x :=
  hσ.eq_or_lt.elim (fun h ↦ by simp [← h, optimalVarianceFn_apply])
    (fun h ↦ (optimalVarianceFn_pos hπ h hx).le)

/-- Vanishing of the optimal probability flux $V^*(x)\pi(x) \to 0$ at $x_1^+$. -/
theorem tendsto_optimalVarianceFn_mul_pi_rightFilter {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Tendsto (fun x ↦ optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x) (rightFilter x₁) (nhds 0) := by
  have ht := (tendsto_setIntegral_openInterval_rightFilter hπ.lt
    (integrableOn_sub_mul_pi hπ (firstMoment x₁ x₂ π))).const_mul (optimalRate x₁ x₂ π σ_hat_sq)
  rw [mul_zero] at ht
  exact ht.congr' <| by
    filter_upwards [openInterval_mem_rightFilter hπ.lt] with x hx
    exact (optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx).symm

/-- Vanishing of the optimal probability flux $V^*(x)\pi(x) \to 0$ at $x_2^-$. -/
theorem tendsto_optimalVarianceFn_mul_pi_leftFilter {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Tendsto (fun x ↦ optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x) (leftFilter x₂) (nhds 0) := by
  have ht := (tendsto_setIntegral_openInterval_leftFilter hπ.lt
    (integrableOn_sub_mul_pi hπ (firstMoment x₁ x₂ π))).const_mul (optimalRate x₁ x₂ π σ_hat_sq)
  rw [integral_sub_firstMoment_mul_pi_eq_zero hπ, mul_zero] at ht
  exact ht.congr' <| by
    filter_upwards [openInterval_mem_leftFilter hπ.lt] with x hx
    exact (optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx).symm

/-- Detailed-balance derivative $\frac{\mathrm{d}}{\mathrm{d}x}(V^*(x)\pi(x)) = \mu^*(x)\pi(x)$
on $(x_1, x_2)$. -/
theorem hasDerivAt_optimalVarianceFn_mul_pi {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    HasDerivAt (fun y ↦ optimalVarianceFn x₁ x₂ π σ_hat_sq y * π y)
      (optimalDrift x₁ x₂ π σ_hat_sq x * π x) x := by
  have hd := (hasDerivAt_steinKernel hπ hx).const_mul (optimalRate x₁ x₂ π σ_hat_sq)
  rw [show optimalRate x₁ x₂ π σ_hat_sq * ((firstMoment x₁ x₂ π - x) * π x) =
    optimalDrift x₁ x₂ π σ_hat_sq x * π x by rw [optimalRate_def, optimalDrift_apply]; ring] at hd
  exact hd.congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_openInterval x₁ x₂).mem_nhds hx] with y hy
    exact optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hy

/-- Squared volatility identity $\frac{1}{2}(\sigma^*(x))^2 = V^*(x)$ on $(x_1, x_2)$. -/
theorem half_sq_optimalVolatility_eq {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 ≤ σ_hat_sq)
    {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    (1 / 2 : ℝ) * optimalVolatility x₁ x₂ π σ_hat_sq x ^ 2 =
      optimalVarianceFn x₁ x₂ π σ_hat_sq x := by
  rw [optimalVolatility_apply, Real.sq_sqrt (mul_nonneg zero_le_two
    (optimalVarianceFn_nonneg hπ hσ hx))]; ring

/-- Continuity of the optimal volatility $\sigma^*$ on $(x_1, x_2)$. -/
theorem continuousOn_optimalVolatility {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    ContinuousOn (optimalVolatility x₁ x₂ π σ_hat_sq) (openInterval x₁ x₂) := by
  have hcont_Vπ : ContinuousOn (fun y ↦ optimalVarianceFn x₁ x₂ π σ_hat_sq y * π y)
      (openInterval x₁ x₂) := fun y hy ↦
    (hasDerivAt_optimalVarianceFn_mul_pi hπ hy).continuousAt.continuousWithinAt
  have hcont_V : ContinuousOn (optimalVarianceFn x₁ x₂ π σ_hat_sq) (openInterval x₁ x₂) :=
    (hcont_Vπ.div hπ.continuousOn_pi fun y hy ↦ (hπ.pos_on y hy).ne').congr fun y hy ↦
      (mul_div_cancel_right₀ _ (hπ.pos_on y hy).ne').symm
  exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hcont_V)

end VarianceFormulasAndPositivity

section AverageVarianceIdentity

private lemma integrableOn_steinKernel_and_integral {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    IntegrableOn (steinKernel x₁ x₂ π) (openInterval x₁ x₂) ∧
      ∫ x in openInterval x₁ x₂, steinKernel x₁ x₂ π x = stationaryVariance x₁ x₂ π := by
  set m₁ := firstMoment x₁ x₂ π; have hm₁ := firstMoment_mem_openInterval hπ
  have hπ_m := measurable_of_continuousOn_open_of_eq_zero_off (isOpen_openInterval x₁ x₂)
    hπ.continuousOn_pi hπ.eq_zero_off
  have hcont_K : ContinuousOn (steinKernel x₁ x₂ π) (openInterval x₁ x₂) := fun _ hx ↦
    (hasDerivAt_steinKernel hπ hx).continuousAt.continuousWithinAt
  have hsqL : (fun z ↦ (m₁ - z) * ((m₁ - z) * π z)) = fun z ↦ (z - m₁) ^ 2 * π z :=
    funext fun _ ↦ by ring
  have hsqR : (fun z ↦ (z - m₁) * ((z - m₁) * π z)) = fun z ↦ (z - m₁) ^ 2 * π z :=
    funext fun _ ↦ by ring
  have hIL := measurableSet_openInterval x₁ (m₁ : EReal)
  have hIR := measurableSet_openInterval (m₁ : EReal) x₂
  obtain ⟨hIL_int, hL_eq⟩ := integrableOn_and_integral_of_lintegral_ofReal hIL
    ((hcont_K.mono (openInterval_sub_left hm₁)).aestronglyMeasurable hIL)
    (fun _ hx ↦ (steinKernel_pos hπ (openInterval_sub_left hm₁ hx)).le)
    (setIntegral_nonneg hIL fun _ _ ↦ mul_nonneg (sq_nonneg _) (hπ.nonneg _))
    (hsqL ▸ lintegral_setIntegral_left (f := fun z ↦ (m₁ - z) * π z)
      ((measurable_const.sub measurable_id).mul hπ_m)
      (fun z hz ↦ mul_nonneg (sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hz.2).le) (hπ.nonneg z))
      ((integrableOn_sub_mul_pi hπ m₁).mono_set (openInterval_sub_left hm₁))
      (hsqL.symm ▸ (integrableOn_sub_sq_mul_pi hπ).mono_set (openInterval_sub_left hm₁)))
  obtain ⟨hIR_int, hR_eq⟩ := integrableOn_and_integral_of_lintegral_ofReal hIR
    ((hcont_K.mono (openInterval_sub_right hm₁)).aestronglyMeasurable hIR)
    (fun _ hx ↦ (steinKernel_pos hπ (openInterval_sub_right hm₁ hx)).le)
    (setIntegral_nonneg hIR fun _ _ ↦ mul_nonneg (sq_nonneg _) (hπ.nonneg _))
    ((setLIntegral_congr_fun hIR fun _ hx ↦ by
      rw [steinKernel_eq_right hπ (openInterval_sub_right hm₁ hx)]).trans
      (hsqR ▸ lintegral_setIntegral_right (f := fun z ↦ (z - m₁) * π z)
        ((measurable_id.sub measurable_const).mul hπ_m)
        (fun z hz ↦ mul_nonneg (sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hz.1).le) (hπ.nonneg z))
        ((integrableOn_id_sub_mul_pi hπ m₁).mono_set (openInterval_sub_right hm₁))
        (hsqR.symm ▸ (integrableOn_sub_sq_mul_pi hπ).mono_set (openInterval_sub_right hm₁))))
  have hK_int : IntegrableOn (steinKernel x₁ x₂ π) (openInterval x₁ x₂) :=
    ((openInterval_union_split hm₁).symm ▸ hIL_int.union hIR_int).congr_set_ae
      (sdiff_null_ae_eq_self (measure_singleton m₁)).symm
  exact ⟨hK_int, by
    rw [setIntegral_openInterval_split hK_int hm₁, hL_eq, hR_eq,
      ← setIntegral_openInterval_split (integrableOn_sub_sq_mul_pi hπ) hm₁,
      stationaryVariance_eq_integral_sq_sub hπ]⟩

/-- Integrability of the weighted optimal variance function $V^*(x)\pi(x)$ on $(x_1, x_2)$. -/
theorem integrableOn_optimalVarianceFn_mul_pi {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    IntegrableOn (fun x ↦ optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x) (openInterval x₁ x₂) :=
  IntegrableOn.congr_fun
    ((integrableOn_steinKernel_and_integral hπ).1.const_mul (optimalRate x₁ x₂ π σ_hat_sq))
    (fun _ hx ↦ (optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx).symm)
    (measurableSet_openInterval x₁ x₂)

/-- Exact weighted integral
$\int_{x_1}^{x_2} V^*(x)\pi(x)\,\mathrm{d}x = \widehat{\sigma}^2 / 2$. -/
theorem integral_optimalVarianceFn_mul_pi {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    ∫ x in openInterval x₁ x₂, optimalVarianceFn x₁ x₂ π σ_hat_sq x * π x = σ_hat_sq / 2 := by
  rw [setIntegral_congr_fun (measurableSet_openInterval x₁ x₂)
      (fun _ hx ↦ optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx),
    integral_const_mul, (integrableOn_steinKernel_and_integral hπ).2, optimalRate_def]
  field_simp [(stationaryVariance_pos hπ).ne']

/-- Average variance identity $\int_{x_1}^{x_2} \frac{1}{2}(\sigma^*(x))^2\pi(x)\,\mathrm{d}x =
\widehat{\sigma}^2 / 2$ for $\widehat{\sigma}^2 \ge 0$. -/
theorem averageVariance_optimalVolatility {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 ≤ σ_hat_sq) :
    averageVariance x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π = σ_hat_sq / 2 := by
  rw [averageVariance_def, ← integral_optimalVarianceFn_mul_pi (σ_hat_sq := σ_hat_sq) hπ]
  exact setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun _ hx ↦ by
    rw [half_sq_optimalVolatility_eq hπ hσ hx]

end AverageVarianceIdentity

section OptimalityAndPoincare

/-- Reversibility of the optimal diffusion $(\mu^*, \sigma^*, \pi)$ on $(x_1, x_2)$. -/
theorem isReversibleDiffusionOn_optimal {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    IsReversibleDiffusionOn x₁ x₂ (optimalDrift x₁ x₂ π σ_hat_sq)
      (optimalVolatility x₁ x₂ π σ_hat_sq) π where
  stationary := hπ
  continuousOn_sigma := continuousOn_optimalVolatility hπ
  integrableOn_variance :=
    (integrableOn_optimalVarianceFn_mul_pi (σ_hat_sq := σ_hat_sq) hπ).congr_fun
      (fun _ hx ↦ by rw [half_sq_optimalVolatility_eq hπ hσ.le hx])
      (measurableSet_openInterval x₁ x₂)
  detailed_balance := fun x hx ↦
    (hasDerivAt_optimalVarianceFn_mul_pi hπ hx).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_openInterval x₁ x₂).mem_nhds hx] with y hy
      rw [half_sq_optimalVolatility_eq hπ hσ.le hy]
  tendsto_right_zero :=
    (tendsto_optimalVarianceFn_mul_pi_rightFilter (σ_hat_sq := σ_hat_sq) hπ).congr' <| by
      filter_upwards [openInterval_mem_rightFilter hπ.lt] with x hx
      rw [half_sq_optimalVolatility_eq hπ hσ.le hx]
  tendsto_left_zero :=
    (tendsto_optimalVarianceFn_mul_pi_leftFilter (σ_hat_sq := σ_hat_sq) hπ).congr' <| by
      filter_upwards [openInterval_mem_leftFilter hπ.lt] with x hx
      rw [half_sq_optimalVolatility_eq hπ hσ.le hx]

private lemma hasDerivAt_optimalEigenfn (x₁ x₂ : EReal) (π : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (optimalEigenfn x₁ x₂ π) (1 / Real.sqrt (stationaryVariance x₁ x₂ π)) x :=
  ((hasDerivAt_id x).sub_const (firstMoment x₁ x₂ π)).div_const _

private lemma deriv_optimalEigenfn (x₁ x₂ : EReal) (π : ℝ → ℝ) (x : ℝ) :
    deriv (optimalEigenfn x₁ x₂ π) x = 1 / Real.sqrt (stationaryVariance x₁ x₂ π) :=
  (hasDerivAt_optimalEigenfn x₁ x₂ π x).deriv

/-- Admissibility of $\phi_1^*(x) = (x - m_1)/\sqrt{m_2 - m_1^2}$ as a Rayleigh test function for
any reversible diffusion with stationary density $\pi$. -/
theorem isAdmissibleTestFn_optimalEigenfn_of_reversible {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π) :
    IsAdmissibleTestFn x₁ x₂ σ π (optimalEigenfn x₁ x₂ π) := by
  have hπ := h.stationary; have hv_pos := stationaryVariance_pos hπ
  set m₁ := firstMoment x₁ x₂ π; set v := stationaryVariance x₁ x₂ π; set s := Real.sqrt v
  have hmul : (fun x ↦ π x * optimalEigenfn x₁ x₂ π x) =
      fun x ↦ (1 / s) * (x * π x - m₁ * π x) := by ext x; rw [optimalEigenfn_apply]; ring
  have hsq : (fun x ↦ π x * optimalEigenfn x₁ x₂ π x ^ 2) =
      fun x ↦ (1 / v) * ((x - m₁) ^ 2 * π x) := by
    ext x; rw [optimalEigenfn_apply, div_pow, Real.sq_sqrt hv_pos.le]; ring
  have hen : (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (optimalEigenfn x₁ x₂ π) x ^ 2) =
      fun x ↦ (1 / v) * ((1 / 2 : ℝ) * σ x ^ 2 * π x) := by
    ext x; rw [deriv_optimalEigenfn, div_pow, one_pow, Real.sq_sqrt hv_pos.le]; ring
  refine ⟨fun x _ ↦ (hasDerivAt_optimalEigenfn x₁ x₂ π x).differentiableAt,
    by rw [hmul]; exact ((integrableOn_id_mul_density hπ).sub
      (hπ.integrableOn_pi.const_mul m₁)).const_mul _,
    by rw [hsq]; exact (integrableOn_sub_sq_mul_pi hπ).const_mul _,
    by rw [hen]; exact h.integrableOn_variance.const_mul _,
    by rw [hsq, integral_const_mul, ← stationaryVariance_eq_integral_sq_sub hπ]
       exact one_div_mul_cancel hv_pos.ne',
    by rw [hmul, integral_const_mul,
        integral_sub (integrableOn_id_mul_density hπ) (hπ.integrableOn_pi.const_mul m₁),
        integral_const_mul, ← firstMoment_def, hπ.integral_eq_one, mul_one, sub_self, mul_zero],
    by have ht := h.tendsto_right_zero.mul_const (1 / s); rw [zero_mul] at ht
       exact ht.congr fun _ ↦ by rw [deriv_optimalEigenfn],
    by have ht := h.tendsto_left_zero.mul_const (1 / s); rw [zero_mul] at ht
       exact ht.congr fun _ ↦ by rw [deriv_optimalEigenfn]⟩

/-- Rayleigh quotient evaluation on $\phi_1^*$: $\mathcal{R}(\phi_1^*) = \lambda_1^*$. -/
theorem rayleighQuotient_optimalEigenfn {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (havg : averageVariance x₁ x₂ σ π = σ_hat_sq / 2) :
    rayleighQuotient x₁ x₂ σ π (optimalEigenfn x₁ x₂ π) = optimalRate x₁ x₂ π σ_hat_sq := by
  have hv_pos := stationaryVariance_pos h.stationary
  have hcongr : ∫ x in openInterval x₁ x₂,
        (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (optimalEigenfn x₁ x₂ π) x ^ 2 =
      ∫ x in openInterval x₁ x₂,
        (1 / stationaryVariance x₁ x₂ π) * ((1 / 2 : ℝ) * σ x ^ 2 * π x) :=
    setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun _ _ ↦ by
      rw [deriv_optimalEigenfn, div_pow, one_pow, Real.sq_sqrt hv_pos.le]; ring
  rw [rayleighQuotient_eq_energy_of_isAdmissibleTestFn
      (isAdmissibleTestFn_optimalEigenfn_of_reversible h),
    hcongr, integral_const_mul, ← averageVariance_def, havg, optimalRate_def]; ring

/-- Universal upper bound on the spectral gap: $\lambda_1 \le \lambda_1^*$. -/
theorem spectralGap_le_optimalRate {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (havg : averageVariance x₁ x₂ σ π = σ_hat_sq / 2) :
    spectralGap x₁ x₂ σ π ≤ optimalRate x₁ x₂ π σ_hat_sq :=
  (spectralGap_le_rayleighQuotient h.stationary
    (isAdmissibleTestFn_optimalEigenfn_of_reversible h)).trans_eq
    (rayleighQuotient_optimalEigenfn h havg)

private lemma tendsto_sub_firstMoment_mul_steinKernel_rightFilter {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Tendsto (fun x ↦ (firstMoment x₁ x₂ π - x) * steinKernel x₁ x₂ π x)
      (rightFilter x₁) (nhds 0) := by
  set m₁ := firstMoment x₁ x₂ π; have hm₁ := firstMoment_mem_openInterval hπ
  have hint_sq : IntegrableOn (fun z ↦ (m₁ - z) ^ 2 * π z) (openInterval x₁ x₂) :=
    (integrableOn_sub_sq_mul_pi hπ).congr_fun (fun _ _ ↦ by ring) (measurableSet_openInterval x₁ x₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setIntegral_openInterval_rightFilter hπ.lt hint_sq)
    (by filter_upwards [openInterval_mem_rightFilter hm₁.1] with x hx
        exact mul_nonneg (sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hx.2).le)
          (steinKernel_pos hπ (openInterval_sub_left hm₁ hx)).le) ?_
  filter_upwards [openInterval_mem_rightFilter hm₁.1] with x hx
  have hsub := openInterval_sub_left (openInterval_sub_left hm₁ hx)
  rw [steinKernel, ← integral_const_mul]
  exact setIntegral_mono_on (((integrableOn_sub_mul_pi hπ m₁).mono_set hsub).const_mul _)
    (hint_sq.mono_set hsub) (measurableSet_openInterval x₁ (x : EReal)) fun z hz ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (by nlinarith [EReal.coe_lt_coe_iff.mp hz.2, EReal.coe_lt_coe_iff.mp hx.2]) (hπ.nonneg z)

private lemma tendsto_sub_firstMoment_mul_steinKernel_leftFilter {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Tendsto (fun x ↦ (x - firstMoment x₁ x₂ π) * steinKernel x₁ x₂ π x)
      (leftFilter x₂) (nhds 0) := by
  set m₁ := firstMoment x₁ x₂ π; have hm₁ := firstMoment_mem_openInterval hπ
  have hint_sq := integrableOn_sub_sq_mul_pi hπ
  have hupper : Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval (x : EReal) x₂, (z - m₁) ^ 2 * π z)
      (leftFilter x₂) (nhds 0) := by
    have ht := (tendsto_setIntegral_openInterval_leftFilter hπ.lt hint_sq).const_sub
      (∫ z in openInterval x₁ x₂, (z - m₁) ^ 2 * π z); rw [sub_self] at ht
    exact ht.congr' <| by
      filter_upwards [openInterval_mem_leftFilter hπ.lt] with x hx
      linarith [setIntegral_openInterval_split hint_sq hx]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (by filter_upwards [openInterval_mem_leftFilter hm₁.2] with x hx
        exact mul_nonneg (sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp hx.1).le)
          (steinKernel_pos hπ (openInterval_sub_right hm₁ hx)).le) ?_
  filter_upwards [openInterval_mem_leftFilter hm₁.2] with x hx
  have hxI := openInterval_sub_right hm₁ hx; have hsub := openInterval_sub_right hxI
  rw [steinKernel_eq_right hπ hxI, ← integral_const_mul]
  exact setIntegral_mono_on (((integrableOn_id_sub_mul_pi hπ m₁).mono_set hsub).const_mul _)
    (hint_sq.mono_set hsub) (measurableSet_openInterval (x : EReal) x₂) fun z hz ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (by nlinarith [EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hz.1]) (hπ.nonneg z)

/-- Sturm–Liouville eigenpair verification for $(\lambda_1^*, \phi_1^*)$ on $(x_1, x_2)$. -/
theorem isSturmLiouvilleEigenpair_optimal {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    IsSturmLiouvilleEigenpair x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π
      (optimalRate x₁ x₂ π σ_hat_sq) (optimalEigenfn x₁ x₂ π) := by
  have hrev := isReversibleDiffusionOn_optimal hπ hσ
  have hadm := isAdmissibleTestFn_optimalEigenfn_of_reversible hrev
  have hv_pos := stationaryVariance_pos hπ; have hs_ne := (Real.sqrt_pos.mpr hv_pos).ne'
  have halg : ∀ x ∈ openInterval x₁ x₂, optimalEigenfn x₁ x₂ π x *
      ((1 / 2 : ℝ) * optimalVolatility x₁ x₂ π σ_hat_sq x ^ 2 * π x *
        deriv (optimalEigenfn x₁ x₂ π) x) =
      (optimalRate x₁ x₂ π σ_hat_sq / stationaryVariance x₁ x₂ π) *
        ((x - firstMoment x₁ x₂ π) * steinKernel x₁ x₂ π x) := fun x hx ↦ by
    rw [half_sq_optimalVolatility_eq hπ hσ.le hx,
      optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx,
      optimalEigenfn_apply, deriv_optimalEigenfn]
    field_simp [hs_ne, hv_pos.ne']; rw [Real.sq_sqrt hv_pos.le]; ring
  refine ⟨hadm.differentiableOn_test, fun x hx ↦ ?_, hadm.tendsto_right_zero,
    hadm.tendsto_left_zero, ?_, ?_, hadm.integrableOn_sq, hadm.integrableOn_energy, ?_⟩
  · have hd := (hrev.detailed_balance x hx).mul_const (1 / Real.sqrt (stationaryVariance x₁ x₂ π))
    rw [show (optimalDrift x₁ x₂ π σ_hat_sq x * π x) *
        (1 / Real.sqrt (stationaryVariance x₁ x₂ π)) =
        -optimalRate x₁ x₂ π σ_hat_sq * π x * optimalEigenfn x₁ x₂ π x by
      rw [optimalDrift_apply, optimalRate_def, optimalEigenfn_apply]; ring] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; rw [deriv_optimalEigenfn])
  · have ht := (tendsto_sub_firstMoment_mul_steinKernel_rightFilter hπ).const_mul
      (-(optimalRate x₁ x₂ π σ_hat_sq / stationaryVariance x₁ x₂ π)); rw [mul_zero] at ht
    exact ht.congr' <| by
      filter_upwards [openInterval_mem_rightFilter hπ.lt] with x hx; rw [halg x hx]; ring
  · have ht := (tendsto_sub_firstMoment_mul_steinKernel_leftFilter hπ).const_mul
      (optimalRate x₁ x₂ π σ_hat_sq / stationaryVariance x₁ x₂ π); rw [mul_zero] at ht
    exact ht.congr' <| by
      filter_upwards [openInterval_mem_leftFilter hπ.lt] with x hx; exact (halg x hx).symm
  · have hm₁ := firstMoment_mem_openInterval hπ; obtain ⟨x, hx⟩ := nonempty_openInterval hm₁.1
    exact ⟨x, openInterval_sub_left hm₁ hx, by
      rw [optimalEigenfn_apply]
      exact div_ne_zero (sub_ne_zero.mpr (EReal.coe_lt_coe_iff.mp hx.2).ne) hs_ne⟩

/-- Generator eigenpair verification for $(\lambda_1^*, \phi_1^*)$ on $(x_1, x_2)$. -/
theorem isGeneratorEigenpair_optimal {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    IsGeneratorEigenpair x₁ x₂ (optimalDrift x₁ x₂ π σ_hat_sq)
      (optimalVolatility x₁ x₂ π σ_hat_sq) π
      (optimalRate x₁ x₂ π σ_hat_sq) (optimalEigenfn x₁ x₂ π) :=
  isGeneratorEigenpair_of_isSturmLiouvilleEigenpair (isReversibleDiffusionOn_optimal hπ hσ)
    (isSturmLiouvilleEigenpair_optimal hπ hσ) fun _ _ ↦ by
      rw [show deriv (optimalEigenfn x₁ x₂ π) = fun _ ↦ 1 / Real.sqrt (stationaryVariance x₁ x₂ π)
        from funext (deriv_optimalEigenfn x₁ x₂ π)]
      exact differentiableAt_const _

private def upperTriangle (x₁ x₂ : EReal) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ openInterval x₁ x₂ ∧ p.2 ∈ openInterval x₁ x₂ ∧ p.2 < p.1}

private lemma measurableSet_upperTriangle (x₁ x₂ : EReal) :
    MeasurableSet (upperTriangle x₁ x₂) :=
  (((isOpen_openInterval x₁ x₂).preimage continuous_fst).inter
    (((isOpen_openInterval x₁ x₂).preimage continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst))).measurableSet

private lemma intervalIntegrable_deriv_sq_of_admissible {x₁ x₂ : EReal} {π Q : ℝ → ℝ}
    {σ_hat_sq : ℝ} (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q)
    {y x : ℝ} (hy : y ∈ openInterval x₁ x₂) (hx : x ∈ openInterval x₁ x₂) (hyx : y ≤ x) :
    IntegrableOn (fun t ↦ deriv Q t ^ 2) (Set.Icc y x) ∧
      IntervalIntegrable (fun t ↦ deriv Q t ^ 2) volume y x ∧
      IntervalIntegrable (deriv Q) volume y x := by
  let W : ℝ → ℝ := fun t ↦ optimalVarianceFn x₁ x₂ π σ_hat_sq t * π t
  have hIcc_sub := (convex_openInterval x₁ x₂).ordConnected.out hy hx
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y, Set.left_mem_Icc.mpr hyx⟩
    (fun t ht ↦ (hasDerivAt_optimalVarianceFn_mul_pi hπ
      (hIcc_sub ht)).continuousAt.continuousWithinAt : ContinuousOn W (Set.Icc y x))
  have hc_pos : 0 < W t₀ :=
    mul_pos (optimalVarianceFn_pos hπ hσ (hIcc_sub ht₀)) (hπ.pos_on t₀ (hIcc_sub ht₀))
  have hW_int : IntegrableOn (fun t ↦ W t * deriv Q t ^ 2) (Set.Icc y x) :=
    (hQ.integrableOn_energy.congr_fun (fun t ht ↦ by
      dsimp only [W]
      rw [half_sq_optimalVolatility_eq hπ hσ.le ht])
      (measurableSet_openInterval x₁ x₂)).mono_set hIcc_sub
  have hsq_int : IntegrableOn (fun t ↦ deriv Q t ^ 2) (Set.Icc y x) :=
    (hW_int.const_mul (W t₀)⁻¹).mono' ((measurable_deriv Q).pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hmin ht) (sq_nonneg (deriv Q t))) (inv_nonneg.mpr hc_pos.le)
        rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hle)
  refine ⟨hsq_int, (intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).mpr
    (hsq_int.mono_set Set.Ioc_subset_Icc_self),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).mpr <|
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).add
        (hsq_int.mono_set Set.Ioc_subset_Icc_self)).mono'
        (measurable_deriv Q).aestronglyMeasurable (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs]; change |deriv Q t| ≤ 1 + deriv Q t ^ 2
          nlinarith [sq_abs (deriv Q t), sq_nonneg (|deriv Q t| - 1)])⟩

private lemma cauchy_schwarz_defect_interval {x₁ x₂ : EReal} {π Q : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q)
    {y x : ℝ} (hy : y ∈ openInterval x₁ x₂) (hx : x ∈ openInterval x₁ x₂) (hyx : y < x) :
    (x - y) * ∫ t in y..x, (deriv Q t - (Q x - Q y) / (x - y)) ^ 2 =
      (x - y) * (∫ t in y..x, deriv Q t ^ 2) - (Q x - Q y) ^ 2 := by
  obtain ⟨_, hsq_ii, hd_ii⟩ := intervalIntegrable_deriv_sq_of_admissible hπ hσ hQ hy hx hyx.le
  have hftc : ∫ t in y..x, deriv Q t = Q x - Q y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ (hQ.differentiableOn_test t
      ((convex_openInterval x₁ x₂).ordConnected.out hy hx
        (by rwa [Set.uIcc_of_le hyx.le] at ht))).hasDerivAt) hd_ii
  set c := (Q x - Q y) / (x - y)
  rw [show (fun t ↦ (deriv Q t - c) ^ 2) = fun t ↦ (deriv Q t ^ 2 - (2 * c) * deriv Q t) + c ^ 2
      from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (hsq_ii.sub (hd_ii.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq_ii (hd_ii.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hftc]
  dsimp [c]; field_simp [(sub_pos.mpr hyx).ne']; ring

private lemma sq_sub_le_mul_integral_deriv_sq {x₁ x₂ : EReal} {π Q : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q)
    {p : ℝ × ℝ} (hp : p ∈ upperTriangle x₁ x₂) :
    (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) ≤
      (p.1 - p.2) * (∫ t in p.2..p.1, deriv Q t ^ 2) * (π p.1 * π p.2) := by
  have hnn : 0 ≤ (p.1 - p.2) * ∫ t in p.2..p.1, (deriv Q t - (Q p.1 - Q p.2) / (p.1 - p.2)) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hp.2.2.le)
      (intervalIntegral.integral_nonneg hp.2.2.le fun _ _ ↦ sq_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (by linarith [cauchy_schwarz_defect_interval hπ hσ hQ hp.2.1 hp.1 hp.2.2])
    (mul_nonneg (hπ.nonneg _) (hπ.nonneg _))

private lemma setIntegral_sq_sub_upperTriangle {x₁ x₂ : EReal} {π Q : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2)) (upperTriangle x₁ x₂) ∧
      ∫ p in upperTriangle x₁ x₂, (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) = 1 := by
  let I := openInterval x₁ x₂; let U := upperTriangle x₁ x₂
  let U' : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2}
  have hprod : ∀ {f g : ℝ → ℝ}, IntegrableOn f I → IntegrableOn g I →
      IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (I ×ˢ I) := fun hf hg ↦ by
    rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) =
      (volume.restrict I).prod (volume.restrict I) by rw [Measure.prod_restrict]; rfl]
    exact hf.mul_prod hg
  have h1 := hprod hQ.integrableOn_sq hπ.integrableOn_pi
  have h2 := (hprod hQ.integrableOn_mul hQ.integrableOn_mul).const_mul 2
  have h3 := hprod hπ.integrableOn_pi hQ.integrableOn_sq
  have hfun : (fun p : ℝ × ℝ ↦ (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2)) =
      fun p ↦ ((π p.1 * Q p.1 ^ 2) * π p.2 - 2 * ((π p.1 * Q p.1) * (π p.2 * Q p.2))) +
        π p.1 * (π p.2 * Q p.2 ^ 2) := funext fun _ ↦ by ring
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2)) (I ×ˢ I) := by
    rw [hfun]; exact (h1.sub h2).add h3
  have htot : ∫ p in I ×ˢ I, (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) = 2 := by
    have hadd := integral_add (h1.sub h2) h3; simp only [Pi.sub_apply] at hadd
    rw [hfun, hadd, integral_sub h1 h2, integral_const_mul,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod_mul (f := fun x ↦ π x * Q x ^ 2) (g := π),
      setIntegral_prod_mul (f := fun x ↦ π x * Q x) (g := fun y ↦ π y * Q y),
      setIntegral_prod_mul (f := π) (g := fun y ↦ π y * Q y ^ 2),
      hQ.integral_sq_eq_one, hπ.integral_eq_one, hQ.integral_mul_eq_zero]; ring
  have hdiag : volume ({p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp only [show ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 from fun x ↦ by
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
        measure_singleton], lintegral_zero]
  have hunion : U ∪ U' = (I ×ˢ I) \ {p : ℝ × ℝ | p.1 = p.2} := by
    ext ⟨x, y⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_prod, U, U',
      upperTriangle]
    exact ⟨fun h ↦ h.elim (fun ⟨hx, hy, hlt⟩ ↦ ⟨⟨hx, hy⟩, hlt.ne'⟩)
        (fun ⟨hx, hy, hlt⟩ ↦ ⟨⟨hx, hy⟩, hlt.ne⟩),
      fun ⟨⟨hx, hy⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr ⟨hx, hy, h⟩)
        (fun h ↦ Or.inl ⟨hx, hy, h⟩)⟩
  have hU'_eq : U' = Prod.swap ⁻¹' U := by
    ext ⟨x, y⟩; simp [U, U', upperTriangle, I, and_left_comm, and_comm]
  have hswap : ∫ p in U', (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) =
      ∫ p in U, (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) := by
    rw [hU'_eq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.measurePreserving_swap.setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding]
    exact setIntegral_congr_fun (measurableSet_upperTriangle x₁ x₂) fun _ _ ↦ by dsimp; ring
  have hU_sub : U ⊆ I ×ˢ I := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hsplit : ∫ p in I ×ˢ I, (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) =
      (∫ p in U, (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2)) +
        ∫ p in U', (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2) := by
    rw [← setIntegral_congr_set (sdiff_null_ae_eq_self hdiag), ← hunion,
      setIntegral_union (Set.disjoint_left.mpr fun p (h1 : p ∈ U) (h2 : p ∈ U') ↦
        lt_asymm h1.2.2 h2.2.2)
        (hU'_eq ▸ (measurableSet_upperTriangle x₁ x₂).preimage measurable_swap)
        (hint.mono_set hU_sub) (hint.mono_set (fun _ hp ↦ ⟨hp.1, hp.2.1⟩ : U' ⊆ I ×ˢ I))]
  exact ⟨hint.mono_set hU_sub, by linarith⟩

private lemma integral_prod_steinKernel {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {t : ℝ} (ht : t ∈ openInterval x₁ x₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) * (π p.1 * π p.2))
        ((openInterval (t : EReal) x₂) ×ˢ (openInterval x₁ (t : EReal))) ∧
      ∫ p in (openInterval (t : EReal) x₂) ×ˢ (openInterval x₁ (t : EReal)),
        (p.1 - p.2) * (π p.1 * π p.2) = steinKernel x₁ x₂ π t := by
  let IR := openInterval (t : EReal) x₂; let IL := openInterval x₁ (t : EReal)
  have hfun : (fun p : ℝ × ℝ ↦ (p.1 - p.2) * (π p.1 * π p.2)) =
      fun p ↦ (p.1 * π p.1) * π p.2 - π p.1 * (p.2 * π p.2) := funext fun _ ↦ by ring
  have hvol : (volume : Measure (ℝ × ℝ)).restrict (IR ×ˢ IL) =
      (volume.restrict IR).prod (volume.restrict IL) := by rw [Measure.prod_restrict]; rfl
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 * π p.1) * π p.2) (IR ×ˢ IL) := by
    rw [IntegrableOn, hvol]
    exact ((integrableOn_id_mul_density hπ).mono_set (openInterval_sub_right ht)).mul_prod
      (hπ.integrableOn_pi.mono_set (openInterval_sub_left ht))
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ π p.1 * (p.2 * π p.2)) (IR ×ˢ IL) := by
    rw [IntegrableOn, hvol]
    exact (hπ.integrableOn_pi.mono_set (openInterval_sub_right ht)).mul_prod
      ((integrableOn_id_mul_density hπ).mono_set (openInterval_sub_left ht))
  refine ⟨by rw [hfun]; exact h1.sub h2, ?_⟩
  rw [hfun, integral_sub h1 h2, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul (f := fun x ↦ x * π x) (g := π),
    setIntegral_prod_mul (f := π) (g := fun y ↦ y * π y)]
  have hsp1 := setIntegral_openInterval_split hπ.integrableOn_pi ht; rw [hπ.integral_eq_one] at hsp1
  have hsp2 := setIntegral_openInterval_split (integrableOn_id_mul_density hπ) ht
  rw [← firstMoment_def] at hsp2
  have hsub : ∫ z in IL, (firstMoment x₁ x₂ π - z) * π z =
      firstMoment x₁ x₂ π * (∫ z in IL, π z) - ∫ z in IL, z * π z := by
    rw [show (fun z ↦ (firstMoment x₁ x₂ π - z) * π z) =
        fun z ↦ firstMoment x₁ x₂ π * π z - z * π z from funext fun _ ↦ by ring,
      integral_sub ((hπ.integrableOn_pi.mono_set (openInterval_sub_left ht)).const_mul _)
        ((integrableOn_id_mul_density hπ).mono_set (openInterval_sub_left ht)), integral_const_mul]
  rw [show ∫ x in IR, x * π x = firstMoment x₁ x₂ π - ∫ y in IL, y * π y by linarith,
    show ∫ x in IR, π x = 1 - ∫ y in IL, π y by linarith, steinKernel, hsub]; ring

private lemma poincare_tonelli_identity {x₁ x₂ : EReal} {π Q : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        (p.1 - p.2) * (∫ t in p.2..p.1, deriv Q t ^ 2) * (π p.1 * π p.2))
        (upperTriangle x₁ x₂) ∧
      ∫ p in upperTriangle x₁ x₂,
        (p.1 - p.2) * (∫ t in p.2..p.1, deriv Q t ^ 2) * (π p.1 * π p.2) =
          (1 / optimalRate x₁ x₂ π σ_hat_sq) *
            rayleighQuotient x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q := by
  let I := openInterval x₁ x₂; let U := upperTriangle x₁ x₂
  let H : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) * (∫ t in p.2..p.1, deriv Q t ^ 2) * (π p.1 * π p.2)
  have hI := measurableSet_openInterval x₁ x₂; have hU := measurableSet_upperTriangle x₁ x₂
  have hπ_m := measurable_of_continuousOn_open_of_eq_zero_off (isOpen_openInterval x₁ x₂)
    hπ.continuousOn_pi hπ.eq_zero_off
  let μp : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict U
  let μt : Measure ℝ := volume.restrict I
  let F : (ℝ × ℝ) × ℝ → ℝ≥0∞ := {q : (ℝ × ℝ) × ℝ | q.1.2 < q.2 ∧ q.2 < q.1.1}.indicator fun q ↦
    ENNReal.ofReal ((q.1.1 - q.1.2) * (π q.1.1 * π q.1.2) * deriv Q q.2 ^ 2)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((((measurable_fst.comp measurable_fst).sub
      (measurable_snd.comp measurable_fst)).mul
      ((hπ_m.comp (measurable_fst.comp measurable_fst)).mul
      (hπ_m.comp (measurable_snd.comp measurable_fst)))).mul
      (((measurable_deriv Q).pow_const 2).comp measurable_snd))).indicator
      ((isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_fst.comp continuous_fst))).measurableSet
  have h_ptwise : ∀ p ∈ U, ∫⁻ t, F (p, t) ∂μt = ENNReal.ofReal (H p) := by
    rintro p ⟨hp1, hp2, hplt⟩
    have hnn_c : 0 ≤ (p.1 - p.2) * (π p.1 * π p.2) :=
      mul_nonneg (sub_nonneg.mpr hplt.le) (mul_nonneg (hπ.nonneg _) (hπ.nonneg _))
    obtain ⟨hsq_int, _, _⟩ := intervalIntegrable_deriv_sq_of_admissible hπ hσ hQ hp2 hp1 hplt.le
    rw [show (fun t ↦ F (p, t)) = (Set.Ioo p.2 p.1).indicator (fun t ↦
          ENNReal.ofReal ((p.1 - p.2) * (π p.1 * π p.2) * deriv Q t ^ 2)) from
        funext fun _ ↦ by simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioo],
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_comm, Set.inter_eq_right.mpr
        (Set.Ioo_subset_Icc_self.trans ((convex_openInterval x₁ x₂).ordConnected.out hp2 hp1)),
      setLIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ ENNReal.ofReal_mul hnn_c),
      lintegral_const_mul _ (((measurable_deriv Q).pow_const 2).ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal (hsq_int.mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun _ ↦ sq_nonneg _), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hplt.le, ← ENNReal.ofReal_mul hnn_c]
    congr 1; dsimp [H]; ring
  have h_rhs : ∫⁻ t, ∫⁻ p, F (p, t) ∂μp ∂μt =
      ENNReal.ofReal ((1 / optimalRate x₁ x₂ π σ_hat_sq) *
        rayleighQuotient x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q) := by
    have hinner : ∫⁻ t in I, ∫⁻ p, F (p, t) ∂μp =
        ∫⁻ t in I, ENNReal.ofReal (steinKernel x₁ x₂ π t * deriv Q t ^ 2) := by
      refine setLIntegral_congr_fun hI fun t ht ↦ ?_
      let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < t ∧ t < p.1}
      have hR_m : MeasurableSet R := ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const continuous_fst)).measurableSet
      have hset : U ∩ R = (openInterval (t : EReal) x₂) ×ˢ (openInterval x₁ (t : EReal)) := by
        ext ⟨x, y⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, mem_openInterval,
          R, U, upperTriangle]
        exact ⟨fun ⟨⟨⟨_, hx₂⟩, ⟨hy₁, _⟩, _⟩, hyt, htx⟩ ↦
            ⟨⟨EReal.coe_lt_coe htx, hx₂⟩, ⟨hy₁, EReal.coe_lt_coe hyt⟩⟩,
          fun ⟨⟨htx, hx₂⟩, ⟨hy₁, hyt⟩⟩ ↦ ⟨⟨⟨ht.1.trans htx, hx₂⟩, ⟨hy₁, hyt.trans ht.2⟩,
            (EReal.coe_lt_coe_iff.mp hyt).trans (EReal.coe_lt_coe_iff.mp htx)⟩,
            EReal.coe_lt_coe_iff.mp hyt, EReal.coe_lt_coe_iff.mp htx⟩⟩
      have hpm := (measurableSet_openInterval (t : EReal) x₂).prod
        (measurableSet_openInterval x₁ (t : EReal))
      obtain ⟨hint_prod_sk, hval_sk⟩ := integral_prod_steinKernel hπ ht
      rw [show (fun p ↦ F (p, t)) = R.indicator (fun p ↦
            ENNReal.ofReal ((p.1 - p.2) * (π p.1 * π p.2) * deriv Q t ^ 2)) from
          funext fun _ ↦ by simp only [F, R, Set.indicator_apply, Set.mem_ofPred_eq],
        lintegral_indicator hR_m, Measure.restrict_restrict hR_m, Set.inter_comm, hset,
        setLIntegral_congr_fun hpm (fun _ _ ↦ by
          rw [mul_comm _ (deriv Q t ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]),
        lintegral_const_mul (ENNReal.ofReal (deriv Q t ^ 2))
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) * (π p.1 * π p.2))),
        ← ofReal_integral_eq_lintegral_ofReal hint_prod_sk
          (ae_restrict_of_forall_mem hpm fun _ hp ↦
            mul_nonneg (sub_nonneg.mpr (EReal.coe_lt_coe_iff.mp (hp.2.2.trans hp.1.1)).le)
              (mul_nonneg (hπ.nonneg _) (hπ.nonneg _))),
        hval_sk, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    have hW_eq : ∀ t ∈ I, (1 / optimalRate x₁ x₂ π σ_hat_sq) *
        ((1 / 2 : ℝ) * optimalVolatility x₁ x₂ π σ_hat_sq t ^ 2 * π t * deriv Q t ^ 2) =
        steinKernel x₁ x₂ π t * deriv Q t ^ 2 := fun t ht ↦ by
      rw [half_sq_optimalVolatility_eq hπ hσ.le ht,
        optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ ht]
      field_simp [(optimalRate_pos hπ hσ).ne']
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal
      (IntegrableOn.congr_fun (hQ.integrableOn_energy.const_mul (1 / optimalRate x₁ x₂ π σ_hat_sq))
        hW_eq hI)
      (ae_restrict_of_forall_mem hI fun t ht ↦ mul_nonneg (steinKernel_pos hπ ht).le (sq_nonneg _)),
      rayleighQuotient_eq_energy_of_isAdmissibleTestFn hQ, ← integral_const_mul]
    exact congrArg ENNReal.ofReal (setIntegral_congr_fun hI fun t ht ↦ (hW_eq t ht).symm)
  have hH_nn : ∀ p ∈ U, 0 ≤ H p := fun p hp ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.2.le)
      (intervalIntegral.integral_nonneg hp.2.2.le fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (hπ.nonneg _) (hπ.nonneg _))
  exact integrableOn_and_integral_of_lintegral_ofReal hU
    (((hF_meas.lintegral_prod_right').ennreal_toReal).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem hU fun p hp ↦ by
        dsimp only; rw [h_ptwise p hp, ENNReal.toReal_ofReal (hH_nn p hp)]))
    hH_nn (mul_nonneg (one_div_nonneg.mpr (optimalRate_pos hπ hσ).le) (rayleighQuotient_nonneg hπ))
    (by rw [← setLIntegral_congr_fun hU h_ptwise,
          lintegral_lintegral_swap (f := fun p t ↦ F (p, t)) hF_meas.aemeasurable, h_rhs])

/-- Weighted Poincaré inequality for the optimal variance function: every admissible test function
$Q$ satisfies $\lambda_1^* \le \mathcal{R}_{\sigma^*}(Q)$. -/
theorem weighted_poincare_optimalVarianceFn {x₁ x₂ : EReal} {π Q : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q) :
    optimalRate x₁ x₂ π σ_hat_sq ≤
      rayleighQuotient x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q := by
  obtain ⟨hint_sq, hval_sq⟩ := setIntegral_sq_sub_upperTriangle hπ hQ
  obtain ⟨hint_H, hval_H⟩ := poincare_tonelli_identity hπ hσ hQ
  have hle := setIntegral_mono_on hint_sq hint_H (measurableSet_upperTriangle x₁ x₂)
    fun _ hp ↦ sq_sub_le_mul_integral_deriv_sq hπ hσ hQ hp
  rw [hval_sq, hval_H] at hle
  have hlam := optimalRate_pos hπ hσ
  have hmul := mul_le_mul_of_nonneg_left hle hlam.le
  rwa [mul_one, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul

/-- Uniqueness of the optimal eigenmode up to sign: any admissible test function attaining
$\lambda_1^*$ agrees with $\pm \phi_1^*$ on $(x_1, x_2)$. -/
theorem optimal_eigenmode_unique {x₁ x₂ : EReal} {π Q : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq)
    (hQ : IsAdmissibleTestFn x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q)
    (hopt : rayleighQuotient x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π Q =
      optimalRate x₁ x₂ π σ_hat_sq) :
    (∀ x ∈ openInterval x₁ x₂, Q x = optimalEigenfn x₁ x₂ π x) ∨
      (∀ x ∈ openInterval x₁ x₂, Q x = -optimalEigenfn x₁ x₂ π x) := by
  let I := openInterval x₁ x₂; let U := upperTriangle x₁ x₂
  let D : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) * (∫ t in p.2..p.1, deriv Q t ^ 2) * (π p.1 * π p.2) -
    (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2)
  obtain ⟨hint_sq, hval_sq⟩ := setIntegral_sq_sub_upperTriangle hπ hQ
  obtain ⟨hint_H, hval_H⟩ := poincare_tonelli_identity hπ hσ hQ
  have hD_ae : D =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem (measurableSet_upperTriangle x₁ x₂) fun _ hp ↦
        sub_nonneg.mpr (sq_sub_le_mul_integral_deriv_sq hπ hσ hQ hp))
      (hint_H.sub hint_sq : IntegrableOn D U)).mp (by
        change ∫ p in U, ((p.1 - p.2) * (∫ t in p.2..p.1, deriv Q t ^ 2) * (π p.1 * π p.2) -
          (Q p.1 - Q p.2) ^ 2 * (π p.1 * π p.2)) = 0
        rw [integral_sub hint_H hint_sq, hval_H, hval_sq, hopt,
          one_div_mul_cancel (optimalRate_pos hπ hσ).ne', sub_self])
  have haff_seg : ∀ {y x : ℝ}, y ∈ I → x ∈ I → y < x → D (x, y) = 0 → ∀ z ∈ Set.Icc y x,
      Q z - Q y = ((Q x - Q y) / (x - y)) * (z - y) := by
    intro y x hy hx hyx hDz z hz
    have hdiff0 : (x - y) * (∫ t in y..x, deriv Q t ^ 2) - (Q x - Q y) ^ 2 = 0 := by
      rw [show D (x, y) = ((x - y) * (∫ t in y..x, deriv Q t ^ 2) - (Q x - Q y) ^ 2) *
          (π x * π y) by dsimp [D]; ring] at hDz
      exact (mul_eq_zero.mp hDz).resolve_right (mul_pos (hπ.pos_on x hx) (hπ.pos_on y hy)).ne'
    have hdef := cauchy_schwarz_defect_interval hπ hσ hQ hy hx hyx; rw [hdiff0] at hdef
    set c := (Q x - Q y) / (x - y)
    obtain ⟨hsq_int, _, hd_ii⟩ := intervalIntegrable_deriv_sq_of_admissible hπ hσ hQ hy hx hyx.le
    have hsub_int : IntegrableOn (fun t ↦ (deriv Q t - c) ^ 2) (Set.Ioc y x) := by
      rw [show (fun t ↦ (deriv Q t - c) ^ 2) = fun t ↦ (deriv Q t ^ 2 - (2 * c) * deriv Q t) +
        c ^ 2 from funext fun _ ↦ by ring]
      exact ((hsq_int.mono_set Set.Ioc_subset_Icc_self).sub
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx.le).mp hd_ii).const_mul (2 * c))).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hae_eq : deriv Q =ᵐ[volume.restrict (Set.Ioc y z)] fun _ ↦ c := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hz.2)
        ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_int).mp (by
          rw [← intervalIntegral.integral_of_le hyx.le]
          exact (mul_eq_zero.mp hdef).resolve_left (sub_pos.mpr hyx).ne'))] with t ht
      linarith [sq_eq_zero_iff.mp ht]
    have hftc : ∫ t in y..z, deriv Q t = Q z - Q y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ (hQ.differentiableOn_test t
        ((convex_openInterval x₁ x₂).ordConnected.out hy
          ((convex_openInterval x₁ x₂).ordConnected.out hy hx hz)
          (by rwa [Set.uIcc_of_le hz.1] at ht))).hasDerivAt)
        (hd_ii.mono_set (Set.uIcc_subset_uIcc_left (by rwa [Set.uIcc_of_le hyx.le])))
    rw [← hftc, intervalIntegral.integral_of_le hz.1, integral_congr_ae hae_eq,
      ← intervalIntegral.integral_of_le hz.1, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  have hm₁ := firstMoment_mem_openInterval hπ
  obtain ⟨a₀, ha₀L⟩ := nonempty_openInterval hm₁.1
  set b₀ := firstMoment x₁ x₂ π; have ha₀ : a₀ ∈ I := openInterval_sub_left hm₁ ha₀L
  have hab₀ : a₀ < b₀ := EReal.coe_lt_coe_iff.mp ha₀L.2
  set c := (Q b₀ - Q a₀) / (b₀ - a₀); set d := Q a₀ - c * a₀
  have haff : ∀ z ∈ I, Q z = c * z + d := fun z hz ↦ by
    let a := min a₀ z; let b := max b₀ z
    have ha : a ∈ I := by rcases le_total a₀ z with h | h <;> simp [a, h, ha₀, hz]
    have hb : b ∈ I := by
      rcases le_total b₀ z with h | h <;> simp only [b, max_eq_right, max_eq_left, h]
      · exact hz
      · exact hm₁
    have hab : a < b := (min_le_left a₀ z).trans_lt (hab₀.trans_le (le_max_left b₀ z))
    let R : Set (ℝ × ℝ) := (openInterval (b : EReal) x₂) ×ˢ (openInterval x₁ (a : EReal))
    have : (ae (volume.restrict R)).NeBot := ae_neBot.mpr <| by
      obtain ⟨rx, hrx⟩ := nonempty_openInterval hb.2; obtain ⟨ry, hry⟩ := nonempty_openInterval ha.1
      rw [ne_eq, Measure.restrict_eq_zero]
      exact (((isOpen_openInterval (b : EReal) x₂).prod
        (isOpen_openInterval x₁ (a : EReal))).measure_pos volume ⟨(rx, ry), hrx, hry⟩).ne'
    obtain ⟨⟨x, y⟩, ⟨hxR, hyR⟩, hDxy⟩ :=
      ((ae_restrict_mem ((measurableSet_openInterval (b : EReal) x₂).prod
        (measurableSet_openInterval x₁ (a : EReal)))).and
        (ae_restrict_of_ae_restrict_of_subset (fun _ ⟨hxR, hyR⟩ ↦
          ⟨openInterval_sub_right hb hxR, openInterval_sub_left ha hyR,
            (EReal.coe_lt_coe_iff.mp hyR.2).trans (hab.trans (EReal.coe_lt_coe_iff.mp hxR.1))⟩ :
          R ⊆ U) hD_ae)).exists
    have hya := EReal.coe_lt_coe_iff.mp hyR.2; have hbx := EReal.coe_lt_coe_iff.mp hxR.1
    have hseg := haff_seg (openInterval_sub_left ha hyR) (openInterval_sub_right hb hxR)
      (hya.trans (hab.trans hbx)) hDxy
    have haL := hya.le.trans (min_le_left a₀ z); have hbR := (le_max_left b₀ z).trans hbx.le
    have hqa := hseg a₀ ⟨haL, hab₀.le.trans hbR⟩; have hqb := hseg b₀ ⟨haL.trans hab₀.le, hbR⟩
    have hqz := hseg z ⟨hya.le.trans (min_le_right a₀ z), (le_max_right b₀ z).trans hbx.le⟩
    have hslope : (Q x - Q y) / (x - y) = c := by
      dsimp [c]; rw [eq_comm, div_eq_iff (sub_pos.mpr hab₀).ne']; linarith
    rw [hslope] at hqa hqz; dsimp [d]; linarith
  rcases le_or_gt 0 c with hc | hc
  · exact Or.inl <| optimal_eigenfn_eq hπ (sq_nonneg c)
      (fun x hx ↦ by rw [Real.sqrt_sq hc]; exact haff x hx)
      hQ.integral_mul_eq_zero hQ.integral_sq_eq_one
  · right
    have hneg := optimal_eigenfn_eq (φ₁ := fun x ↦ -Q x) (ν := (-c) ^ 2) (c := -d) hπ
      (sq_nonneg (-c)) (fun x hx ↦ by rw [Real.sqrt_sq (neg_pos.mpr hc).le, haff x hx]; ring)
      (by simp only [mul_neg, integral_neg, hQ.integral_mul_eq_zero, neg_zero])
      (by simp only [neg_sq, hQ.integral_sq_eq_one])
    intro x hx; have hx' := hneg x hx; rw [optimalEigenfn_apply]; linarith

/-- Exact spectral-gap attainment: $\lambda_1(\sigma^*) = \lambda_1^*$. -/
theorem spectralGap_optimalVolatility {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    spectralGap x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π = optimalRate x₁ x₂ π σ_hat_sq := by
  refine le_antisymm (spectralGap_le_optimalRate (isReversibleDiffusionOn_optimal hπ hσ)
    (averageVariance_optimalVolatility hπ hσ.le)) ?_
  rw [spectralGap_def]
  exact le_csInf ⟨_, optimalEigenfn x₁ x₂ π,
      isAdmissibleTestFn_optimalEigenfn_of_reversible (isReversibleDiffusionOn_optimal hπ hσ), rfl⟩
    fun _ ⟨_, hQ, hr⟩ ↦ hr ▸ weighted_poincare_optimalVarianceFn hπ hσ hQ

/-- Main optimal diffusion theorem bundling reversibility, positivity and the CDF variance formula,
average variance constraint, Sturm–Liouville and generator eigenpairs, universal spectral-gap upper
bound, and exact attainment of the optimal convergence rate and relaxation time. -/
theorem optimal_diffusion_theorem {x₁ x₂ : EReal} {π : ℝ → ℝ} {σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hσ : 0 < σ_hat_sq) :
    IsReversibleDiffusionOn x₁ x₂ (optimalDrift x₁ x₂ π σ_hat_sq)
        (optimalVolatility x₁ x₂ π σ_hat_sq) π ∧
      (∀ x ∈ openInterval x₁ x₂,
        0 < optimalVarianceFn x₁ x₂ π σ_hat_sq x ∧
          (1 / 2 : ℝ) * optimalVolatility x₁ x₂ π σ_hat_sq x ^ 2 =
            (1 / π x) * ((σ_hat_sq / (2 * stationaryVariance x₁ x₂ π)) *
              ((firstMoment x₁ x₂ π - x) * cdfOn x₁ π x +
                ∫ z in openInterval x₁ (x : EReal), cdfOn x₁ π z))) ∧
      averageVariance x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π = σ_hat_sq / 2 ∧
      IsSturmLiouvilleEigenpair x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π
        (optimalRate x₁ x₂ π σ_hat_sq) (optimalEigenfn x₁ x₂ π) ∧
      IsGeneratorEigenpair x₁ x₂ (optimalDrift x₁ x₂ π σ_hat_sq)
        (optimalVolatility x₁ x₂ π σ_hat_sq) π
        (optimalRate x₁ x₂ π σ_hat_sq) (optimalEigenfn x₁ x₂ π) ∧
      (∀ μ σ : ℝ → ℝ, IsReversibleDiffusionOn x₁ x₂ μ σ π →
        averageVariance x₁ x₂ σ π = σ_hat_sq / 2 →
        spectralGap x₁ x₂ σ π ≤ optimalRate x₁ x₂ π σ_hat_sq) ∧
      spectralGap x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π =
        optimalRate x₁ x₂ π σ_hat_sq ∧
      1 / spectralGap x₁ x₂ (optimalVolatility x₁ x₂ π σ_hat_sq) π =
        optimalRelaxationTime x₁ x₂ π σ_hat_sq := by
  have hgap := spectralGap_optimalVolatility hπ hσ
  refine ⟨isReversibleDiffusionOn_optimal hπ hσ,
    fun x hx ↦ ⟨optimalVarianceFn_pos hπ hσ hx,
      (half_sq_optimalVolatility_eq hπ hσ.le hx).trans (optimalVarianceFn_eq_cdf_formula hπ hx)⟩,
    averageVariance_optimalVolatility hπ hσ.le, isSturmLiouvilleEigenpair_optimal hπ hσ,
    isGeneratorEigenpair_optimal hπ hσ, fun _ _ hrev havg ↦ spectralGap_le_optimalRate hrev havg,
    hgap, by rw [hgap, one_div, optimalRelaxationTime_eq_inv_optimalRate]⟩

private lemma spectralGap_congr_sq {x₁ x₂ : EReal} {σ₁ σ₂ π : ℝ → ℝ} (hx : x₁ < x₂)
    (hsq : ∀ x ∈ openInterval x₁ x₂, σ₁ x ^ 2 = σ₂ x ^ 2) :
    spectralGap x₁ x₂ σ₁ π = spectralGap x₁ x₂ σ₂ π := by
  have hconv : ∀ (σa σb : ℝ → ℝ), (∀ x ∈ openInterval x₁ x₂, σa x ^ 2 = σb x ^ 2) →
      ∀ Q, IsAdmissibleTestFn x₁ x₂ σa π Q → IsAdmissibleTestFn x₁ x₂ σb π Q :=
    fun _ _ heq _ hQ ↦ ⟨hQ.differentiableOn_test, hQ.integrableOn_mul, hQ.integrableOn_sq,
      hQ.integrableOn_energy.congr_fun (fun x hx' ↦ by dsimp only; rw [heq x hx'])
        (measurableSet_openInterval x₁ x₂),
      hQ.integral_sq_eq_one, hQ.integral_mul_eq_zero,
      hQ.tendsto_right_zero.congr' <| by
        filter_upwards [openInterval_mem_rightFilter hx] with x hx'; rw [heq x hx'],
      hQ.tendsto_left_zero.congr' <| by
        filter_upwards [openInterval_mem_leftFilter hx] with x hx'; rw [heq x hx']⟩
  have hray : ∀ Q, rayleighQuotient x₁ x₂ σ₁ π Q = rayleighQuotient x₁ x₂ σ₂ π Q := fun Q ↦ by
    rw [rayleighQuotient_def, rayleighQuotient_def]; congr 1
    exact setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun x hx' ↦ by rw [hsq x hx']
  rw [spectralGap_def, spectralGap_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨Q, hQ, hr⟩ ↦ ⟨Q, hconv σ₁ σ₂ hsq Q hQ, (hray Q).symm.trans hr⟩,
    fun ⟨Q, hQ, hr⟩ ↦ ⟨Q, hconv σ₂ σ₁ (fun x hx' ↦ (hsq x hx').symm) Q hQ, (hray Q).trans hr⟩⟩

/-- Linear-drift optimality characterization: any reversible diffusion with affine drift
$\mu(x) = a x + b$ on $(x_1, x_2)$ and average variance $\widehat{\sigma}^2 / 2 > 0$ coincides
with the optimal diffusion, with $a = -\lambda_1^*$, $b = \lambda_1^* m_1$, and spectral gap
$\lambda_1 = -a = \lambda_1^*$. -/
theorem isOptimal_of_linear_drift {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ} {a b σ_hat_sq : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (hlin : ∀ x ∈ openInterval x₁ x₂, μ x = a * x + b)
    (havg : averageVariance x₁ x₂ σ π = σ_hat_sq / 2)
    (hσ : 0 < σ_hat_sq) :
    a = -optimalRate x₁ x₂ π σ_hat_sq ∧
      b = optimalRate x₁ x₂ π σ_hat_sq * firstMoment x₁ x₂ π ∧
      (∀ x ∈ openInterval x₁ x₂,
        μ x = optimalDrift x₁ x₂ π σ_hat_sq x ∧
          (1 / 2 : ℝ) * σ x ^ 2 = optimalVarianceFn x₁ x₂ π σ_hat_sq x) ∧
      spectralGap x₁ x₂ σ π = -a ∧
      spectralGap x₁ x₂ σ π = optimalRate x₁ x₂ π σ_hat_sq := by
  have hπ := h.stationary; set m₁ := firstMoment x₁ x₂ π
  have hb_eq : b = -a * m₁ := by
    have hmean := integral_drift_mul_density_eq_zero h
      (IntegrableOn.congr_fun
        (((integrableOn_id_mul_density hπ).const_mul a).add (hπ.integrableOn_pi.const_mul b))
        (fun x hx ↦ by simp only [Pi.add_apply]; rw [hlin x hx]; ring)
        (measurableSet_openInterval x₁ x₂))
    rw [setIntegral_congr_fun (measurableSet_openInterval x₁ x₂)
        (fun x hx ↦ show μ x * π x = a * (x * π x) + b * π x by rw [hlin x hx]; ring),
      integral_add ((integrableOn_id_mul_density hπ).const_mul a)
        (hπ.integrableOn_pi.const_mul b),
      integral_const_mul, integral_const_mul, ← firstMoment_def, hπ.integral_eq_one, mul_one]
      at hmean
    linarith
  have hdiff : ∀ x ∈ openInterval x₁ x₂,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y - (-a) * steinKernel x₁ x₂ π y) 0 x :=
    fun x hx ↦ by
      have hsub := (h.detailed_balance x hx).sub ((hasDerivAt_steinKernel hπ hx).const_mul (-a))
      rwa [show μ x * π x - (-a) * ((m₁ - x) * π x) = 0 by rw [hlin x hx, hb_eq]; ring] at hsub
  obtain ⟨C, hC⟩ := optimal_eigenfn_eq_affine_of_deriv_eq_sqrt (ν := 0) hπ.lt
    (fun z hz ↦ (hdiff z hz).differentiableAt)
    (fun z hz ↦ by rw [(hdiff z hz).deriv, Real.sqrt_zero])
  have hFG : ∀ x ∈ openInterval x₁ x₂,
      (1 / 2 : ℝ) * σ x ^ 2 * π x = (-a) * steinKernel x₁ x₂ π x := by
    have hlim_G := (tendsto_setIntegral_openInterval_rightFilter hπ.lt
      (integrableOn_sub_mul_pi hπ m₁)).const_mul (-a)
    rw [mul_zero] at hlim_G
    have hlim_diff := h.tendsto_right_zero.sub hlim_G; rw [sub_zero] at hlim_diff
    have hlim_const : Tendsto (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y - (-a) * steinKernel x₁ x₂ π y)
        (rightFilter x₁) (nhds C) := tendsto_const_nhds.congr' <| by
      filter_upwards [openInterval_mem_rightFilter hπ.lt] with y hy
      have hyC := hC y hy; rw [Real.sqrt_zero, zero_mul, zero_add] at hyC; exact hyC.symm
    have : (rightFilter x₁).NeBot := by
      induction x₁ using EReal.rec with
      | bot => rw [rightFilter_bot]; infer_instance
      | coe c => rw [rightFilter_coe]; exact nhdsGT_neBot c
      | top => exact False.elim (not_top_lt hπ.lt)
    have hC0 : C = 0 := tendsto_nhds_unique hlim_const hlim_diff
    intro x hx; have hxC := hC x hx; rw [Real.sqrt_zero, zero_mul, zero_add, hC0] at hxC; linarith
  have havg_eq : σ_hat_sq / 2 = (-a) * stationaryVariance x₁ x₂ π := by
    rw [← havg, averageVariance_def, setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) hFG,
      integral_const_mul, (integrableOn_steinKernel_and_integral hπ).2]
  have ha_eq : a = -optimalRate x₁ x₂ π σ_hat_sq := by
    rw [optimalRate_def]; field_simp [(stationaryVariance_pos hπ).ne']; linarith
  have hb_opt : b = optimalRate x₁ x₂ π σ_hat_sq * m₁ := by rw [hb_eq, ha_eq]; ring
  have hpoint : ∀ x ∈ openInterval x₁ x₂,
      μ x = optimalDrift x₁ x₂ π σ_hat_sq x ∧
        (1 / 2 : ℝ) * σ x ^ 2 = optimalVarianceFn x₁ x₂ π σ_hat_sq x := fun x hx ↦
    ⟨by rw [hlin x hx, ha_eq, hb_opt, optimalRate_def, optimalDrift_apply]; ring, by
      have hfx := hFG x hx
      rw [ha_eq, neg_neg, ← optimalVarianceFn_mul_pi_eq_rate_mul_steinKernel hπ hx] at hfx
      exact mul_right_cancel₀ (hπ.pos_on x hx).ne' hfx⟩
  have hgap : spectralGap x₁ x₂ σ π = optimalRate x₁ x₂ π σ_hat_sq :=
    (spectralGap_congr_sq hπ.lt fun x hx ↦ by
      linarith [(hpoint x hx).2, half_sq_optimalVolatility_eq hπ hσ.le hx]).trans
      (spectralGap_optimalVolatility hπ hσ)
  exact ⟨ha_eq, hb_opt, hpoint, by linarith, hgap⟩

end OptimalityAndPoincare

section MixtureConvexity

private lemma continuousOn_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {U : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) U) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t hat ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_and_integral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {U : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) U) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) U ∧
      ∫ x in U, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in U, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hat
    rw [hfun, Finset.sum_insert hat]
    exact ⟨(hf a (Finset.mem_insert_self a t)).add ht_int, by
      rw [integral_add (hf a (Finset.mem_insert_self a t)) ht_int, ht_eq]⟩

/-- Finite convex mixture density $\pi(x) = \sum_{i \in s} p_i \pi_i(x)$. -/
def mixtureDensity {ι : Type*} (s : Finset ι) (p : ι → ℝ) (πs : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, p i * πs i x

/-- Definitional function equality for `mixtureDensity`. -/
lemma mixtureDensity_def {ι : Type*} (s : Finset ι) (p : ι → ℝ) (πs : ι → ℝ → ℝ) :
    mixtureDensity s p πs = fun x ↦ ∑ i ∈ s, p i * πs i x := rfl

/-- Pointwise evaluation of `mixtureDensity`. -/
@[simp, grind =] lemma mixtureDensity_apply {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (πs : ι → ℝ → ℝ) (x : ℝ) :
    mixtureDensity s p πs x = ∑ i ∈ s, p i * πs i x := rfl

private lemma mul_mixtureDensity_eq_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (πs : ι → ℝ → ℝ) (g : ℝ → ℝ) :
    (fun x ↦ g x * mixtureDensity s p πs x) = fun x ↦ ∑ i ∈ s, p i * (g x * πs i x) := by
  ext x; rw [mixtureDensity_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A finite convex combination of stationary densities on $(x_1, x_2)$ is a stationary density. -/
theorem isStationaryDensityOn_mixture {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) :
    IsStationaryDensityOn x₁ x₂ (mixtureDensity s p πs) := by
  obtain ⟨i₀, hi₀, hp₀⟩ : ∃ i₀ ∈ s, 0 < p i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hp i hi)]
  obtain ⟨hint_pi, hval_pi⟩ := integrableOn_and_integral_finset_sum s (U := openInterval x₁ x₂)
    (f := fun i x ↦ p i * πs i x) fun i hi ↦ (hπ i hi).integrableOn_pi.const_mul (p i)
  refine ⟨(hπ i₀ hi₀).lt,
    continuousOn_finset_sum_fun s fun i hi ↦ continuousOn_const.mul (hπ i hi).continuousOn_pi,
    fun x hx ↦ lt_of_lt_of_le (mul_pos hp₀ ((hπ i₀ hi₀).pos_on x hx))
      (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hp i hi) ((hπ i hi).pos_on x hx).le) hi₀),
    fun x hx ↦ Finset.sum_eq_zero fun i hi ↦ by rw [(hπ i hi).eq_zero_off x hx, mul_zero],
    hint_pi,
    by rw [mixtureDensity_def, hval_pi, Finset.sum_congr rfl fun i hi ↦ by
        rw [integral_const_mul, (hπ i hi).integral_eq_one, mul_one], hsum],
    by rw [mul_mixtureDensity_eq_sum]
       exact (integrableOn_and_integral_finset_sum s fun i hi ↦
        (hπ i hi).integrableOn_sq_mul_pi.const_mul (p i)).1⟩

/-- Cumulative distribution function of a finite mixture density. -/
theorem cdfOn_mixture {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ}
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) (x : ℝ) :
    cdfOn x₁ (mixtureDensity s p πs) x = ∑ i ∈ s, p i * cdfOn x₁ (πs i) x := by
  rw [cdfOn_apply, mixtureDensity_def, (integrableOn_and_integral_finset_sum s fun i hi ↦
    ((hπ i hi).integrable.integrableOn).const_mul (p i)).2]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, cdfOn_apply]

/-- First moment of a finite mixture density: $m_1 = \sum_{i \in s} p_i m_1(i)$. -/
theorem firstMoment_mixture {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ}
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) :
    firstMoment x₁ x₂ (mixtureDensity s p πs) = ∑ i ∈ s, p i * firstMoment x₁ x₂ (πs i) := by
  rw [firstMoment_def, mul_mixtureDensity_eq_sum s p πs (fun x ↦ x),
    (integrableOn_and_integral_finset_sum s fun i hi ↦
      (integrableOn_id_mul_density (hπ i hi)).const_mul (p i)).2]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, firstMoment_def]

/-- Law of total variance for a finite mixture density:
$m_2 - m_1^2 = \sum_{i \in s} p_i ((m_1 - m_1(i))^2 + (m_2(i) - m_1(i)^2))$. -/
theorem stationaryVariance_mixture_eq {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ}
    (hsum : ∑ i ∈ s, p i = 1)
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) :
    stationaryVariance x₁ x₂ (mixtureDensity s p πs) =
      ∑ i ∈ s, p i * ((firstMoment x₁ x₂ (mixtureDensity s p πs) -
        firstMoment x₁ x₂ (πs i)) ^ 2 + stationaryVariance x₁ x₂ (πs i)) := by
  set m₁ := firstMoment x₁ x₂ (mixtureDensity s p πs)
  have hm₂ : secondMoment x₁ x₂ (mixtureDensity s p πs) =
      ∑ i ∈ s, p i * secondMoment x₁ x₂ (πs i) := by
    rw [secondMoment_def, mul_mixtureDensity_eq_sum s p πs (· ^ 2),
      (integrableOn_and_integral_finset_sum s fun i hi ↦
        (hπ i hi).integrableOn_sq_mul_pi.const_mul (p i)).2]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, secondMoment_def]
  have hexp : ∑ i ∈ s, p i * ((m₁ - firstMoment x₁ x₂ (πs i)) ^ 2 +
      stationaryVariance x₁ x₂ (πs i)) =
      m₁ ^ 2 * (∑ i ∈ s, p i) - 2 * m₁ * (∑ i ∈ s, p i * firstMoment x₁ x₂ (πs i)) +
        ∑ i ∈ s, p i * secondMoment x₁ x₂ (πs i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [stationaryVariance_def]; ring
  rw [hexp, hsum, mul_one, ← firstMoment_mixture hπ, ← hm₂, stationaryVariance_def]; ring

/-- Concavity of the stationary variance under finite convex mixtures. -/
theorem stationaryVariance_mixture_ge {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) :
    ∑ i ∈ s, p i * stationaryVariance x₁ x₂ (πs i) ≤
      stationaryVariance x₁ x₂ (mixtureDensity s p πs) := by
  rw [stationaryVariance_mixture_eq hsum hπ]
  exact Finset.sum_le_sum fun i hi ↦ by
    nlinarith [hp i hi,
      sq_nonneg (firstMoment x₁ x₂ (mixtureDensity s p πs) - firstMoment x₁ x₂ (πs i))]

/-- Concavity of the optimal relaxation time $\tau^*$ with respect to the stationary density. -/
theorem optimalRelaxationTime_concave {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ} {σ_hat_sq : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) (hσ : 0 < σ_hat_sq) :
    ∑ i ∈ s, p i * optimalRelaxationTime x₁ x₂ (πs i) σ_hat_sq ≤
      optimalRelaxationTime x₁ x₂ (mixtureDensity s p πs) σ_hat_sq := by
  have hmul := mul_le_mul_of_nonneg_left (stationaryVariance_mixture_ge hp hsum hπ)
    (div_nonneg zero_le_two hσ.le)
  rw [Finset.mul_sum] at hmul
  exact (Finset.sum_congr rfl fun _ _ ↦ by rw [optimalRelaxationTime_def]; ring).le.trans
    (hmul.trans_eq (by rw [optimalRelaxationTime_def]; ring))

/-- Convexity of the optimal convergence rate $\lambda_1^*$ with respect to the stationary
density. -/
theorem optimalRate_convex {ι : Type*} {x₁ x₂ : EReal}
    {s : Finset ι} {p : ι → ℝ} {πs : ι → ℝ → ℝ} {σ_hat_sq : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hπ : ∀ i ∈ s, IsStationaryDensityOn x₁ x₂ (πs i)) (hσ : 0 < σ_hat_sq) :
    optimalRate x₁ x₂ (mixtureDensity s p πs) σ_hat_sq ≤
      ∑ i ∈ s, p i * optimalRate x₁ x₂ (πs i) σ_hat_sq := by
  let τ : ι → ℝ := fun i ↦ optimalRelaxationTime x₁ x₂ (πs i) σ_hat_sq
  have hτ_pos : ∀ i ∈ s, 0 < τ i := fun i hi ↦ optimalRelaxationTime_pos (hπ i hi) hσ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (p i * τ i)) (fun i ↦ Real.sqrt (p i / τ i))
  have hr2 : ∑ i ∈ s, Real.sqrt (p i / τ i) ^ 2 =
      ∑ i ∈ s, p i * optimalRate x₁ x₂ (πs i) σ_hat_sq := Finset.sum_congr rfl fun i hi ↦ by
    rw [Real.sq_sqrt (div_nonneg (hp i hi) (hτ_pos i hi).le), div_eq_mul_inv]
    dsimp [τ]; rw [optimalRelaxationTime_eq_inv_optimalRate, inv_inv]
  rw [show ∑ i ∈ s, Real.sqrt (p i * τ i) * Real.sqrt (p i / τ i) = 1 from by
      rw [← hsum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg (hp i hi) (hτ_pos i hi).le),
        show p i * τ i * (p i / τ i) = p i ^ 2 by field_simp [(hτ_pos i hi).ne'],
        Real.sqrt_sq (hp i hi)],
    one_pow,
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (mul_nonneg (hp i hi) (hτ_pos i hi).le),
    hr2] at hcs
  have hle := hcs.trans (mul_le_mul_of_nonneg_right (optimalRelaxationTime_concave hp hsum hπ hσ)
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp i hi) (optimalRate_pos (hπ i hi) hσ).le))
  rw [show optimalRate x₁ x₂ (mixtureDensity s p πs) σ_hat_sq =
      1 / optimalRelaxationTime x₁ x₂ (mixtureDensity s p πs) σ_hat_sq by
      rw [optimalRelaxationTime_eq_inv_optimalRate, one_div, inv_inv],
    div_le_iff₀' (optimalRelaxationTime_pos (isStationaryDensityOn_mixture hp hsum hπ) hσ)]
  exact hle

end MixtureConvexity

end Papers.arxiv_2412_20934

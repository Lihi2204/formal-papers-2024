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

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2403_19959.AdditiveNoise

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2403_19959.ItoChainRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Itô Decomposition Uniqueness and Regularity Utilities

Shared Itô-process uniqueness, Wiener integral regularity, and partial-derivative lemmas supporting
the exact solution verifications and stochastic counterexamples in Section 3 of Adjibi et al.,
*Exact Solutions of Stochastic Burgers-KdV Equation with Variable Coefficients*
(`arXiv:2403.19959v1`).

## Main declarations

* `deterministicItoIntegral_const_indist`, `deterministicItoIntegral_one_indist`: evaluation of
  constant-integrand deterministic Itô integrals.
* `isItoProcess_intervalIntegral_of_pred`, `isItoProcess_time_add_brownian`: basic `IsItoProcess`
  constructors for pathwise Lebesgue integrals and linear-drift Brownian motion.
* `ae_drift_eq_of_ito_vs_decomp`, `ae_diff_eq_of_ito_vs_decomp`: almost-everywhere uniqueness of
  continuous drift and diffusion coefficients on `[0, 1]` against an `IsItoProcess`.
* `not_ae_eq_zero_of_isPreBrownianReal`: non-degeneracy of pre-Brownian marginals at `0 < t`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2403_19959

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Constant-integrand deterministic Itô integral indistinguishability: `∫_0^t c dW_s = c W_t`. -/
lemma deterministicItoIntegral_const_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) :
    deterministicItoIntegral hW (fun _ ↦ c) 0 ≡ᵐ[P] fun t ω ↦ c * W t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P)
    (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (1 : ℝ)))
  have hc_bi := brownianIntegrable_deterministic (ℱ := ℱ) (P := P)
    (continuous_const : Continuous (fun _ : ℝ≥0 ↦ c))
  filter_upwards [hW.itoIntegral_const_mul_indist hc h1_bi c,
    hW.itoIntegral_one_indist hc, hW.itoIntegral_zero_ae_eq hc hc_bi] with ω hmul h1ω h0ω t
  have hmt : hW.itoIntegral (fun _ _ ↦ c * (1 : ℝ)) t ω =
      c * hW.itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω := hmul t
  have h1t : hW.itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W t ω := h1ω t
  simp only [mul_one] at hmt
  rw [deterministicItoIntegral_apply, hmt, h1t, h0ω, Pi.zero_apply, sub_zero]

/-- Unit-integrand deterministic Itô integral indistinguishability: `∫_0^t 1 dW_s = W_t`. -/
lemma deterministicItoIntegral_one_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    deterministicItoIntegral hW (fun _ ↦ 1) 0 ≡ᵐ[P] W :=
  (deterministicItoIntegral_const_indist hW hc 1).mono fun ω hω t ↦ by
    rw [hω t]; dsimp only; rw [one_mul]

/-- Pathwise Lebesgue integral `t ↦ ∫_0^t f(s) ds` of a continuous strongly predictable process
is an `IsItoProcess` with drift `f` and zero diffusion. -/
lemma isItoProcess_intervalIntegral_of_pred (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ≥0 → Ω → ℝ}
    (hf_pred : IsStronglyPredictable ℱ f)
    (hf_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ f t ω)) :
    IsItoProcess ℱ W P (fun (t : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal ω) f 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ f s ω) (Ioc 0 T) nnvolume :=
    hf_cont.mono fun _ hcf T ↦
      (hcf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hX_eq : (fun (t : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal ω) =
      fun t ω ↦ ∫ s in Ioc 0 t, f s ω ∂nnvolume := by
    ext t ω
    simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
      (setIntegral_Ioc_nnvolume_eq_intervalIntegral zero_le (fun s ↦ f s.toNNReal ω)).symm
  rw [hX_eq]
  refine ⟨hW, hc, isStronglyPredictable_integral_Ioc hf_pred,
    hf_int.mono fun _ hi ↦ continuous_integral_Ioc_of_forall_integrable hi, hf_pred, hf_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  simp [h0 t]

/-- A pre-Brownian marginal `W_t` is not `P`-a.e. zero at any strictly positive time `0 < t`. -/
lemma not_ae_eq_zero_of_isPreBrownianReal (hW : IsFilteredPreBrownianReal ℱ W P)
    {t : ℝ≥0} (ht : 0 < t) : ¬ (W t =ᵐ[P] 0) := by
  intro h0
  have := (hW.hasLaw_eval t).isProbabilityMeasure
  have hz : W t =ᵐ[P] fun _ ↦ (0 : ℝ) := h0
  have hmap : P.map (W t) = gaussianReal 0 0 := by
    rw [Measure.map_congr hz, Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  rw [(hW.hasLaw_eval t).map_eq, gaussianReal_ext_iff] at hmap
  exact ht.ne' hmap.2

private lemma continuousOn_Icc_eq_zero_of_integral_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ≥0) 1, ∫ s in (0 : ℝ)..(t : ℝ), f s = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos_case (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
      (hg0 : ∀ u ∈ Icc (0 : ℝ≥0) 1, ∫ s in (0 : ℝ)..(u : ℝ), g s = 0)
      (hgt : 0 < g t) : False := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hg t ht (g t / 2) (half_pos hgt)
    let a : ℝ := max 0 (t - δ / 2); let b : ℝ := min 1 (t + δ / 2)
    have ha0 : 0 ≤ a := le_max_left 0 _; have hb1 : b ≤ 1 := min_le_left 1 _
    have hab : a < b := lt_min (max_lt zero_lt_one (by linarith [ht.2]))
      (max_lt (by linarith [ht.1]) (by linarith))
    have hsub : Icc a b ⊆ Icc 0 1 := fun s hs ↦ ⟨ha0.trans hs.1, hs.2.trans hb1⟩
    have hg_pos : ∀ s ∈ Icc a b, 0 < g s := fun s hs ↦ by
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;>
          linarith [hs.1, hs.2, le_max_right 0 (t - δ / 2), min_le_right 1 (t + δ / 2)]
      have h1 := hball s (hsub hs) hdist; rw [Real.dist_eq, abs_lt] at h1; linarith
    have hint_pos : 0 < ∫ s in a..b, g s :=
      intervalIntegral.integral_pos hab (hg.mono hsub)
        (fun s hs ↦ (hg_pos s (Ioc_subset_Icc_self hs)).le)
        ⟨a, ⟨le_rfl, hab.le⟩, hg_pos a ⟨le_rfl, hab.le⟩⟩
    have hia := hg0 a.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hab.le.trans hb1)⟩
    have hib := hg0 b.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hb1⟩
    rw [Real.coe_toNNReal a ha0] at hia; rw [Real.coe_toNNReal b (ha0.trans hab.le)] at hib
    have hsub_int : ∫ s in a..b, g s = (∫ s in (0 : ℝ)..b, g s) - ∫ s in (0 : ℝ)..a, g s :=
      (intervalIntegral.integral_interval_sub_left
        ((hg.mono (Icc_subset_Icc_right hb1)).intervalIntegrable_of_Icc (ha0.trans hab.le))
        ((hg.mono (Icc_subset_Icc_right (hab.le.trans hb1))).intervalIntegrable_of_Icc ha0)).symm
    rw [hsub_int, hib, hia, sub_zero] at hint_pos; exact lt_irrefl 0 hint_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos_case (-f) hf.neg (fun u hu ↦ by simp [h0 u hu]) (neg_pos.mpr hlt)
  · exact hpos_case f hf h0 hgt

/-- Uniqueness of continuous drift on `[0, 1]` when an `IsItoProcess` satisfies a second Itô
decomposition on `[0, 1]` with matching diffusion coefficient on `(0, 1]`. -/
lemma ae_drift_eq_of_ito_vs_decomp {u₀ μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h_ito : IsItoProcess ℱ W P u₀ μ₁ σ₁)
    (_h2_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ₂ s ω) (Ioc 0 1) nnvolume)
    (h2_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc 0 1 then σ₂ s ω else 0))
    (hσ_eq : ∀ s ∈ Ioc (0 : ℝ≥0) 1, ∀ ω, σ₁ s ω = σ₂ s ω)
    (h1_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ ↦ μ₁ s.toNNReal ω) (Icc 0 1))
    (h2_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ ↦ μ₂ s.toNNReal ω) (Icc 0 1))
    (heq2 : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
      u₀ t ω - u₀ 0 ω = (∫ s in (0 : ℝ)..(t : ℝ), μ₂ s.toNNReal ω) +
        h_ito.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ if s ∈ Ioc 0 1 then σ₂ s ω' else 0) t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) 1, μ₁ t.toNNReal ω = μ₂ t.toNNReal ω := by
  have hW := h_ito.isFilteredPreBrownian; have hc := h_ito.ae_continuous_W
  obtain ⟨h1_int, h1_loc, heq1⟩ := isItoProcess_to_interval_eq h_ito zero_le_one
  have hloc_eq := localItoIntegral_eq_on_Icc hW hc zero_le_one h1_loc h2_loc
    (.of_forall fun ω s hs ↦ by split_ifs; exact hσ_eq s hs ω)
    (fun s hs _ ↦ by split_ifs; rfl) (fun s hs _ ↦ by split_ifs; rfl)
  filter_upwards [heq1, heq2, hloc_eq, h1_cont, h2_cont] with ω h1 h2 hloc hc1 hc2 t ht
  refine sub_eq_zero.mp (continuousOn_Icc_eq_zero_of_integral_eq_zero (hc1.sub hc2) (fun u hu ↦ ?_)
    t ht)
  dsimp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub
    ((hc1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu.2))).intervalIntegrable_of_Icc
      u.coe_nonneg)
    ((hc2.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu.2))).intervalIntegrable_of_Icc
      u.coe_nonneg)]
  have h1u := h1 u hu; have h2u := h2 u hu; have hlu := hloc u hu
  rw [NNReal.coe_zero] at h1u; linarith

/-- Uniqueness of continuous diffusion on `[0, 1]` via quadratic variation when an `IsItoProcess`
satisfies a second Itô decomposition on `[0, 1]`. -/
lemma ae_diff_eq_of_ito_vs_decomp {u₀ μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h_ito : IsItoProcess ℱ W P u₀ μ₁ σ₁)
    (h2_pred : IsStronglyPredictable ℱ μ₂)
    (h2_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ₂ s ω) (Ioc 0 1) nnvolume)
    (h2_loc : LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc 0 1 then σ₂ s ω else 0))
    (h1_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ ↦ σ₁ s.toNNReal ω) (Icc 0 1))
    (h2_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ ↦ σ₂ s.toNNReal ω) (Icc 0 1))
    (heq2 : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
      u₀ t ω - u₀ 0 ω = (∫ s in (0 : ℝ)..(t : ℝ), μ₂ s.toNNReal ω) +
        h_ito.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ if s ∈ Ioc 0 1 then σ₂ s ω' else 0) t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) 1, σ₁ t.toNNReal ω = σ₂ t.toNNReal ω := by
  have hW := h_ito.isFilteredPreBrownian; have hc := h_ito.ae_continuous_W
  obtain ⟨h1_int, h1_loc, heq1⟩ := isItoProcess_to_interval_eq h_ito zero_le_one
  let σ₁_on : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc 0 1 then σ₁ s ω else 0
  let σ₂_on : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc 0 1 then σ₂ s ω else 0
  let Δμ_on : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc 0 1 then μ₁ s ω - μ₂ s ω else 0
  let Δσ_on : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc 0 1 then σ₁ s ω - σ₂ s ω else 0
  have hΔσ_eq : Δσ_on = σ₁_on - σ₂_on := by
    ext s ω; simp only [Δσ_on, σ₁_on, σ₂_on, Pi.sub_apply]; split_ifs <;> ring
  have hΔμ_ind (ω : Ω) : (fun s ↦ Δμ_on s ω) = (Ioc 0 1).indicator (fun s ↦ μ₁ s ω - μ₂ s ω) := by
    ext s; simp [Δμ_on, Set.indicator_apply]
  have hΔμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ Δμ_on s ω) (Ioc 0 T) nnvolume :=
    (h1_int.and h2_int).mono fun ω ⟨hi1, hi2⟩ T ↦ by
      rw [hΔμ_ind]; exact ((hi1.sub hi2).integrable_indicator measurableSet_Ioc).integrableOn
  have hzero : IsItoProcess ℱ W P 0 Δμ_on Δσ_on := by
    have hstop_eq : (fun (t : ℝ≥0) ω ↦
        if (t : WithTop ℝ≥0) ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) then Δσ_on t ω else 0) = Δσ_on := by
      ext t ω; dsimp only [Δσ_on]
      split_ifs with h1 h2 h2 <;> try rfl
      exact absurd (WithTop.coe_le_coe.mpr h2.2) h1
    refine ⟨hW, hc, stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const,
      isStronglyPredictable_ite_mem_Ioc (h_ito.stronglyPredictable_drift.sub h2_pred),
      hΔμ_int, hΔσ_eq ▸ h1_loc.sub h2_loc, ?_⟩
    filter_upwards [heq1, heq2, h1_int, h2_int, hW.localItoIntegral_sub_indist hc h1_loc h2_loc,
      hW.localItoIntegral_ite_le_indist hc (hΔσ_eq ▸ h1_loc.sub h2_loc)
        (isStoppingTime_const ℱ (1 : ℝ≥0))] with ω h1 h2 hi1 hi2 hsub hstop t
    have eval_le {u : ℝ≥0} (hu : u ≤ 1) :
        (∫ s in Ioc 0 u, Δμ_on s ω ∂nnvolume) + hW.localItoIntegral Δσ_on u ω = 0 := by
      have hcv (g : ℝ≥0 → Ω → ℝ) : ∫ s in Ioc 0 u, g s ω ∂nnvolume =
          ∫ s in (0 : ℝ)..(u : ℝ), g s.toNNReal ω := by
        simpa only [NNReal.coe_zero, Real.toNNReal_coe] using
          (setIntegral_Ioc_nnvolume_eq_intervalIntegral zero_le (fun s ↦ g s.toNNReal ω))
      have h_int : ∫ s in Ioc 0 u, Δμ_on s ω ∂nnvolume =
          (∫ s in (0 : ℝ)..(u : ℝ), μ₁ s.toNNReal ω) -
            ∫ s in (0 : ℝ)..(u : ℝ), μ₂ s.toNNReal ω := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s ↦ μ₁ s ω - μ₂ s ω)
            (fun s hs ↦ by
              dsimp only [Δμ_on]; split_ifs with h
              · rfl
              · exact absurd (Ioc_subset_Ioc_right hu hs) h),
          integral_sub (hi1.mono_set (Ioc_subset_Ioc_right hu))
            (hi2.mono_set (Ioc_subset_Ioc_right hu)), hcv μ₁, hcv μ₂]
      have h1u := h1 u ⟨zero_le, hu⟩; have h2u := h2 u ⟨zero_le, hu⟩
      have hsu : hW.localItoIntegral (σ₁_on - σ₂_on) u ω =
          hW.localItoIntegral σ₁_on u ω - hW.localItoIntegral σ₂_on u ω := hsub u
      rw [NNReal.coe_zero] at h1u; rw [h_int, hΔσ_eq, hsu]
      dsimp only [σ₁_on, σ₂_on] at h1u h2u ⊢; linarith
    simp only [Pi.zero_apply, zero_add]
    by_cases ht1 : t ≤ 1
    · exact (eval_le ht1).symm
    · push Not at ht1
      have hst := hstop t; rw [hstop_eq] at hst
      have hst' : hW.localItoIntegral Δσ_on t ω = hW.localItoIntegral Δσ_on 1 ω := by
        rw [hst, stoppedProcess_eq_of_ge (τ := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr ht1.le)]; rfl
      have hint_eq : ∫ s in Ioc 0 t, Δμ_on s ω ∂nnvolume =
          ∫ s in Ioc 0 1, Δμ_on s ω ∂nnvolume := by
        rw [hΔμ_ind, setIntegral_indicator measurableSet_Ioc,
          setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, Ioc_inter_Ioc,
          max_eq_right zero_le, min_eq_right ht1.le, min_self]
      rw [hint_eq, hst', ← eval_le le_rfl]
  have hsq : IsItoProcess ℱ W P 0
      (fun s ω ↦ if s ∈ Ioc 0 1 then (σ₁ s ω - σ₂ s ω) ^ 2 else 0) 0 := by
    refine isItoProcess_congr (isItoProcess_mul hzero hzero) (by ext s ω; simp) ?_
      (by ext s ω; simp)
    ext s ω; simp only [Pi.zero_apply, zero_mul, zero_add, Δσ_on]; split_ifs <;> ring
  filter_upwards [hsq.eq_indist, hW.localItoIntegral_zero_indist hc, h1_cont, h2_cont] with
    ω hω hloc0 hc1 hc2 t ht
  refine sub_eq_zero.mp (sq_eq_zero_iff.mp (continuousOn_Icc_eq_zero_of_integral_eq_zero
    ((hc1.sub hc2).pow 2) (fun u hu ↦ ?_) t ht))
  have hωu := hω u; simp only [Pi.zero_apply, zero_add, hloc0 u, add_zero] at hωu
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s ↦ (σ₁ s ω - σ₂ s ω) ^ 2) (fun s hs ↦ by
      split_ifs with h <;> [rfl; exact absurd (Ioc_subset_Ioc_right hu.2 hs) h])] at hωu
  have hcv := setIntegral_Ioc_nnvolume_eq_intervalIntegral zero_le
    (fun s ↦ (σ₁ s.toNNReal ω - σ₂ s.toNNReal ω) ^ 2) (b := u)
  simp only [NNReal.coe_zero, Real.toNNReal_coe] at hcv
  dsimp only [Pi.pow_apply, Pi.sub_apply]; linarith [hcv]

/-- Almost-everywhere sample-path continuity of `gluedWienerProcess` under `stdWienerInfinitePi`. -/
lemma gluedWiener_ae_continuous :
    ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
  .of_forall continuous_gluedWienerProcess

/-- Strong predictability of `gluedWienerProcess` with respect to `gluedWienerNaturalFiltration`. -/
lemma gluedWiener_isStronglyPredictable :
    IsStronglyPredictable gluedWienerNaturalFiltration gluedWienerProcess := by
  rw [gluedWienerNaturalFiltration_def]
  exact (Filtration.stronglyAdapted_natural fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess

/-- Continuity of `∂_t V` and spatial derivatives `∂_x V`, `∂_{xx} V`, `∂_{xxx} V` for a `C^3`
space-time function `V`. -/
lemma contDiff_partials_three {V : ℝ → ℝ → ℝ} (hV : ContDiff ℝ 3 (Function.uncurry V)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ V s p.2) p.1) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (V p.1) p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (V p.1)) p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (V p.1))) p.2) := by
  obtain ⟨hVt_c, hVx_cd, hVxx_c⟩ := contDiff_partials_two (hV.of_le (by norm_num))
  have hVx_cd2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (V p.1) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (V p.1) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry V) p (0, 1) from
      funext fun p ↦ deriv_snd_eq_fderiv (hV.of_le (by norm_num)) p]
    exact (hV.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  have hVxx_cd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (deriv (V p.1)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (deriv (V p.1)) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (V q.1) q.2) p (0, 1) from
      funext fun p ↦ deriv_snd_eq_fderiv (hVx_cd2.of_le one_le_two) p]
    exact (hVx_cd2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hVxxx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (V p.1))) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (V p.1))) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ deriv (deriv (V q.1)) q.2) p (0, 1) from
      funext fun p ↦ deriv_snd_eq_fderiv hVxx_cd1 p]
    exact (hVxx_cd1.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const
  exact ⟨hVt_c, hVx_cd.continuous, hVxx_c, hVxxx_c⟩

/-- Exact origin evaluation of `kdvBurgersPaperWave 1 1 1` and its first time and first three
spatial derivatives at `(0, 0)`. -/
lemma kdvBurgersPaperWave_one_eval_zero :
    kdvBurgersPaperWave 1 1 1 0 0 = 9 / 25 ∧
    deriv (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) 0 = 18 / 3125 ∧
    deriv (kdvBurgersPaperWave 1 1 1 0) 0 = -3 / 125 ∧
    deriv (deriv (kdvBurgersPaperWave 1 1 1 0)) 0 = -3 / 1250 ∧
    deriv (deriv (deriv (kdvBurgersPaperWave 1 1 1 0))) 0 = 3 / 6250 := by
  have hv : kdvBurgersPaperWave 1 1 1 0 0 = 9 / 25 := by
    simp [kdvBurgersPaperWave_apply]; norm_num
  have ht : deriv (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) 0 = 18 / 3125 := by
    have hfun : (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) = fun s ↦
        (3 / 25) * (1 - Real.tanh (-(6 / 250) * s) ^ 2) -
          (6 / 25) * Real.tanh (-(6 / 250) * s) + 6 / 25 := by
      ext s; rw [kdvBurgersPaperWave_apply, sech_sq_eq_one_sub_tanh_sq]; ring_nf
    have hlin : HasDerivAt (fun s : ℝ ↦ -(6 / 250 : ℝ) * s) (-(6 / 250)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (-(6 / 250 : ℝ))).congr_deriv (mul_one _)
    have htanh : HasDerivAt (fun s ↦ Real.tanh (-(6 / 250) * s)) (-(6 / 250)) 0 :=
      ((hasDerivAt_tanh (-(6 / 250) * 0)).comp 0 hlin).congr_deriv (by
        simp only [mul_zero, Real.tanh_zero, sq, sub_zero, one_mul])
    have hfull := (((((htanh.fun_pow 2).const_sub 1).const_mul (3 / 25)).fun_sub
      (htanh.const_mul (6 / 25))).add_const (6 / 25))
    rw [hfun, hfull.deriv]; simp only [mul_zero, Real.tanh_zero]; norm_num
  have hx : deriv (kdvBurgersPaperWave 1 1 1 0) 0 = -3 / 125 := by
    rw [deriv_kdvBurgersPaperWave_space]; simp; norm_num
  have hxx : deriv (deriv (kdvBurgersPaperWave 1 1 1 0)) 0 = -3 / 1250 := by
    have hfun : deriv (kdvBurgersPaperWave 1 1 1 0) = fun y ↦
        -(3 / 125) * (1 + Real.tanh (y / 10)) * (1 - Real.tanh (y / 10) ^ 2) := by
      ext y; rw [deriv_kdvBurgersPaperWave_space, sech_sq_eq_one_sub_tanh_sq]; ring_nf
    have hlin : HasDerivAt (fun y : ℝ ↦ y / 10) (1 / 10) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const (10 : ℝ)).congr_deriv (by norm_num)
    have htanh : HasDerivAt (fun y ↦ Real.tanh (y / 10)) (1 / 10) 0 := by
      have hT := hasDerivAt_tanh ((0 : ℝ) / 10)
      have h := hT.comp (0 : ℝ) hlin
      exact h.congr_deriv (by simp only [zero_div, Real.tanh_zero]; norm_num)
    have hfull := (((htanh.const_add 1).const_mul (-(3 / 125))).fun_mul
      ((htanh.fun_pow 2).const_sub 1))
    rw [hfun, hfull.deriv]; simp only [zero_div, Real.tanh_zero]; norm_num
  have hxxx : deriv (deriv (deriv (kdvBurgersPaperWave 1 1 1 0))) 0 = 3 / 6250 := by
    have hpde := (kdvBurgersPaperWave_solves_negated one_ne_zero one_ne_zero 1).pde 0 0
    simp only [Pi.zero_apply, zero_mul, add_zero] at hpde
    rw [hv, ht, hx, hxx] at hpde; linarith
  exact ⟨hv, ht, hx, hxx, hxxx⟩

/-- Strict positivity of the spatial derivative `∂_x (kdvBurgersTravelingWave 1 1 1 t) x` at all
`(t, x)`. -/
lemma deriv_kdvBurgersTravelingWave_one_pos (t x : ℝ) :
    0 < deriv (kdvBurgersTravelingWave 1 1 1 t) x := by
  rw [deriv_kdvBurgersTravelingWave_space]
  let ξ : ℝ := (1 : ℝ) / (10 * 1) * x + 6 * 1 ^ 3 / (250 * 1 ^ 2) * t
  have hdiff : Real.cosh ξ - Real.sinh ξ = Real.exp (-ξ) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have htanh : Real.tanh ξ < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos ξ)]
    linarith [Real.exp_pos (-ξ)]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr htanh)) (pow_pos (sech_pos ξ) 2)

/-- Almost-everywhere continuity of `langevinPositionPath` on `[0, 1]` for continuous coefficients
`B, K`. -/
lemma ae_continuousOn_langevinPositionPath (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (B K : ℝ≥0 → ℝ)
    (hB : Continuous B) (hK : Continuous K) (z : ℝ) :
    ∀ᵐ ω ∂P, ContinuousOn (fun u : ℝ≥0 ↦ langevinPositionPath hW B K z 0 u ω) (Icc 0 1) :=
  (ae_continuous_langevinVelocity hW hc hB hK.measurable
    (locallyBounded_of_continuous hK) 0).mono fun ω hv ↦ by
    have hf : Continuous (fun s : ℝ ↦ langevinVelocity hW B K 0 s.toNNReal ω) :=
      hv.comp continuous_real_toNNReal
    simp_rw [langevinPositionPath_apply]
    exact (continuous_const.add ((intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hf.intervalIntegrable a b) 0).comp NNReal.continuous_coe)).continuousOn

/-- The drifted Brownian motion `t + W_t` is an `IsItoProcess` with unit drift and unit
diffusion. -/
lemma isItoProcess_time_add_brownian (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    IsItoProcess ℱ W P (fun t ω ↦ (t : ℝ) + W t ω) 1 1 :=
  isItoProcess_congr ((isItoProcess_time hW hc).add (IsItoProcess.of_brownian hW hc hWp))
    rfl (by ext t ω; simp) (by ext t ω; simp)

/-- Simplification of `scaledBurgersCoeff 1 0 0` to the constant function `1`. -/
lemma scaledBurgersCoeff_one_zero :
    scaledBurgersCoeff (fun _ ↦ (1 : ℝ)) 0 0 = fun _ ↦ 1 := by
  ext t; simp [scaledBurgersCoeff_apply, dampingFactor_apply]

/-- `kdvBurgersTravelingWave 1 1 1` solves `SolvesDetKdVBurgers` with `scaledBurgersCoeff 1 0 0`. -/
lemma kdvBurgersTravelingWave_one_solvesDet :
    SolvesDetKdVBurgers (fun _ ↦ 1) (fun _ ↦ 1) (scaledBurgersCoeff (fun _ ↦ 1) 0 0) 0 0
      (kdvBurgersTravelingWave 1 1 1) := by
  rw [scaledBurgersCoeff_one_zero]
  exact kdvBurgersTravelingWave_solvesDetKdVBurgers one_ne_zero one_ne_zero 1

/-- Initial-time closed form of `kdvBurgersTravelingWave 1 1 1` at `t = 0`. -/
lemma kdvBurgersTravelingWave_one_zero (z : ℝ) :
    kdvBurgersTravelingWave 1 1 1 0 z =
      (3 / 25) * sech (z / 10) ^ 2 + (6 / 25) * Real.tanh (z / 10) + 6 / 25 := by
  rw [kdvBurgersTravelingWave_zero, show (1 : ℝ) / (10 * 1) * z = z / 10 by ring]; norm_num

end Helpers

end Papers.arxiv_2403_19959

end
end

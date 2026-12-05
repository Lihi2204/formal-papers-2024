module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ExtendedLyapunov
public import Papers.arxiv_2405_15532.ExtendedWellPosedness
public import Papers.arxiv_2405_15532.ParabolicDissipation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Attractivity of the Extended Drug-Free Equilibrium

This module establishes the Section 7.2.1 Lyapunov dissipation estimate, damped `(S, R)` forcing
operators, and global `(L²(𝒰))^6` attractivity of `extDrugFreeEquilibrium` for the extended
6-compartment cocaine-heroin reaction-diffusion system `(7.1)`–`(7.3)` of `arXiv:2405.15532v1`
under standard Lean axioms whenever `extBasicReproductionNumber r < 1`.

## Main declarations

- `Papers.arxiv_2405_15532.extSchrMinDeathRate_le_eta1`: `extSchrMinDeathRate r ≤ r.η₁`.
- `Papers.arxiv_2405_15532.extLyapunov_functional_diss`: dissipation and convergence to `0` of
  the spatial integral of `extDrugFreeLyapunov` along bounded global strong solutions.
- `Papers.arxiv_2405_15532.w1p_value_norm_sq_le_of_lyapunov`: `L²(𝒰)` squared norm control from
  the Lyapunov functional integral and uniform `L^∞` bounds.
- `Papers.arxiv_2405_15532.extDampedSForcing`, `norm_extDampedSForcing_le`,
  `extDampedRForcing`, `norm_extDampedRForcing_le`, `dampedS_linear_sol`, `dampedR_linear_sol`:
  damped linear parabolic forcing representations for the `S` and `R` compartments.
- `Papers.arxiv_2405_15532.extDrugFree_global_attractivity`: global `(L²(𝒰))^6` convergence to
  `extDrugFreeEquilibrium r` whenever `extBasicReproductionNumber r < 1`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 7.2.1 (`\label{S7}`, `\label{E7.4}`).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_exta (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- The minimum death rate of the extended 6-compartment system is at most `r.η₁`. -/
theorem extSchrMinDeathRate_le_eta1 (r : ExtEpidemicRates) :
    extSchrMinDeathRate r ≤ r.η₁ := by
  rw [extSchrMinDeathRate_def, schrMinDeathRate_def]
  exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))

private lemma lyapunov_real_upper_alg {α₁ α₂ α₃ α_max κ v x₁ x₂ x₃ x₄ : ℝ}
    (hα_max : 0 < α_max) (hκ : 0 ≤ κ)
    (hlyap : v ≤ -κ * (x₁ + x₂ + x₃ + x₄))
    (hV : x₁ + α₁ * x₂ + α₂ * x₃ + α₃ * x₄ ≤ α_max * (x₁ + x₂ + x₃ + x₄)) :
    v ≤ -(κ / α_max) * (x₁ + α₁ * x₂ + α₂ * x₃ + α₃ * x₄) := by
  have hdiv : (x₁ + α₁ * x₂ + α₂ * x₃ + α₃ * x₄) / α_max ≤ x₁ + x₂ + x₃ + x₄ :=
    (div_le_iff₀ hα_max).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv hκ
  have hrw : κ * ((x₁ + α₁ * x₂ + α₂ * x₃ + α₃ * x₄) / α_max) =
      (κ / α_max) * (x₁ + α₁ * x₂ + α₂ * x₃ + α₃ * x₄) := by ring
  linarith

private lemma lyapunov_real_upper_sum {α₁ α₂ α₃ α_max x₁ x₂ x₃ x₄ : ℝ}
    (h1 : 1 ≤ α_max) (h2 : α₁ ≤ α_max) (h3 : α₂ ≤ α_max) (h4 : α₃ ≤ α_max)
    (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hx3 : 0 ≤ x₃) (hx4 : 0 ≤ x₄) :
    x₁ + α₁ * x₂ + α₂ * x₃ + α₃ * x₄ ≤ α_max * (x₁ + x₂ + x₃ + x₄) := by
  have hm1 : 1 * x₁ ≤ α_max * x₁ := mul_le_mul_of_nonneg_right h1 hx1
  have hm2 : α₁ * x₂ ≤ α_max * x₂ := mul_le_mul_of_nonneg_right h2 hx2
  have hm3 : α₂ * x₃ ≤ α_max * x₃ := mul_le_mul_of_nonneg_right h3 hx3
  have hm4 : α₃ * x₄ ≤ α_max * x₄ := mul_le_mul_of_nonneg_right h4 hx4
  linarith

private lemma lyapunov_real_lower_alg {α_min a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ : ℝ}
    (hα_min : 0 ≤ α_min)
    (h1 : α_min ≤ a₁) (h2 : α_min ≤ a₂) (h3 : α_min ≤ a₃) (h4 : α_min ≤ a₄)
    (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hx3 : 0 ≤ x₃) (hx4 : 0 ≤ x₄) :
    α_min * x₁ ≤ a₁ * x₁ + a₂ * x₂ + a₃ * x₃ + a₄ * x₄ := by
  have h1m : α_min * x₁ ≤ a₁ * x₁ := mul_le_mul_of_nonneg_right h1 hx1
  have h2m : 0 ≤ a₂ * x₂ := mul_nonneg (hα_min.trans h2) hx2
  have h3m : 0 ≤ a₃ * x₃ := mul_nonneg (hα_min.trans h3) hx3
  have h4m : 0 ≤ a₄ * x₄ := mul_nonneg (hα_min.trans h4) hx4
  linarith

/-- Spatial integral dissipation and asymptotic convergence to `0` of the Section 7.2.1
linear drug-free Lyapunov functional along non-negative global strong solutions. -/
theorem extLyapunov_functional_diss
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {α₁ α₂ α₃ κ δ_S : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hκ : 0 < κ)
    (hlyap : ∀ y : Fin 6 → ℝ, (∀ i, 0 ≤ y i) → y 0 ≤ r.Λ / r.η₁ + δ_S →
      extDrugFreeLyapunov α₁ α₂ α₃ (extSchrReaction r y) ≤ -κ * (y 1 + y 2 + y 3 + y 4))
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hnn : ∀ t : ℝ, 0 ≤ t →
      ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hS_le : ∀ t : ℝ, t₀ ≤ t →
      (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ r.Λ / r.η₁ + δ_S) :
    let V : ℝ → W1p volume 𝒰 2 := fun t ↦ u 1 t + α₁ • u 2 t + α₂ • u 3 t + α₃ • u 4 t
    let G : ℝ → ℝ := fun t ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (V t) x
    (∀ t ≥ t₀, G t ≤ G t₀) ∧ Tendsto G atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let V : ℝ → W1p volume 𝒰 2 := fun t ↦ u 1 t + α₁ • u 2 t + α₂ • u 3 t + α₃ • u 4 t
  let G : ℝ → ℝ := fun t ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value (V t) x
  let α_max : ℝ := max 1 (max α₁ (max α₂ α₃))
  have hα_max : 0 < α_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_pos : 0 < κ / α_max := div_pos hκ hα_max
  have hV_val : ∀ t, W1p.value (V t) =
      W1p.value (u 1 t) + α₁ • W1p.value (u 2 t) +
        α₂ • W1p.value (u 3 t) + α₃ • W1p.value (u 4 t) := fun t ↦ by
    simp only [V, ← W1p.valueL_apply, map_add, map_smul]
  have hV_ae : ∀ t, (W1p.value (V t) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
      fun x ↦ extDrugFreeLyapunov α₁ α₂ α₃ (fun j ↦ W1p.value (u j t) x) := fun t ↦ by
    rw [hV_val t]
    filter_upwards [Lp.coeFn_add (W1p.value (u 1 t) + α₁ • W1p.value (u 2 t) +
        α₂ • W1p.value (u 3 t)) (α₃ • W1p.value (u 4 t)),
      Lp.coeFn_add (W1p.value (u 1 t) + α₁ • W1p.value (u 2 t)) (α₂ • W1p.value (u 3 t)),
      Lp.coeFn_add (W1p.value (u 1 t)) (α₁ • W1p.value (u 2 t)),
      Lp.coeFn_smul α₁ (W1p.value (u 2 t)), Lp.coeFn_smul α₂ (W1p.value (u 3 t)),
      Lp.coeFn_smul α₃ (W1p.value (u 4 t))] with x ha1 ha2 ha3 hs1 hs2 hs3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs1, hs2, hs3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      extDrugFreeLyapunov_def]
  have hG_nn : ∀ t ≥ t₀, 0 ≤ G t := fun t ht ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hV_ae t, ae_all_iff.mpr (hnn t (ht₀.trans ht))] with x hx hnnx
    rw [hx, extDrugFreeLyapunov_def]
    exact add_nonneg (add_nonneg (add_nonneg (hnnx 1) (mul_nonneg hα₁.le (hnnx 2)))
      (mul_nonneg hα₂.le (hnnx 3))) (mul_nonneg hα₃.le (hnnx 4))
  have hG_cont : ContinuousOn G (Ici t₀) := by
    intro t ht
    let b : ℝ := t + 1
    have hb : 0 < b := by have : t₀ ≤ t := ht; linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
    obtain ⟨_, _, _, hsol, _, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
    have hV_cont : ContinuousOn V (Icc 0 b) := by
      have h1 : ContinuousOn (u 1) (Icc 0 b) := (isLinearNeumannParabolicSolution_iff.mp (hsol 1)).1
      have h2 : ContinuousOn (fun s ↦ α₁ • u 2 s) (Icc 0 b) :=
        (continuousOn_const (c := α₁)).smul (isLinearNeumannParabolicSolution_iff.mp (hsol 2)).1
      have h3 : ContinuousOn (fun s ↦ α₂ • u 3 s) (Icc 0 b) :=
        (continuousOn_const (c := α₂)).smul (isLinearNeumannParabolicSolution_iff.mp (hsol 3)).1
      have h4 : ContinuousOn (fun s ↦ α₃ • u 4 s) (Icc 0 b) :=
        (continuousOn_const (c := α₃)).smul (isLinearNeumannParabolicSolution_iff.mp (hsol 4)).1
      exact ((h1.add h2).add h3).add h4
    let L : W1p volume 𝒰 2 →L[ℝ] ℝ :=
      (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).comp W1p.valueL
    have hGL : ∀ τ, G τ = L (V τ) := fun τ ↦ by
      dsimp only [G, L]
      rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply, innerSL_apply_apply,
        inner_spatialL2_const_one]
    have hG_cc : ContinuousOn G (Icc 0 b) :=
      (L.continuous.comp_continuousOn hV_cont).congr fun τ _ ↦ hGL τ
    have hnhds : Icc 0 b ∈ 𝓝[Ici t₀] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      rcases eq_or_lt_of_le (ht₀.trans ht) with ht_eq | ht_pos
      · refine ⟨Iio b, Iio_mem_nhds (by linarith), fun τ hτ ↦ ⟨?_, hτ.1.le⟩⟩
        have : t₀ ≤ τ := hτ.2
        linarith
      · refine ⟨Ioo 0 b, Ioo_mem_nhds ht_pos (by linarith), fun τ hτ ↦ Ioo_subset_Icc_self hτ.1⟩
    exact (hG_cc.continuousWithinAt ⟨ht₀.trans ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hG_diss : ∀ s t, t₀ ≤ s → s ≤ t → G t - G s ≤ -(κ / α_max) * ∫ τ in s..t, G τ := by
    intro s t hs hst
    let b : ℝ := t + 1
    have hb : 0 < b := by have := ht₀.trans hs; linarith
    have := isFiniteMeasure_restrict_Ioo_exta 0 b
    obtain ⟨_, _, _, _, hstrong⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
    obtain ⟨h, u', hh, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hstrong
    let V₀ : W1p volume 𝒰 2 :=
      Wkp.firstOrder 1 (ϑ₀ 1) + α₁ • Wkp.firstOrder 1 (ϑ₀ 2) +
        α₂ • Wkp.firstOrder 1 (ϑ₀ 3) + α₃ • Wkp.firstOrder 1 (ϑ₀ 4)
    let V' : ℝ → SpatialL2 𝒰 := fun τ ↦ u' 1 τ + α₁ • u' 2 τ + α₂ • u' 3 τ + α₃ • u' 4 τ
    let H : ℝ → SpatialL2 𝒰 := fun τ ↦ h 1 τ + α₁ • h 2 τ + α₂ • h 3 τ + α₃ • h 4 τ
    have hH_mem : MemLp H 2 (volume.restrict (Ioo 0 b)) :=
      (((hh 1).add ((hh 2).const_smul α₁)).add ((hh 3).const_smul α₂)).add
        ((hh 4).const_smul α₃)
    have hsol_V : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ V₀ (fun τ ↦ r.d⁻¹ • H τ) V V' := by
      have h12 := linearNeumannParabolic_add (hsol 1) (linearNeumannParabolic_smul α₁ (hsol 2))
      have h123 := linearNeumannParabolic_add h12 (linearNeumannParabolic_smul α₂ (hsol 3))
      have h1234 := linearNeumannParabolic_add h123 (linearNeumannParabolic_smul α₃ (hsol 4))
      refine linearNeumannParabolic_congr_forcing h1234 (.of_forall fun τ ↦ ?_)
      simp only [H, smul_add, smul_comm r.d⁻¹]
    have heq_int := integral_linearNeumannParabolic_eq h𝒰.isBounded hb.le r.d_pos hsol_V
      (ht₀.trans hs) hst (by linarith)
    change G t - G s = ∫ τ in s..t, ∫ x in ↑𝒰, H τ x at heq_int
    have hH_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 b),
        (H τ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦
          extDrugFreeLyapunov α₁ α₂ α₃ (extSchrReaction r fun j ↦ W1p.value (u j τ) x) := by
      filter_upwards [ae_all_iff.mpr hF] with τ hFτ
      filter_upwards [hFτ 1, hFτ 2, hFτ 3, hFτ 4,
        Lp.coeFn_add (h 1 τ + α₁ • h 2 τ + α₂ • h 3 τ) (α₃ • h 4 τ),
        Lp.coeFn_add (h 1 τ + α₁ • h 2 τ) (α₂ • h 3 τ),
        Lp.coeFn_add (h 1 τ) (α₁ • h 2 τ),
        Lp.coeFn_smul α₁ (h 2 τ), Lp.coeFn_smul α₂ (h 3 τ), Lp.coeFn_smul α₃ (h 4 τ)]
        with x h1 h2 h3 h4 ha1 ha2 ha3 hs1 hs2 hs3
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs1, hs2, hs3,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h1, h2, h3, h4, extDrugFreeLyapunov_def]
    have h1 : 1 ≤ α_max := le_max_left _ _
    have h2 : α₁ ≤ α_max := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : α₂ ≤ α_max := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h4 : α₃ ≤ α_max := ((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)
    have hH_le_st : ∀ᵐ τ ∂volume.restrict (Ioo s t), ∫ x in ↑𝒰, H τ x ≤ -(κ / α_max) * G τ := by
      have hsub_oo : Ioo s t ⊆ Ioo 0 b := Ioo_subset_Ioo (ht₀.trans hs) (by linarith)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo hH_ae,
        ae_restrict_mem measurableSet_Ioo] with τ hHτ hτ_oo
      have hτ_t₀ : t₀ ≤ τ := hs.trans hτ_oo.1.le
      have hτ_nn := ht₀.trans hτ_t₀
      change ∫ x in ↑𝒰, H τ x ≤ -(κ / α_max) * ∫ x in ↑𝒰, W1p.value (V τ) x
      rw [← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp (H τ)).integrable one_le_two)
        (((Lp.memLp (W1p.value (V τ))).integrable one_le_two).const_mul (-(κ / α_max))) ?_
      filter_upwards [hHτ, hV_ae τ, ae_all_iff.mpr (hnn τ hτ_nn), hS_le τ hτ_t₀]
        with x hx_H hx_V hx_nn hx_S
      simp only [Pi.zero_apply] at hx_nn
      have hlyap_x := hlyap (fun j ↦ W1p.value (u j τ) x) hx_nn hx_S
      simp_rw [extDrugFreeLyapunov_def] at hlyap_x
      rw [hx_H, hx_V]
      simp_rw [extDrugFreeLyapunov_def]
      exact lyapunov_real_upper_alg hα_max hκ.le hlyap_x
        (lyapunov_real_upper_sum h1 h2 h3 h4 (hx_nn 1) (hx_nn 2) (hx_nn 3) (hx_nn 4))
    have hH_int_st : IntervalIntegrable (fun τ ↦ ∫ x in ↑𝒰, H τ x) volume s t := by
      have hL : MemLp (fun τ ↦ innerSL ℝ (Lp.const 2 μ (1 : ℝ)) (H τ)) 2
          (volume.restrict (Ioo 0 b)) :=
        (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).comp_memLp' hH_mem
      have hLeq : (fun τ ↦ innerSL ℝ (Lp.const 2 μ (1 : ℝ)) (H τ)) =
          fun τ ↦ ∫ x in ↑𝒰, H τ x := funext fun τ ↦ inner_spatialL2_const_one (H τ)
      rw [hLeq] at hL
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
        (IntegrableOn.mono_set (hL.integrable one_le_two)
          (Ioo_subset_Ioo (ht₀.trans hs) (by linarith)))
    have hG_int_st : IntervalIntegrable (fun τ ↦ -(κ / α_max) * G τ) volume s t :=
      ((hG_cont.mono (fun _ (hτ : _ ∈ Icc s t) ↦ hs.trans hτ.1)).intervalIntegrable_of_Icc
        hst).const_mul _
    calc G t - G s
        = ∫ τ in s..t, ∫ x in ↑𝒰, H τ x := heq_int
      _ ≤ ∫ τ in s..t, -(κ / α_max) * G τ := by
          rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact integral_mono_ae
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mp hH_int_st)
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mp hG_int_st) hH_le_st
      _ = -(κ / α_max) * ∫ τ in s..t, G τ := intervalIntegral.integral_const_mul _ _
  exact tendsto_zero_and_le_of_dissipative hc_pos hG_nn hG_cont hG_diss

private lemma w1p_norm_sq_le_const_mul_integral
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {K : ℝ} (_hK : 0 ≤ K) {v : W1p volume 𝒰 2}
    (hnn : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value v)
    (hle : (W1p.value v : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K) :
    ‖W1p.value v‖ ^ 2 ≤ K * ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))), W1p.value v x := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  refine integral_mono_ae ?_
    (((Lp.memLp (W1p.value v)).integrable one_le_two).const_mul K) ?_
  · exact ((Lp.memLp (W1p.value v)).integrable_sq).congr
      (.of_forall fun x ↦ (by rw [Real.norm_eq_abs, sq_abs] :
        ‖W1p.value v x‖ ^ 2 = W1p.value v x ^ 2).symm)
  · filter_upwards [hnn, hle] with x hx1 hx2
    simp only [Pi.zero_apply] at hx1
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (by linarith : W1p.value v x ≤ K) hx1

/-- `L²(𝒰)` squared-norm bounds for four non-negative `L^∞`-bounded components controlled by the
integral of their linear Lyapunov combination `v₁ + α₁ • v₂ + α₂ • v₃ + α₃ • v₄`. -/
theorem w1p_value_norm_sq_le_of_lyapunov
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {α₁ α₂ α₃ K : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hK : 0 ≤ K)
    {v₁ v₂ v₃ v₄ : W1p volume 𝒰 2}
    (hnn₁ : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value v₁)
    (hnn₂ : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value v₂)
    (hnn₃ : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value v₃)
    (hnn₄ : 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value v₄)
    (hle₁ : (W1p.value v₁ : _ → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K)
    (hle₂ : (W1p.value v₂ : _ → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K)
    (hle₃ : (W1p.value v₃ : _ → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K)
    (hle₄ : (W1p.value v₄ : _ → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K) :
    let α_min := min 1 (min α₁ (min α₂ α₃))
    let G := ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value (v₁ + α₁ • v₂ + α₂ • v₃ + α₃ • v₄) x
    ‖W1p.value v₁‖ ^ 2 ≤ (K / α_min) * G ∧
    ‖W1p.value v₂‖ ^ 2 ≤ (K / α_min) * G ∧
    ‖W1p.value v₃‖ ^ 2 ≤ (K / α_min) * G ∧
    ‖W1p.value v₄‖ ^ 2 ≤ (K / α_min) * G := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let α_min : ℝ := min 1 (min α₁ (min α₂ α₃))
  have hα_min : 0 < α_min := lt_min zero_lt_one (lt_min hα₁ (lt_min hα₂ hα₃))
  let V : W1p volume 𝒰 2 := v₁ + α₁ • v₂ + α₂ • v₃ + α₃ • v₄
  have hV_val : W1p.value V =
      W1p.value v₁ + α₁ • W1p.value v₂ + α₂ • W1p.value v₃ + α₃ • W1p.value v₄ := by
    simp only [V, ← W1p.valueL_apply, map_add, map_smul]
  have hV_ae : (W1p.value V : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦
      W1p.value v₁ x + α₁ * W1p.value v₂ x + α₂ * W1p.value v₃ x + α₃ * W1p.value v₄ x := by
    rw [hV_val]
    filter_upwards [Lp.coeFn_add (W1p.value v₁ + α₁ • W1p.value v₂ + α₂ • W1p.value v₃)
        (α₃ • W1p.value v₄),
      Lp.coeFn_add (W1p.value v₁ + α₁ • W1p.value v₂) (α₂ • W1p.value v₃),
      Lp.coeFn_add (W1p.value v₁) (α₁ • W1p.value v₂),
      Lp.coeFn_smul α₁ (W1p.value v₂), Lp.coeFn_smul α₂ (W1p.value v₃),
      Lp.coeFn_smul α₃ (W1p.value v₄)] with x ha1 ha2 ha3 hs1 hs2 hs3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs1, hs2, hs3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hcomb : ∀ w : W1p volume 𝒰 2, (0 ≤ᵐ[μ] W1p.value w) →
      ((W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun _ ↦ K) →
      (α_min • W1p.value w ≤ᵐ[μ] W1p.value V) →
      ‖W1p.value w‖ ^ 2 ≤ (K / α_min) * ∫ x in ↑𝒰, W1p.value V x := by
    intro w hwnn hwle hwV
    have hint_le : α_min * ∫ x in ↑𝒰, W1p.value w x ≤ ∫ x in ↑𝒰, W1p.value V x := by
      rw [← integral_const_mul]
      refine integral_mono_ae (((Lp.memLp (W1p.value w)).integrable one_le_two).const_mul α_min)
        ((Lp.memLp (W1p.value V)).integrable one_le_two) ?_
      filter_upwards [hwV, Lp.coeFn_smul α_min (W1p.value w)] with x hx hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul] at hx
      exact hx
    have hdiv : ∫ x in ↑𝒰, W1p.value w x ≤ (∫ x in ↑𝒰, W1p.value V x) / α_min :=
      (le_div_iff₀ hα_min).mpr (by linarith)
    calc ‖W1p.value w‖ ^ 2
        ≤ K * ∫ x in ↑𝒰, W1p.value w x := w1p_norm_sq_le_const_mul_integral hK hwnn hwle
      _ ≤ K * ((∫ x in ↑𝒰, W1p.value V x) / α_min) := mul_le_mul_of_nonneg_left hdiv hK
      _ = (K / α_min) * ∫ x in ↑𝒰, W1p.value V x := by ring
  have h1 : α_min ≤ 1 := min_le_left _ _
  have h2 : α_min ≤ α₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : α_min ≤ α₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 : α_min ≤ α₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨hcomb v₁ hnn₁ hle₁ ?_, hcomb v₂ hnn₂ hle₂ ?_,
    hcomb v₃ hnn₃ hle₃ ?_, hcomb v₄ hnn₄ hle₄ ?_⟩
  · filter_upwards [hV_ae, Lp.coeFn_smul α_min (W1p.value v₁), hnn₁, hnn₂, hnn₃, hnn₄]
      with x hVx hsm hx1 hx2 hx3 hx4
    simp only [Pi.zero_apply] at hx1 hx2 hx3 hx4
    rw [hsm, Pi.smul_apply, smul_eq_mul, hVx]
    simpa only [one_mul] using
      lyapunov_real_lower_alg hα_min.le h1 h2 h3 h4 hx1 hx2 hx3 hx4
  · filter_upwards [hV_ae, Lp.coeFn_smul α_min (W1p.value v₂), hnn₁, hnn₂, hnn₃, hnn₄]
      with x hVx hsm hx1 hx2 hx3 hx4
    simp only [Pi.zero_apply] at hx1 hx2 hx3 hx4
    rw [hsm, Pi.smul_apply, smul_eq_mul, hVx]
    have h := lyapunov_real_lower_alg hα_min.le h2 h1 h3 h4 hx2 hx1 hx3 hx4
    linarith
  · filter_upwards [hV_ae, Lp.coeFn_smul α_min (W1p.value v₃), hnn₁, hnn₂, hnn₃, hnn₄]
      with x hVx hsm hx1 hx2 hx3 hx4
    simp only [Pi.zero_apply] at hx1 hx2 hx3 hx4
    rw [hsm, Pi.smul_apply, smul_eq_mul, hVx]
    have h := lyapunov_real_lower_alg hα_min.le h3 h1 h2 h4 hx3 hx1 hx2 hx4
    linarith
  · filter_upwards [hV_ae, Lp.coeFn_smul α_min (W1p.value v₄), hnn₁, hnn₂, hnn₃, hnn₄]
      with x hVx hsm hx1 hx2 hx3 hx4
    simp only [Pi.zero_apply] at hx1 hx2 hx3 hx4
    rw [hsm, Pi.smul_apply, smul_eq_mul, hVx]
    have h := lyapunov_real_lower_alg hα_min.le h4 h1 h2 h3 hx4 hx1 hx2 hx3
    linarith

private lemma memLp_extDampedSForcing_pt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) {K : ℝ} (hK : 0 ≤ K)
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) :
    MemLp (fun x ↦ -r.β * (max 0 (min K (W1p.value (u 0 t) x)) * W1p.value (u 1 t) x)) 2
      (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  have hm : AEStronglyMeasurable
      (fun x ↦ -r.β * (max 0 (min K (W1p.value (u 0 t) x)) * W1p.value (u 1 t) x)) μ :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value (u 0 t))) |>.mul
      (Lp.aestronglyMeasurable (W1p.value (u 1 t)))).const_mul (-r.β)
  refine ((Lp.memLp (W1p.value (u 1 t))).norm.const_mul (r.β * K)).mono' hm (.of_forall fun x ↦ ?_)
  have hclamp : |max 0 (min K (W1p.value (u 0 t) x))| ≤ K := by
    rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le hK (min_le_left K _)
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos r.β_pos, abs_mul]
  calc r.β * (|max 0 (min K (W1p.value (u 0 t) x))| * |W1p.value (u 1 t) x|)
      ≤ r.β * (K * |W1p.value (u 1 t) x|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hclamp (abs_nonneg _)) r.β_pos.le
    _ = r.β * K * ‖W1p.value (u 1 t) x‖ := by rw [Real.norm_eq_abs, mul_assoc]

/-- Clamped bilinear forcing term `-β max(0, min K (S t)) C t` in `L²(𝒰)` for the damped
`S - Λ / η₁` equation. -/
noncomputable def extDampedSForcing
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) {K : ℝ} (hK : 0 ≤ K)
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) : SpatialL2 𝒰 :=
  (memLp_extDampedSForcing_pt r hK u t).toLp _

/-- A.e. pointwise representation of `extDampedSForcing`. -/
theorem extDampedSForcing_ae
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) {K : ℝ} (hK : 0 ≤ K)
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) :
    (extDampedSForcing r hK u t : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ -r.β * (max 0 (min K (W1p.value (u 0 t) x)) * W1p.value (u 1 t) x) :=
  (memLp_extDampedSForcing_pt r hK u t).coeFn_toLp

/-- `L²(𝒰)` norm bound `‖extDampedSForcing r hK u t‖ ≤ (β K) ‖C t‖`. -/
theorem norm_extDampedSForcing_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) {K : ℝ} (hK : 0 ≤ K)
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) :
    ‖extDampedSForcing r hK u t‖ ≤ (r.β * K) * ‖W1p.value (u 1 t)‖ := by
  have hle : ‖extDampedSForcing r hK u t‖ ≤ ‖(r.β * K) • W1p.value (u 1 t)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [extDampedSForcing_ae r hK u t,
      Lp.coeFn_smul (r.β * K) (W1p.value (u 1 t))] with x hx1 hx2
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]
    have hclamp : |max 0 (min K (W1p.value (u 0 t) x))| ≤ K := by
      rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le hK (min_le_left K _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos r.β_pos, abs_mul,
      abs_mul, abs_of_nonneg (mul_nonneg r.β_pos.le hK)]
    calc r.β * (|max 0 (min K (W1p.value (u 0 t) x))| * |W1p.value (u 1 t) x|)
        ≤ r.β * (K * |W1p.value (u 1 t) x|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hclamp (abs_nonneg _)) r.β_pos.le
      _ = r.β * K * |W1p.value (u 1 t) x| := by ring
  simpa only [norm_smul, Real.norm_of_nonneg (mul_nonneg r.β_pos.le hK)] using hle

/-- Linear recovery forcing term `γ₁ C t + γ₂ H t + γ₃ U_c t + γ₄ U_h t` in `L²(𝒰)` for the
damped `R` equation. -/
noncomputable def extDampedRForcing
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) : SpatialL2 𝒰 :=
  r.γ₁ • W1p.value (u 1 t) + r.γ₂ • W1p.value (u 3 t) +
    r.γ₃ • W1p.value (u 2 t) + r.γ₄ • W1p.value (u 4 t)

theorem extDampedRForcing_def
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) :
    extDampedRForcing r u t = r.γ₁ • W1p.value (u 1 t) + r.γ₂ • W1p.value (u 3 t) +
      r.γ₃ • W1p.value (u 2 t) + r.γ₄ • W1p.value (u 4 t) := by rfl

/-- `L²(𝒰)` norm bound for `extDampedRForcing`. -/
theorem norm_extDampedRForcing_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) (u : Fin 6 → ℝ → W1p volume 𝒰 2) (t : ℝ) :
    ‖extDampedRForcing r u t‖ ≤
      r.γ₁ * ‖W1p.value (u 1 t)‖ + r.γ₂ * ‖W1p.value (u 3 t)‖ +
        r.γ₃ * ‖W1p.value (u 2 t)‖ + r.γ₄ * ‖W1p.value (u 4 t)‖ := by
  have h1 : ‖r.γ₁ • W1p.value (u 1 t)‖ = r.γ₁ * ‖W1p.value (u 1 t)‖ := by
    rw [norm_smul, Real.norm_of_nonneg r.γ₁_pos.le]
  have h2 : ‖r.γ₂ • W1p.value (u 3 t)‖ = r.γ₂ * ‖W1p.value (u 3 t)‖ := by
    rw [norm_smul, Real.norm_of_nonneg r.γ₂_pos.le]
  have h3 : ‖r.γ₃ • W1p.value (u 2 t)‖ = r.γ₃ * ‖W1p.value (u 2 t)‖ := by
    rw [norm_smul, Real.norm_of_nonneg r.γ₃_pos.le]
  have h4 : ‖r.γ₄ • W1p.value (u 4 t)‖ = r.γ₄ * ‖W1p.value (u 4 t)‖ := by
    rw [norm_smul, Real.norm_of_nonneg r.γ₄_pos.le]
  calc ‖extDampedRForcing r u t‖
      ≤ ‖r.γ₁ • W1p.value (u 1 t) + r.γ₂ • W1p.value (u 3 t) +
          r.γ₃ • W1p.value (u 2 t)‖ + ‖r.γ₄ • W1p.value (u 4 t)‖ := norm_add_le _ _
    _ ≤ (‖r.γ₁ • W1p.value (u 1 t) + r.γ₂ • W1p.value (u 3 t)‖ +
          ‖r.γ₃ • W1p.value (u 2 t)‖) + ‖r.γ₄ • W1p.value (u 4 t)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖r.γ₁ • W1p.value (u 1 t)‖ + ‖r.γ₂ • W1p.value (u 3 t)‖) +
          ‖r.γ₃ • W1p.value (u 2 t)‖) + ‖r.γ₄ • W1p.value (u 4 t)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ = _ := by rw [h1, h2, h3, h4]

/-- Rewrites the susceptible component `u 0 t - W1p.const (Λ / η₁)` into damped linear parabolic
form with forcing `extDampedSForcing`. -/
theorem dampedS_linear_sol
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {K : ℝ} (hK : 0 ≤ K)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t →
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K)
    {b : ℝ} (hb : 0 < b) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
    MemLp (extDampedSForcing r hK u) 2 (volume.restrict (Ioo 0 b)) ∧
    ∃ w' : ℝ → SpatialL2 𝒰,
      IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹
        (Wkp.firstOrder 1 (ϑ₀ 0) - W1p.const (r.Λ / r.η₁))
        (fun t ↦ r.d⁻¹ • (-(r.η₁ • W1p.value (u 0 t - W1p.const (r.Λ / r.η₁))) +
          extDampedSForcing r hK u t))
        (fun t ↦ u 0 t - W1p.const (r.Λ / r.η₁)) w' := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  refine damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 0 (r.Λ / r.η₁) r.η₁
    (extDampedSForcing r hK u) hb ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_oo
  filter_upwards [(hbds t ht_oo.1.le).1, (hbds t ht_oo.1.le).2,
    extDampedSForcing_ae r hK u t] with x hx_nn hx_K hx_g
  simp only [Pi.zero_apply] at hx_nn
  rw [extSchrReaction_zero, hx_g, min_eq_right hx_K, max_eq_right hx_nn]
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  field_simp [hη₁]
  ring

/-- Rewrites the recovered component `u 5 t` into damped linear parabolic form with forcing
`extDampedRForcing`. -/
theorem dampedR_linear_sol
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    {b : ℝ} (hb : 0 < b) :
    MemLp (extDampedRForcing r u) 2 (volume.restrict (Ioo 0 b)) ∧
    ∃ w' : ℝ → SpatialL2 𝒰,
      IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (Wkp.firstOrder 1 (ϑ₀ 5))
        (fun t ↦ r.d⁻¹ • (-(r.η₄ • W1p.value (u 5 t)) + extDampedRForcing r u t))
        (u 5) w' := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have hg_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
      ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        extSchrReaction r (fun j ↦ (W1p.value (u j s) : EuclideanSpace ℝ (Fin 2) → ℝ) x) 5 =
          -r.η₄ * ((W1p.value (u 5 s) : EuclideanSpace ℝ (Fin 2) → ℝ) x - 0) +
            extDampedRForcing r u s x := by
    filter_upwards with t
    filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (u 1 t) + r.γ₂ • W1p.value (u 3 t) +
        r.γ₃ • W1p.value (u 2 t)) (r.γ₄ • W1p.value (u 4 t)),
      Lp.coeFn_add (r.γ₁ • W1p.value (u 1 t) + r.γ₂ • W1p.value (u 3 t))
        (r.γ₃ • W1p.value (u 2 t)),
      Lp.coeFn_add (r.γ₁ • W1p.value (u 1 t)) (r.γ₂ • W1p.value (u 3 t)),
      Lp.coeFn_smul r.γ₁ (W1p.value (u 1 t)), Lp.coeFn_smul r.γ₂ (W1p.value (u 3 t)),
      Lp.coeFn_smul r.γ₃ (W1p.value (u 2 t)), Lp.coeFn_smul r.γ₄ (W1p.value (u 4 t))]
      with x ha1 ha2 ha3 hs1 hs2 hs3 hs4
    rw [extDampedRForcing_def, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply,
      hs1, hs2, hs3, hs4, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, extSchrReaction_five]
    ring
  obtain ⟨hg_mem, w', hsol⟩ :=
    damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 5 0 r.η₄ (extDampedRForcing r u) hb hg_ae
  refine ⟨hg_mem, w', ?_⟩
  simp_rw [@w1p_const_zero_eq 𝒰 (isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded),
    sub_zero] at hsol
  exact hsol

/-- Global `(L²(𝒰))^6` attractivity of `extDrugFreeEquilibrium r` over all non-negative
`(H²(𝒰))^6` initial data whenever `extBasicReproductionNumber r < 1`. -/
theorem extDrugFree_global_attractivity
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1)
    (ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2) (u : Fin 6 → ℝ → W1p volume 𝒰 2)
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u) :
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
      (fun i ↦ W1p.value (u i t)) (extDrugFreeEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨α₁, α₂, α₃, κ, δ_S, hα₁, hα₂, hα₃, hκ, hδ_S, hlyap⟩ :=
    exists_pos_extDrugFreeLyapunov_weights_of_lt_one r hR0
  obtain ⟨M₀, hM₀, hinv⟩ := exists_sum_bound_of_isGlobalStrongExtSCHRSolution r h𝒰 hϑ₀
    (isGlobalStrongExtSCHRSolution_iff.mpr hu)
  let K_max : ℝ := r.Λ / extSchrMinDeathRate r + M₀
  have hK_max : 0 ≤ K_max := by
    have := extSchrMinDeathRate_pos r
    positivity [r.Λ_pos]
  have hbds_all : ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin 6, 0 ≤ᵐ[μ] (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (∀ i : Fin 6, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun _ ↦ K_max) := by
    intro t ht
    obtain ⟨hnn_t, hsum_t⟩ := hinv t ht
    refine ⟨hnn_t, fun i ↦ ?_⟩
    filter_upwards [ae_all_iff.mpr hnn_t, hsum_t] with x hx_nn hx_sum
    simp only [Pi.zero_apply] at hx_nn
    have h1 := Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ i)
    have h2 : M₀ * Real.exp (-extSchrMinDeathRate r * t) ≤ M₀ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by nlinarith [extSchrMinDeathRate_pos r])) hM₀).trans_eq (mul_one _)
    dsimp only [K_max]
    linarith [hx_sum]
  have hu0_init : ∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i) := fun i ↦ by
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  have hS_upper : ∀ t : ℝ, 0 ≤ t → (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + K_max * Real.exp (-r.η₁ * t) := fun t ht ↦ by
    let b : ℝ := t + 1
    have hb : 0 < b := by linarith
    obtain ⟨_, _, _, _, hstrong⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
    obtain ⟨h, u', _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hstrong
    have hu0_le : (W1p.value (Wkp.firstOrder 1 (ϑ₀ 0)) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + K_max := by
      rw [← hu0_init 0]
      filter_upwards [(hbds_all 0 le_rfl).2 0] with x hx
      have hdiv : 0 ≤ r.Λ / r.η₁ := (div_pos r.Λ_pos r.η₁_pos).le
      linarith
    have hh0_le : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
        (h 0 s : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun x ↦ r.Λ - r.η₁ * W1p.value (u 0 s) x := by
      filter_upwards [hF 0, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hbds_all s hs_oo.1.le).1 0, (hbds_all s hs_oo.1.le).1 1]
        with x hx_F hx0 hx1
      simp only [Pi.zero_apply] at hx0 hx1
      rw [hx_F, extSchrReaction_zero]
      have hmul : 0 ≤ r.β * W1p.value (u 0 s) x * W1p.value (u 1 s) x :=
        mul_nonneg (mul_nonneg r.β_pos.le hx0) hx1
      linarith
    exact ae_le_const_add_exp_of_linear_reaction h𝒰.isBounded hb.le r.d_pos r.η₁_pos
      (hsol 0) hu0_le hh0_le ⟨ht, by linarith⟩
  let t₀ : ℝ := max 0 (Real.log ((K_max + 1) / δ_S) / r.η₁)
  have ht₀ : 0 ≤ t₀ := le_max_left _ _
  have hS_le : ∀ t : ℝ, t₀ ≤ t → (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + δ_S := fun t ht ↦ by
    have hlog : Real.log ((K_max + 1) / δ_S) ≤ r.η₁ * t := by
      have h1 := (div_le_iff₀ r.η₁_pos).mp ((le_max_right _ _).trans ht)
      linarith
    have hexp_le : Real.exp (-r.η₁ * t) ≤ δ_S / (K_max + 1) := by
      rw [show -r.η₁ * t = -(r.η₁ * t) by ring, Real.exp_neg, ← inv_div (K_max + 1) δ_S]
      exact inv_anti₀ (div_pos (by linarith) hδ_S)
        (by rwa [← Real.log_le_iff_le_exp (div_pos (by linarith) hδ_S)])
    have hmul : K_max * Real.exp (-r.η₁ * t) ≤ δ_S := by
      calc K_max * Real.exp (-r.η₁ * t)
          ≤ K_max * (δ_S / (K_max + 1)) := mul_le_mul_of_nonneg_left hexp_le hK_max
        _ ≤ (K_max + 1) * (δ_S / (K_max + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith : K_max ≤ K_max + 1) (by positivity)
        _ = δ_S := mul_div_cancel₀ δ_S (by linarith : K_max + 1 ≠ 0)
    filter_upwards [hS_upper t (ht₀.trans ht)] with x hx
    linarith
  obtain ⟨_, hG_tendsto⟩ := extLyapunov_functional_diss h𝒰 r hα₁ hα₂ hα₃ hκ hlyap hu ht₀
    (fun t ht ↦ (hbds_all t ht).1) hS_le
  let α_min : ℝ := min 1 (min α₁ (min α₂ α₃))
  have hα_min : 0 < α_min := lt_min zero_lt_one (lt_min hα₁ (lt_min hα₂ hα₃))
  let G : ℝ → ℝ := fun t ↦ ∫ x in ↑𝒰, W1p.value (u 1 t + α₁ • u 2 t + α₂ • u 3 t + α₃ • u 4 t) x
  have hsq_tend : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      Tendsto (fun t ↦ ‖W1p.value (u i t)‖ ^ 2) atTop (𝓝 0) := fun i hi ↦ by
    have h_le : ∀ t ≥ 0, ‖W1p.value (u i t)‖ ^ 2 ≤ (K_max / α_min) * G t := fun t ht ↦ by
      have h4 := w1p_value_norm_sq_le_of_lyapunov hα₁ hα₂ hα₃ hK_max
        ((hbds_all t ht).1 1) ((hbds_all t ht).1 2) ((hbds_all t ht).1 3) ((hbds_all t ht).1 4)
        ((hbds_all t ht).2 1) ((hbds_all t ht).2 2) ((hbds_all t ht).2 3) ((hbds_all t ht).2 4)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h4.1
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h4.2.1
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h4.2.2.1
          · rw [Finset.mem_singleton] at hi; subst hi; exact h4.2.2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hG_tendsto.const_mul (K_max / α_min)) ?_ ?_
    · exact Filter.Eventually.of_forall fun t ↦ sq_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact h_le t ht
  have hnorm_tend : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      Tendsto (fun t ↦ ‖W1p.value (u i t)‖) atTop (𝓝 0) := fun i hi ↦
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp (hsq_tend i hi)).congr fun t ↦
      Real.sqrt_sq (norm_nonneg _)
  have ht1 : Tendsto (fun t ↦ ‖W1p.value (u 1 t)‖) atTop (𝓝 0) := hnorm_tend 1 (by simp)
  have ht2 : Tendsto (fun t ↦ ‖W1p.value (u 2 t)‖) atTop (𝓝 0) := hnorm_tend 2 (by simp)
  have ht3 : Tendsto (fun t ↦ ‖W1p.value (u 3 t)‖) atTop (𝓝 0) := hnorm_tend 3 (by simp)
  have ht4 : Tendsto (fun t ↦ ‖W1p.value (u 4 t)‖) atTop (𝓝 0) := hnorm_tend 4 (by simp)
  have hg₀_tend : Tendsto (fun t ↦ ‖extDampedSForcing r hK_max u t‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht1.const_mul (r.β * K_max))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun t ↦ norm_extDampedSForcing_le r hK_max u t)
  have hg₅_tend : Tendsto (fun t ↦ ‖extDampedRForcing r u t‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t ↦ r.γ₁ * ‖W1p.value (u 1 t)‖ + r.γ₂ * ‖W1p.value (u 3 t)‖ +
        r.γ₃ * ‖W1p.value (u 2 t)‖ + r.γ₄ * ‖W1p.value (u 4 t)‖) atTop (𝓝 0) := by
      simpa using (((ht1.const_mul r.γ₁).add (ht3.const_mul r.γ₂)).add
        (ht2.const_mul r.γ₃)).add (ht4.const_mul r.γ₄)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun t ↦ norm_extDampedRForcing_le r u t)
  have ht0 : Tendsto (fun t ↦ ‖W1p.value (u 0 t) - Lp.const 2 μ (r.Λ / r.η₁)‖) atTop (𝓝 0) := by
    have hw₀ := tendsto_norm_zero_of_damped_linear_parabolic r.d_pos r.η₁_pos
      (fun b hb ↦ (dampedS_linear_sol h𝒰 r hK_max hu
        (fun t ht ↦ ⟨(hbds_all t ht).1 0, (hbds_all t ht).2 0⟩) hb).2)
      (fun b hb ↦ (dampedS_linear_sol h𝒰 r hK_max hu
        (fun t ht ↦ ⟨(hbds_all t ht).1 0, (hbds_all t ht).2 0⟩) hb).1) hg₀_tend
    exact hw₀.congr fun t ↦ by rw [w1p_value_sub_const_eq]
  have ht5 : Tendsto (fun t ↦ ‖W1p.value (u 5 t)‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_damped_linear_parabolic r.d_pos r.η₄_pos
      (fun b hb ↦ (dampedR_linear_sol h𝒰 r hu hb).2)
      (fun b hb ↦ (dampedR_linear_sol h𝒰 r hu hb).1) hg₅_tend
  have hsum_tend : Tendsto (fun t ↦ ∑ i : Fin 6,
      ‖W1p.value (u i t) - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
        (extDrugFreeEquilibrium r i)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [Fin.sum_univ_six, extDrugFreeEquilibrium_zero, extDrugFreeEquilibrium_one,
      extDrugFreeEquilibrium_two, extDrugFreeEquilibrium_three, extDrugFreeEquilibrium_four,
      extDrugFreeEquilibrium_five]
    simp_rw [lp_const_zero_eq, sub_zero]
    have hsq0 : Tendsto (fun t ↦ ‖W1p.value (u 0 t) - Lp.const 2 μ (r.Λ / r.η₁)‖ ^ 2)
        atTop (𝓝 0) := by simpa using ht0.pow 2
    have hsq5 : Tendsto (fun t ↦ ‖W1p.value (u 5 t)‖ ^ 2) atTop (𝓝 0) := by
      simpa using ht5.pow 2
    simpa using ((((hsq0.add (hsq_tend 1 (by simp))).add (hsq_tend 2 (by simp))).add
      (hsq_tend 3 (by simp))).add (hsq_tend 4 (by simp))).add hsq5
  rw [show (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
      (fun i ↦ W1p.value (u i t)) (extDrugFreeEquilibrium r)) =
      fun t ↦ Real.sqrt (∑ i : Fin 6,
        ‖W1p.value (u i t) - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
          (extDrugFreeEquilibrium r i)‖ ^ 2) from funext fun t ↦ l2EquilibriumDist_def _ _ _ _ _]
  exact ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsum_tend).congr
    fun _ ↦ rfl

end Papers.arxiv_2405_15532

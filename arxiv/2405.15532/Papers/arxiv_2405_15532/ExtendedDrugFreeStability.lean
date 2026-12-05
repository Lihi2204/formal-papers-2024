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

public import Papers.arxiv_2405_15532.ExtendedDrugFreeAttractivity
public import Papers.arxiv_2405_15532.InstabilityCounterexamples
public import Papers.arxiv_2405_15532.ParabolicDissipation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global and Local `L²` Stability and Dichotomy for the Extended Drug-Free Equilibrium

This module formalizes Section 7.2.1 of `arXiv:2405.15532v1` for the extended 6-compartment
`(S, C, U_c, H, U_h, R)` cocaine-heroin reaction-diffusion system under standard Lean axioms:
Lyapunov stability, local asymptotic stability, global asymptotic stability in `(L²(𝒰))^6` of
`extDrugFreeEquilibrium` when `extBasicReproductionNumber r < 1`, and the complete stability vs.
instability dichotomy across `extBasicReproductionNumber r < 1` and
`1 < extBasicReproductionNumber r`.

## Main declarations

- `Papers.arxiv_2405_15532.isLyapunovStableL2_extDrugFree_of_lt_one`: nonlinear `(L²(𝒰))^6`
  Lyapunov stability of `extDrugFreeEquilibrium r` with respect to non-negative `(H²(𝒰))^6`
  perturbations when `extBasicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.isLocallyAsymptoticallyStableL2_extDrugFree_of_lt_one`: local
  asymptotic stability in `(L²(𝒰))^6` when `extBasicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one`: global
  asymptotic stability in `(L²(𝒰))^6` over all non-negative `(H²(𝒰))^6` initial data when
  `extBasicReproductionNumber r < 1`.
- `Papers.arxiv_2405_15532.ext_drugFree_stability_theorem`: Section 7.2.1 dichotomy on smooth
  connected planar domains (`extBasicReproductionNumber r < 1 → IsGloballyAsymptoticallyStableL2`
  and
  `1 < extBasicReproductionNumber r → ¬ IsLyapunovStableL2 ∧ ¬ IsGloballyAsymptoticallyStableL2`).

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 7.2.1 (`\label{S7}`, `\label{E7.4}`).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_exts (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma damped_parabolic_l2_exp_bd
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {d α M δ : ℝ} (hd : 0 < d) (hα : 0 < α) (hM : 0 ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {w₀ : W1p volume 𝒰 2} {g : ℝ → SpatialL2 𝒰} {w : ℝ → W1p volume 𝒰 2}
    (hw0 : ‖W1p.value w₀‖ ≤ δ)
    (hsol : ∀ T : ℝ, 0 < T → ∃ w' : ℝ → SpatialL2 𝒰,
      IsLinearNeumannParabolicSolution 𝒰 T d⁻¹ w₀
        (fun s ↦ d⁻¹ • (-(α • W1p.value (w s)) + g s)) w w')
    (hg_mem : ∀ T : ℝ, 0 < T → MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ s : ℝ, 0 ≤ s → ‖g s‖ ^ 2 ≤ M * δ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖W1p.value (w t)‖ ^ 2 ≤ (1 + α⁻¹ ^ 2 * M) * δ := by
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have := isFiniteMeasure_restrict_Ioo_exts 0 T
  have ht_Icc : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  obtain ⟨w', hw'⟩ := hsol T hT
  have hbd := norm_sq_le_of_damped_linear_parabolic hT.le hd hα hw' (hg_mem T hT) ht_Icc
  have h0_le : Real.exp (-α * t) * ‖W1p.value w₀‖ ^ 2 ≤ δ ^ 2 := by
    have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα])
    have hnsq : ‖W1p.value w₀‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw0 2
    exact (mul_le_mul hexp hnsq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hexp_cont : Continuous fun s ↦ Real.exp (-α * (t - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hg_sq_int : IntervalIntegrable
      (fun s ↦ Real.exp (-α * (t - s)) * ‖g s‖ ^ 2) volume 0 t := by
    have h1 : MemLp (fun s ↦ ‖g s‖ ^ 2) 1 (volume.restrict (Ioo 0 T)) :=
      memLp_one_iff_integrable.mpr
        ((hg_mem T hT).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    have h2 : MemLp (fun s ↦ Real.exp (-α * (t - s))) ∞ (volume.restrict (Ioo 0 T)) :=
      hexp_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self ∞
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
      (IntegrableOn.mono_set ((h2.smul h1).integrable le_rfl) (Ioo_subset_Ioo_right ht_Icc.2))
  have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤ α⁻¹ * (M * δ) := by
    have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * (M * δ) :=
      intervalIntegral.integral_mono_on ht hg_sq_int
        ((hexp_cont.mul continuous_const).intervalIntegrable 0 t) fun s hs ↦
        mul_le_mul_of_nonneg_left (hg_bd s hs.1) (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const] at hmono
    exact hmono.trans
      (mul_le_mul_of_nonneg_right (integral_exp_damped_le hα ht) (mul_nonneg hM hδ0))
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
  have hmul_int : α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2 ≤
      α⁻¹ ^ 2 * M * δ := by
    calc α⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * ‖g s‖ ^ 2
        ≤ α⁻¹ * (α⁻¹ * (M * δ)) := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hα).le
      _ = α⁻¹ ^ 2 * M * δ := by ring
  linarith

private lemma extDampedRForcing_sq_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} (r : ExtEpidemicRates)
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) {s M : ℝ} (hM : 0 ≤ M)
    (h4 : ‖W1p.value (u 1 s)‖ ^ 2 ≤ M ∧ ‖W1p.value (u 2 s)‖ ^ 2 ≤ M ∧
      ‖W1p.value (u 3 s)‖ ^ 2 ≤ M ∧ ‖W1p.value (u 4 s)‖ ^ 2 ≤ M) :
    ‖extDampedRForcing r u s‖ ^ 2 ≤ (r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄) ^ 2 * M := by
  have hns : ∀ {w : W1p volume 𝒰 2}, ‖W1p.value w‖ ^ 2 ≤ M →
      ‖W1p.value w‖ ≤ Real.sqrt M := fun hw ↦ by
    have h := Real.sqrt_le_sqrt hw
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hn1 := hns h4.1
  have hn2 := hns h4.2.1
  have hn3 := hns h4.2.2.1
  have hn4 := hns h4.2.2.2
  have hnr : ‖extDampedRForcing r u s‖ ≤ (r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄) * Real.sqrt M := by
    calc ‖extDampedRForcing r u s‖
        ≤ r.γ₁ * ‖W1p.value (u 1 s)‖ + r.γ₂ * ‖W1p.value (u 3 s)‖ +
            r.γ₃ * ‖W1p.value (u 2 s)‖ + r.γ₄ * ‖W1p.value (u 4 s)‖ :=
          norm_extDampedRForcing_le r u s
      _ ≤ r.γ₁ * Real.sqrt M + r.γ₂ * Real.sqrt M +
            r.γ₃ * Real.sqrt M + r.γ₄ * Real.sqrt M := by
          have h1 := mul_le_mul_of_nonneg_left hn1 r.γ₁_pos.le
          have h2 := mul_le_mul_of_nonneg_left hn3 r.γ₂_pos.le
          have h3 := mul_le_mul_of_nonneg_left hn2 r.γ₃_pos.le
          have h4' := mul_le_mul_of_nonneg_left hn4 r.γ₄_pos.le
          linarith
      _ = (r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄) * Real.sqrt M := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnr 2
  rwa [mul_pow, Real.sq_sqrt hM] at hsq

private lemma ext_sum_init_le_carrying
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (r : ExtEpidemicRates) {C_H2 δ : ℝ} (hCH2 : 0 ≤ C_H2) (hδ1 : δ ≤ 1)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    (hpt : ∀ i : Fin 6, ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      |(Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x - extDrugFreeEquilibrium r i| ≤
        C_H2 * δ) :
    (fun x ↦ ∑ i : Fin 6, (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ r.Λ / extSchrMinDeathRate r + 6 * C_H2 := by
  filter_upwards [ae_all_iff.mpr hpt] with x hx
  have hi_le : ∀ i : Fin 6, (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x ≤
      extDrugFreeEquilibrium r i + C_H2 * δ := fun i ↦ by
    linarith [(abs_le.mp (hx i)).2]
  have hsum_eq : ∑ i : Fin 6, extDrugFreeEquilibrium r i = r.Λ / r.η₁ := by
    simp [Fin.sum_univ_six]
  have hsum_bound : ∑ i : Fin 6, (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x ≤
      r.Λ / r.η₁ + 6 * (C_H2 * δ) := by
    calc ∑ i : Fin 6, (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x
        ≤ ∑ i : Fin 6, (extDrugFreeEquilibrium r i + C_H2 * δ) :=
          Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (∑ i : Fin 6, extDrugFreeEquilibrium r i) + 6 * (C_H2 * δ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
      _ = r.Λ / r.η₁ + 6 * (C_H2 * δ) := by rw [hsum_eq]
  have hη_le : r.Λ / r.η₁ ≤ r.Λ / extSchrMinDeathRate r :=
    div_le_div_of_nonneg_left r.Λ_pos.le (extSchrMinDeathRate_pos r) (extSchrMinDeathRate_le_eta1 r)
  have hδ_le : 6 * (C_H2 * δ) ≤ 6 * C_H2 := by
    have : C_H2 * δ ≤ C_H2 := (mul_le_mul_of_nonneg_left hδ1 hCH2).trans_eq (mul_one _)
    linarith
  linarith

private lemma ext_S_upper_bound_stay
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {δ_S C_H2 δ : ℝ} (hδ_S : 0 ≤ δ_S) (hCH2_δ : C_H2 * δ ≤ δ_S)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hpt0 : ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      |(Wkp.value 2 (ϑ₀ 0) : EuclideanSpace ℝ (Fin 2) → ℝ) x - extDrugFreeEquilibrium r 0| ≤
        C_H2 * δ)
    (hnn : ∀ s : ℝ, 0 ≤ s →
      ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i s) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∀ s : ℝ, 0 ≤ s → (W1p.value (u 0 s) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ r.Λ / r.η₁ + δ_S := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  intro s hs
  let b : ℝ := s + 1
  have hb : 0 < b := by linarith
  obtain ⟨_, _, _, _, hstrong⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu b hb
  obtain ⟨h, _, _, hsol, hF, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hstrong
  have hu0_le : (W1p.value (Wkp.firstOrder 1 (ϑ₀ 0)) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + δ_S := by
    rw [Wkp.value_firstOrder 1 (ϑ₀ 0)]
    filter_upwards [hpt0] with x hx
    rw [extDrugFreeEquilibrium_zero] at hx
    linarith [(abs_le.mp hx).2, hCH2_δ]
  have hh0_le : ∀ᵐ τ ∂volume.restrict (Ioo 0 b),
      (h 0 τ : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun x ↦ r.Λ - r.η₁ * W1p.value (u 0 τ) x := by
    filter_upwards [hF 0, ae_restrict_mem measurableSet_Ioo] with τ hτ hτ_oo
    filter_upwards [hτ, hnn τ hτ_oo.1.le 0, hnn τ hτ_oo.1.le 1] with x hx_F hx0 hx1
    simp only [Pi.zero_apply] at hx0 hx1
    rw [hx_F, extSchrReaction_zero]
    have hmul : 0 ≤ r.β * W1p.value (u 0 τ) x * W1p.value (u 1 τ) x :=
      mul_nonneg (mul_nonneg r.β_pos.le hx0) hx1
    linarith
  have hcmp := ae_le_const_add_exp_of_linear_reaction h𝒰.isBounded hb.le r.d_pos r.η₁_pos
    (hsol 0) hu0_le hh0_le ⟨hs, by linarith⟩
  filter_upwards [hcmp] with x hx
  have hexp : δ_S * Real.exp (-r.η₁ * s) ≤ δ_S :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [r.η₁_pos]))
      hδ_S).trans_eq (mul_one _)
  linarith

private lemma ext_G0_lyapunov_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (r : ExtEpidemicRates) (α₁ α₂ α₃ : ℝ) {δ : ℝ}
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu0 : ∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i))
    (hinit : ∀ i : Fin 6,
      ‖W1p.value (Wkp.firstOrder 1 (ϑ₀ i)) -
        Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
          (extDrugFreeEquilibrium r i)‖ ≤ δ)
    (hnn0 : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (W1p.value (u i 0) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value (u 1 0 + α₁ • u 2 0 + α₂ • u 3 0 + α₃ • u 4 0) x ≤
      4 * max 1 (max α₁ (max α₂ α₃)) *
        ‖Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)‖ * δ := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let α_max : ℝ := max 1 (max α₁ (max α₂ α₃))
  let M_area : ℝ := ‖Lp.const 2 μ (1 : ℝ)‖
  have hα_max : 0 < α_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_area : 0 ≤ M_area := norm_nonneg _
  have hV_val : W1p.value (u 1 0 + α₁ • u 2 0 + α₂ • u 3 0 + α₃ • u 4 0) =
      W1p.value (u 1 0) + α₁ • W1p.value (u 2 0) +
        α₂ • W1p.value (u 3 0) + α₃ • W1p.value (u 4 0) := by
    simp only [← W1p.valueL_apply, map_add, map_smul]
  have hV_ae : (W1p.value (u 1 0 + α₁ • u 2 0 + α₂ • u 3 0 + α₃ • u 4 0) : _ → ℝ) =ᵐ[μ]
      fun x ↦ W1p.value (u 1 0) x + α₁ * W1p.value (u 2 0) x +
        α₂ * W1p.value (u 3 0) x + α₃ * W1p.value (u 4 0) x := by
    rw [hV_val]
    filter_upwards [Lp.coeFn_add (W1p.value (u 1 0) + α₁ • W1p.value (u 2 0) +
        α₂ • W1p.value (u 3 0)) (α₃ • W1p.value (u 4 0)),
      Lp.coeFn_add (W1p.value (u 1 0) + α₁ • W1p.value (u 2 0)) (α₂ • W1p.value (u 3 0)),
      Lp.coeFn_add (W1p.value (u 1 0)) (α₁ • W1p.value (u 2 0)),
      Lp.coeFn_smul α₁ (W1p.value (u 2 0)), Lp.coeFn_smul α₂ (W1p.value (u 3 0)),
      Lp.coeFn_smul α₃ (W1p.value (u 4 0))] with x ha1 ha2 ha3 hs1 hs2 hs3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hs1, hs2, hs3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : 1 ≤ α_max := le_max_left _ _
  have h2 : α₁ ≤ α_max := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : α₂ ≤ α_max := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4 : α₃ ≤ α_max := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hint_le : ∫ x in ↑𝒰, W1p.value (u 1 0 + α₁ • u 2 0 + α₂ • u 3 0 + α₃ • u 4 0) x ≤
      ∫ x in ↑𝒰, α_max * (W1p.value (u 1 0) x + W1p.value (u 2 0) x +
        W1p.value (u 3 0) x + W1p.value (u 4 0) x) := by
    refine integral_mono_ae ((Lp.memLp _).integrable one_le_two) ?_ ?_
    · exact (((((Lp.memLp (W1p.value (u 1 0))).integrable one_le_two).add
        ((Lp.memLp (W1p.value (u 2 0))).integrable one_le_two)).add
        ((Lp.memLp (W1p.value (u 3 0))).integrable one_le_two)).add
        ((Lp.memLp (W1p.value (u 4 0))).integrable one_le_two)).const_mul α_max
    · filter_upwards [hV_ae, hnn0 1, hnn0 2, hnn0 3, hnn0 4] with x hx hx1 hx2 hx3 hx4
      simp only [Pi.zero_apply] at hx1 hx2 hx3 hx4
      rw [hx]
      have hm1 := mul_le_mul_of_nonneg_right h1 hx1
      have hm2 := mul_le_mul_of_nonneg_right h2 hx2
      have hm3 := mul_le_mul_of_nonneg_right h3 hx3
      have hm4 := mul_le_mul_of_nonneg_right h4 hx4
      linarith
  have hi_bd : ∀ i : Fin 6, extDrugFreeEquilibrium r i = 0 →
      ∫ x in ↑𝒰, W1p.value (u i 0) x ≤ M_area * δ := fun i hzero ↦ by
    have hnorm : ‖W1p.value (u i 0)‖ ≤ δ := by
      have h' := hinit i
      rw [← hu0 i, hzero, lp_const_zero_eq, sub_zero] at h'
      exact h'
    exact (integral_spatialL2_le_const_mul_norm _).trans
      (mul_le_mul_of_nonneg_left hnorm hM_area)
  have hi1 := hi_bd 1 (extDrugFreeEquilibrium_one r)
  have hi2 := hi_bd 2 (extDrugFreeEquilibrium_two r)
  have hi3 := hi_bd 3 (extDrugFreeEquilibrium_three r)
  have hi4 := hi_bd 4 (extDrugFreeEquilibrium_four r)
  have hsplit : ∫ x in ↑𝒰, α_max * (W1p.value (u 1 0) x + W1p.value (u 2 0) x +
      W1p.value (u 3 0) x + W1p.value (u 4 0) x) =
      α_max * ((∫ x in ↑𝒰, W1p.value (u 1 0) x) + (∫ x in ↑𝒰, W1p.value (u 2 0) x) +
        (∫ x in ↑𝒰, W1p.value (u 3 0) x) + (∫ x in ↑𝒰, W1p.value (u 4 0) x)) := by
    rw [integral_const_mul]
    have ha : Integrable (fun x ↦ W1p.value (u 1 0) x) μ := (Lp.memLp _).integrable one_le_two
    have hb' : Integrable (fun x ↦ W1p.value (u 2 0) x) μ := (Lp.memLp _).integrable one_le_two
    have hc : Integrable (fun x ↦ W1p.value (u 3 0) x) μ := (Lp.memLp _).integrable one_le_two
    have hd : Integrable (fun x ↦ W1p.value (u 4 0) x) μ := (Lp.memLp _).integrable one_le_two
    have hab : Integrable (fun x ↦ W1p.value (u 1 0) x + W1p.value (u 2 0) x) μ := ha.add hb'
    have habc : Integrable (fun x ↦
        W1p.value (u 1 0) x + W1p.value (u 2 0) x + W1p.value (u 3 0) x) μ := hab.add hc
    rw [integral_add habc hd, integral_add hab hc, integral_add ha hb']
  calc ∫ x in ↑𝒰, W1p.value (u 1 0 + α₁ • u 2 0 + α₂ • u 3 0 + α₃ • u 4 0) x
      ≤ α_max * ((∫ x in ↑𝒰, W1p.value (u 1 0) x) + (∫ x in ↑𝒰, W1p.value (u 2 0) x) +
          (∫ x in ↑𝒰, W1p.value (u 3 0) x) + (∫ x in ↑𝒰, W1p.value (u 4 0) x)) :=
        hint_le.trans_eq hsplit
    _ ≤ α_max * (4 * (M_area * δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα_max.le
    _ = 4 * α_max * M_area * δ := by ring

/-- **Section 7.2.1 (Lyapunov stability of `extDrugFreeEquilibrium`)**: whenever
`extBasicReproductionNumber r < 1` on a smooth bounded 2D domain `𝒰`, `extDrugFreeEquilibrium r` is
Lyapunov stable in `(L²(𝒰))^6` with respect to `(H²(𝒰))^6` non-negative perturbations. -/
theorem isLyapunovStableL2_extDrugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r) (extDrugFreeEquilibrium r) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨α₁, α₂, α₃, κ, δ_S, hα₁, hα₂, hα₃, hκ, hδ_S, hlyap⟩ :=
    exists_pos_extDrugFreeLyapunov_weights_of_lt_one r hR0
  obtain ⟨C_H2, hC_H2, hSob⟩ := exists_ae_abs_le_of_wkp_two_dim2 h𝒰
  let α_min : ℝ := min 1 (min α₁ (min α₂ α₃))
  let α_max : ℝ := max 1 (max α₁ (max α₂ α₃))
  have hα_min : 0 < α_min := lt_min zero_lt_one (lt_min hα₁ (lt_min hα₂ hα₃))
  have hα_max : 0 < α_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_unif : ℝ := r.Λ / extSchrMinDeathRate r + 6 * C_H2
  have hK_unif : 0 ≤ K_unif := by have := extSchrMinDeathRate_pos r; positivity [r.Λ_pos]
  let M_area : ℝ := ‖Lp.const 2 μ (1 : ℝ)‖
  let A_inf : ℝ := (K_unif / α_min) * (4 * α_max * M_area)
  have hA_inf : 0 ≤ A_inf := by positivity
  let C_R : ℝ := r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄
  have hC_R : 0 ≤ C_R := by linarith [r.γ₁_pos, r.γ₂_pos, r.γ₃_pos, r.γ₄_pos]
  let C_tot : ℝ := 1 + 4 * A_inf + (1 + r.η₁⁻¹ ^ 2 * (r.β * K_unif) ^ 2 * A_inf) +
    (1 + r.η₄⁻¹ ^ 2 * C_R ^ 2 * A_inf)
  have hC_tot : 0 < C_tot := by positivity
  rw [isLyapunovStableL2_iff]
  intro ε hε
  let δ : ℝ := min 1 (min (δ_S / C_H2) ((ε ^ 2 / 2) / C_tot))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (div_pos hδ_S hC_H2) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_S_le : C_H2 * δ ≤ δ_S :=
    (le_div_iff₀' hC_H2).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_eps : C_tot * δ ≤ ε ^ 2 / 2 :=
    (le_div_iff₀' hC_tot).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, fun ϑ₀ u hϑ₀ hdist hu t ht ↦ ?_⟩
  obtain ⟨_, hl2_init, hpt_diff⟩ :=
    initial_linfty_and_l2_of_h2EquilibriumDist_lt h𝒰 hC_H2 hSob hdist
  have hl2_init' : ∀ i : Fin 6, ‖W1p.value (Wkp.firstOrder 1 (ϑ₀ i)) -
      Lp.const 2 μ (extDrugFreeEquilibrium r i)‖ < δ := fun i ↦ by
    simpa only [w1p_value_sub_const_eq] using hl2_init i
  have hsum₀ := ext_sum_init_le_carrying r hC_H2.le hδ1 hpt_diff
  have hinv := nonneg_and_sum_le_of_isGlobalStrongExtSCHRSolution r h𝒰
    (by positivity : 0 ≤ 6 * C_H2) hϑ₀ hsum₀ (isGlobalStrongExtSCHRSolution_iff.mpr hu)
  have hbds_unif : ∀ s : ℝ, 0 ≤ s →
      (∀ i : Fin 6, 0 ≤ᵐ[μ] (W1p.value (u i s) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (∀ i : Fin 6, (W1p.value (u i s) : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun _ ↦ K_unif) :=
    fun s hs ↦ by
      obtain ⟨hnn_s, hsum_s⟩ := hinv s hs
      refine ⟨hnn_s, fun i ↦ ?_⟩
      filter_upwards [ae_all_iff.mpr hnn_s, hsum_s] with x hx_nn hx_sum
      simp only [Pi.zero_apply] at hx_nn
      have h1 := Finset.single_le_sum (fun j _ ↦ hx_nn j) (Finset.mem_univ i)
      have h2 : (6 * C_H2) * Real.exp (-extSchrMinDeathRate r * s) ≤ 6 * C_H2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (by nlinarith [extSchrMinDeathRate_pos r])) (by positivity)).trans_eq (mul_one _)
      dsimp only [K_unif]
      linarith [hx_sum]
  have hu0_init : ∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i) := fun i ↦ by
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  have hS_le := ext_S_upper_bound_stay h𝒰 r hδ_S.le hδ_S_le hu (hpt_diff 0)
    (fun s hs ↦ (hbds_unif s hs).1)
  obtain ⟨hG_le, _⟩ := extLyapunov_functional_diss h𝒰 r hα₁ hα₂ hα₃ hκ hlyap hu le_rfl
    (fun s hs ↦ (hbds_unif s hs).1) hS_le
  have hG0_le := ext_G0_lyapunov_le r α₁ α₂ α₃ hu0_init (fun i ↦ (hl2_init' i).le)
    (hbds_unif 0 le_rfl).1
  have hmid_sq : ∀ s : ℝ, 0 ≤ s →
      ‖W1p.value (u 1 s)‖ ^ 2 ≤ A_inf * δ ∧ ‖W1p.value (u 2 s)‖ ^ 2 ≤ A_inf * δ ∧
      ‖W1p.value (u 3 s)‖ ^ 2 ≤ A_inf * δ ∧ ‖W1p.value (u 4 s)‖ ^ 2 ≤ A_inf * δ := fun s hs ↦ by
    have h4 := w1p_value_norm_sq_le_of_lyapunov hα₁ hα₂ hα₃ hK_unif
      ((hbds_unif s hs).1 1) ((hbds_unif s hs).1 2) ((hbds_unif s hs).1 3) ((hbds_unif s hs).1 4)
      ((hbds_unif s hs).2 1) ((hbds_unif s hs).2 2) ((hbds_unif s hs).2 3) ((hbds_unif s hs).2 4)
    have hGs_bd : (K_unif / α_min) *
        ∫ x in ↑𝒰, W1p.value (u 1 s + α₁ • u 2 s + α₂ • u 3 s + α₃ • u 4 s) x ≤ A_inf * δ := by
      calc (K_unif / α_min) *
            ∫ x in ↑𝒰, W1p.value (u 1 s + α₁ • u 2 s + α₂ • u 3 s + α₃ • u 4 s) x
          ≤ (K_unif / α_min) * (4 * α_max * M_area * δ) :=
            mul_le_mul_of_nonneg_left ((hG_le s hs).trans hG0_le) (div_nonneg hK_unif hα_min.le)
        _ = A_inf * δ := by dsimp only [A_inf]; ring
    exact ⟨h4.1.trans hGs_bd, h4.2.1.trans hGs_bd, h4.2.2.1.trans hGs_bd, h4.2.2.2.trans hGs_bd⟩
  have hS_t : ‖W1p.value (u 0 t) - Lp.const 2 μ (r.Λ / r.η₁)‖ ^ 2 ≤
      (1 + r.η₁⁻¹ ^ 2 * (r.β * K_unif) ^ 2 * A_inf) * δ := by
    let w0₀ : W1p volume 𝒰 2 := Wkp.firstOrder 1 (ϑ₀ 0) - W1p.const (r.Λ / r.η₁)
    have hw0₀ : ‖W1p.value w0₀‖ ≤ δ := by
      simpa only [w0₀, extDrugFreeEquilibrium_zero] using (hl2_init 0).le
    have hbd := damped_parabolic_l2_exp_bd (M := (r.β * K_unif) ^ 2 * A_inf)
      r.d_pos r.η₁_pos (mul_nonneg (sq_nonneg _) hA_inf) hδ.le hδ1 hw0₀
      (fun T hT ↦ (dampedS_linear_sol h𝒰 r hK_unif hu
        (fun s hs ↦ ⟨(hbds_unif s hs).1 0, (hbds_unif s hs).2 0⟩) hT).2)
      (fun T hT ↦ (dampedS_linear_sol h𝒰 r hK_unif hu
        (fun s hs ↦ ⟨(hbds_unif s hs).1 0, (hbds_unif s hs).2 0⟩) hT).1)
      (fun s hs ↦ by
        have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_extDampedSForcing_le r hK_unif u s) 2
        rw [mul_pow] at hn
        exact le_trans hn ((mul_le_mul_of_nonneg_left (hmid_sq s hs).1 (sq_nonneg _)).trans_eq
          (mul_assoc _ _ _).symm)) ht
    rw [w1p_value_sub_const_eq, ← mul_assoc (r.η₁⁻¹ ^ 2)] at hbd
    exact hbd
  have hR_t : ‖W1p.value (u 5 t)‖ ^ 2 ≤ (1 + r.η₄⁻¹ ^ 2 * C_R ^ 2 * A_inf) * δ := by
    have hw0₅ : ‖W1p.value (Wkp.firstOrder 1 (ϑ₀ 5))‖ ≤ δ := by
      simpa only [w1p_value_sub_const_eq, extDrugFreeEquilibrium_five, lp_const_zero_eq,
        sub_zero] using (hl2_init 5).le
    have hbd := damped_parabolic_l2_exp_bd (M := C_R ^ 2 * A_inf)
      r.d_pos r.η₄_pos (mul_nonneg (sq_nonneg _) hA_inf) hδ.le hδ1 hw0₅
      (fun T hT ↦ (dampedR_linear_sol h𝒰 r hu hT).2)
      (fun T hT ↦ (dampedR_linear_sol h𝒰 r hu hT).1)
      (fun s hs ↦ by
        have h := extDampedRForcing_sq_le r u (mul_nonneg hA_inf hδ.le) (hmid_sq s hs)
        exact h.trans_eq (by dsimp only [C_R]; ring)) ht
    rwa [← mul_assoc (r.η₄⁻¹ ^ 2)] at hbd
  have hmid_t := hmid_sq t ht
  have hsum_sq : ∑ i : Fin 6, ‖W1p.value (u i t) -
      Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
        (extDrugFreeEquilibrium r i)‖ ^ 2 < ε ^ 2 := by
    simp_rw [Fin.sum_univ_six, extDrugFreeEquilibrium_zero, extDrugFreeEquilibrium_one,
      extDrugFreeEquilibrium_two, extDrugFreeEquilibrium_three, extDrugFreeEquilibrium_four,
      extDrugFreeEquilibrium_five]
    simp_rw [lp_const_zero_eq, sub_zero]
    have hsum_bd : ‖W1p.value (u 0 t) - Lp.const 2 μ (r.Λ / r.η₁)‖ ^ 2 +
        ‖W1p.value (u 1 t)‖ ^ 2 + ‖W1p.value (u 2 t)‖ ^ 2 + ‖W1p.value (u 3 t)‖ ^ 2 +
        ‖W1p.value (u 4 t)‖ ^ 2 + ‖W1p.value (u 5 t)‖ ^ 2 ≤ C_tot * δ := by
      dsimp only [C_tot]
      linarith [hS_t, hR_t, hmid_t.1, hmid_t.2.1, hmid_t.2.2.1, hmid_t.2.2.2, hδ.le]
    have hhalf : ε ^ 2 / 2 < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
    linarith
  rw [l2EquilibriumDist_def]
  exact (Real.sqrt_lt' hε).mpr hsum_sq

/-- **Section 7.2.1 (Local asymptotic stability of `extDrugFreeEquilibrium`)**: whenever
`extBasicReproductionNumber r < 1` on a smooth bounded 2D domain `𝒰`, `extDrugFreeEquilibrium r` is
locally asymptotically stable in `(L²(𝒰))^6`. -/
theorem isLocallyAsymptoticallyStableL2_extDrugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extDrugFreeEquilibrium r) :=
  isLocallyAsymptoticallyStableL2_iff.mpr
    ⟨isLyapunovStableL2_extDrugFree_of_lt_one h𝒰 r hR0, 1, zero_lt_one,
      fun ϑ₀ u hϑ₀ _ hu ↦ extDrugFree_global_attractivity h𝒰 r hR0 ϑ₀ u hϑ₀ hu⟩

/-- **Section 7.2.1 (Global asymptotic stability of `extDrugFreeEquilibrium`)**: whenever
`extBasicReproductionNumber r < 1` on a smooth bounded 2D domain `𝒰`, `extDrugFreeEquilibrium r` is
globally asymptotically stable in `(L²(𝒰))^6` over all non-negative `(H²(𝒰))^6` initial data. -/
theorem isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : extBasicReproductionNumber r < 1) :
    IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extDrugFreeEquilibrium r) :=
  isGloballyAsymptoticallyStableL2_iff.mpr
    ⟨isLyapunovStableL2_extDrugFree_of_lt_one h𝒰 r hR0,
      fun ϑ₀ u hϑ₀ hu ↦ extDrugFree_global_attractivity h𝒰 r hR0 ϑ₀ u hϑ₀ hu⟩

/-- **Section 7.2.1 (Complete stability dichotomy of `extDrugFreeEquilibrium`)**: on any smooth
bounded connected planar domain `𝒰 ⊂ ℝ²`, `extDrugFreeEquilibrium r` is globally asymptotically
stable in `(L²(𝒰))^6` when `extBasicReproductionNumber r < 1`, and is neither Lyapunov stable nor
globally asymptotically stable in `(L²(𝒰))^6` when `1 < extBasicReproductionNumber r`. -/
theorem ext_drugFree_stability_theorem
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) :
    (extBasicReproductionNumber r < 1 →
      IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
        (extDrugFreeEquilibrium r)) ∧
    (1 < extBasicReproductionNumber r →
      ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
          (extDrugFreeEquilibrium r) ∧
      ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
          (extDrugFreeEquilibrium r)) :=
  ⟨fun hlt ↦ isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one h𝒰.isSmoothBoundedDomain r hlt,
   fun hgt ↦ ⟨not_isLyapunovStableL2_extDrugFree_of_one_lt h𝒰 r hgt,
     not_isGloballyAsymptoticallyStableL2_extDrugFree_of_one_lt h𝒰 r hgt⟩⟩

end Papers.arxiv_2405_15532

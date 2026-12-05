module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_10213.ContinuousWellPosedness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Motsch–Tadmor SDDI Inequalities and Lyapunov Functionals

This module derives the system of dissipative differential inequalities (SDDI)
for the continuous Motsch–Tadmor model (`eq: conti_MT`)—both unconditionally under
`IsMTKernel a c₁ c₂ Lₐ` and in the `[MT14]` form under `0 < a ≤ 1` antitone and continuous—and
analyzes the Lyapunov functionals `ℋ^±` (`eq: lyapunov_H_MT`), proving the sharp repaired
estimate corresponding to `\label{B-0-6}`.

## Main declarations

- `continuousMT_diam_pos_lip_integral`, `continuousMT_diam_pos_deriv_le`: integral and pointwise
  forms of the first SDDI inequality `|d/dt 𝒟(X)| ≤ 𝒟(V)`.
- `continuousMT_diam_vel_antitone`, `continuousMT_diam_vel_le_of_isMTKernel`,
  `continuousMT_diam_vel_le_integral`, `continuousMT_sddi_vel_mt14`: monotonicity, unconditional
  `IsMTKernel` exponential decay, and `[MT14]` SDDI decay for `𝒟(V)`.
- `mtLyapunovPlus`, `mtLyapunovMinus`, `continuousMT_lyapunov_bound_repaired`: Lyapunov
  functionals `ℋ^±` and sharp variation bound repairing `\label{B-0-6}`.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`), Section 2.2:
  - `\label{B-0-5}`: `continuousMT_diam_pos_lip_integral`, `continuousMT_diam_pos_deriv_le`,
    `continuousMT_diam_vel_le_integral`, `continuousMT_sddi_vel_mt14`.
  - `\label{eq: lyapunov_H_MT}` & `\label{B-0-6}`: `mtLyapunovPlus`, `mtLyapunovMinus`,
    `continuousMT_lyapunov_bound_repaired`.

## Formalization Notes

- `\label{B-0-6}` omits `+ κ ∫_0^{𝒟(X^0)} a(η) dη` from `ℋ⁺(0)` and fails at `t = 0` when
  `𝒟(X^0) > 0`; the sharp variation inequality is proved in `continuousMT_lyapunov_bound_repaired`
  (and refuted without that term in `ContinuousFlocking.lean`).
- `\label{B-0-5}` (second line) omits the `[MT14]` hypotheses `a ≤ 1` and monotonicity on
  `[0, ∞)`, proved here under those explicit hypotheses alongside the unconditional
  `IsMTKernel` decay `continuousMT_diam_vel_le_of_isMTKernel`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2408_10213

section ContinuousSDDI

private lemma uIcc_subset_Ici_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Set.uIcc u v ⊆ Set.Ici 0 :=
  fun _ hx ↦ (le_min hu hv).trans hx.1

/-- Integral Lipschitz form of the spatial diameter inequality `(|d/dt 𝒟(X)| ≤ 𝒟(V))` in
`\label{B-0-5}`: `|𝒟(X(t)) - 𝒟(X(s))| ≤ ∫_{s}^{t} 𝒟(V(τ)) dτ` for all `0 ≤ s ≤ t`. -/
theorem continuousMT_diam_pos_lip_integral {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |diamEnsemble (X t) - diamEnsemble (X s)| ≤ ∫ τ in s..t, diamEnsemble (V τ) := by
  have hint : IntervalIntegrable (fun τ ↦ diamEnsemble (V τ)) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hst]
    exact (continuousMT_diam_vel_continuousOn hsol).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  have hvel_int : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → ∀ i j : Fin N,
      ‖∫ τ in u₁..u₂, (V τ i - V τ j)‖ ≤ ∫ τ in u₁..u₂, diamEnsemble (V τ) := by
    intro u₁ u₂ hu₁ hu₁₂ i j
    have hsub : Set.Icc u₁ u₂ ⊆ Set.Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu₁)
    have hVcont_diff : ContinuousOn (fun τ ↦ V τ i - V τ j) (Set.uIcc u₁ u₂) := by
      rw [Set.uIcc_of_le hu₁₂]
      exact ((continuousMT_vel_coord_continuousOn hsol i).sub
        (continuousMT_vel_coord_continuousOn hsol j)).mono hsub
    have hD_int : IntervalIntegrable (fun τ ↦ diamEnsemble (V τ)) volume u₁ u₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hu₁₂]
      exact (continuousMT_diam_vel_continuousOn hsol).mono hsub
    exact (intervalIntegral.norm_integral_le_integral_norm hu₁₂).trans
      (intervalIntegral.integral_mono_on hu₁₂ hVcont_diff.norm.intervalIntegrable hD_int
        fun τ _ ↦ norm_sub_le_diamEnsemble (V τ) i j)
  have hcoord_int : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → ∀ k : Fin N,
      IntervalIntegrable (fun τ ↦ V τ k) volume u₁ u₂ := by
    intro u₁ u₂ hu₁ hu₁₂ k
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hu₁₂]
    exact (continuousMT_vel_coord_continuousOn hsol k).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu₁))
  have h_upper : diamEnsemble (X t) - diamEnsemble (X s) ≤ ∫ τ in s..t, diamEnsemble (V τ) := by
    obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_diamEnsemble (X t)
    have hsub : (X t i - X t j) - (X s i - X s j) = ∫ τ in s..t, (V τ i - V τ j) := by
      rw [intervalIntegral.integral_sub (hcoord_int s t hs hst i) (hcoord_int s t hs hst j),
        intervalIntegral_vel_eq_sub hsol hs hst i, intervalIntegral_vel_eq_sub hsol hs hst j]
      abel
    have hnorm : ‖X t i - X t j‖ ≤ ‖X s i - X s j‖ + ‖∫ τ in s..t, (V τ i - V τ j)‖ := by
      have hid : X t i - X t j = (X s i - X s j) + ∫ τ in s..t, (V τ i - V τ j) := by
        rw [← hsub]; abel
      rw [hid]
      exact norm_add_le _ _
    linarith [hvel_int s t hs hst i j, norm_sub_le_diamEnsemble (X s) i j]
  have h_lower : diamEnsemble (X s) - diamEnsemble (X t) ≤ ∫ τ in s..t, diamEnsemble (V τ) := by
    obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_diamEnsemble (X s)
    have hsub : (X s i - X s j) - (X t i - X t j) = -(∫ τ in s..t, (V τ i - V τ j)) := by
      rw [intervalIntegral.integral_sub (hcoord_int s t hs hst i) (hcoord_int s t hs hst j),
        intervalIntegral_vel_eq_sub hsol hs hst i, intervalIntegral_vel_eq_sub hsol hs hst j]
      abel
    have hnorm : ‖X s i - X s j‖ ≤ ‖X t i - X t j‖ + ‖∫ τ in s..t, (V τ i - V τ j)‖ := by
      have hid : X s i - X s j = (X t i - X t j) + -(∫ τ in s..t, (V τ i - V τ j)) := by
        rw [← hsub]; abel
      rw [hid]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    linarith [hvel_int s t hs hst i j, norm_sub_le_diamEnsemble (X t) i j]
  exact abs_le.mpr ⟨by linarith, h_upper⟩

/-- Pointwise derivative form of the first SDDI inequality: whenever
`t ↦ 𝒟(X(t))` is differentiable within `[0, ∞)` at `t > 0` with derivative `D'`,
`|D'| ≤ 𝒟(V(t))`. -/
theorem continuousMT_diam_pos_deriv_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {t D' : ℝ} (ht : 0 < t)
    (hderiv : HasDerivWithinAt (fun τ ↦ diamEnsemble (X τ)) D' (Set.Ici 0) t) :
    |D'| ≤ diamEnsemble (V t) := by
  have ht_deriv : HasDerivAt (fun τ ↦ diamEnsemble (X τ)) D' t :=
    hderiv.hasDerivAt (Ici_mem_nhds ht)
  have hslope_bound : ∀ᶠ τ in 𝓝[>] t,
      |(diamEnsemble (X τ) - diamEnsemble (X t)) / (τ - t)| ≤
        (∫ u in t..τ, diamEnsemble (V u)) / (τ - t) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
    rw [abs_div, abs_of_pos (sub_pos.mpr hτ)]
    exact div_le_div_of_nonneg_right
      (continuousMT_diam_pos_lip_integral hsol ht.le hτ.le) (sub_pos.mpr hτ).le
  have h_lhs : Tendsto (fun τ ↦ |(diamEnsemble (X τ) - diamEnsemble (X t)) / (τ - t)|)
      (𝓝[>] t) (𝓝 |D'|) := by
    have ht0 := (hasDerivAt_iff_tendsto_slope.mp ht_deriv).mono_left
      (nhdsWithin_mono (s := Set.Ioi t) t fun _ h ↦ h.ne')
    simpa only [slope_def_field] using ht0.abs
  have h_rhs : Tendsto (fun τ ↦ (∫ u in t..τ, diamEnsemble (V u)) / (τ - t))
      (𝓝[>] t) (𝓝 (diamEnsemble (V t))) := by
    have hcont : ContinuousOn (fun τ ↦ diamEnsemble (V τ)) (Set.Ici 0) :=
      continuousMT_diam_vel_continuousOn hsol
    have hcat : ContinuousAt (fun τ ↦ diamEnsemble (V τ)) t :=
      (hcont t ht.le).continuousAt (Ici_mem_nhds ht)
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ diamEnsemble (V τ)) (𝓝 t) volume :=
      (hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
    have hprim_t : HasDerivAt (fun τ ↦ ∫ u in t..τ, diamEnsemble (V u)) (diamEnsemble (V t)) t :=
      intervalIntegral.integral_hasDerivAt_right (by simp) hmeas hcat
    have ht0 : Tendsto (fun τ ↦ slope (fun r ↦ ∫ u in t..r, diamEnsemble (V u)) t τ)
        (𝓝[>] t) (𝓝 (diamEnsemble (V t))) :=
      (hasDerivAt_iff_tendsto_slope.mp hprim_t).mono_left
        (nhdsWithin_mono (s := Set.Ioi t) t fun _ h ↦ h.ne')
    simpa only [slope_def_field, intervalIntegral.integral_same, sub_zero] using ht0
  exact le_of_tendsto_of_tendsto h_lhs h_rhs hslope_bound

private lemma pair_inner_mtVelRHS_sub_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hκ : 0 ≤ κ) (X V : ParticleEnsemble N d) {i j : Fin N}
    {μ : ℝ} (hmax : ∀ k l : Fin N, ‖V k - V l‖ ≤ ‖V i - V j‖)
    (hμ : μ ≤ ∑ l : Fin N, min (commWeight a X i l) (commWeight a X j l)) :
    ⟪V i - V j, mtVelRHS a κ X V i - mtVelRHS a κ X V j⟫ ≤ -κ * μ * ‖V i - V j‖ ^ 2 := by
  let u := V i - V j
  let p : Fin N → ℝ := fun l ↦ commWeight a X i l
  let q : Fin N → ℝ := fun l ↦ commWeight a X j l
  let m : Fin N → ℝ := fun l ↦ min (p l) (q l)
  let η : ℝ := ∑ l : Fin N, m l
  have hp_sum : ∑ l : Fin N, p l = 1 := sum_commWeight_eq_one ha X i
  have hq_sum : ∑ l : Fin N, q l = 1 := sum_commWeight_eq_one ha X j
  have hη_le : η ≤ 1 := by
    calc
      η = ∑ l : Fin N, min (p l) (q l) := rfl
      _ ≤ ∑ l : Fin N, p l := Finset.sum_le_sum fun l _ ↦ min_le_left _ _
      _ = 1 := hp_sum
  have h1η_nn : 0 ≤ 1 - η := sub_nonneg.mpr hη_le
  have hsum_i : ∑ l : Fin N, p l • (V l - V i) = (∑ l : Fin N, p l • V l) - V i := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul]
  have hsum_j : ∑ l : Fin N, q l • (V l - V j) = (∑ l : Fin N, q l • V l) - V j := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq_sum, one_smul]
  have hdiff_rhs : mtVelRHS a κ X V i - mtVelRHS a κ X V j =
      κ • ((∑ l : Fin N, (p l - m l) • V l) - (∑ l : Fin N, (q l - m l) • V l) - u) := by
    simp only [mtVelRHS_apply]
    rw [← smul_sub]
    congr 1
    change (∑ l : Fin N, p l • (V l - V i)) - (∑ l : Fin N, q l • (V l - V j)) = _
    rw [hsum_i, hsum_j]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    dsimp [u]
    abel
  obtain ⟨l₁, -, hl₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l : Fin N ↦ ⟪u, V l⟫)
  obtain ⟨l₂, -, hl₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun l : Fin N ↦ ⟪u, V l⟫)
  have h_hi : ∀ l : Fin N, ⟪u, V l⟫ ≤ ⟪u, V l₁⟫ := fun l ↦ by
    rw [← hl₁]
    exact Finset.le_sup' (fun k : Fin N ↦ ⟪u, V k⟫) (mem_univ l)
  have h_lo : ∀ l : Fin N, ⟪u, V l₂⟫ ≤ ⟪u, V l⟫ := fun l ↦ by
    rw [← hl₂]
    exact Finset.inf'_le (fun k : Fin N ↦ ⟪u, V k⟫) (mem_univ l)
  have hp_rem_sum : ∑ l : Fin N, (p l - m l) = 1 - η := by
    rw [Finset.sum_sub_distrib, hp_sum]
  have hq_rem_sum : ∑ l : Fin N, (q l - m l) = 1 - η := by
    rw [Finset.sum_sub_distrib, hq_sum]
  have hsum_p_le : ∑ l : Fin N, (p l - m l) * ⟪u, V l⟫ ≤ (1 - η) * ⟪u, V l₁⟫ := by
    calc
      ∑ l : Fin N, (p l - m l) * ⟪u, V l⟫
          ≤ ∑ l : Fin N, (p l - m l) * ⟪u, V l₁⟫ :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (h_hi l)
              (sub_nonneg.mpr (min_le_left _ _))
      _ = (∑ l : Fin N, (p l - m l)) * ⟪u, V l₁⟫ := by rw [← Finset.sum_mul]
      _ = (1 - η) * ⟪u, V l₁⟫ := by rw [hp_rem_sum]
  have hsum_q_ge : (1 - η) * ⟪u, V l₂⟫ ≤ ∑ l : Fin N, (q l - m l) * ⟪u, V l⟫ := by
    calc
      (1 - η) * ⟪u, V l₂⟫
          = (∑ l : Fin N, (q l - m l)) * ⟪u, V l₂⟫ := by rw [hq_rem_sum]
      _ = ∑ l : Fin N, (q l - m l) * ⟪u, V l₂⟫ := by rw [Finset.sum_mul]
      _ ≤ ∑ l : Fin N, (q l - m l) * ⟪u, V l⟫ :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (h_lo l)
              (sub_nonneg.mpr (min_le_right _ _))
  have hgap : ⟪u, V l₁⟫ - ⟪u, V l₂⟫ ≤ ‖u‖ ^ 2 := by
    rw [← inner_sub_right]
    have hcs := real_inner_le_norm u (V l₁ - V l₂)
    have hnorm : ‖V l₁ - V l₂‖ ≤ ‖u‖ := hmax l₁ l₂
    nlinarith [norm_nonneg u]
  have hinner :
      ⟪u, (∑ l : Fin N, (p l - m l) • V l) - (∑ l : Fin N, (q l - m l) • V l) - u⟫ ≤
        -μ * ‖u‖ ^ 2 := by
    rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, inner_sum, inner_sum]
    simp_rw [inner_smul_right]
    have h1 : ∑ l : Fin N, (p l - m l) * ⟪u, V l⟫ - ∑ l : Fin N, (q l - m l) * ⟪u, V l⟫ ≤
        (1 - η) * ‖u‖ ^ 2 := by
      have hsub : ∑ l : Fin N, (p l - m l) * ⟪u, V l⟫ - ∑ l : Fin N, (q l - m l) * ⟪u, V l⟫ ≤
          (1 - η) * (⟪u, V l₁⟫ - ⟪u, V l₂⟫) := by linarith
      exact hsub.trans (mul_le_mul_of_nonneg_left hgap h1η_nn)
    have h2 : -η * ‖u‖ ^ 2 ≤ -μ * ‖u‖ ^ 2 := by
      have : μ ≤ η := hμ
      nlinarith [sq_nonneg ‖u‖]
    linarith
  rw [hdiff_rhs, inner_smul_right]
  calc
    κ * ⟪u, (∑ l : Fin N, (p l - m l) • V l) - (∑ l : Fin N, (q l - m l) • V l) - u⟫
        ≤ κ * (-μ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hinner hκ
    _ = -κ * μ * ‖V i - V j‖ ^ 2 := by ring

private lemma continuousMT_diam_vel_le_of_Icc {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hκ : 0 ≤ κ) {μ : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Set.Ici 0)) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (hμ_le : ∀ τ ∈ Set.Icc s T, ∀ i j : Fin N,
      μ τ ≤ ∑ l : Fin N, min (commWeight a (X τ) i l) (commWeight a (X τ) j l)) :
    diamEnsemble (V T) ≤ diamEnsemble (V s) * Real.exp (-κ * ∫ τ in s..T, μ τ) := by
  have hint_sT : ∀ u ∈ Set.Icc s T, IntervalIntegrable μ volume s u := fun u hu ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hu.1]
    exact hμ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  have hsq_bound : ∀ δ > 0, diamEnsemble (V T) ^ 2 ≤
      diamEnsemble (V s) ^ 2 * Real.exp (-2 * κ * (∫ τ in s..T, μ τ) + δ * (T - s)) := by
    intro δ hδ
    let F : ℝ × (Fin N × Fin N) → ℝ := fun q ↦
      ‖V q.1 q.2.1 - V q.1 q.2.2‖ ^ 2 *
        Real.exp (2 * κ * (∫ r in s..q.1, μ r) - δ * (q.1 - s))
    have hVcont : ∀ i : Fin N, ContinuousOn (fun t ↦ V t i) (Set.Icc s T) := fun i ↦
      (continuousMT_vel_coord_continuousOn hsol i).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
    have hprim_cont : ContinuousOn (fun τ ↦ ∫ r in s..τ, μ r) (Set.Icc s T) := by
      have h_int : IntegrableOn μ (Set.uIcc s T) := by
        rw [Set.uIcc_of_le hsT]
        exact (hμ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))).integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) h_int
      rwa [Set.uIcc_of_le hsT] at hc
    have hFcont : ContinuousOn F (Set.Icc s T ×ˢ (Set.univ : Set (Fin N × Fin N))) := by
      intro q hq
      have hq1 : q.1 ∈ Set.Icc s T := hq.1
      have hnorm_cont : ContinuousWithinAt
          (fun w : ℝ × (Fin N × Fin N) ↦ ‖V w.1 q.2.1 - V w.1 q.2.2‖ ^ 2)
          (Set.Icc s T ×ˢ Set.univ) q := by
        have hsub : ContinuousWithinAt (fun t ↦ ‖V t q.2.1 - V t q.2.2‖ ^ 2)
            (Set.Icc s T) q.1 :=
          (((hVcont q.2.1 q.1 hq1).sub (hVcont q.2.2 q.1 hq1)).norm).pow 2
        exact hsub.comp continuousWithinAt_fst fun w hw ↦ hw.1
      have hexp_arg_cont : ContinuousWithinAt
          (fun w : ℝ × (Fin N × Fin N) ↦ 2 * κ * (∫ r in s..w.1, μ r) - δ * (w.1 - s))
          (Set.Icc s T ×ˢ Set.univ) q := by
        have h1 : ContinuousWithinAt (fun t ↦ 2 * κ * (∫ r in s..t, μ r) - δ * (t - s))
            (Set.Icc s T) q.1 :=
          (continuousWithinAt_const.mul (hprim_cont q.1 hq1)).sub
            (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
        exact h1.comp continuousWithinAt_fst fun w hw ↦ hw.1
      have hexp_cont := Real.continuous_exp.continuousAt.comp_continuousWithinAt hexp_arg_cont
      have hev : ∀ᶠ w : ℝ × (Fin N × Fin N) in 𝓝[Set.Icc s T ×ˢ Set.univ] q,
          F w = ‖V w.1 q.2.1 - V w.1 q.2.2‖ ^ 2 *
            Real.exp (2 * κ * (∫ r in s..w.1, μ r) - δ * (w.1 - s)) := by
        have hopen : Set.univ ×ˢ ({q.2} : Set (Fin N × Fin N)) ∈
            𝓝[Set.Icc s T ×ˢ Set.univ] q :=
          nhdsWithin_le_nhds
            (IsOpen.mem_nhds (isOpen_univ.prod (isOpen_discrete _)) ⟨Set.mem_univ _, rfl⟩)
        filter_upwards [hopen] with w hw
        have hw2 : w.2 = q.2 := hw.2
        simp [F, hw2]
      exact (hnorm_cont.mul hexp_cont).congr_of_eventuallyEq hev rfl
    have hcomp : IsCompact (Set.Icc s T ×ˢ (Set.univ : Set (Fin N × Fin N))) :=
      isCompact_Icc.prod isCompact_univ
    have hne : (Set.Icc s T ×ˢ (Set.univ : Set (Fin N × Fin N))).Nonempty :=
      ⟨(s, (0, 0)), ⟨le_rfl, hsT⟩, mem_univ _⟩
    obtain ⟨⟨t₀, p₀⟩, ht₀_mem, hmax⟩ := hcomp.exists_isMaxOn hne hFcont
    have hmax_val : F (t₀, p₀) ≤ diamEnsemble (V s) ^ 2 := by
      rcases ht₀_mem.1.1.eq_or_lt with ht₀_eq | ht₀_lt
      · have h0 := norm_sub_le_diamEnsemble (V s) p₀.1 p₀.2
        have h0sq : ‖V s p₀.1 - V s p₀.2‖ ^ 2 ≤ diamEnsemble (V s) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h0 2
        have hts : t₀ = s := ht₀_eq.symm
        subst hts
        simpa [F] using h0sq
      · have ht₀_pos : 0 < t₀ := hs.trans_lt ht₀_lt
        have hslice_max : IsMaxOn (fun t ↦ F (t, p₀)) (Set.Icc s T) t₀ := fun t ht ↦
          hmax ⟨ht, mem_univ p₀⟩
        have hVi : HasDerivAt (fun τ ↦ V τ p₀.1) (mtVelRHS a κ (X t₀) (V t₀) p₀.1) t₀ := by
          have h1 := (isContinuousMTSol_iff_forall.mp hsol t₀ ht₀_pos.le p₀.1).2
          simpa only [← mtVelRHS_apply] using h1.hasDerivAt (Ici_mem_nhds ht₀_pos)
        have hVj : HasDerivAt (fun τ ↦ V τ p₀.2) (mtVelRHS a κ (X t₀) (V t₀) p₀.2) t₀ := by
          have h2 := (isContinuousMTSol_iff_forall.mp hsol t₀ ht₀_pos.le p₀.2).2
          simpa only [← mtVelRHS_apply] using h2.hasDerivAt (Ici_mem_nhds ht₀_pos)
        have hnorm_deriv : HasDerivAt (fun τ ↦ ‖V τ p₀.1 - V τ p₀.2‖ ^ 2)
            (2 * ⟪V t₀ p₀.1 - V t₀ p₀.2,
              mtVelRHS a κ (X t₀) (V t₀) p₀.1 - mtVelRHS a κ (X t₀) (V t₀) p₀.2⟫) t₀ :=
          (hVi.sub hVj).norm_sq
        have hμ_at : ContinuousAt μ t₀ :=
          (hμ_cont t₀ ht₀_pos.le).continuousAt (Ici_mem_nhds ht₀_pos)
        have hμ_meas : StronglyMeasurableAtFilter μ (𝓝 t₀) volume :=
          (hμ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t₀ ht₀_pos
        have hprim_deriv : HasDerivAt (fun τ ↦ ∫ r in s..τ, μ r) (μ t₀) t₀ :=
          intervalIntegral.integral_hasDerivAt_right (hint_sT t₀ ht₀_mem.1) hμ_meas hμ_at
        have hexp_arg_deriv :
            HasDerivAt (fun τ ↦ 2 * κ * (∫ r in s..τ, μ r) - δ * (τ - s))
              (2 * κ * μ t₀ - δ) t₀ :=
          ((hprim_deriv.const_mul (2 * κ)).sub
            (((hasDerivAt_id' t₀).sub_const s).const_mul δ)).congr_deriv (by ring)
        have hexp_deriv :
            HasDerivAt (fun τ ↦ Real.exp (2 * κ * (∫ r in s..τ, μ r) - δ * (τ - s)))
              ((2 * κ * μ t₀ - δ) *
                Real.exp (2 * κ * (∫ r in s..t₀, μ r) - δ * (t₀ - s))) t₀ :=
          (hexp_arg_deriv.exp).congr_deriv (by ring)
        have hprod_deriv : HasDerivAt (fun τ ↦ F (τ, p₀))
            ((2 * ⟪V t₀ p₀.1 - V t₀ p₀.2,
                mtVelRHS a κ (X t₀) (V t₀) p₀.1 - mtVelRHS a κ (X t₀) (V t₀) p₀.2⟫ +
              (2 * κ * μ t₀ - δ) * ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2) *
              Real.exp (2 * κ * (∫ r in s..t₀, μ r) - δ * (t₀ - s))) t₀ :=
          (hnorm_deriv.mul hexp_deriv).congr_deriv (by ring)
        have hderiv_nonneg := deriv_nonneg_of_isMaxOn_Icc_of_lt hprod_deriv hslice_max
          ht₀_lt ht₀_mem.1.2
        have hpair_max : ∀ k l : Fin N, ‖V t₀ k - V t₀ l‖ ≤ ‖V t₀ p₀.1 - V t₀ p₀.2‖ := fun k l ↦ by
          have hkl : F (t₀, (k, l)) ≤ F (t₀, p₀) := hmax ⟨ht₀_mem.1, mem_univ (k, l)⟩
          dsimp [F] at hkl
          have hsqkl : ‖V t₀ k - V t₀ l‖ ^ 2 ≤ ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 :=
            (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp hkl
          exact le_of_sq_le_sq hsqkl (norm_nonneg _)
        have hinner := pair_inner_mtVelRHS_sub_le ha hκ (X t₀) (V t₀) hpair_max
          (hμ_le t₀ ht₀_mem.1 p₀.1 p₀.2)
        have hnorm_zero : ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 = 0 := by
          have hbrack :
              2 * ⟪V t₀ p₀.1 - V t₀ p₀.2,
                  mtVelRHS a κ (X t₀) (V t₀) p₀.1 - mtVelRHS a κ (X t₀) (V t₀) p₀.2⟫ +
                (2 * κ * μ t₀ - δ) * ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 ≤
                  -δ * ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 := by
            linarith
          have hmul_le :
              0 ≤ -δ * ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 *
                Real.exp (2 * κ * (∫ r in s..t₀, μ r) - δ * (t₀ - s)) :=
            hderiv_nonneg.trans (mul_le_mul_of_nonneg_right hbrack (Real.exp_pos _).le)
          have hnonneg :
              0 ≤ δ * ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 *
                Real.exp (2 * κ * (∫ r in s..t₀, μ r) - δ * (t₀ - s)) := by positivity
          have heq0 :
              δ * ‖V t₀ p₀.1 - V t₀ p₀.2‖ ^ 2 *
                Real.exp (2 * κ * (∫ r in s..t₀, μ r) - δ * (t₀ - s)) = 0 :=
            le_antisymm (by linarith) hnonneg
          rcases mul_eq_zero.mp heq0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with hδ0 | hnorm0
            · exact absurd hδ0 hδ.ne'
            · exact hnorm0
          · exact absurd h2 (Real.exp_pos _).ne'
        have hF0 : F (t₀, p₀) = 0 := by simp [F, hnorm_zero]
        rw [hF0]
        exact sq_nonneg _
    obtain ⟨i_m, j_m, hij⟩ := exists_norm_sub_eq_diamEnsemble (V T)
    have hF_T : F (T, (i_m, j_m)) ≤ F (t₀, p₀) := hmax ⟨⟨hsT, le_rfl⟩, mem_univ _⟩
    have hF_le := hF_T.trans hmax_val
    have hmul := mul_le_mul_of_nonneg_right hF_le
      (Real.exp_pos (-2 * κ * (∫ r in s..T, μ r) + δ * (T - s))).le
    have hid : F (T, (i_m, j_m)) * Real.exp (-2 * κ * (∫ r in s..T, μ r) + δ * (T - s)) =
        diamEnsemble (V T) ^ 2 := by
      simp only [F, hij, mul_assoc, ← Real.exp_add]
      rw [show (2 * (κ * ∫ r in s..T, μ r) - δ * (T - s) +
          (-2 * (κ * ∫ r in s..T, μ r) + δ * (T - s))) = 0 by ring, Real.exp_zero, mul_one]
    rwa [hid] at hmul
  have htend : Tendsto
      (fun δ : ℝ ↦ diamEnsemble (V s) ^ 2 * Real.exp (-2 * κ * (∫ τ in s..T, μ τ) + δ * (T - s)))
      (𝓝[>] 0) (𝓝 (diamEnsemble (V s) ^ 2 * Real.exp (-2 * κ * (∫ τ in s..T, μ τ)))) := by
    have h0 : Continuous fun δ : ℝ ↦
        diamEnsemble (V s) ^ 2 * Real.exp (-2 * κ * (∫ τ in s..T, μ τ) + δ * (T - s)) :=
      continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.add (continuous_id.mul continuous_const)))
    have h1 := (h0.continuousAt (x := (0 : ℝ))).tendsto
    simpa only [zero_mul, add_zero] using h1.mono_left nhdsWithin_le_nhds
  have hsq : diamEnsemble (V T) ^ 2 ≤
      diamEnsemble (V s) ^ 2 * Real.exp (-2 * κ * (∫ τ in s..T, μ τ)) :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hsq_bound δ hδ)
  have hsq_eq : diamEnsemble (V s) ^ 2 * Real.exp (-2 * κ * (∫ τ in s..T, μ τ)) =
      (diamEnsemble (V s) * Real.exp (-κ * ∫ τ in s..T, μ τ)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hsq_eq] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (diamEnsemble_nonneg _) (Real.exp_pos _).le)

/-- Antitonicity of the velocity diameter `t ↦ 𝒟(V(t))` on `[0, ∞)` whenever `a > 0` and
`0 ≤ κ`. -/
theorem continuousMT_diam_vel_antitone {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hκ : 0 ≤ κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    AntitoneOn (fun t ↦ diamEnsemble (V t)) (Set.Ici 0) := by
  intro s hs t ht hst
  have h := continuousMT_diam_vel_le_of_Icc hsol ha hκ (μ := fun _ ↦ 0)
    continuousOn_const hs hst fun τ _ i j ↦
      Finset.sum_nonneg fun l _ ↦ le_min
        (commWeight_nonneg (fun r hr ↦ (ha r hr).le) (X τ) i l)
        (commWeight_nonneg (fun r hr ↦ (ha r hr).le) (X τ) j l)
  simpa using h

/-- Unconditional exponential decay of velocity diameter under `IsMTKernel a c₁ c₂ Lₐ`:
`𝒟(V(t)) ≤ 𝒟(V(s)) * exp (-κ * (c₁ / c₂) * (t - s))` for all `0 ≤ s ≤ t`. -/
theorem continuousMT_diam_vel_le_of_isMTKernel {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    diamEnsemble (V t) ≤ diamEnsemble (V s) * Real.exp (-(κ * (c₁ / c₂) * (t - s))) := by
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
  have hbound := continuousMT_diam_vel_le_of_Icc hsol ha_pos hκ
    (μ := fun _ ↦ c₁ / c₂) continuousOn_const hs hst fun τ _ i j ↦ by
      have hmin : ∀ l : Fin N, c₁ / ((N : ℝ) * c₂) ≤ min (commWeight a (X τ) i l)
          (commWeight a (X τ) j l) := fun l ↦
        le_min (commWeight_bounds ha (X τ) i l).1 (commWeight_bounds ha (X τ) j l).1
      calc
        c₁ / c₂ = (N : ℝ) * (c₁ / ((N : ℝ) * c₂)) := by
          have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
          field_simp [hN, ha.c₂_pos.ne']
        _ = ∑ _l : Fin N, (c₁ / ((N : ℝ) * c₂)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ l : Fin N, min (commWeight a (X τ) i l) (commWeight a (X τ) j l) :=
              Finset.sum_le_sum fun l _ ↦ hmin l
  simpa only [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_comm (t - s),
    mul_assoc] using hbound

/-- Lower bound on the pairwise weight overlap `∑ l, min (φ_{il}(X)) (φ_{jl}(X)) ≥ a(𝒟(X))`
under `[MT14]` hypotheses (`0 < a ≤ 1`, antitone on `[0, ∞)`). -/
theorem sum_min_commWeight_ge_of_mt14 {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) (X : ParticleEnsemble N d) (i j : Fin N) :
    a (diamEnsemble X) ≤ ∑ l : Fin N, min (commWeight a X i l) (commWeight a X j l) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcell : ∀ k l : Fin N, a (diamEnsemble X) / (N : ℝ) ≤ commWeight a X k l := by
    intro k l
    rw [commWeight_def]
    have hnum : a (diamEnsemble X) ≤ a ‖X k - X l‖ :=
      ha_anti (norm_nonneg _) (diamEnsemble_nonneg X) (norm_sub_le_diamEnsemble X k l)
    have hden : ∑ m : Fin N, a ‖X k - X m‖ ≤ N := by
      calc
        ∑ m : Fin N, a ‖X k - X m‖ ≤ ∑ _m : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ ha_le _ (norm_nonneg _)
        _ = N := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
    have hden_pos : 0 < ∑ m : Fin N, a ‖X k - X m‖ :=
      Finset.sum_pos (fun m _ ↦ ha_pos _ (norm_nonneg _)) Finset.univ_nonempty
    exact div_le_div₀ (ha_pos _ (norm_nonneg _)).le hnum hden_pos hden
  calc
    a (diamEnsemble X) = ∑ _l : Fin N, a (diamEnsemble X) / (N : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN.ne']
    _ ≤ ∑ l : Fin N, min (commWeight a X i l) (commWeight a X j l) :=
      Finset.sum_le_sum fun l _ ↦ le_min (hcell i l) (hcell j l)

/-- Integral exponential decay of velocity diameter under `[MT14]` hypotheses
(`0 < a ≤ 1`, antitone and continuous on `[0, ∞)`):
`𝒟(V(t)) ≤ 𝒟(V(s)) * exp (-κ * ∫_{s}^{t} a(𝒟(X(τ))) dτ)` for `0 ≤ s ≤ t`. -/
theorem continuousMT_diam_vel_le_integral {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) (ha_cont : ContinuousOn a (Set.Ici 0))
    (hκ : 0 ≤ κ) {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    diamEnsemble (V t) ≤
      diamEnsemble (V s) * Real.exp (-κ * ∫ τ in s..t, a (diamEnsemble (X τ))) := by
  have hμ_cont : ContinuousOn (fun τ ↦ a (diamEnsemble (X τ))) (Set.Ici 0) :=
    ha_cont.comp (continuousMT_diam_pos_continuousOn hsol) fun τ _ ↦ diamEnsemble_nonneg (X τ)
  exact continuousMT_diam_vel_le_of_Icc hsol ha_pos hκ hμ_cont hs hst
    fun τ _ i j ↦ sum_min_commWeight_ge_of_mt14 ha_pos ha_le ha_anti (X τ) i j

/-- Pointwise derivative form of the second SDDI inequality under `[MT14]`
hypotheses (`0 < a ≤ 1`, antitone and continuous on `[0, ∞)`): whenever `t ↦ 𝒟(V(t))` is
differentiable within `[0, ∞)` at `t > 0` with derivative `D'`,
`D' ≤ -κ * a (𝒟(X(t))) * 𝒟(V(t))`. -/
theorem continuousMT_sddi_vel_mt14 {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) (ha_cont : ContinuousOn a (Set.Ici 0))
    (hκ : 0 ≤ κ) {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {t D' : ℝ} (ht : 0 < t)
    (hderiv : HasDerivWithinAt (fun τ ↦ diamEnsemble (V τ)) D' (Set.Ici 0) t) :
    D' ≤ -κ * a (diamEnsemble (X t)) * diamEnsemble (V t) := by
  have ht_deriv : HasDerivAt (fun τ ↦ diamEnsemble (V τ)) D' t :=
    hderiv.hasDerivAt (Ici_mem_nhds ht)
  let α : ℝ → ℝ := fun τ ↦ a (diamEnsemble (X τ))
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    ha_cont.comp (continuousMT_diam_pos_continuousOn hsol) fun τ _ ↦ diamEnsemble_nonneg (X τ)
  have hα_at : ContinuousAt α t := (hα_cont t ht.le).continuousAt (Ici_mem_nhds ht)
  have hα_meas : StronglyMeasurableAtFilter α (𝓝 t) volume :=
    (hα_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hprim : HasDerivAt (fun τ ↦ ∫ r in t..τ, α r) (α t) t :=
    intervalIntegral.integral_hasDerivAt_right (by simp) hα_meas hα_at
  have hrhs_deriv :
      HasDerivAt (fun τ ↦ diamEnsemble (V t) * Real.exp (-κ * ∫ r in t..τ, α r))
        (-κ * α t * diamEnsemble (V t)) t := by
    have h1 := ((hprim.const_mul (-κ)).exp).const_mul (diamEnsemble (V t))
    refine h1.congr_deriv ?_
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero]
    ring
  have hle_right : ∀ᶠ τ in 𝓝[>] t,
      (diamEnsemble (V τ) - diamEnsemble (V t)) / (τ - t) ≤
        (diamEnsemble (V t) * Real.exp (-κ * ∫ r in t..τ, α r) - diamEnsemble (V t)) /
          (τ - t) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : t < τ)
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hτ).le
    linarith [continuousMT_diam_vel_le_integral ha_pos ha_le ha_anti ha_cont hκ hsol ht.le hτ.le]
  have h_lhs : Tendsto (fun τ ↦ (diamEnsemble (V τ) - diamEnsemble (V t)) / (τ - t))
      (𝓝[>] t) (𝓝 D') := by
    have h1 : Tendsto (fun τ ↦ slope (fun r ↦ diamEnsemble (V r)) t τ) (𝓝[>] t) (𝓝 D') :=
      (hasDerivAt_iff_tendsto_slope.mp ht_deriv).mono_left
        (nhdsWithin_mono (s := Set.Ioi t) t fun _ h ↦ h.ne')
    simpa only [slope_def_field] using h1
  have h_rhs :
      Tendsto (fun τ ↦ (diamEnsemble (V t) * Real.exp (-κ * ∫ r in t..τ, α r) -
          diamEnsemble (V t)) / (τ - t))
        (𝓝[>] t) (𝓝 (-κ * α t * diamEnsemble (V t))) := by
    have h1 : Tendsto
        (fun τ ↦ slope (fun r ↦ diamEnsemble (V t) * Real.exp (-κ * ∫ u in t..r, α u)) t τ)
        (𝓝[>] t) (𝓝 (-κ * α t * diamEnsemble (V t))) :=
      (hasDerivAt_iff_tendsto_slope.mp hrhs_deriv).mono_left
        (nhdsWithin_mono (s := Set.Ioi t) t fun _ h ↦ h.ne')
    simpa only [slope_def_field, intervalIntegral.integral_same, mul_zero, Real.exp_zero,
      mul_one] using h1
  exact le_of_tendsto_of_tendsto h_lhs h_rhs hle_right

/-- Upper Lyapunov functional `ℋ⁺(X, V) = 𝒟(V) + κ ∫_0^{𝒟(X)} a(η) dη` from
`\label{eq: lyapunov_H_MT}`. -/
noncomputable def mtLyapunovPlus {N d : ℕ} [NeZero N] (a : ℝ → ℝ) (κ : ℝ)
    (X V : ParticleEnsemble N d) : ℝ :=
  diamEnsemble V + κ * ∫ η in (0 : ℝ)..diamEnsemble X, a η

lemma mtLyapunovPlus_def {N d : ℕ} [NeZero N] (a : ℝ → ℝ) (κ : ℝ)
    (X V : ParticleEnsemble N d) :
    mtLyapunovPlus a κ X V =
      diamEnsemble V + κ * ∫ η in (0 : ℝ)..diamEnsemble X, a η := rfl

/-- Lower Lyapunov functional `ℋ⁻(X, V) = 𝒟(V) - κ ∫_0^{𝒟(X)} a(η) dη` from
`\label{eq: lyapunov_H_MT}`. -/
noncomputable def mtLyapunovMinus {N d : ℕ} [NeZero N] (a : ℝ → ℝ) (κ : ℝ)
    (X V : ParticleEnsemble N d) : ℝ :=
  diamEnsemble V - κ * ∫ η in (0 : ℝ)..diamEnsemble X, a η

lemma mtLyapunovMinus_def {N d : ℕ} [NeZero N] (a : ℝ → ℝ) (κ : ℝ)
    (X V : ParticleEnsemble N d) :
    mtLyapunovMinus a κ X V =
      diamEnsemble V - κ * ∫ η in (0 : ℝ)..diamEnsemble X, a η := rfl

private lemma exp_neg_le_one_sub_add_half_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + t) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id' t).neg.exp).congr_deriv (by dsimp; ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hf_mono : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (hf_deriv t).differentiableAt)
    fun t ↦ by
      rw [(hf_deriv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f y := hf_mono hy
  dsimp [f] at h0
  norm_num at h0
  linarith

private lemma intervalIntegral_split_finset {f : ℝ → ℝ} {p : ℕ → ℝ} {K : ℕ}
    (hf : ∀ k < K, IntervalIntegrable f volume (p k) (p (k + 1))) :
    IntervalIntegrable f volume (p 0) (p K) ∧
      ∫ η in p 0..p K, f η = ∑ k ∈ Finset.range K, ∫ η in p k..p (k + 1), f η := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hf' : ∀ j < k, IntervalIntegrable f volume (p j) (p (j + 1)) := fun j hj ↦
      hf j (Nat.lt_succ_of_lt hj)
    obtain ⟨hleft, hsum⟩ := ih hf'
    have hlast := hf k (Nat.lt_succ_self k)
    refine ⟨hleft.trans hlast, ?_⟩
    rw [Finset.sum_range_succ, ← hsum]
    exact (intervalIntegral.integral_add_adjacent_intervals hleft hlast).symm

/-- Sharp Lyapunov variation bound from a continuous pairwise weight lower bound `c * a(𝒟(X(τ)))`:
`𝒟(V(t)) + c * κ * |∫_{𝒟(X(s))}^{𝒟(X(t))} a(η) dη| ≤ 𝒟(V(s))`. -/
theorem lyapunov_variation_bound_of_lower {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ c : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hμ_cont : ContinuousOn (fun τ ↦ c * a (diamEnsemble (X τ))) (Set.Ici 0))
    (hμ_le : ∀ τ ∈ Set.Icc s t, ∀ i j : Fin N,
      c * a (diamEnsemble (X τ)) ≤ ∑ l : Fin N, min (commWeight a (X τ) i l)
        (commWeight a (X τ) j l)) :
    diamEnsemble (V t) + c * κ * |∫ η in diamEnsemble (X s)..diamEnsemble (X t), a η| ≤
      diamEnsemble (V s) := by
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp
  let x : ℝ → ℝ := fun τ ↦ diamEnsemble (X τ)
  let v : ℝ → ℝ := fun τ ↦ diamEnsemble (V τ)
  have hv_anti : AntitoneOn v (Set.Ici 0) := continuousMT_diam_vel_antitone ha_pos hκ hsol
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using hv_anti hs (hs.trans hst) hst
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · simpa using hv_anti hs (hs.trans hst) hst
  have hx_lip : ∀ u₁ u₂ : ℝ, s ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ t → |x u₂ - x u₁| ≤ (u₂ - u₁) * v u₁ := by
    intro u₁ u₂ hu₁ hu₁₂ _
    have hint := continuousMT_diam_pos_lip_integral hsol (hs.trans hu₁) hu₁₂
    have hv_int : IntervalIntegrable v volume u₁ u₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hu₁₂]
      exact (continuousMT_diam_vel_continuousOn hsol).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hs.trans hu₁)))
    have hconst : IntervalIntegrable (fun _ ↦ v u₁) volume u₁ u₂ := intervalIntegrable_const
    have hmono : ∫ τ in u₁..u₂, v τ ≤ ∫ _τ in u₁..u₂, v u₁ :=
      intervalIntegral.integral_mono_on hu₁₂ hv_int hconst fun τ hτ ↦
        hv_anti (hs.trans hu₁) (hs.trans (hu₁.trans hτ.1)) hτ.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hint.trans hmono
  set R_x : ℝ := x s + (t - s) * v s
  have hx_mem : ∀ τ ∈ Set.Icc s t, x τ ∈ Set.Icc 0 R_x := fun τ hτ ↦ by
    refine ⟨diamEnsemble_nonneg (X τ), ?_⟩
    have hl := hx_lip s τ le_rfl hτ.1 hτ.2
    have hmul : (τ - s) * v s ≤ (t - s) * v s :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.2]) (diamEnsemble_nonneg _)
    linarith [(abs_le.mp hl).2]
  have ha_uc : UniformContinuousOn a (Set.Icc 0 R_x) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (ha_cont.mono Icc_subset_Ici_self)
  have hca_le1 : ∀ τ ∈ Set.Icc s t, c * a (x τ) ≤ 1 := fun τ hτ ↦ by
    have hsum := hμ_le τ hτ (0 : Fin N) 0
    have hle1 : ∑ l : Fin N, min (commWeight a (X τ) 0 l) (commWeight a (X τ) 0 l) ≤ 1 := by
      calc
        ∑ l : Fin N, min (commWeight a (X τ) 0 l) (commWeight a (X τ) 0 l)
            ≤ ∑ l : Fin N, commWeight a (X τ) 0 l := Finset.sum_le_sum fun l _ ↦ min_le_left _ _
        _ = 1 := sum_commWeight_eq_one ha_pos (X τ) 0
    exact hsum.trans hle1
  have h_eps : ∀ ε > 0, v t + c * κ * |∫ η in x s..x t, a η| - v s ≤ ε := by
    intro ε hε
    set C_err : ℝ := (t - s) * (2 * c * κ * v s + κ * v s / 2 + 1) + 1
    have hC_pos : 0 < C_err := by
      have : 0 ≤ v s := diamEnsemble_nonneg _
      have : 0 < t - s := sub_pos.mpr hst_lt
      dsimp [C_err]
      positivity
    set ε₁ : ℝ := ε / C_err
    have hε₁_pos : 0 < ε₁ := div_pos hε hC_pos
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp ha_uc ε₁ hε₁_pos
    obtain ⟨K, hK_gt⟩ := exists_nat_gt
      (max ((t - s) * (v s + 1) / δ₁) (max (κ * (t - s) / ε₁) 1))
    have hK_pos : (0 : ℝ) < K := (lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans
      (le_max_right _ _))).trans hK_gt
    set h : ℝ := (t - s) / K
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hst_lt) hK_pos
    have h_step_x : h * v s < δ₁ := by
      have hK1 : (t - s) * (v s + 1) / δ₁ < K := (le_max_left _ _).trans_lt hK_gt
      rw [div_lt_iff₀ hδ₁_pos] at hK1
      have hvs_nn : 0 ≤ v s := diamEnsemble_nonneg _
      have hlt : (t - s) * v s < K * δ₁ := by nlinarith [sub_pos.mpr hst_lt]
      dsimp [h]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK_pos]
      linarith
    have h_κh : κ * h < ε₁ := by
      have hK2 : κ * (t - s) / ε₁ < K :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK_gt
      rw [div_lt_iff₀ hε₁_pos] at hK2
      dsimp [h]
      rw [mul_div_assoc', div_lt_iff₀ hK_pos]
      linarith
    let p : ℕ → ℝ := fun k ↦ s + (k : ℝ) * h
    have hp0 : p 0 = s := by simp [p]
    have hpK : p K = t := by
      dsimp [p, h]
      rw [mul_div_cancel₀ _ hK_pos.ne']
      ring
    have hp_mem : ∀ k ≤ K, p k ∈ Set.Icc s t := fun k hk ↦ by
      refine ⟨by dsimp [p]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le], ?_⟩
      dsimp [p]
      have hle : (k : ℝ) * h ≤ (K : ℝ) * h :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
      have hKh : (K : ℝ) * h = t - s := mul_div_cancel₀ _ hK_pos.ne'
      linarith
    have hint_step : ∀ k < K, IntervalIntegrable a volume (x (p k)) (x (p (k + 1))) := by
      intro k hk
      refine ContinuousOn.intervalIntegrable (ha_cont.mono ?_)
      exact uIcc_subset_Ici_of_nonneg (diamEnsemble_nonneg _) (diamEnsemble_nonneg _)
    have h_one_step : ∀ k < K,
        v (p (k + 1)) - v (p k) + c * κ * |∫ η in x (p k)..x (p (k + 1)), a η| ≤
          h * (2 * c * κ * v s + κ * v s / 2) * ε₁ := by
      intro k hk
      have hpk_mem := hp_mem k hk.le
      have hpk1_mem := hp_mem (k + 1) hk
      have hpk_le : p k ≤ p (k + 1) := by dsimp [p]; push_cast; linarith [hh_pos.le]
      have hpk1_sub : p (k + 1) - p k = h := by dsimp [p]; push_cast; ring
      let y_k : ℝ := κ * ∫ τ in p k..p (k + 1), c * a (x τ)
      have hμ_int : IntervalIntegrable (fun τ ↦ c * a (x τ)) volume (p k) (p (k + 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hpk_le]
        exact hμ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hs.trans hpk_mem.1)))
      have hyk_nonneg : 0 ≤ y_k := by
        refine mul_nonneg hκ (intervalIntegral.integral_nonneg hpk_le fun τ _ ↦ ?_)
        exact mul_nonneg hc (ha_pos _ (diamEnsemble_nonneg _)).le
      have hyk_le : y_k ≤ κ * h := by
        have hconst : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume (p k) (p (k + 1)) :=
          intervalIntegrable_const
        have hm : ∫ τ in p k..p (k + 1), c * a (x τ) ≤ ∫ _τ in p k..p (k + 1), (1 : ℝ) :=
          intervalIntegral.integral_mono_on hpk_le hμ_int hconst fun τ hτ ↦
            hca_le1 τ ⟨hpk_mem.1.trans hτ.1, hτ.2.trans hpk1_mem.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hpk1_sub] at hm
        exact mul_le_mul_of_nonneg_left hm hκ
      have ha_near_t : ∀ τ ∈ Set.Icc (p k) (p (k + 1)), a (x (p k)) - ε₁ ≤ a (x τ) := by
        intro τ hτ
        have hτ_mem : τ ∈ Set.Icc s t := ⟨hpk_mem.1.trans hτ.1, hτ.2.trans hpk1_mem.2⟩
        have hdx : dist (x τ) (x (p k)) < δ₁ := by
          rw [Real.dist_eq]
          have hlip1 := hx_lip (p k) τ hpk_mem.1 hτ.1 hτ_mem.2
          have hvs1 : v (p k) ≤ v s := hv_anti hs (hs.trans hpk_mem.1) hpk_mem.1
          have hτ_le : τ - p k ≤ h := by linarith [hτ.2, hpk1_sub]
          calc
            |x τ - x (p k)| ≤ (τ - p k) * v (p k) := hlip1
            _ ≤ h * v s := mul_le_mul hτ_le hvs1 (diamEnsemble_nonneg _) hh_pos.le
            _ < δ₁ := h_step_x
        have hda := hδ₁ (x τ) (hx_mem τ hτ_mem) (x (p k)) (hx_mem (p k) hpk_mem) hdx
        rw [Real.dist_eq] at hda
        linarith [(abs_lt.mp hda).1]
      have hyk_lo : c * κ * h * (a (x (p k)) - ε₁) ≤ y_k := by
        have hconst : IntervalIntegrable (fun _ ↦ c * (a (x (p k)) - ε₁))
            volume (p k) (p (k + 1)) := intervalIntegrable_const
        have hm : ∫ _τ in p k..p (k + 1), c * (a (x (p k)) - ε₁) ≤
            ∫ τ in p k..p (k + 1), c * a (x τ) :=
          intervalIntegral.integral_mono_on hpk_le hconst hμ_int fun τ hτ ↦
            mul_le_mul_of_nonneg_left (ha_near_t τ hτ) hc
        rw [intervalIntegral.integral_const, smul_eq_mul, hpk1_sub] at hm
        have hmul := mul_le_mul_of_nonneg_left hm hκ
        linarith
      have hv_step := continuousMT_diam_vel_le_of_Icc hsol ha_pos hκ hμ_cont
        (hs.trans hpk_mem.1) hpk_le fun τ hτ i j ↦
          hμ_le τ ⟨hpk_mem.1.trans hτ.1, hτ.2.trans hpk1_mem.2⟩ i j
      have hv_diff : v (p (k + 1)) - v (p k) ≤ (-y_k + y_k ^ 2 / 2) * v (p k) := by
        have hexp : Real.exp (-y_k) ≤ 1 - y_k + y_k ^ 2 / 2 :=
          exp_neg_le_one_sub_add_half_sq hyk_nonneg
        have hv_eq : -κ * ∫ τ in p k..p (k + 1), c * a (x τ) = -y_k := by dsimp [y_k]; ring
        rw [hv_eq] at hv_step
        have hv1 : v (p (k + 1)) ≤ v (p k) * (1 - y_k + y_k ^ 2 / 2) :=
          hv_step.trans (mul_le_mul_of_nonneg_left hexp (diamEnsemble_nonneg _))
        linarith
      have ha_near_x : ∀ η ∈ Set.uIcc (x (p k)) (x (p (k + 1))), a η ≤ a (x (p k)) + ε₁ := by
        intro η hη
        have hη_mem : η ∈ Set.Icc 0 R_x :=
          Set.uIcc_subset_Icc (hx_mem (p k) hpk_mem) (hx_mem (p (k + 1)) hpk1_mem) hη
        have hdist_x : |x (p (k + 1)) - x (p k)| < δ₁ := by
          have hlip1 := hx_lip (p k) (p (k + 1)) hpk_mem.1 hpk_le hpk1_mem.2
          have hvs1 : v (p k) ≤ v s := hv_anti hs (hs.trans hpk_mem.1) hpk_mem.1
          rw [hpk1_sub] at hlip1
          exact hlip1.trans_lt (mul_le_mul_of_nonneg_left hvs1 hh_pos.le |>.trans_lt h_step_x)
        have hdist_η : dist η (x (p k)) < δ₁ := by
          rw [Real.dist_eq]
          have h1 : |η - x (p k)| ≤ |x (p (k + 1)) - x (p k)| := by
            rcases le_total (x (p k)) (x (p (k + 1))) with hle | hle
            · rw [Set.uIcc_of_le hle] at hη
              rw [abs_of_nonneg (sub_nonneg.mpr hη.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              exact sub_le_sub_right hη.2 _
            · rw [Set.uIcc_of_ge hle] at hη
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hη.2),
                abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
              exact sub_le_sub_left hη.1 _
          exact h1.trans_lt hdist_x
        have hda := hδ₁ η hη_mem (x (p k)) (hx_mem (p k) hpk_mem) hdist_η
        rw [Real.dist_eq] at hda
        linarith [(abs_lt.mp hda).2]
      have hx_int :
          |∫ η in x (p k)..x (p (k + 1)), a η| ≤ (a (x (p k)) + ε₁) * h * v (p k) := by
        have hbound : |∫ η in x (p k)..x (p (k + 1)), a η| ≤
            (a (x (p k)) + ε₁) * |x (p (k + 1)) - x (p k)| := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x (p k))
            (b := x (p (k + 1))) (C := a (x (p k)) + ε₁) (f := a) fun η hη ↦ by
            have hη_mem := Set.uIoc_subset_uIcc hη
            have hη_nn : 0 ≤ η := (uIcc_subset_Ici_of_nonneg (diamEnsemble_nonneg _)
              (diamEnsemble_nonneg _)) hη_mem
            rw [Real.norm_of_nonneg (ha_pos η hη_nn).le]
            exact ha_near_x η hη_mem
          simpa only [Real.norm_eq_abs, mul_comm] using hnorm
        have hdx : |x (p (k + 1)) - x (p k)| ≤ h * v (p k) := by
          simpa only [hpk1_sub] using hx_lip (p k) (p (k + 1)) hpk_mem.1 hpk_le hpk1_mem.2
        have hnonneg_a : 0 ≤ a (x (p k)) + ε₁ :=
          add_nonneg (ha_pos _ (diamEnsemble_nonneg _)).le hε₁_pos.le
        exact hbound.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hdx hnonneg_a)
      have hvpk_le : v (p k) ≤ v s := hv_anti hs (hs.trans hpk_mem.1) hpk_mem.1
      have hvpk_nn : 0 ≤ v (p k) := diamEnsemble_nonneg _
      have hyk_sq : y_k ^ 2 / 2 ≤ (κ * h) * ε₁ / 2 := by
        have h1 : y_k ^ 2 ≤ (κ * h) ^ 2 := pow_le_pow_left₀ hyk_nonneg hyk_le 2
        have h2 : (κ * h) ^ 2 ≤ (κ * h) * ε₁ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left h_κh.le (mul_nonneg hκ hh_pos.le)
        linarith
      have hcomb1 : (-y_k + y_k ^ 2 / 2) * v (p k) ≤
          (-c * κ * h * (a (x (p k)) - ε₁) + (κ * h) * ε₁ / 2) * v (p k) :=
        mul_le_mul_of_nonneg_right (by linarith) hvpk_nn
      have hcomb2 : c * κ * |∫ η in x (p k)..x (p (k + 1)), a η| ≤
          c * κ * (a (x (p k)) + ε₁) * h * v (p k) := by
        have hmul := mul_le_mul_of_nonneg_left hx_int (mul_nonneg hc hκ)
        linarith
      have hcancel :
          (-c * κ * h * (a (x (p k)) - ε₁) + (κ * h) * ε₁ / 2) * v (p k) +
            c * κ * (a (x (p k)) + ε₁) * h * v (p k) =
          h * (2 * c * κ * v (p k) + κ * v (p k) / 2) * ε₁ := by ring
      have hmono_v : h * (2 * c * κ * v (p k) + κ * v (p k) / 2) * ε₁ ≤
          h * (2 * c * κ * v s + κ * v s / 2) * ε₁ := by
        gcongr
      linarith
    have hsum_v : ∑ k ∈ Finset.range K, (v (p (k + 1)) - v (p k)) = v t - v s := by
      rw [Finset.sum_range_sub (fun k ↦ v (p k)) K, hp0, hpK]
    have hsum_x : |∫ η in x s..x t, a η| ≤
        ∑ k ∈ Finset.range K, |∫ η in x (p k)..x (p (k + 1)), a η| := by
      rw [← hp0, ← hpK, (intervalIntegral_split_finset hint_step).2]
      exact Finset.abs_sum_le_sum_abs _ _
    calc
      v t + c * κ * |∫ η in x s..x t, a η| - v s
          = (v t - v s) + c * κ * |∫ η in x s..x t, a η| := by ring
      _ ≤ ∑ k ∈ Finset.range K, (v (p (k + 1)) - v (p k)) +
            c * κ * ∑ k ∈ Finset.range K, |∫ η in x (p k)..x (p (k + 1)), a η| := by
            rw [hsum_v]
            gcongr
      _ = ∑ k ∈ Finset.range K,
            (v (p (k + 1)) - v (p k) + c * κ * |∫ η in x (p k)..x (p (k + 1)), a η|) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ _k ∈ Finset.range K, h * (2 * c * κ * v s + κ * v s / 2) * ε₁ :=
            Finset.sum_le_sum fun k hk ↦ h_one_step k (Finset.mem_range.mp hk)
      _ = (K : ℝ) * h * (2 * c * κ * v s + κ * v s / 2) * ε₁ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = (t - s) * (2 * c * κ * v s + κ * v s / 2) * ε₁ := by
            rw [show (K : ℝ) * h = t - s from mul_div_cancel₀ _ hK_pos.ne']
      _ ≤ C_err * ε₁ := by
            refine mul_le_mul_of_nonneg_right ?_ hε₁_pos.le
            dsimp [C_err]
            nlinarith [sub_pos.mpr hst_lt]
      _ = ε := by dsimp [ε₁]; exact mul_div_cancel₀ ε hC_pos.ne'
  have hnonpos : v t + c * κ * |∫ η in x s..x t, a η| - v s ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ (h_eps ε hε).trans_eq (zero_add ε).symm
  linarith

/-- Sharp repaired Lyapunov inequality:
for `0 < a ≤ 1` antitone and continuous on `[0, ∞)` and `0 ≤ κ`,
`𝒟(V(t)) + κ * |∫_{𝒟(X(s))}^{𝒟(X(t))} a(η) dη| ≤ 𝒟(V(s))` for all `0 ≤ s ≤ t`,
and consequently both `ℋ⁺(t) ≤ ℋ⁺(s)` and `ℋ⁻(t) ≤ ℋ⁻(s)`. -/
theorem continuousMT_lyapunov_bound_repaired {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha_pos : ∀ r, 0 ≤ r → 0 < a r) (ha_le : ∀ r, 0 ≤ r → a r ≤ 1)
    (ha_anti : AntitoneOn a (Set.Ici 0)) (ha_cont : ContinuousOn a (Set.Ici 0))
    (hκ : 0 ≤ κ) {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (diamEnsemble (V t) + κ * |∫ η in diamEnsemble (X s)..diamEnsemble (X t), a η| ≤
        diamEnsemble (V s)) ∧
      mtLyapunovPlus a κ (X t) (V t) ≤ mtLyapunovPlus a κ (X s) (V s) ∧
      mtLyapunovMinus a κ (X t) (V t) ≤ mtLyapunovMinus a κ (X s) (V s) := by
  have hμ_cont : ContinuousOn (fun τ ↦ (1 : ℝ) * a (diamEnsemble (X τ))) (Set.Ici 0) :=
    continuousOn_const.mul
      (ha_cont.comp (continuousMT_diam_pos_continuousOn hsol) fun τ _ ↦ diamEnsemble_nonneg (X τ))
  have hvar := lyapunov_variation_bound_of_lower ha_pos ha_cont hκ zero_le_one hsol hs hst
    hμ_cont fun τ _ i j ↦ by
      simpa only [one_mul] using sum_min_commWeight_ge_of_mt14 ha_pos ha_le ha_anti (X τ) i j
  rw [one_mul] at hvar
  have h_add : (∫ η in (0 : ℝ)..diamEnsemble (X s), a η) +
      (∫ η in diamEnsemble (X s)..diamEnsemble (X t), a η) =
        ∫ η in (0 : ℝ)..diamEnsemble (X t), a η :=
    intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable (ha_cont.mono
        (uIcc_subset_Ici_of_nonneg le_rfl (diamEnsemble_nonneg _))))
      (ContinuousOn.intervalIntegrable (ha_cont.mono
        (uIcc_subset_Ici_of_nonneg (diamEnsemble_nonneg _) (diamEnsemble_nonneg _))))
  have hplus : mtLyapunovPlus a κ (X t) (V t) ≤ mtLyapunovPlus a κ (X s) (V s) := by
    rw [mtLyapunovPlus_def, mtLyapunovPlus_def, ← h_add]
    have hle := le_abs_self (∫ η in diamEnsemble (X s)..diamEnsemble (X t), a η)
    nlinarith [hvar, hκ]
  have hminus : mtLyapunovMinus a κ (X t) (V t) ≤ mtLyapunovMinus a κ (X s) (V s) := by
    rw [mtLyapunovMinus_def, mtLyapunovMinus_def, ← h_add]
    have hle := neg_le_abs (∫ η in diamEnsemble (X s)..diamEnsemble (X t), a η)
    nlinarith [hvar, hκ]
  exact ⟨hvar, hplus, hminus⟩

end ContinuousSDDI

end Papers.arxiv_2408_10213

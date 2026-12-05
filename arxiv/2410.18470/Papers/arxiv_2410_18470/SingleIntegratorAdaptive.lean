module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18470.SingleIntegratorMoving

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Sliding-Mode Control for Single-Integrator Tracking (Theorem 6)

This module formalizes Theorem 6 (, Eq. `(28)`) of Le-Phan, Nguyen,
Ahn, and Trinh (`arXiv:2410.18470v1`, `lines 610-708`) for a single-integrator agent
`p'(t) = u(t)` tracking beacons moving with an unknown bounded velocity `v*(t)` whose upper
bound `η_v` is unknown:

1. **Adaptive Lyapunov potential, decay rate, and ultimate bounds**:
   - `BeaconConfig.adaptiveSMCLyap`: `V(t) = V₀(p(t) - c(t)) + (1 / (2 k_β)) (β(t) - β̄)²`.
   - `BeaconConfig.adaptiveSMCDecayRate`: `ϱ = min (k χ h(R)) (k_β τ_β)`.
   - `BeaconConfig.adaptiveSMCLyapBound` and `BeaconConfig.adaptiveSMCUltimateRadius`:
     exponential Lyapunov decay envelope and finite-time ultimate error radius `ξ(μ)`.
2. **A.e. dissipation inequality and safe-ball convergence**:
   - `BeaconConfig.adaptiveSMCLyap_ac_and_ae_deriv_le`: while `p(t) - c(t) ∈ B_R`,
     `V'(t) ≤ -ϱ V(t) + (τ_β / 2) β̄²` a.e.
   - `BeaconConfig.uub_of_adaptiveSMC_mem_safeBall`: exponential decay of `V(t)` to
     `τ_β β̄² / (2 ϱ)` and finite-time entry into the ultimate error ball.
3. **Sublevel forward invariance (Theorem 6)**:
   - `exists_first_exit_lt_thresh`: first-exit barrier helper on `[0, t₁]`.
   - `BeaconConfig.uub_of_adaptiveSMC_sublevel` and
     `BeaconConfig.uub_fermatWeberPoint_of_adaptiveSMC_sublevel`: when
     `max V(0) (τ_β β̄² / (2 ϱ)) < λ_min(M*) R² / (2 (R + max_i d_i*))`, the relative error
     remains strictly inside `B_R` (avoiding all collisions) for all `t ≥ 0` and enters the
     ultimate bound in finite time.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.adaptiveSMCLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.adaptiveSMCDecayRate`
- `Papers.arxiv_2410_18470.BeaconConfig.adaptiveSMCLyapBound`
- `Papers.arxiv_2410_18470.BeaconConfig.adaptiveSMCUltimateRadius`
- `Papers.arxiv_2410_18470.BeaconConfig.adaptiveSMCLyap_ac_and_ae_deriv_le`
- `Papers.arxiv_2410_18470.BeaconConfig.uub_of_adaptiveSMC_mem_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.uub_of_adaptiveSMC_sublevel`
- `Papers.arxiv_2410_18470.BeaconConfig.uub_fermatWeberPoint_of_adaptiveSMC_mem_safeBall`
- `Papers.arxiv_2410_18470.BeaconConfig.uub_fermatWeberPoint_of_adaptiveSMC_sublevel`

## Source correspondence

- `autosam.tex`:
  - Section 3.2.2 & Theorem 6 (, `lines 610-708`, Eq. `(28)`):
    `BeaconConfig.adaptiveSMCLyap`, `BeaconConfig.adaptiveSMCDecayRate`,
    `BeaconConfig.adaptiveSMCLyapBound`, `BeaconConfig.adaptiveSMCUltimateRadius`,
    `BeaconConfig.adaptiveSMCLyap_ac_and_ae_deriv_le`,
    `BeaconConfig.uub_of_adaptiveSMC_mem_safeBall`,
    `BeaconConfig.uub_of_adaptiveSMC_sublevel`,
    `BeaconConfig.uub_fermatWeberPoint_of_adaptiveSMC_mem_safeBall`,
    `BeaconConfig.uub_fermatWeberPoint_of_adaptiveSMC_sublevel`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

/-- First-exit barrier helper on `[0, t₂]`: if `V` is continuous on `[0, ∞)` with
`V(0) ≤ α < thresh` and `α < V(t₂)`, then there exists `t₁ ∈ (0, t₂]` such that
`V(s) < thresh` for all `s ∈ [0, t₁]` and `α < V(t₁)`. -/
theorem exists_first_exit_lt_thresh {V : ℝ → ℝ} {α thresh t₂ : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici (0 : ℝ))) (hV0 : V 0 ≤ α)
    (hα_lt : α < thresh) (ht₂ : 0 ≤ t₂) (hVt₂ : α < V t₂) :
    ∃ t₁ ∈ Set.Ioc (0 : ℝ) t₂, (∀ s ∈ Set.Icc (0 : ℝ) t₁, V s < thresh) ∧ α < V t₁ := by
  let M_mid := min ((α + V t₂) / 2) ((α + thresh) / 2)
  have hα_lt_mid : α < M_mid := lt_min (by linarith) (by linarith)
  have hmid_lt_Vt₂ : M_mid < V t₂ := (min_le_left _ _).trans_lt (by linarith)
  have hmid_lt_thresh : M_mid < thresh := (min_le_right _ _).trans_lt (by linarith)
  let E : Set ℝ := {s ∈ Set.Icc 0 t₂ | M_mid ≤ V s}
  have hE_closed : IsClosed E :=
    (hV_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ := sInf E
  have ht₁_mem : t₁ ∈ E := hE_closed.csInf_mem ⟨t₂, ⟨ht₂, le_rfl⟩, hmid_lt_Vt₂.le⟩ hE_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    have : M_mid ≤ V 0 := h0 ▸ ht₁_mem.2
    linarith
  have hlt_before : ∀ s ∈ Set.Ico (0 : ℝ) t₁, V s < M_mid := fun s hs ↦ by
    by_contra hge; push Not at hge
    linarith [csInf_le hE_bdd (show s ∈ E from ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩), hs.2]
  have hne_bot : (𝓝[Set.Ico (0 : ℝ) t₁] t₁).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
  have ht₁_le_mid : V t₁ ≤ M_mid :=
    le_of_tendsto ((hV_cont t₁ ht₁_mem.1.1).mono_left
      (nhdsWithin_mono t₁ Set.Ico_subset_Ici_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_before s hs).le)
  refine ⟨t₁, ⟨ht₁_pos, ht₁_mem.1.2⟩, fun s hs ↦ ?_, lt_of_lt_of_le hα_lt_mid ht₁_mem.2⟩
  rcases hs.2.eq_or_lt with rfl | hlt
  · exact lt_of_le_of_lt ht₁_le_mid hmid_lt_thresh
  · exact (hlt_before s ⟨hs.1, hlt⟩).trans hmid_lt_thresh

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Composite Lyapunov function `V(t) = V₀(p(t) - c(t)) + (1 / (2 k_β)) (β(t) - β̄)²`
for the adaptive sliding-mode controller Eq. `(28)` (`autosam.tex`, line 653). -/
@[expose] noncomputable def adaptiveSMCLyap (pStar₀ : EuclideanSpace ℝ (Fin d)) (k_β βBar : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℝ :=
  cfg.bearingLyap pStar₀ δ + (1 / (2 * k_β)) * (β - βBar) ^ 2

theorem adaptiveSMCLyap_def (pStar₀ : EuclideanSpace ℝ (Fin d)) (k_β βBar : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    cfg.adaptiveSMCLyap pStar₀ k_β βBar δ β =
      cfg.bearingLyap pStar₀ δ + (1 / (2 * k_β)) * (β - βBar) ^ 2 := rfl

theorem bearingLyap_le_adaptiveSMCLyap {k_β : ℝ} (hk_β : 0 < k_β)
    (pStar₀ : EuclideanSpace ℝ (Fin d)) (βBar : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    cfg.bearingLyap pStar₀ δ ≤ cfg.adaptiveSMCLyap pStar₀ k_β βBar δ β := by
  rw [adaptiveSMCLyap_def]
  have h2 : 0 ≤ (1 / (2 * k_β)) * (β - βBar) ^ 2 := by positivity
  linarith

theorem adaptiveSMCLyap_nonneg {k_β : ℝ} (hk_β : 0 < k_β)
    (pStar₀ : EuclideanSpace ℝ (Fin d)) (βBar : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    0 ≤ cfg.adaptiveSMCLyap pStar₀ k_β βBar δ β :=
  (cfg.bearingLyap_nonneg pStar₀ δ).trans
    (cfg.bearingLyap_le_adaptiveSMCLyap hk_β pStar₀ βBar δ β)

/-- Exponential decay rate `ϱ = min (k * χ * h(R)) (k_β * τ_β)` for Theorem 6
(`autosam.tex`, line 697). -/
@[expose] noncomputable def adaptiveSMCDecayRate [NeZero d] (pStar₀ : EuclideanSpace ℝ (Fin d))
    (ε k k_β τ_β : ℝ) : ℝ :=
  min (k * cfg.lyapDissipationChi pStar₀ *
      cfg.distRatioLowerBound pStar₀ (cfg.safeRadius pStar₀ ε))
    (k_β * τ_β)

theorem adaptiveSMCDecayRate_def [NeZero d] (pStar₀ : EuclideanSpace ℝ (Fin d))
    (ε k k_β τ_β : ℝ) :
    cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β =
      min (k * cfg.lyapDissipationChi pStar₀ *
        cfg.distRatioLowerBound pStar₀ (cfg.safeRadius pStar₀ ε))
        (k_β * τ_β) := rfl

theorem adaptiveSMCDecayRate_pos [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i, pStar₀ ≠ cfg.pos i) {ε k k_β τ_β : ℝ}
    (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀)
    (hk : 0 < k) (hk_β : 0 < k_β) (hτ_β : 0 < τ_β) :
    0 < cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β := by
  rw [adaptiveSMCDecayRate_def]
  refine lt_min ?_ (mul_pos hk_β hτ_β)
  have hchi := cfg.lyapDissipationChi_pos hne
  have hh := cfg.distRatioLowerBound_pos_of_lt hne (cfg.safeRadius_pos hεR).le
    (cfg.safeRadius_lt_minEqDist hε0)
  positivity

/-- Exponential Lyapunov decay envelope for Eq. `(28)` (`autosam.tex:697-700`):
`eqV + (V(0) - eqV) * exp(-ϱ t)` with steady-state value `eqV = τ_β β̄² / (2 ϱ)`. -/
@[expose] noncomputable def adaptiveSMCLyapBound [NeZero d]
    (pStar₀ : EuclideanSpace ℝ (Fin d)) (ε k k_β τ_β βBar : ℝ)
    (δ₀ : EuclideanSpace ℝ (Fin d)) (β₀ t : ℝ) : ℝ :=
  let ϱ := cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β
  let eqV := τ_β * βBar ^ 2 / (2 * ϱ)
  eqV + (cfg.adaptiveSMCLyap pStar₀ k_β βBar δ₀ β₀ - eqV) * Real.exp (-ϱ * t)

theorem adaptiveSMCLyapBound_def [NeZero d]
    (pStar₀ : EuclideanSpace ℝ (Fin d)) (ε k k_β τ_β βBar : ℝ)
    (δ₀ : EuclideanSpace ℝ (Fin d)) (β₀ t : ℝ) :
    cfg.adaptiveSMCLyapBound pStar₀ ε k k_β τ_β βBar δ₀ β₀ t =
      τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β) +
        (cfg.adaptiveSMCLyap pStar₀ k_β βBar δ₀ β₀ -
          τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β)) *
          Real.exp (-cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β * t) := rfl

/-- Ultimate tracking error radius `ξ(μ)` for the adaptive sliding-mode controller Eq. `(28)`
(`autosam.tex:704-707`). -/
@[expose] noncomputable def adaptiveSMCUltimateRadius [NeZero d]
    (pStar₀ : EuclideanSpace ℝ (Fin d)) (ε k k_β τ_β βBar μ : ℝ) : ℝ :=
  quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue (cfg.maxEqDist pStar₀)
    (τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β * μ))

theorem adaptiveSMCUltimateRadius_def [NeZero d]
    (pStar₀ : EuclideanSpace ℝ (Fin d)) (ε k k_β τ_β βBar μ : ℝ) :
    cfg.adaptiveSMCUltimateRadius pStar₀ ε k k_β τ_β βBar μ =
      quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue (cfg.maxEqDist pStar₀)
        (τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β * μ)) := rfl

/-- Absolute continuity and a.e. dissipation inequality
`deriv V t ≤ -ϱ V t + (τ_β / 2) β̄²` on `[0, T]` while `p(t) - c(t) ∈ B_R`. -/
theorem adaptiveSMCLyap_ac_and_ae_deriv_le [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε k k_β τ_β βBar η_v : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀)
    (hk : 0 < k) (hk_β : 0 < k_β) (hτ_β : 0 < τ_β) (_hβBar : η_v < βBar)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t) (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p)
    (hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t)
    {T : ℝ} (hT : 0 < T)
    (hsafe : ∀ t ∈ Set.Icc 0 T, p t - c t ∈ cfg.safeBall pStar₀ ε) :
    let V : ℝ → ℝ := fun t ↦ cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t)
    let ϱ := cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β
    ODE.IsAbsolutelyContinuousOn V 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        deriv V t ≤ -ϱ * V t + (τ_β / 2) * βBar ^ 2 := by
  intro V ϱ
  have hβ_cont : ContinuousOn β (Set.Ici 0) :=
    fun t ht ↦ (hβ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨w, M, hM_nn, hw_int, hrep_δ, hae_δ⟩ :=
    cfg.relError_ac_and_ae_deriv_of_smcSol hβ_cont hc hv_cont hp hT
  have hlip_δ : LipschitzOnWith ⟨M, hM_nn⟩ (fun t ↦ p t - c t) (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hw_int hrep_δ
      (hae_δ.mono fun _ h ↦ h.2.1)
  obtain ⟨v₀, hv₀_int, hrep_v₀⟩ :=
    cfg.isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn pStar₀ hM_nn hT hlip_δ
  dsimp only at hrep_v₀
  let gβ : ℝ → ℝ := fun t ↦ (β t - βBar) *
    ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)
  have hgβ_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (1 / (2 * k_β)) * (β s - βBar) ^ 2) (gβ t) t := by
    intro t ht
    convert (((hβ_deriv t ht).sub_const βBar).pow 2).const_mul (1 / (2 * k_β)) using 1
    dsimp only [gβ]; have hk_ne : k_β ≠ 0 := hk_β.ne'; field_simp [hk_ne]; ring
  have hδ_cont : ContinuousOn (fun t ↦ p t - c t) (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨w, hw_int, hrep_δ⟩
  have hs_cont : ContinuousOn (fun t ↦ cfg.gradControl (p t - c t)) (Set.Icc 0 T) :=
    fun t ht ↦ ContinuousAt.comp_continuousWithinAt (f := fun t ↦ p t - c t)
      (cfg.continuousAt_gradControl_of_ne
        (cfg.ne_pos_of_mem_safeBall hε0.le (hsafe t ht))) (hδ_cont t ht)
  have hl1_cont : ContinuousOn (fun t ↦
      ∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) (Set.Icc 0 T) := by
    refine Finset.induction_on Finset.univ continuousOn_const fun j s hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn hs_cont).abs).add ih
  have hgβ_cont : ContinuousOn gβ (Set.Icc 0 T) :=
    ((hβ_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).mul
      (hl1_cont.sub (continuousOn_const.mul (hβ_cont.mono Set.Icc_subset_Ici_self)))
  have hrep_gβ : ∀ t ∈ Set.Icc 0 T,
      (1 / (2 * k_β)) * (β t - βBar) ^ 2 =
        (1 / (2 * k_β)) * (β 0 - βBar) ^ 2 + ∫ s in (0 : ℝ)..t, gβ s := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by rw [Set.uIcc_of_le ht.1] at hs; exact hgβ_deriv s (hsub hs).1)
      ((hgβ_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
    linarith
  have hVac : ODE.IsAbsolutelyContinuousOn V 0 T := by
    refine ⟨fun s ↦ v₀ s + gβ s,
      hv₀_int.add (hgβ_cont.intervalIntegrable_of_Icc hT.le), fun t ht ↦ ?_⟩
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le])
    dsimp only [V]
    rw [adaptiveSMCLyap_def, adaptiveSMCLyap_def, hrep_v₀ t ht, hrep_gβ t ht,
      intervalIntegral.integral_add (hv₀_int.mono_set hsub)
        ((hgβ_cont.intervalIntegrable_of_Icc hT.le).mono_set hsub)]
    abel
  refine ⟨hVac, ?_⟩
  filter_upwards [hae_δ, ae_restrict_mem measurableSet_Icc] with t ⟨hdr, _, η, hη_mem, hweq⟩ ht_mem
  have hne_t : ∀ i, p t - c t ≠ cfg.pos i :=
    cfg.ne_pos_of_mem_safeBall hε0.le (hsafe t ht_mem)
  have hp_t : HasDerivAt p (w t + vStar t) t := by
    convert hdr.add (hc t ht_mem.1) using 1; ext u; simp
  have hVd₀ := cfg.hasDerivAt_bearingLyap heq hp_t (hc t ht_mem.1) hne_t
  have hVd_tot : HasDerivAt V
      (⟪∑ i : Fin n, cfg.weight i • cfg.bearing (p t - c t) i,
        vStar t - (w t + vStar t)⟫_ℝ + gβ t) t := by
    convert hVd₀.add (hgβ_deriv t ht_mem.1) using 1
    ext s; rfl
  rw [hVd_tot.deriv, ← gradControl_def]
  let S_t := cfg.gradControl (p t - c t)
  have hsub_v : vStar t - (w t + vStar t) = vStar t - (k • S_t + β t • η) := by
    rw [hweq]; dsimp only [S_t]; abel
  have hinner_S : ⟪S_t, vStar t - (k • S_t + β t • η)⟫_ℝ =
      ⟪S_t, vStar t⟫_ℝ - k * ‖S_t‖ ^ 2 - β t * ∑ j : Fin d, |S_t.ofLp j| := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ODE.inner_of_mem_euclideanSetValuedSgn hη_mem]
    ring
  have hv_in : ⟪S_t, vStar t⟫_ℝ ≤ (∑ j : Fin d, |S_t.ofLp j|) * η_v :=
    inner_le_sum_abs_mul_of_coord_le S_t (vStar t) (hv_bound t ht_mem.1)
  have hsub_inner :
      ⟪S_t, vStar t - (w t + vStar t)⟫_ℝ = ⟪S_t, vStar t - (k • S_t + β t • η)⟫_ℝ := by
    rw [hsub_v]
  rw [hsub_inner, hinner_S]
  dsimp only [gβ, S_t]
  have hl1_nn : 0 ≤ ∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcoerc := cfg.norm_gradControl_sq_ge_of_mem_safeBall hne₀ heq hε0 hεR (hsafe t ht_mem)
  have hV₀_nn := cfg.bearingLyap_nonneg pStar₀ (p t - c t)
  have hterm1 : ϱ * cfg.bearingLyap pStar₀ (p t - c t) ≤
      k * ‖cfg.gradControl (p t - c t)‖ ^ 2 := by
    calc
      ϱ * cfg.bearingLyap pStar₀ (p t - c t)
          ≤ (k * cfg.lyapDissipationChi pStar₀ *
              cfg.distRatioLowerBound pStar₀ (cfg.safeRadius pStar₀ ε)) *
              cfg.bearingLyap pStar₀ (p t - c t) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hV₀_nn
      _ = k * (cfg.lyapDissipationChi pStar₀ *
            cfg.distRatioLowerBound pStar₀ (cfg.safeRadius pStar₀ ε) *
            cfg.bearingLyap pStar₀ (p t - c t)) := by ring
      _ ≤ k * ‖cfg.gradControl (p t - c t)‖ ^ 2 := mul_le_mul_of_nonneg_left hcoerc hk.le
  have hterm2 : ϱ * ((1 / (2 * k_β)) * (β t - βBar) ^ 2) ≤
      (τ_β / 2) * (β t - βBar) ^ 2 := by
    have hk_ne : k_β ≠ 0 := hk_β.ne'
    have h2 : (k_β * τ_β) * ((1 / (2 * k_β)) * (β t - βBar) ^ 2) =
        (τ_β / 2) * (β t - βBar) ^ 2 := by field_simp [hk_ne]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq h2
  have hβ_quad : (τ_β / 2) * (β t - βBar) ^ 2 - (τ_β / 2) * βBar ^ 2 ≤
      τ_β * (β t - βBar) * β t := by nlinarith [sq_nonneg (β t), hτ_β]
  have hexp : (β t - βBar) *
      ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t) =
      β t * (∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) -
      βBar * (∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) -
      τ_β * (β t - βBar) * β t := by ring
  dsimp only [V]; rw [adaptiveSMCLyap_def]; nlinarith

/-- **Theorem 6 (safe-ball version)** (, `autosam.tex:648-708`,
Eq. `(28)`): under Eq. `(28)`, while `p(t) - c(t) ∈ B_R`, `V(t)` decays exponentially to
`τ_β β̄² / (2 ϱ)` and `p(t) - (p*(0) + c(t))` enters
`quadBoundRoot λ_min(M*) (max_i d_i*) (τ_β β̄² / (2 ϱ μ))` in finite time for any `μ ∈ (0, 1)`. -/
theorem uub_of_adaptiveSMC_mem_safeBall [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε k k_β τ_β βBar η_v : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀)
    (hk : 0 < k) (hk_β : 0 < k_β) (hτ_β : 0 < τ_β) (hβBar : η_v < βBar)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t) (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p)
    (hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t)
    (hsafe : ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε) :
    (∀ t ≥ 0, cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t) ≤
      cfg.adaptiveSMCLyapBound pStar₀ ε k k_β τ_β βBar (p 0 - c 0) (β 0) t) ∧
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ T ≥ 0, ∀ t ≥ T,
      ‖p t - (pStar₀ + c t)‖ ≤ cfg.adaptiveSMCUltimateRadius pStar₀ ε k k_β τ_β βBar μ) := by
  let V0 := cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0)
  let ϱ := cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β
  have hϱ_pos : 0 < ϱ := cfg.adaptiveSMCDecayRate_pos hne₀ hε0 hεR hk hk_β hτ_β
  let V : ℝ → ℝ := fun t ↦ cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t)
  let eqV : ℝ := τ_β * βBar ^ 2 / (2 * ϱ)
  let W : ℝ → ℝ := fun t ↦ V t - eqV
  have hW_exp : ∀ t ≥ 0, W t ≤ W 0 * Real.exp (-ϱ * t) := by
    have hWac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn W 0 T := by
      intro T hT
      obtain ⟨⟨v, hv, hrep⟩, _⟩ := cfg.adaptiveSMCLyap_ac_and_ae_deriv_le hne₀ heq hε0 hεR
        hk hk_β hτ_β hβBar hc hv_cont hv_bound hp hβ_deriv hT (fun s hs ↦ hsafe s hs.1)
      exact ⟨v, hv, fun s hs ↦ by dsimp only [W]; linarith [hrep s hs]⟩
    have hW_deriv : ∀ T > 0, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv W s ≤ -ϱ * W s := by
      intro T hT
      obtain ⟨_, hae⟩ := cfg.adaptiveSMCLyap_ac_and_ae_deriv_le hne₀ heq hε0 hεR
        hk hk_β hτ_β hβBar hc hv_cont hv_bound hp hβ_deriv hT (fun s hs ↦ hsafe s hs.1)
      filter_upwards [hae] with s hs
      rw [deriv_sub_const eqV]; dsimp only [W, eqV]
      have hmul : -ϱ * (V s - τ_β * βBar ^ 2 / (2 * ϱ)) = -ϱ * V s + (τ_β / 2) * βBar ^ 2 := by
        field_simp [hϱ_pos.ne']; ring
      linarith
    intro t ht
    simpa using ODE.le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le hWac hW_deriv t ht
  have hexp_bound : ∀ t ≥ 0, V t ≤ eqV + (V0 - eqV) * Real.exp (-ϱ * t) := by
    intro t ht; have h1 := hW_exp t ht; dsimp only [W, V0] at h1; linarith
  refine ⟨fun t ht ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [adaptiveSMCLyapBound_def]; exact hexp_bound t ht
  have hη_nn : 0 ≤ η_v := le_trans (abs_nonneg _) (hv_bound 0 le_rfl ⟨0, NeZero.pos d⟩)
  have hβBar_pos : 0 < βBar := lt_of_le_of_lt hη_nn hβBar
  have htarget_gt : eqV < τ_β * βBar ^ 2 / (2 * ϱ * μ) := by
    dsimp only [eqV]
    rw [div_lt_div_iff₀ (by positivity) (mul_pos (by positivity) hμ.1)]
    have hnum_pos : 0 < τ_β * βBar ^ 2 := by positivity
    have h1 : μ < 1 := hμ.2
    have h2 : 2 * ϱ * μ < 2 * ϱ := by nlinarith
    exact mul_lt_mul_of_pos_left h2 hnum_pos
  let gap := τ_β * βBar ^ 2 / (2 * ϱ * μ) - eqV
  have hgap_pos : 0 < gap := sub_pos.mpr htarget_gt
  have hlim : Tendsto (fun t : ℝ ↦ (V0 - eqV) * Real.exp (-ϱ * t)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -ϱ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hϱ_pos)
    simpa [mul_zero] using
      (tendsto_const_nhds (x := V0 - eqV)).mul (Real.tendsto_exp_atBot.comp hbot)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim gap hgap_pos
  refine ⟨max 0 T₀, le_max_left 0 T₀, fun t ht ↦ ?_⟩
  have hrem := hT₀ t ((le_max_right 0 T₀).trans ht)
  rw [Real.dist_eq, sub_zero] at hrem
  have hVt_le : V t ≤ τ_β * βBar ^ 2 / (2 * ϱ * μ) := by
    linarith [hexp_bound t ((le_max_left 0 T₀).trans ht), (abs_lt.mp hrem).2]
  have hsub : p t - (pStar₀ + c t) = (p t - c t) - pStar₀ := by abel
  rw [hsub, adaptiveSMCUltimateRadius_def]
  have hbound_nn : 0 ≤ τ_β * βBar ^ 2 / (2 * ϱ * μ) :=
    div_nonneg (mul_nonneg hτ_β.le (sq_nonneg βBar)) (mul_nonneg (by positivity) hμ.1.le)
  refine cfg.norm_sub_le_quadBoundRoot hne₀ hbound_nn ?_
  exact (cfg.bearingLyap_le_adaptiveSMCLyap hk_β pStar₀ βBar (p t - c t) (β t)).trans hVt_le

/-- **Theorem 6 (sublevel invariant version)** (, `autosam.tex:648-708`,
Eq. `(28)`): when `max (V(0)) (τ_β β̄² / (2 ϱ)) < λ_min(M*) R² / (2 (R + max_i d_i*))`, the
trajectory remains inside `B_R` (avoiding all collisions) for all `t ≥ 0` and enters the ultimate
bound ball in finite time. -/
theorem uub_of_adaptiveSMC_sublevel [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε k k_β τ_β βBar η_v : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀)
    (hk : 0 < k) (hk_β : 0 < k_β) (hτ_β : 0 < τ_β) (hβBar : η_v < βBar)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t) (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p)
    (hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t)
    (hinit : max (cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0))
      (τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β)) <
      (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue * (cfg.safeRadius pStar₀ ε) ^ 2 /
        (2 * (cfg.safeRadius pStar₀ ε + cfg.maxEqDist pStar₀))) :
    (∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t - c t) i) ∧
    (∀ t ≥ 0, cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t) ≤
      cfg.adaptiveSMCLyapBound pStar₀ ε k k_β τ_β βBar (p 0 - c 0) (β 0) t) ∧
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ T ≥ 0, ∀ t ≥ T,
      ‖p t - (pStar₀ + c t)‖ ≤ cfg.adaptiveSMCUltimateRadius pStar₀ ε k k_β τ_β βBar μ) := by
  let V0 := cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0)
  let ϱ := cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β
  let R := cfg.safeRadius pStar₀ ε
  let lMin := (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue
  let dMax := cfg.maxEqDist pStar₀
  let thresh := lMin * R ^ 2 / (2 * (R + dMax))
  let eqV := τ_β * βBar ^ 2 / (2 * ϱ)
  let B_V := max V0 eqV
  have hϱ_pos : 0 < ϱ := cfg.adaptiveSMCDecayRate_pos hne₀ hε0 hεR hk hk_β hτ_β
  have hR_pos : 0 < R := cfg.safeRadius_pos hεR
  have hlMin_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hne₀).minEigenvalue_pos
  have hdMax_pos : 0 < dMax :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne₀) (cfg.minEqDist_le_maxEqDist pStar₀)
  let V : ℝ → ℝ := fun t ↦ cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t)
  have hV_safe_of_lt : ∀ t : ℝ, V t < thresh → p t - c t ∈ cfg.safeBall pStar₀ ε := by
    intro t hVt
    rw [safeBall_def, Metric.mem_ball, dist_eq_norm]
    have hV₀_le : cfg.bearingLyap pStar₀ (p t - c t) ≤ V t :=
      cfg.bearingLyap_le_adaptiveSMCLyap hk_β pStar₀ βBar (p t - c t) (β t)
    have hV₀_nn := cfg.bearingLyap_nonneg pStar₀ (p t - c t)
    exact (cfg.norm_sub_le_quadBoundRoot hne₀ hV₀_nn le_rfl).trans_lt
      (quadBoundRoot_lt_of_lt hlMin_pos hdMax_pos hR_pos hV₀_nn (lt_of_le_of_lt hV₀_le hVt))
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    have hδ_cont : ContinuousOn (fun t ↦ p t - c t) (Set.Ici 0) :=
      hp.1.sub fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt
    have hβ_cont : ContinuousOn β (Set.Ici 0) :=
      fun t ht ↦ (hβ_deriv t ht).continuousAt.continuousWithinAt
    have hfn : V = fun t ↦ cfg.bearingLyap pStar₀ (p t - c t) +
        (1 / (2 * k_β)) * (β t - βBar) ^ 2 := by
      ext t; exact cfg.adaptiveSMCLyap_def pStar₀ k_β βBar (p t - c t) (β t)
    rw [hfn]
    exact (cfg.continuousOn_bearingLyap_comp pStar₀ hδ_cont).add
      (continuousOn_const.mul ((hβ_cont.sub continuousOn_const).pow 2))
  have hV_le_B : ∀ t ≥ 0, V t ≤ B_V := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₂, ht₂_nn, ht₂_gt⟩ := hnot
    obtain ⟨t₁, ⟨ht₁_pos, _⟩, hlt_thresh, ht₁_gt⟩ :=
      exists_first_exit_lt_thresh hV_cont (le_max_left _ _) hinit ht₂_nn ht₂_gt
    have hsafe_t₁ : ∀ s ∈ Set.Icc (0 : ℝ) t₁, p s - c s ∈ cfg.safeBall pStar₀ ε :=
      fun s hs ↦ hV_safe_of_lt s (hlt_thresh s hs)
    obtain ⟨⟨vV, hvV_int, hrep_V⟩, hae⟩ := cfg.adaptiveSMCLyap_ac_and_ae_deriv_le hne₀ heq hε0 hεR
      hk hk_β hτ_β hβBar hc hv_cont hv_bound hp hβ_deriv ht₁_pos hsafe_t₁
    let W : ℝ → ℝ := fun s ↦ V s - eqV
    have hae_W : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₁)), deriv W s ≤ -ϱ * W s := by
      filter_upwards [hae] with s hs
      rw [deriv_sub_const eqV]; dsimp only [W, eqV]
      have hmul : -ϱ * (V s - τ_β * βBar ^ 2 / (2 * ϱ)) = -ϱ * V s + (τ_β / 2) * βBar ^ 2 := by
        field_simp [hϱ_pos.ne']; ring
      linarith
    have hW_t₁ := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le (f := W) ht₁_pos.le
      ⟨vV, hvV_int, fun s hs ↦ by dsimp only [W]; linarith [hrep_V s hs]⟩ hae_W
    have hexp_le_one : Real.exp (-ϱ * (t₁ - 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht₁_pos])
    have hW0_le : W 0 ≤ B_V - eqV := by dsimp only [W, V0, B_V]; linarith [le_max_left V0 eqV]
    have hB_sub_nn : 0 ≤ B_V - eqV := by dsimp only [B_V]; linarith [le_max_right V0 eqV]
    have hWt₁_le : W t₁ ≤ B_V - eqV := by
      calc
        W t₁ ≤ W 0 * Real.exp (-ϱ * (t₁ - 0)) := hW_t₁
        _ ≤ (B_V - eqV) * Real.exp (-ϱ * (t₁ - 0)) :=
            mul_le_mul_of_nonneg_right hW0_le (Real.exp_nonneg _)
        _ ≤ (B_V - eqV) * 1 := mul_le_mul_of_nonneg_left hexp_le_one hB_sub_nn
        _ = B_V - eqV := mul_one _
    dsimp only [W] at hWt₁_le
    linarith
  have hsafe_all : ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε :=
    fun t ht ↦ hV_safe_of_lt t (lt_of_le_of_lt (hV_le_B t ht) hinit)
  obtain ⟨hexp, huub⟩ := cfg.uub_of_adaptiveSMC_mem_safeBall hne₀ heq hε0 hεR
    hk hk_β hτ_β hβBar hc hv_cont hv_bound hp hβ_deriv hsafe_all
  exact ⟨fun t ht ↦ ⟨hsafe_all t ht, fun i ↦ cfg.lt_distTo_of_mem_safeBall (hsafe_all t ht) i⟩,
    hexp, huub⟩

/-- **Theorem 6** (safe-ball version) specialized to `cfg.fermatWeberPoint hsub`. -/
theorem uub_fermatWeberPoint_of_adaptiveSMC_mem_safeBall [NeZero d]
    (hsub : cfg.SubgradientCondition)
    {ε k k_β τ_β βBar η_v : ℝ} (hε0 : 0 < ε)
    (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub))
    (hk : 0 < k) (hk_β : 0 < k_β) (hτ_β : 0 < τ_β) (hβBar : η_v < βBar)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t) (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p)
    (hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t)
    (hsafe : ∀ t ≥ 0, p t - c t ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε) :
    let pStar₀ := cfg.fermatWeberPoint hsub
    (∀ t ≥ 0, cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t) ≤
      cfg.adaptiveSMCLyapBound pStar₀ ε k k_β τ_β βBar (p 0 - c 0) (β 0) t) ∧
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ T ≥ 0, ∀ t ≥ T,
      ‖p t - (pStar₀ + c t)‖ ≤ cfg.adaptiveSMCUltimateRadius pStar₀ ε k k_β τ_β βBar μ) :=
  cfg.uub_of_adaptiveSMC_mem_safeBall (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hε0 hεR hk hk_β hτ_β hβBar hc hv_cont hv_bound
    hp hβ_deriv hsafe

/-- **Theorem 6** (sublevel invariant version) specialized to `cfg.fermatWeberPoint hsub`. -/
theorem uub_fermatWeberPoint_of_adaptiveSMC_sublevel [NeZero d]
    (hsub : cfg.SubgradientCondition)
    {ε k k_β τ_β βBar η_v : ℝ} (hε0 : 0 < ε)
    (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub))
    (hk : 0 < k) (hk_β : 0 < k_β) (hτ_β : 0 < τ_β) (hβBar : η_v < βBar)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t) (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p)
    (hβ_deriv : ∀ t ≥ 0, HasDerivAt β
      (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t)
    (hinit : max (cfg.adaptiveSMCLyap (cfg.fermatWeberPoint hsub) k_β βBar (p 0 - c 0) (β 0))
      (τ_β * βBar ^ 2 /
        (2 * cfg.adaptiveSMCDecayRate (cfg.fermatWeberPoint hsub) ε k k_β τ_β)) <
      (cfg.eqProjMatrix_isHermitian (cfg.fermatWeberPoint hsub)).minEigenvalue *
        (cfg.safeRadius (cfg.fermatWeberPoint hsub) ε) ^ 2 /
        (2 * (cfg.safeRadius (cfg.fermatWeberPoint hsub) ε +
          cfg.maxEqDist (cfg.fermatWeberPoint hsub)))) :
    let pStar₀ := cfg.fermatWeberPoint hsub
    (∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t - c t) i) ∧
    (∀ t ≥ 0, cfg.adaptiveSMCLyap pStar₀ k_β βBar (p t - c t) (β t) ≤
      cfg.adaptiveSMCLyapBound pStar₀ ε k k_β τ_β βBar (p 0 - c 0) (β 0) t) ∧
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ T ≥ 0, ∀ t ≥ T,
      ‖p t - (pStar₀ + c t)‖ ≤ cfg.adaptiveSMCUltimateRadius pStar₀ ε k k_β τ_β βBar μ) :=
  cfg.uub_of_adaptiveSMC_sublevel (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hε0 hεR hk hk_β hτ_β hβBar hc hv_cont hv_bound
    hp hβ_deriv hinit

end BeaconConfig

end Papers.arxiv_2410_18470

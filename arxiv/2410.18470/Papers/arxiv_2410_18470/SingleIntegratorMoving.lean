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

public import Papers.arxiv_2410_18470.MovingBeacons

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_18470.BeaconSeparation

/-!
# Single-Integrator Agent with Constant-Velocity and Bounded-Velocity Moving Beacons

This module formalizes Sections 3.2.1 and 3.2.2 (Theorems 4 and 5) of Le-Phan, Nguyen, Ahn, and
Trinh (`arXiv:2410.18470v1`, `lines 548-600`) for a single-integrator agent `p'(t) = u(t)`
tracking beacons moving with a common velocity `v*(t)`:

1. **Constant-velocity PI bearing-only control (Theorem 4, ,
   Eq. `(24)`)**:
   - `BeaconConfig.piLyap`: `V(t) = V₀(p(t) - t • v*) + (1 / (2 k)) ‖v̂(t) - v*‖²`.
   - `BeaconConfig.hasDerivAt_piLyap`, `BeaconConfig.piLyap_le_initial`,
     `BeaconConfig.norm_sub_moving_le_of_piControl`.
   - `BeaconConfig.tendsto_of_piControl` and `BeaconConfig.tendsto_fermatWeberPoint_of_piControl`:
     under collision avoidance `p(t) - t • v* ≠ p_i` alone (automatic uniform beacon separation
     via `BeaconSeparation.exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum`),
     `p(t) - (p*(0) + t • v*) → 0` and `v̂(t) → v*`.
2. **Bounded-velocity Filippov sliding-mode control (Theorem 5,
   , Eq. `(26)`)**:
   - `BeaconConfig.filippovSMCControlSet`:
     `U_{SMC}(k, β, δ) = { k • gradControl δ + β • η | η ∈ Sgn(gradControl δ) }`.
   - `BeaconConfig.relError_ac_and_ae_deriv_of_smcSol`: shared AC/Filippov derivative helper.
   - `BeaconConfig.norm_sub_moving_le_of_boundedSMC`: uniform error bound under `η_v < β`, `k ≥ 0`.
   - `BeaconConfig.tendsto_of_boundedSMC` and `BeaconConfig.tendsto_fermatWeberPoint_of_boundedSMC`:
     global asymptotic tracking `p(t) - (p*(0) + c(t)) → 0` from `p(t) - c(t) ≠ p_i` alone.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.piLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.hasDerivAt_piLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.piLyap_le_initial`
- `Papers.arxiv_2410_18470.BeaconConfig.norm_sub_moving_le_of_piControl`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_piControl`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_fermatWeberPoint_of_piControl`
- `Papers.arxiv_2410_18470.BeaconConfig.filippovSMCControlSet`
- `Papers.arxiv_2410_18470.BeaconConfig.relError_ac_and_ae_deriv_of_smcSol`
- `Papers.arxiv_2410_18470.BeaconConfig.norm_sub_moving_le_of_boundedSMC`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_boundedSMC`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_fermatWeberPoint_of_boundedSMC`

## Source correspondence

- `autosam.tex`:
  - Section 3.2.1 & Theorem 4 (, `lines 548-571`, Eq. `(24)`):
    `BeaconConfig.piLyap`, `BeaconConfig.hasDerivAt_piLyap`, `BeaconConfig.piLyap_le_initial`,
    `BeaconConfig.norm_sub_moving_le_of_piControl`, `BeaconConfig.tendsto_of_piControl`,
    `BeaconConfig.tendsto_fermatWeberPoint_of_piControl`.
  - Section 3.2.2 & Theorem 5 (, `lines 572-600`,
    Eq. `(26)`): `BeaconConfig.filippovSMCControlSet`,
    `BeaconConfig.relError_ac_and_ae_deriv_of_smcSol`,
    `BeaconConfig.norm_sub_moving_le_of_boundedSMC`, `BeaconConfig.tendsto_of_boundedSMC`,
    `BeaconConfig.tendsto_fermatWeberPoint_of_boundedSMC`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-! ### Constant-Velocity PI Bearing-Only Control (Theorem 4, Eq. `(24)`) -/

/-- Composite Lyapunov function `V(t) = V₀(p(t) - t • v*) + (1 / (2 k)) ‖v̂(t) - v*‖²`
for the constant-velocity PI controller Eq. `(24)` (`autosam.tex`, line 561). -/
@[expose] noncomputable def piLyap (pStar₀ vStar : EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (p vHat : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  cfg.bearingLyap pStar₀ (p - t • vStar) + (1 / (2 * k)) * ‖vHat - vStar‖ ^ 2

theorem piLyap_def (pStar₀ vStar : EuclideanSpace ℝ (Fin d)) (k : ℝ)
    (p vHat : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cfg.piLyap pStar₀ vStar k p vHat t =
      cfg.bearingLyap pStar₀ (p - t • vStar) + (1 / (2 * k)) * ‖vHat - vStar‖ ^ 2 := rfl

theorem bearingLyap_le_piLyap {k : ℝ} (hk : 0 < k) (pStar₀ vStar : EuclideanSpace ℝ (Fin d))
    (p vHat : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    cfg.bearingLyap pStar₀ (p - t • vStar) ≤ cfg.piLyap pStar₀ vStar k p vHat t := by
  rw [piLyap_def]
  have h2 : 0 ≤ (1 / (2 * k)) * ‖vHat - vStar‖ ^ 2 := by positivity
  linarith

theorem piLyap_nonneg {k : ℝ} (hk : 0 < k) (pStar₀ vStar : EuclideanSpace ℝ (Fin d))
    (p vHat : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ cfg.piLyap pStar₀ vStar k p vHat t :=
  (cfg.bearingLyap_nonneg pStar₀ (p - t • vStar)).trans
    (cfg.bearingLyap_le_piLyap hk pStar₀ vStar p vHat t)

/-- Time derivative `V'(t) = -‖∑ i, ω_i • g_i(p(t) - t • v*)‖²` along Eq. `(24)`
(`autosam.tex`, lines 564–568). -/
theorem hasDerivAt_piLyap {pStar₀ vStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {k : ℝ} (hk : 0 < k)
    {p vHat : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t)
    (hvHat : HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t)
    (hne : ∀ i, p t - t • vStar ≠ cfg.pos i) :
    HasDerivAt (fun s ↦ cfg.piLyap pStar₀ vStar k (p s) (vHat s) s)
      (-‖cfg.gradControl (p t - t • vStar)‖ ^ 2) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ s • vStar) vStar t := by
    simpa using (hasDerivAt_id' t).smul_const vStar
  have h1 := cfg.hasDerivAt_bearingLyap heq hp hc hne
  rw [← gradControl_def] at h1
  have h2 := (hasDerivAt_half_norm_sq vStar hvHat).const_mul (1 / k)
  convert h1.add h2 using 1
  · ext s; simp only [Pi.add_apply, piLyap_def]; ring
  · have hinner1 : ⟪cfg.gradControl (p t - t • vStar),
        vStar - (cfg.gradControl (p t - t • vStar) + vHat t)⟫_ℝ =
        ⟪cfg.gradControl (p t - t • vStar), vStar - vHat t⟫_ℝ -
          ‖cfg.gradControl (p t - t • vStar)‖ ^ 2 := by
      have hsplit : vStar - (cfg.gradControl (p t - t • vStar) + vHat t) =
          (vStar - vHat t) - cfg.gradControl (p t - t • vStar) := by abel
      rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
    have hinner2 : (1 / k) * ⟪vHat t - vStar, k • cfg.gradControl (p t - t • vStar)⟫_ℝ =
        ⟪cfg.gradControl (p t - t • vStar), vHat t - vStar⟫_ℝ := by
      rw [real_inner_smul_right, one_div, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul,
        real_inner_comm]
    rw [hinner1, hinner2, sub_add_eq_add_sub, ← inner_add_right]
    have hzero : (vStar - vHat t) + (vHat t - vStar) = 0 := by abel
    rw [hzero, inner_zero_right, zero_sub]

/-- Nonincrease of `piLyap` along collision-free solutions of Eq. `(24)`. -/
theorem piLyap_le_initial {pStar₀ vStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {k : ℝ} (hk : 0 < k)
    {p vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t)
    (hvHat : ∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t - t • vStar ≠ cfg.pos i)
    {t : ℝ} (ht : 0 ≤ t) :
    cfg.piLyap pStar₀ vStar k (p t) (vHat t) t ≤ cfg.piLyap pStar₀ vStar k (p 0) (vHat 0) 0 := by
  let V : ℝ → ℝ := fun s ↦ cfg.piLyap pStar₀ vStar k (p s) (vHat s) s
  let V' : ℝ → ℝ := fun s ↦ -‖cfg.gradControl (p s - s • vStar)‖ ^ 2
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s :=
    fun s hs ↦ (cfg.hasDerivAt_piLyap heq hk (hp s hs) (hvHat s hs) (hne s hs)).hasDerivWithinAt
  have hVcont : ContinuousOn V (Set.Ici (0 : ℝ)) := fun s hs ↦
    (cfg.hasDerivAt_piLyap heq hk (hp s hs) (hvHat s hs) (hne s hs)).continuousAt.continuousWithinAt
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(0 : ℝ) * V s := fun s _ ↦ by
    dsimp only [V']; rw [neg_zero, zero_mul, neg_nonpos]; exact sq_nonneg _
  simpa [V] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hVcont hVd hle ht

/-- Uniform boundedness of the tracking error `p(t) - (p*(0) + t • v*)` under Eq. `(24)`. -/
theorem norm_sub_moving_le_of_piControl [NeZero d] {pStar₀ vStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {k : ℝ} (hk : 0 < k)
    {p vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t)
    (hvHat : ∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t - t • vStar ≠ cfg.pos i)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖p t - (pStar₀ + t • vStar)‖ ≤
      quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue
        (cfg.maxEqDist pStar₀) (cfg.piLyap pStar₀ vStar k (p 0) (vHat 0) 0) := by
  have hsub : p t - (pStar₀ + t • vStar) = (p t - t • vStar) - pStar₀ := by abel
  rw [hsub]
  refine cfg.norm_sub_le_quadBoundRoot hne₀ (cfg.piLyap_nonneg hk pStar₀ vStar (p 0) (vHat 0) 0) ?_
  exact (cfg.bearingLyap_le_piLyap hk pStar₀ vStar (p t) (vHat t) t).trans
    (cfg.piLyap_le_initial heq hk hp hvHat hne ht)

/-- **Theorem 4** (, `autosam.tex:558-571`, Eq. `(24)`):
when beacons move with constant velocity `v*`, under any collision-free solution of the PI
control law Eq. `(24)`, `p(t) - (p*(0) + t • v*) → 0` and `v̂(t) → v*` as `t → ∞`. -/
theorem tendsto_of_piControl [NeZero d] {pStar₀ vStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {k : ℝ} (hk : 0 < k)
    {p vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t)
    (hvHat : ∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t - t • vStar ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (pStar₀ + t • vStar)) atTop (𝓝 0) ∧
      Tendsto vHat atTop (𝓝 vStar) := by
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ p t - t • vStar
  let s : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ cfg.gradControl (δ t)
  let V : ℝ → ℝ := fun t ↦ cfg.piLyap pStar₀ vStar k (p t) (vHat t) t
  let V₀ : ℝ := V 0
  have hV₀_nonneg : 0 ≤ V₀ := cfg.piLyap_nonneg hk pStar₀ vStar (p 0) (vHat 0) 0
  have hV_le_V₀ : ∀ t ≥ 0, V t ≤ V₀ := fun t ht ↦ cfg.piLyap_le_initial heq hk hp hvHat hne ht
  have hδ_deriv : ∀ t ≥ 0, HasDerivAt δ (s t + (vHat t - vStar)) t := by
    intro t ht
    have hc : HasDerivAt (fun r : ℝ ↦ r • vStar) vStar t := by
      simpa using (hasDerivAt_id' t).smul_const vStar
    convert (hp t ht).sub hc using 1
    dsimp only [s, δ]; abel
  have hδ_cont : ContinuousOn δ (Set.Ici 0) :=
    fun t ht ↦ (hδ_deriv t ht).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn s (Set.Ici 0) := by
    have hfn : s = fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i :=
      funext fun t ↦ cfg.gradControl_def (δ t)
    rw [hfn]; exact cfg.continuousOn_sum_bearing_of_ne hδ_cont hne
  have hVd : ∀ t ≥ 0, HasDerivAt V (-‖s t‖ ^ 2) t :=
    fun t ht ↦ cfg.hasDerivAt_piLyap heq hk (hp t ht) (hvHat t ht) (hne t ht)
  have hl2_s : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, ‖s t‖ ^ 2 ≤ V₀ := by
    intro T hT
    have hcont_sq : ContinuousOn (fun t ↦ ‖s t‖ ^ 2) (Set.Icc 0 T) :=
      (hs_cont.mono Set.Icc_subset_Ici_self).norm.pow 2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hVd t (by rw [Set.uIcc_of_le hT] at ht; exact ht.1))
      (hcont_sq.neg.intervalIntegrable_of_Icc hT)
    rw [intervalIntegral.integral_neg] at hftc
    have hVT : 0 ≤ V T := cfg.piLyap_nonneg hk pStar₀ vStar (p T) (vHat T) T
    linarith
  let W_tot : ℝ := ∑ i : Fin n, cfg.weight i
  have hW_nonneg : 0 ≤ W_tot := Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le
  let M_δ : ℝ := W_tot + Real.sqrt (2 * k * V₀)
  have hM_δ_nonneg : 0 ≤ M_δ := by dsimp only [M_δ]; positivity
  have hδ_deriv_bound : ∀ t ≥ 0, ‖s t + (vHat t - vStar)‖ ≤ M_δ := by
    intro t ht
    have hs_le : ‖s t‖ ≤ W_tot := cfg.norm_gradControl_le (δ t)
    have hv_sq : ‖vHat t - vStar‖ ^ 2 ≤ 2 * k * V₀ := by
      have h1 : (1 / (2 * k)) * ‖vHat t - vStar‖ ^ 2 ≤ V t := by
        dsimp only [V]; rw [piLyap_def]; linarith [cfg.bearingLyap_nonneg pStar₀ (δ t)]
      have h2 := h1.trans (hV_le_V₀ t ht)
      have hk2 : 0 < 2 * k := by positivity
      have h3 := (div_le_iff₀' hk2).mp (by simpa [one_div, div_eq_inv_mul] using h2)
      linarith
    have hv_le : ‖vHat t - vStar‖ ≤ Real.sqrt (2 * k * V₀) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hv_sq
    calc
      ‖s t + (vHat t - vStar)‖ ≤ ‖s t‖ + ‖vHat t - vStar‖ := norm_add_le _ _
      _ ≤ M_δ := by dsimp only [M_δ]; linarith
  have hδ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ‖δ t₁ - δ t₂‖ ≤ M_δ * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hδ_deriv r hr).hasDerivWithinAt) hδ_deriv_bound ht₂ ht₁
  obtain ⟨ε, hε, hdist⟩ := cfg.exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum
    (cfg.subgradientCondition_of_ne_of_eq hne₀ heq) hM_δ_nonneg hδ_lip hne
    (fun T hT ↦ by simpa [s, gradControl_def] using hl2_s T hT)
  let M_s : ℝ := (W_tot * (2 / ε)) * M_δ
  have hM_s_nn : 0 ≤ M_s := by dsimp only [M_s]; positivity
  let K_s : ℝ≥0 := ⟨M_s, hM_s_nn⟩
  have hs_lip : ∀ T > 0, LipschitzOnWith K_s s (Set.Icc 0 T) := by
    intro T _
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq]
    calc
      ‖s t₁ - s t₂‖ ≤ (W_tot * (2 / ε)) * ‖δ t₁ - δ t₂‖ :=
        cfg.norm_gradControl_sub_le_of_dist_ge hε (hdist t₁ ht₁.1) (hdist t₂ ht₂.1)
      _ ≤ (W_tot * (2 / ε)) * (M_δ * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left (hδ_lip t₁ ht₁.1 t₂ ht₂.1) (by positivity)
      _ = (K_s : ℝ) * |t₁ - t₂| := by
          change (W_tot * (2 / ε)) * (M_δ * |t₁ - t₂|) = M_s * |t₁ - t₂|
          dsimp only [M_s]; ring
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd hM_s_nn
      (fun T hT ↦ let ⟨v, hv, hrep, hae⟩ :=
        ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le (hs_lip T hT)
        ⟨v, hv, hrep, hae.mono fun _ h ↦ h.2⟩)
      hl2_s
  let M_rad := quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue
    (cfg.maxEqDist pStar₀) V₀
  have hδ_bound : ∀ t ≥ 0, ‖δ t - pStar₀‖ ≤ M_rad := fun t ht ↦ by
    have h1 := cfg.norm_sub_moving_le_of_piControl hne₀ heq hk hp hvHat hne ht
    have hsub : p t - (pStar₀ + t • vStar) = δ t - pStar₀ := by dsimp only [δ]; abel
    rwa [hsub] at h1
  have hδ_sub_tendsto : Tendsto (fun t ↦ δ t - pStar₀) atTop (𝓝 0) :=
    cfg.tendsto_sub_eq_zero_of_gradControl_tendsto_zero hne₀ heq hδ_bound hs_tendsto
  have hδ_tendsto : Tendsto δ atTop (𝓝 pStar₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hδ_sub_tendsto)
  refine ⟨?_, ?_⟩
  · have hfn : (fun t ↦ p t - (pStar₀ + t • vStar)) = (fun t ↦ δ t - pStar₀) :=
      funext fun t ↦ by dsimp only [δ]; abel
    rw [hfn]
    exact hδ_sub_tendsto
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [Metric.tendsto_atTop] at hδ_tendsto hs_tendsto ⊢
    intro η hη
    obtain ⟨T₁, hT₁⟩ := hδ_tendsto (η / 4) (by positivity)
    obtain ⟨T₂, hT₂⟩ := hs_tendsto (η / (2 * (1 + k))) (by positivity)
    refine ⟨max 0 (max T₁ T₂), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have ht2 : T₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have ht_le : t ≤ t + 1 := by linarith
    have hv_cont_icc : ContinuousOn vHat (Set.Icc t (t + 1)) :=
      fun u hu ↦ (hvHat u (ht0.trans hu.1)).continuousAt.continuousWithinAt
    have hcont_i : ContinuousOn (fun u ↦ s u + (vHat u - vStar)) (Set.Icc t (t + 1)) :=
      (hs_cont.mono fun _ (hu : _ ∈ Set.Icc t (t + 1)) ↦ ht0.trans hu.1).add
        (hv_cont_icc.sub continuousOn_const)
    have hδ_int : δ (t + 1) - δ t = ∫ u in t..(t + 1), (s u + (vHat u - vStar)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by rw [Set.uIcc_of_le ht_le] at hu; exact hδ_deriv u (ht0.trans hu.1))
        (hcont_i.intervalIntegrable_of_Icc ht_le)).symm
    have hv_rep : vHat t - vStar =
        (δ (t + 1) - δ t) - ∫ u in t..(t + 1), (s u + (vHat u - vHat t)) := by
      have hconst_int : ∫ _u in t..(t + 1), (vHat t - vStar) = vHat t - vStar := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      have hint_sum : ∫ u in t..(t + 1), (s u + (vHat u - vStar)) =
          (∫ _u in t..(t + 1), (vHat t - vStar)) +
            ∫ u in t..(t + 1), (s u + (vHat u - vHat t)) := by
        have hcont1 : IntervalIntegrable (fun _ : ℝ ↦ vHat t - vStar) volume t (t + 1) :=
          intervalIntegrable_const
        have hcont2 : IntervalIntegrable (fun u ↦ s u + (vHat u - vHat t)) volume t (t + 1) :=
          ((hs_cont.mono fun _ (hu : _ ∈ Set.Icc t (t + 1)) ↦ ht0.trans hu.1).add
            (hv_cont_icc.sub continuousOn_const)).intervalIntegrable_of_Icc ht_le
        rw [← intervalIntegral.integral_add hcont1 hcont2]
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by abel)
      rw [hδ_int, hint_sum, hconst_int]; abel
    have hδ_diff_lt : ‖δ (t + 1) - δ t‖ < η / 2 := by
      have h1 : ‖δ (t + 1) - pStar₀‖ < η / 4 := by
        simpa [dist_eq_norm] using hT₁ (t + 1) (by linarith)
      have h2 : ‖δ t - pStar₀‖ < η / 4 := by simpa [dist_eq_norm] using hT₁ t ht1
      calc
        ‖δ (t + 1) - δ t‖ ≤ ‖δ (t + 1) - pStar₀‖ + ‖pStar₀ - δ t‖ :=
          norm_sub_le_norm_sub_add_norm_sub (δ (t + 1)) pStar₀ (δ t)
        _ = ‖δ (t + 1) - pStar₀‖ + ‖δ t - pStar₀‖ := by rw [norm_sub_rev pStar₀ (δ t)]
        _ < η / 4 + η / 4 := add_lt_add h1 h2
        _ = η / 2 := by ring
    have hint_bound : ‖∫ u in t..(t + 1), (s u + (vHat u - vHat t))‖ ≤ η / 2 := by
      have hpt : ∀ u ∈ Set.Icc t (t + 1), ‖s u + (vHat u - vHat t)‖ ≤ η / 2 := by
        intro u hu
        have hs_u : ‖s u‖ ≤ η / (2 * (1 + k)) := by
          simpa [dist_zero_right] using (hT₂ u (ht2.trans hu.1)).le
        have hv_u : ‖vHat u - vHat t‖ ≤ k * (η / (2 * (1 + k))) := by
          have hcont_ks : ContinuousOn (fun r ↦ k • s r) (Set.Icc t u) :=
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ k) (Set.Icc t u)).smul
              (hs_cont.mono fun _ (hr : _ ∈ Set.Icc t u) ↦ ht0.trans hr.1)
          have hv_int : vHat u - vHat t = ∫ r in t..u, k • s r :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun r hr ↦ by
                rw [Set.uIcc_of_le hu.1] at hr; exact hvHat r (ht0.trans hr.1))
              (hcont_ks.intervalIntegrable_of_Icc hu.1)).symm
          rw [hv_int]
          have hnorm_ks : ∀ r ∈ Set.uIoc t u, ‖k • s r‖ ≤ k * (η / (2 * (1 + k))) := by
            intro r hr
            rw [Set.uIoc_of_le hu.1] at hr
            rw [norm_smul, Real.norm_of_nonneg hk.le]
            refine mul_le_mul_of_nonneg_left ?_ hk.le
            simpa [dist_zero_right] using (hT₂ r (ht2.trans hr.1.le)).le
          calc
            ‖∫ r in t..u, k • s r‖ ≤ (k * (η / (2 * (1 + k)))) * |u - t| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hnorm_ks
            _ ≤ (k * (η / (2 * (1 + k)))) * 1 := by
              rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
              exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
            _ = k * (η / (2 * (1 + k))) := mul_one _
        calc
          ‖s u + (vHat u - vHat t)‖ ≤ ‖s u‖ + ‖vHat u - vHat t‖ := norm_add_le _ _
          _ ≤ η / (2 * (1 + k)) + k * (η / (2 * (1 + k))) := add_le_add hs_u hv_u
          _ = η / 2 := by
              have h1k : 1 + k ≠ 0 := by linarith
              field_simp [h1k]
      calc
        ‖∫ u in t..(t + 1), (s u + (vHat u - vHat t))‖
            ≤ (η / 2) * |(t + 1) - t| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
                rw [Set.uIoc_of_le ht_le] at hu; exact hpt u (Set.Ioc_subset_Icc_self hu)
        _ = η / 2 := by simp
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), hv_rep]
    exact (norm_sub_le (δ (t + 1) - δ t)
      (∫ u in t..(t + 1), (s u + (vHat u - vHat t)))).trans_lt
        ((add_lt_add_of_lt_of_le hδ_diff_lt hint_bound).trans_eq (add_halves η))

/-- **Theorem 4** specialized to the moving Fermat–Weber point
`(cfg.translate (t • v*)).fermatWeberPoint _ = cfg.fermatWeberPoint hsub + t • v*`. -/
theorem tendsto_fermatWeberPoint_of_piControl
    (hsub : cfg.SubgradientCondition) {vStar : EuclideanSpace ℝ (Fin d)}
    {k : ℝ} (hk : 0 < k) {p vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t)
    (hvHat : ∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t)
    (hne : ∀ t ≥ 0, ∀ i, p t - t • vStar ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (cfg.fermatWeberPoint hsub + t • vStar)) atTop (𝓝 0) ∧
      Tendsto vHat atTop (𝓝 vStar) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_piControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hk hp hvHat hne

/-! ### Bounded-Velocity Filippov Sliding-Mode Control (Theorem 5, Eq. `(26)`) -/

/-- Set-valued Filippov sliding-mode control input
`U_{SMC}(k, β, δ) = { k • gradControl δ + β • η | η ∈ K[sgn](gradControl δ) }`
(`autosam.tex`, Eq. `(26)`). -/
@[expose] noncomputable def filippovSMCControlSet (k β : ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∃ η ∈ ODE.euclideanSetValuedSgn (cfg.gradControl δ),
    u = k • cfg.gradControl δ + β • η}

theorem filippovSMCControlSet_def (k β : ℝ) (δ : EuclideanSpace ℝ (Fin d)) :
    cfg.filippovSMCControlSet k β δ =
      {u | ∃ η ∈ ODE.euclideanSetValuedSgn (cfg.gradControl δ),
        u = k • cfg.gradControl δ + β • η} := rfl

@[simp, grind =]
theorem mem_filippovSMCControlSet_iff {k β : ℝ} {δ u : EuclideanSpace ℝ (Fin d)} :
    u ∈ cfg.filippovSMCControlSet k β δ ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn (cfg.gradControl δ),
        u = k • cfg.gradControl δ + β • η := Iff.rfl

/-- Absolute continuity, uniform `L^∞` derivative bound, and a.e. Filippov selection for the
relative position error `p(t) - c(t)` along Eq. `(26)` or `(28)`. -/
theorem relError_ac_and_ae_deriv_of_smcSol
    {k : ℝ} {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Set.Ici 0))
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t) (hv_cont : ContinuousOn vStar (Set.Ici 0))
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p)
    {T : ℝ} (hT : 0 < T) :
    ∃ (w : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ), 0 ≤ M ∧
      IntervalIntegrable w volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, p t - c t = (p 0 - c 0) + ∫ s in (0 : ℝ)..t, w s) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        HasDerivAt (fun s ↦ p s - c s) (w t) t ∧ ‖w t‖ ≤ M ∧
          ∃ η ∈ ODE.euclideanSetValuedSgn (cfg.gradControl (p t - c t)),
            w t = k • cfg.gradControl (p t - c t) + β t • η - vStar t) := by
  obtain ⟨u, hu_int, hrep_p, hae_u⟩ := hp.2 T hT
  have hv_int : IntervalIntegrable vStar volume 0 T :=
    (hv_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hrep_c : ∀ t ∈ Set.Icc 0 T, c t = c 0 + ∫ s in (0 : ℝ)..t, vStar s := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Ici (0 : ℝ) := fun _ hr ↦ hr.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by rw [Set.uIcc_of_le ht.1] at hs; exact hc s (hsub hs))
      ((hv_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
    rw [hftc, add_sub_cancel]
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ u s - vStar s
  have hrep_δ : ∀ t ∈ Set.Icc 0 T, p t - c t = (p 0 - c 0) + ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le])
    rw [hrep_p t ht, hrep_c t ht,
      intervalIntegral.integral_sub (hu_int.mono_set hsub) (hv_int.mono_set hsub)]
    abel
  obtain ⟨B_β, hB_β⟩ := (isCompact_Icc.image_of_continuousOn
    (hβ_cont.mono Set.Icc_subset_Ici_self)).isBounded.exists_norm_le
  obtain ⟨B_v, hB_v⟩ := (isCompact_Icc.image_of_continuousOn
    (hv_cont.mono Set.Icc_subset_Ici_self)).isBounded.exists_norm_le
  let W_tot := ∑ i : Fin n, cfg.weight i
  let M : ℝ := |k| * W_tot + max 0 B_β * Real.sqrt (Fintype.card (Fin d)) + max 0 B_v
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le
  have hM_nn : 0 ≤ M := add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) hW_nn)
      (mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)))
    (le_max_left _ _)
  refine ⟨w, M, hM_nn, hu_int.sub hv_int, hrep_δ, ?_⟩
  filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le (hu_int.sub hv_int) hrep_δ,
    hae_u, ae_restrict_mem measurableSet_Icc] with t hdt hu_mem ht_mem
  obtain ⟨η, hη_mem, hu_eq⟩ := cfg.mem_filippovSMCControlSet_iff.mp hu_mem
  have hw_eq : w t = k • cfg.gradControl (p t - c t) + β t • η - vStar t := by
    dsimp only [w]; rw [hu_eq]
  have hβ_le : |β t| ≤ max 0 B_β := (hB_β (β t) ⟨t, ht_mem, rfl⟩).trans (le_max_right 0 B_β)
  have hv_le : ‖vStar t‖ ≤ max 0 B_v := (hB_v (vStar t) ⟨t, ht_mem, rfl⟩).trans (le_max_right 0 B_v)
  have hη_le : ‖η‖ ≤ Real.sqrt (Fintype.card (Fin d)) :=
    ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη_mem
  have hnorm_le : ‖w t‖ ≤ M := by
    rw [hw_eq]
    calc
      ‖k • cfg.gradControl (p t - c t) + β t • η - vStar t‖
          ≤ ‖k • cfg.gradControl (p t - c t)‖ + ‖β t • η‖ + ‖vStar t‖ := by
            linarith [norm_sub_le (k • cfg.gradControl (p t - c t) + β t • η) (vStar t),
              norm_add_le (k • cfg.gradControl (p t - c t)) (β t • η)]
      _ = |k| * ‖cfg.gradControl (p t - c t)‖ + |β t| * ‖η‖ + ‖vStar t‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |k| * W_tot + max 0 B_β * Real.sqrt (Fintype.card (Fin d)) + max 0 B_v := by
            gcongr; exact cfg.norm_gradControl_le _
  exact ⟨hdt, hnorm_le, η, hη_mem, hw_eq⟩

private lemma smc_relError_ae_norm_le_unif [NeZero d] {k β η_v M : ℝ} (hk : 0 ≤ k)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hae_δ : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      HasDerivAt (fun s ↦ p s - c s) (w t) t ∧ ‖w t‖ ≤ M ∧
        ∃ η ∈ ODE.euclideanSetValuedSgn (cfg.gradControl (p t - c t)),
          w t = k • cfg.gradControl (p t - c t) + β • η - vStar t) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ‖w t‖ ≤ k * (∑ i : Fin n, cfg.weight i) + |β| * Real.sqrt (Fintype.card (Fin d)) +
        η_v * Real.sqrt (Fintype.card (Fin d)) := by
  filter_upwards [hae_δ, ae_restrict_mem measurableSet_Icc] with t ⟨_, _, η, hη_mem, hweq⟩ ht_mem
  rw [hweq]
  have hη_le : ‖η‖ ≤ Real.sqrt (Fintype.card (Fin d)) :=
    ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη_mem
  have hv_le : ‖vStar t‖ ≤ η_v * Real.sqrt (Fintype.card (Fin d)) := by
    have hsq_le : ‖vStar t‖ ^ 2 ≤ (η_v * Real.sqrt (Fintype.card (Fin d))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc
        ∑ j : Fin d, ‖(vStar t).ofLp j‖ ^ 2
            ≤ ∑ _j : Fin d, η_v ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bound t ht_mem.1 j) 2
        _ = η_v ^ 2 * (Fintype.card (Fin d) : ℝ) := by simp [mul_comm]
    exact le_of_sq_le_sq hsq_le (mul_nonneg (le_trans (abs_nonneg _) (hv_bound t ht_mem.1
      ⟨0, NeZero.pos d⟩)) (Real.sqrt_nonneg _))
  calc
    ‖k • cfg.gradControl (p t - c t) + β • η - vStar t‖
        ≤ ‖k • cfg.gradControl (p t - c t)‖ + ‖β • η‖ + ‖vStar t‖ := by
          linarith [norm_sub_le (k • cfg.gradControl (p t - c t) + β • η) (vStar t),
            norm_add_le (k • cfg.gradControl (p t - c t)) (β • η)]
    _ = k * ‖cfg.gradControl (p t - c t)‖ + |β| * ‖η‖ + ‖vStar t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hk, Real.norm_eq_abs]
    _ ≤ k * (∑ i : Fin n, cfg.weight i) + |β| * Real.sqrt (Fintype.card (Fin d)) +
          η_v * Real.sqrt (Fintype.card (Fin d)) := by
          gcongr; exact cfg.norm_gradControl_le _

/-- **Theorem 5** (, `autosam.tex:580-600`, Eq. `(26)`):
uniform boundedness `V₀(p(t) - c(t)) ≤ V₀(p(0))` and
`‖p(t) - (p*(0) + c(t))‖ ≤ quadBoundRoot λ_min(M*) (max_i d_i*) V₀(p(0))` along Eq. `(26)`. -/
theorem norm_sub_moving_le_of_boundedSMC [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {k β η_v : ℝ} (hk : 0 ≤ k) (hβ : η_v < β)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc0 : c 0 = 0) (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t)
    (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p)
    (hne : ∀ t ≥ 0, ∀ i, p t - c t ≠ cfg.pos i)
    {t : ℝ} (ht : 0 ≤ t) :
    cfg.bearingLyap pStar₀ (p t - c t) ≤ cfg.bearingLyap pStar₀ (p 0) ∧
      ‖p t - (pStar₀ + c t)‖ ≤
        quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue
          (cfg.maxEqDist pStar₀) (cfg.bearingLyap pStar₀ (p 0)) := by
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ p s - c s
  let s : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ cfg.gradControl (δ r)
  let V : ℝ → ℝ := fun r ↦ cfg.bearingLyap pStar₀ (δ r)
  have hV_le : V t ≤ V 0 := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact le_rfl
    · obtain ⟨w, M, hM_nn, hw_int, hrep_δ, hae_δ⟩ :=
        cfg.relError_ac_and_ae_deriv_of_smcSol continuousOn_const hc hv_cont hp ht_pos
      have hlip_δ : LipschitzOnWith ⟨M, hM_nn⟩ δ (Set.Icc 0 t) :=
        ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hw_int hrep_δ
          (hae_δ.mono fun _ h ↦ h.2.1)
      have hVac :=
        cfg.isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn pStar₀ hM_nn ht_pos hlip_δ
      have hae_nonpos : ∀ᵐ r ∂(volume.restrict (Set.Icc 0 t)), deriv V r ≤ 0 := by
        filter_upwards [hae_δ, ae_restrict_mem measurableSet_Icc] with
            r ⟨hdr, _, η, hη_mem, hweq⟩ hr_mem
        have hp_r : HasDerivAt p (w r + vStar r) r := by
          convert hdr.add (hc r hr_mem.1) using 1; ext u; simp
        have hVd := cfg.hasDerivAt_bearingLyap heq hp_r (hc r hr_mem.1) (hne r hr_mem.1)
        rw [hVd.deriv, ← gradControl_def]
        have hsub_v : vStar r - (w r + vStar r) = vStar r - (k • s r + β • η) := by
          rw [hweq]; dsimp only [s, δ]; abel
        change ⟪s r, vStar r - (w r + vStar r)⟫_ℝ ≤ 0
        rw [hsub_v, inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq,
          ODE.inner_of_mem_euclideanSetValuedSgn hη_mem]
        have hv_in := inner_le_sum_abs_mul_of_coord_le (s r) (vStar r) (hv_bound r hr_mem.1)
        have hl1_nn : 0 ≤ ∑ j : Fin d, |(s r).ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith [sq_nonneg ‖s r‖]
      exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht_pos.le hVac hae_nonpos
  have hV0_eq : V 0 = cfg.bearingLyap pStar₀ (p 0) := by simp [V, δ, hc0]
  rw [hV0_eq] at hV_le
  refine ⟨hV_le, ?_⟩
  have hsub : p t - (pStar₀ + c t) = δ t - pStar₀ := by dsimp only [δ]; abel
  rw [hsub]
  exact cfg.norm_sub_le_quadBoundRoot hne₀ (cfg.bearingLyap_nonneg pStar₀ (p 0)) hV_le

/-- **Theorem 5** (, `autosam.tex:580-600`, Eq. `(26)`):
under collision avoidance `p(t) - c(t) ≠ p_i` alone (with automatic uniform separation from
`BeaconSeparation.exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum`),
`p(t) - (p*(0) + c(t)) → 0` as `t → ∞`. -/
theorem tendsto_of_boundedSMC [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {k β η_v : ℝ} (hk : 0 ≤ k) (hβ : η_v < β)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc0 : c 0 = 0) (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t)
    (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p)
    (hne : ∀ t ≥ 0, ∀ i, p t - c t ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (pStar₀ + c t)) atTop (𝓝 0) := by
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ p r - c r
  let s : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ cfg.gradControl (δ r)
  let V : ℝ → ℝ := fun r ↦ cfg.bearingLyap pStar₀ (δ r)
  let V₀ : ℝ := cfg.bearingLyap pStar₀ (p 0)
  have hV₀_nonneg : 0 ≤ V₀ := cfg.bearingLyap_nonneg pStar₀ (p 0)
  let W_tot : ℝ := ∑ i : Fin n, cfg.weight i
  have hW_pos : 0 < W_tot :=
    Finset.sum_pos (fun i _ ↦ cfg.weight_pos i)
      ⟨⟨0, by have := cfg.three_le_n; omega⟩, Finset.mem_univ _⟩
  let c_diss : ℝ := (β - η_v) / W_tot
  have hc_diss_pos : 0 < c_diss := div_pos (sub_pos.mpr hβ) hW_pos
  have hδ_cont : ContinuousOn δ (Set.Ici 0) :=
    hp.1.sub fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt
  have hs_cont : ContinuousOn s (Set.Ici 0) := by
    have hfn : s = fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i :=
      funext fun t ↦ cfg.gradControl_def (δ t)
    rw [hfn]; exact cfg.continuousOn_sum_bearing_of_ne hδ_cont hne
  have hl2_s : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, ‖s t‖ ^ 2 ≤ V₀ / c_diss := by
    intro T hT
    rcases hT.eq_or_lt with rfl | hT_pos
    · simp [div_nonneg hV₀_nonneg hc_diss_pos.le]
    · obtain ⟨w, M, hM_nn, hw_int, hrep_δ, hae_δ⟩ :=
        cfg.relError_ac_and_ae_deriv_of_smcSol continuousOn_const hc hv_cont hp hT_pos
      have hlip_δ : LipschitzOnWith ⟨M, hM_nn⟩ δ (Set.Icc 0 T) :=
        ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hw_int hrep_δ
          (hae_δ.mono fun _ h ↦ h.2.1)
      obtain ⟨vV, hvV_int, hrep_V⟩ :=
        cfg.isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn pStar₀ hM_nn hT_pos hlip_δ
      have hsq_int : IntervalIntegrable (fun t ↦ -c_diss * ‖s t‖ ^ 2) volume 0 T :=
        (((hs_cont.mono Set.Icc_subset_Ici_self).norm.pow 2).const_mul
          (-c_diss)).intervalIntegrable_of_Icc hT_pos.le
      have hvV_le : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), vV t ≤ -c_diss * ‖s t‖ ^ 2 := by
        filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_pos.le hvV_int hrep_V,
          hae_δ, ae_restrict_mem measurableSet_Icc] with t hdtV ⟨hdr, _, η, hη_mem, hweq⟩ ht_mem
        have hp_t : HasDerivAt p (w t + vStar t) t := by
          convert hdr.add (hc t ht_mem.1) using 1; ext u; simp
        have hVd := cfg.hasDerivAt_bearingLyap heq hp_t (hc t ht_mem.1) (hne t ht_mem.1)
        rw [← hdtV.deriv, hVd.deriv, ← gradControl_def]
        have hsub_v : vStar t - (w t + vStar t) = vStar t - (k • s t + β • η) := by
          rw [hweq]; dsimp only [s, δ]; abel
        change ⟪s t, vStar t - (w t + vStar t)⟫_ℝ ≤ -c_diss * ‖s t‖ ^ 2
        rw [hsub_v, inner_sub_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq,
          ODE.inner_of_mem_euclideanSetValuedSgn hη_mem]
        have hv_in := inner_le_sum_abs_mul_of_coord_le (s t) (vStar t) (hv_bound t ht_mem.1)
        have hnorm_l1 := norm_le_sum_abs_ofLp (s t)
        have hs_le_W : ‖s t‖ ≤ W_tot := cfg.norm_gradControl_le (δ t)
        have hsq_le : ‖s t‖ ^ 2 ≤ W_tot * ‖s t‖ := by nlinarith [norm_nonneg (s t)]
        have hcd_mul : c_diss * ‖s t‖ ^ 2 ≤ (β - η_v) * ‖s t‖ := by
          have h1 : c_diss * W_tot = β - η_v := div_mul_cancel₀ _ hW_pos.ne'
          calc
            c_diss * ‖s t‖ ^ 2 ≤ c_diss * (W_tot * ‖s t‖) :=
              mul_le_mul_of_nonneg_left hsq_le hc_diss_pos.le
            _ = (c_diss * W_tot) * ‖s t‖ := by ring
            _ = (β - η_v) * ‖s t‖ := by rw [h1]
        nlinarith [sq_nonneg ‖s t‖, sub_pos.mpr hβ]
      have hint_mono := intervalIntegral.integral_mono_ae_restrict hT_pos.le hvV_int hsq_int hvV_le
      rw [intervalIntegral.integral_const_mul] at hint_mono
      have hVT_eq := hrep_V T (right_mem_Icc.mpr hT_pos.le)
      have hVT_nn := cfg.bearingLyap_nonneg pStar₀ (δ T)
      have hV0_eq : V 0 = V₀ := by simp [V, δ, V₀, hc0]
      rw [le_div_iff₀ hc_diss_pos]; dsimp only [V] at hV0_eq; nlinarith
  have hη_nonneg : 0 ≤ η_v := le_trans (abs_nonneg _) (hv_bound 0 le_rfl ⟨0, NeZero.pos d⟩)
  let M_δ_unif : ℝ := k * W_tot + |β| * Real.sqrt (Fintype.card (Fin d)) +
    η_v * Real.sqrt (Fintype.card (Fin d))
  have hM_δ_nn : 0 ≤ M_δ_unif := by dsimp only [M_δ_unif]; positivity
  have hδ_lip_on : ∀ T > 0, LipschitzOnWith ⟨M_δ_unif, hM_δ_nn⟩ δ (Set.Icc 0 T) := by
    intro T hT
    obtain ⟨w, _, _, hw_int, hrep_δ, hae_δ⟩ :=
      cfg.relError_ac_and_ae_deriv_of_smcSol continuousOn_const hc hv_cont hp hT
    exact ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
      (M := ⟨M_δ_unif, hM_δ_nn⟩) hw_int hrep_δ
      (cfg.smc_relError_ae_norm_le_unif hk hv_bound hae_δ)
  have hδ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ‖δ t₁ - δ t₂‖ ≤ M_δ_unif * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    let T := max t₁ t₂ + 1
    have hT : 0 < T := by linarith [le_max_left t₁ t₂]
    have hpt := (lipschitzOnWith_iff_dist_le_mul.mp (hδ_lip_on T hT))
      t₁ ⟨ht₁, (le_max_left _ _).trans (by linarith)⟩
      t₂ ⟨ht₂, (le_max_right _ _).trans (by linarith)⟩
    rwa [dist_eq_norm, Real.dist_eq] at hpt
  obtain ⟨ε, hε, hdist⟩ := cfg.exists_pos_distTo_le_of_lipschitz_of_l2_bearingSum
    (cfg.subgradientCondition_of_ne_of_eq hne₀ heq) hM_δ_nn hδ_lip hne
    (fun T hT ↦ by simpa [s, gradControl_def] using hl2_s T hT)
  let M_s : ℝ := (W_tot * (2 / ε)) * M_δ_unif
  have hM_s_nn : 0 ≤ M_s := by dsimp only [M_s]; positivity
  let K_s : ℝ≥0 := ⟨M_s, hM_s_nn⟩
  have hs_lip : ∀ T > 0, LipschitzOnWith K_s s (Set.Icc 0 T) := by
    intro T hT
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq]
    have hlip_pt := (lipschitzOnWith_iff_dist_le_mul.mp (hδ_lip_on T hT)) t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq] at hlip_pt
    calc
      ‖s t₁ - s t₂‖ ≤ (W_tot * (2 / ε)) * ‖δ t₁ - δ t₂‖ :=
        cfg.norm_gradControl_sub_le_of_dist_ge hε (hdist t₁ ht₁.1) (hdist t₂ ht₂.1)
      _ ≤ (W_tot * (2 / ε)) * (M_δ_unif * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left hlip_pt (by positivity)
      _ = (K_s : ℝ) * |t₁ - t₂| := by
          change (W_tot * (2 / ε)) * (M_δ_unif * |t₁ - t₂|) = M_s * |t₁ - t₂|
          dsimp only [M_s]; ring
  have hs_tendsto : Tendsto s atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd hM_s_nn
      (fun T hT ↦ let ⟨v, hv, hrep, hae⟩ :=
        ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le (hs_lip T hT)
        ⟨v, hv, hrep, hae.mono fun _ h ↦ h.2⟩)
      hl2_s
  let M_rad := quadBoundRoot (cfg.eqProjMatrix_isHermitian pStar₀).minEigenvalue
    (cfg.maxEqDist pStar₀) V₀
  have hδ_bound : ∀ t ≥ 0, ‖δ t - pStar₀‖ ≤ M_rad := fun t ht ↦ by
    have h1 := (cfg.norm_sub_moving_le_of_boundedSMC hne₀ heq hk hβ hc0 hc hv_cont hv_bound
      hp hne ht).2
    have hsub : p t - (pStar₀ + c t) = δ t - pStar₀ := by dsimp only [δ]; abel
    rwa [hsub] at h1
  have hfn : (fun t ↦ p t - (pStar₀ + c t)) = (fun t ↦ δ t - pStar₀) :=
    funext fun t ↦ by dsimp only [δ]; abel
  rw [hfn]
  exact cfg.tendsto_sub_eq_zero_of_gradControl_tendsto_zero hne₀ heq hδ_bound hs_tendsto

/-- **Theorem 5** specialized to the unique moving Fermat–Weber point
`(cfg.translate (c t)).fermatWeberPoint _ = cfg.fermatWeberPoint hsub + c t`. -/
theorem tendsto_fermatWeberPoint_of_boundedSMC
    (hsub : cfg.SubgradientCondition) {k β η_v : ℝ} (hk : 0 ≤ k) (hβ : η_v < β)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc0 : c 0 = 0) (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t)
    (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p)
    (hne : ∀ t ≥ 0, ∀ i, p t - c t ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (cfg.fermatWeberPoint hsub + c t)) atTop (𝓝 0) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_boundedSMC (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hk hβ hc0 hc hv_cont hv_bound hp hne

end BeaconConfig

end Papers.arxiv_2410_18470

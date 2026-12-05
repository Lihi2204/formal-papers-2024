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

public import PaperLib.Analysis.ODE.FilippovSignum
public import Papers.arxiv_2410_18470.DoubleIntegratorStationary

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_18470.BeaconSeparation

/-!
# Double-Integrator Agent with Moving Beacons (Theorems 8 and 9)

This module formalizes Section 4.2 of Le-Phan, Nguyen, Ahn, and Trinh (`arXiv:2410.18470v1`,
`lines 734-785`) for a double-integrator agent `p'(t) = v(t)`, `v'(t) = u(t)` tracking beacons
moving with a common velocity `v*(t)`:

1. **Constant-velocity beacons — adaptive PD control (Theorem 8, ,
   Eq. `(33)`)**:
   - `BeaconConfig.doubleIntegratorConstantVelControl`:
     `u = (k₂ + 1) • gradControl δ - k₁ • (v - v̂)`.
   - `BeaconConfig.doubleIntegratorConstantVelEstimatorRHS`: `v̂' = k₂ • gradControl δ`.
   - `BeaconConfig.doubleIntegratorConstantVelLyap`:
     `V = V₀(δ) + (1 / 2) * ‖v - v̂‖² + (1 / (2 * k₂)) * ‖v̂ - v*‖²`, with
     `V'(t) = -k₁ * ‖v(t) - v̂(t)‖²`.
   - `BeaconConfig.tendsto_of_doubleIntegratorConstantVelControl` and
     `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorConstantVelControl`: under
     collision avoidance `p(t) - t • v* ≠ p_i` alone, `p(t) - (p*(0) + t • v*) → 0`,
     `v(t) → v*`, and `v̂(t) → v*`.
2. **Time-varying bounded-acceleration beacons — Filippov SMC observer-controller (Theorem 9,
   , Eq. `(36)`)**:
   - `BeaconConfig.doubleIntegratorBoundedObserverRHS`: `q' = gradControl δ - v + v*`.
   - `BeaconConfig.doubleIntegratorBoundedFilippovRHS`:
     `U = { 2 • gradControl δ - 2 • (v - v*) + β • η_r | η_r ∈ Sgn(q - v + v*) }`.
   - `BeaconConfig.doubleIntegratorBoundedLyap`:
     `V = V₀(δ) + (1 / 2) * ‖q‖² + (1 / 2) * ‖q - v + v*‖²`, with a.e. dissipation
     `V'(t) ≤ -‖v(t) - v*(t)‖² - (β - η) * ∑ j, |(q(t) - v(t) + v*(t))_j|`.
   - `BeaconConfig.tendsto_of_doubleIntegratorBoundedControl` and
     `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorBoundedControl`: under collision
     avoidance `p(t) - c(t) ≠ p_i` and `‖v*'(t)‖_∞ ≤ η < β`,
     `p(t) - (p*(0) + c(t)) → 0`, `v(t) - v*(t) → 0`, and `q(t) → 0`.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorConstantVelControl`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorConstantVelEstimatorRHS`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorConstantVelLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.hasDerivAt_doubleIntegratorConstantVelLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_doubleIntegratorConstantVelControl`
- `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorConstantVelControl`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorBoundedObserverRHS`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorBoundedFilippovRHS`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorBoundedLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.ac_and_ae_deriv_le_doubleIntegratorBoundedLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_doubleIntegratorBoundedControl`
- `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorBoundedControl`

## Source correspondence

- `autosam.tex`:
  - Section 4.2.1 & Theorem 8 (`lines 735-760`, Eq. `(33)`, ):
    `BeaconConfig.doubleIntegratorConstantVelControl`,
    `BeaconConfig.doubleIntegratorConstantVelEstimatorRHS`,
    `BeaconConfig.doubleIntegratorConstantVelLyap`,
    `BeaconConfig.hasDerivAt_doubleIntegratorConstantVelLyap`,
    `BeaconConfig.tendsto_of_doubleIntegratorConstantVelControl`,
    `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorConstantVelControl`.
  - Section 4.2.2 & Theorem 9 (`lines 761-785`, Eq. `(36)`, ):
    `BeaconConfig.doubleIntegratorBoundedObserverRHS`,
    `BeaconConfig.doubleIntegratorBoundedFilippovRHS`,
    `BeaconConfig.doubleIntegratorBoundedLyap`,
    `BeaconConfig.ac_and_ae_deriv_le_doubleIntegratorBoundedLyap`,
    `BeaconConfig.tendsto_of_doubleIntegratorBoundedControl`,
    `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorBoundedControl`.

## Formalization notes

None (Theorem 9 in `autosam.tex:763` explicitly sets the acceleration bound
`‖v*'(t)‖_∞ ≤ η` and Simulation 2c at `line 963` uses `‖v*(t)‖_∞ = 1 = β` with
`‖v*'(t)‖_∞ = 1 / 2 < β`; this formalization makes the acceleration bound explicit via
`hvStar`, `haStar_cont`, and `haStar_bd`).
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

section Helpers

private lemma continuousOn_Ici_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t) :
    ContinuousOn f (Set.Ici (0 : ℝ)) :=
  fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt

private lemma le_initial_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ≥ (0 : ℝ), f' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 := by
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (continuousOn_Ici_of_hasDerivAt hf) (fun s hs ↦ (hf s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa using hnonpos s hs) ht

private lemma integral_norm_sq_le_of_hasDerivAt_dissipation {E : Type*}
    [NormedAddCommGroup E] {V : ℝ → ℝ} {x : ℝ → E} {c : ℝ} (hc : 0 < c)
    (hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (-c * ‖x t‖ ^ 2) t)
    (hx_cont : ContinuousOn x (Set.Ici (0 : ℝ))) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, ‖x s‖ ^ 2 ≤ V 0 / c := by
  have hsub : Set.uIcc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := by
    rw [Set.uIcc_of_le hT]; exact fun s hs ↦ hs.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hV_deriv s (hsub hs))
    (((hx_cont.mono hsub).norm.pow 2).intervalIntegrable.const_mul (-c))
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [le_div_iff₀ hc]; nlinarith [hV_nonneg T hT]

private lemma isAbsolutelyContinuousOn_of_hasDerivAt_cont {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Ici (0 : ℝ))) :
    IntervalIntegrable f' volume 0 T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := by
  have hsub_u : Set.uIcc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := by
    rw [Set.uIcc_of_le hT]; exact fun s hs ↦ hs.1
  refine ⟨(hf'_cont.mono hsub_u).intervalIntegrable, fun t ht ↦ ?_⟩
  have hsub_t : Set.uIcc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := by
    rw [Set.uIcc_of_le ht.1]; exact fun s hs ↦ hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hf s (hsub_t hs))
    ((hf'_cont.mono hsub_t).intervalIntegrable), add_sub_cancel]

private lemma isAbsolutelyContinuousOn_add_real {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : ODE.IsAbsolutelyContinuousOn f₁ a b) (h₂ : ODE.IsAbsolutelyContinuousOn f₂ a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ f₁ t + f₂ t) a b := by
  obtain ⟨v₁, hv₁, hrep₁⟩ := h₁; obtain ⟨v₂, hv₂, hrep₂⟩ := h₂
  refine ⟨fun t ↦ v₁ t + v₂ t, hv₁.add hv₂, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (ht.1.trans ht.2)]
    exact Set.Icc_subset_Icc_right ht.2
  dsimp only
  rw [hrep₁ t ht, hrep₂ t ht,
    intervalIntegral.integral_add (hv₁.mono_set hsub) (hv₂.mono_set hsub)]; ring

end Helpers

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-! ### Constant-Velocity Moving Beacons — Adaptive PD Control Law (Theorem 8, Eq. `(33)`) -/

/-- Adaptive PD-like bearing-only control law for constant-velocity beacons
(`autosam.tex`, Eq. `(33)`): `u(δ, v, v̂) = (k₂ + 1) • gradControl δ - k₁ • (v - v̂)`. -/
@[expose] noncomputable def doubleIntegratorConstantVelControl (k₁ k₂ : ℝ)
    (δ v vHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (k₂ + 1) • cfg.gradControl δ - k₁ • (v - vHat)

theorem doubleIntegratorConstantVelControl_def (k₁ k₂ : ℝ) :
    cfg.doubleIntegratorConstantVelControl k₁ k₂ = fun δ v vHat ↦
      (k₂ + 1) • cfg.gradControl δ - k₁ • (v - vHat) := rfl

@[simp, grind =]
theorem doubleIntegratorConstantVelControl_apply (k₁ k₂ : ℝ)
    (δ v vHat : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorConstantVelControl k₁ k₂ δ v vHat =
      (k₂ + 1) • cfg.gradControl δ - k₁ • (v - vHat) := rfl

/-- Velocity estimator adaptation law `v̂'(t) = k₂ • gradControl(δ(t))` (`Eq. (33)`). -/
@[expose] noncomputable def doubleIntegratorConstantVelEstimatorRHS (k₂ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  k₂ • cfg.gradControl δ

theorem doubleIntegratorConstantVelEstimatorRHS_def (k₂ : ℝ) :
    cfg.doubleIntegratorConstantVelEstimatorRHS k₂ = fun δ ↦ k₂ • cfg.gradControl δ := rfl

@[simp, grind =]
theorem doubleIntegratorConstantVelEstimatorRHS_apply (k₂ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorConstantVelEstimatorRHS k₂ δ = k₂ • cfg.gradControl δ := rfl

/-- Lyapunov function
`V(δ, v, v̂) = V₀(δ) + (1 / 2) * ‖v - v̂‖² + (1 / (2 * k₂)) * ‖v̂ - v*‖²`
(`autosam.tex`, line 747). -/
@[expose] noncomputable def doubleIntegratorConstantVelLyap (k₂ : ℝ)
    (pStar vStar δ v vHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cfg.bearingLyap pStar δ + (1 / 2 : ℝ) * ‖v - vHat‖ ^ 2 +
    (1 / (2 * k₂)) * ‖vHat - vStar‖ ^ 2

theorem doubleIntegratorConstantVelLyap_def (k₂ : ℝ) (pStar vStar : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorConstantVelLyap k₂ pStar vStar =
      fun δ v vHat ↦ cfg.bearingLyap pStar δ + (1 / 2 : ℝ) * ‖v - vHat‖ ^ 2 +
        (1 / (2 * k₂)) * ‖vHat - vStar‖ ^ 2 := rfl

@[simp, grind =]
theorem doubleIntegratorConstantVelLyap_apply (k₂ : ℝ)
    (pStar vStar δ v vHat : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorConstantVelLyap k₂ pStar vStar δ v vHat =
      cfg.bearingLyap pStar δ + (1 / 2 : ℝ) * ‖v - vHat‖ ^ 2 +
        (1 / (2 * k₂)) * ‖vHat - vStar‖ ^ 2 := rfl

theorem doubleIntegratorConstantVelLyap_nonneg {k₂ : ℝ} (hk₂ : 0 < k₂)
    (pStar vStar δ v vHat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cfg.doubleIntegratorConstantVelLyap k₂ pStar vStar δ v vHat :=
  add_nonneg (add_nonneg (cfg.bearingLyap_nonneg pStar δ) (by positivity)) (by positivity)

/-- Exact Lyapunov derivative `V'(t) = -k₁ * ‖v(t) - v̂(t)‖²` along Eq. `(33)`
(`autosam.tex`, lines 749–756). -/
theorem hasDerivAt_doubleIntegratorConstantVelLyap
    {pStar vStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {k₁ k₂ : ℝ} (hk₂ : 0 < k₂)
    {p v vHat : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p (v t) t)
    (hv : HasDerivAt v
      (cfg.doubleIntegratorConstantVelControl k₁ k₂ (p t - t • vStar) (v t) (vHat t)) t)
    (hvHat : HasDerivAt vHat
      (cfg.doubleIntegratorConstantVelEstimatorRHS k₂ (p t - t • vStar)) t)
    (hne : ∀ i : Fin n, p t - t • vStar ≠ cfg.pos i) :
    HasDerivAt (fun s ↦ cfg.doubleIntegratorConstantVelLyap k₂ pStar vStar
        (p s - s • vStar) (v s) (vHat s))
      (-k₁ * ‖v t - vHat t‖ ^ 2) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ s • vStar) vStar t := by
    simpa using (hasDerivAt_id t).smul_const vStar
  have hev_d : HasDerivAt (fun s ↦ v s - vHat s)
      (cfg.doubleIntegratorConstantVelControl k₁ k₂ (p t - t • vStar) (v t) (vHat t) -
        cfg.doubleIntegratorConstantVelEstimatorRHS k₂ (p t - t • vStar)) t := hv.sub hvHat
  convert ((cfg.hasDerivAt_bearingLyap heq hp hc hne).add
    (hasDerivAt_half_norm_sq 0 hev_d)).add
      ((hasDerivAt_half_norm_sq vStar hvHat).const_mul (k₂⁻¹)) using 1
  · ext s; simp only [Pi.add_apply, doubleIntegratorConstantVelLyap_apply, sub_zero]; ring
  · set S := cfg.gradControl (p t - t • vStar)
    have hS_sum : ∑ i : Fin n, cfg.weight i • cfg.bearing (p t - t • vStar) i = S := rfl
    simp only [sub_zero, doubleIntegratorConstantVelControl_apply,
      doubleIntegratorConstantVelEstimatorRHS_apply, hS_sum]
    have hdiff : (k₂ + 1) • S - k₁ • (v t - vHat t) - k₂ • S = S - k₁ • (v t - vHat t) := by
      rw [add_smul, one_smul]; abel
    have hterm1 : ⟪S, vStar - v t⟫_ℝ = -⟪v t - vHat t, S⟫_ℝ - ⟪vHat t - vStar, S⟫_ℝ := by
      have hv_split : vStar - v t = -(v t - vHat t) - (vHat t - vStar) := by abel
      rw [hv_split, inner_sub_right, inner_neg_right,
        real_inner_comm (v t - vHat t) S, real_inner_comm (vHat t - vStar) S]
    have hterm2 : ⟪v t - vHat t, (k₂ + 1) • S - k₁ • (v t - vHat t) - k₂ • S⟫_ℝ =
        ⟪v t - vHat t, S⟫_ℝ - k₁ * ‖v t - vHat t‖ ^ 2 := by
      rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hterm3 : k₂⁻¹ * ⟪vHat t - vStar, k₂ • S⟫_ℝ = ⟪vHat t - vStar, S⟫_ℝ := by
      rw [real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hk₂.ne', one_mul]
    linarith [hterm1, hterm2, hterm3]

/-- **Theorem 8** (, `autosam.tex:744-760`, Eq. `(33)`):
for constant-velocity beacons under Eq. `(33)` (`k₁, k₂ > 0`), under collision avoidance
`p(t) - t • v* ≠ p_i` alone (with automatic uniform separation from
`BeaconSeparation.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv`),
`p(t) - (p*(0) + t • v*) → 0`, `v(t) → v*`, and `v̂(t) → v*` as `t → ∞`. -/
theorem tendsto_of_doubleIntegratorConstantVelControl [NeZero d]
    {pStar vStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i : Fin n, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {p v vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDoubleIntegratorSol p v
      (fun t ↦ cfg.doubleIntegratorConstantVelControl k₁ k₂ (p t - t • vStar) (v t) (vHat t)))
    (hvHat : ∀ t ≥ (0 : ℝ), HasDerivAt vHat
      (cfg.doubleIntegratorConstantVelEstimatorRHS k₂ (p t - t • vStar)) t)
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t - t • vStar ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (pStar + t • vStar)) atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 vStar) ∧ Tendsto vHat atTop (𝓝 vStar) := by
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ p t - t • vStar
  let ev : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ v t - vHat t
  let V : ℝ → ℝ := fun t ↦
    cfg.doubleIntegratorConstantVelLyap k₂ pStar vStar (δ t) (v t) (vHat t)
  have hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t :=
    fun t _ ↦ cfg.doubleIntegratorConstantVelLyap_nonneg hk₂ pStar vStar (δ t) (v t) (vHat t)
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (-k₁ * ‖ev t‖ ^ 2) t :=
    fun t ht ↦ cfg.hasDerivAt_doubleIntegratorConstantVelLyap heq hk₂
      (hsol t ht).1 (hsol t ht).2 (hvHat t ht) (hne t ht)
  have hV_le : ∀ t ≥ (0 : ℝ), V t ≤ V 0 := fun t ht ↦
    le_initial_of_hasDerivAt_nonpos hV_deriv (fun s _ ↦ by nlinarith [sq_nonneg ‖ev s‖]) ht
  let Mev : ℝ := Real.sqrt (2 * V 0)
  have hMev_nn : 0 ≤ Mev := Real.sqrt_nonneg _
  have hev_bd : ∀ t ≥ (0 : ℝ), ‖ev t‖ ≤ Mev := fun t ht ↦ by
    have hVt := hV_le t ht; dsimp only [V] at hVt; rw [doubleIntegratorConstantVelLyap_apply] at hVt
    exact Real.le_sqrt_of_sq_le (by linarith [cfg.bearingLyap_nonneg pStar (δ t),
      show 0 ≤ (1 / (2 * k₂)) * ‖vHat t - vStar‖ ^ 2 by positivity])
  let Mvh : ℝ := Real.sqrt (2 * k₂ * V 0)
  have hvh_bd : ∀ t ≥ (0 : ℝ), ‖vHat t - vStar‖ ≤ Mvh := fun t ht ↦ by
    have hVt := hV_le t ht; dsimp only [V] at hVt; rw [doubleIntegratorConstantVelLyap_apply] at hVt
    have h1 : (1 / (2 * k₂)) * ‖vHat t - vStar‖ ^ 2 ≤ V 0 := by
      linarith [cfg.bearingLyap_nonneg pStar (δ t), show 0 ≤ (1 / 2 : ℝ) * ‖ev t‖ ^ 2 by positivity]
    have hpos : 0 < 2 * k₂ := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    have hcancel : (2 * k₂) * ((1 / (2 * k₂)) * ‖vHat t - vStar‖ ^ 2) = ‖vHat t - vStar‖ ^ 2 := by
      field_simp [hpos.ne']
    exact Real.le_sqrt_of_sq_le (by linarith)
  let Mδ : ℝ := Mev + Mvh
  have hMδ_nn : 0 ≤ Mδ := add_nonneg hMev_nn (Real.sqrt_nonneg _)
  have hw_bd : ∀ t ≥ (0 : ℝ), ‖v t - vStar‖ ≤ Mδ := fun t ht ↦ by
    have hsplit : v t - vStar = ev t + (vHat t - vStar) := by dsimp [ev]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (hev_bd t ht) (hvh_bd t ht))
  have hδ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt δ (v t - vStar) t := fun t ht ↦
    (hsol t ht).1.sub (by simpa using (hasDerivAt_id t).smul_const vStar)
  have hδ_lip : ∀ t₁ ≥ (0 : ℝ), ∀ t₂ ≥ (0 : ℝ), ‖δ t₁ - δ t₂‖ ≤ Mδ * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hδ_deriv s hs).hasDerivWithinAt) hw_bd ht₂ ht₁
  let M_rad : ℝ := quadBoundRoot
    (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue (cfg.maxEqDist pStar) (V 0)
  have hδ_bd : ∀ t ≥ (0 : ℝ), ‖δ t - pStar‖ ≤ M_rad := fun t ht ↦ by
    have hVt := hV_le t ht; dsimp only [V] at hVt
    rw [doubleIntegratorConstantVelLyap_apply] at hVt
    exact cfg.norm_sub_le_quadBoundRoot hne₀ (hV_nonneg 0 le_rfl) (by
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖ev t‖ ^ 2 by positivity,
        show 0 ≤ (1 / (2 * k₂)) * ‖vHat t - vStar‖ ^ 2 by positivity])
  let W_tot : ℝ := ∑ i : Fin n, cfg.weight i
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le
  let ev' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ cfg.gradControl (δ t) - k₁ • ev t
  have hev_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt ev (ev' t) t := fun t ht ↦ by
    convert (hsol t ht).2.sub (hvHat t ht) using 1
    dsimp only [ev, ev', δ]
    rw [doubleIntegratorConstantVelControl_apply, doubleIntegratorConstantVelEstimatorRHS_apply,
      add_smul, one_smul]; abel
  let Mev' : ℝ := W_tot + k₁ * Mev
  have hMev'_nn : 0 ≤ Mev' := by dsimp only [Mev']; positivity
  have hev'_bd : ∀ t ≥ (0 : ℝ), ‖ev' t‖ ≤ Mev' := fun t ht ↦ by
    dsimp only [ev']; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hk₁.le]
    exact add_le_add (cfg.norm_gradControl_le (δ t))
      (mul_le_mul_of_nonneg_left (hev_bd t ht) hk₁.le)
  have hev'_cont : ContinuousOn ev' (Set.Ici (0 : ℝ)) := by
    have hfn : ev' = fun t ↦ (∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i) - k₁ • ev t :=
      funext fun t ↦ by dsimp only [ev']; rw [gradControl_def]
    rw [hfn]
    have hS_cont := cfg.continuousOn_sum_bearing_of_ne (continuousOn_Ici_of_hasDerivAt hδ_deriv) hne
    exact hS_cont.sub
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ k₁) (Set.Ici 0)).smul
        (continuousOn_Ici_of_hasDerivAt hev_deriv))
  have hl2 : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖ev s‖ ^ 2 ≤ V 0 / k₁ := fun T hT ↦
    integral_norm_sq_le_of_hasDerivAt_dissipation hk₁ hV_nonneg hV_deriv
      (continuousOn_Ici_of_hasDerivAt hev_deriv) hT
  have hev_ac : ∀ T > (0 : ℝ), ∃ w : ℝ → EuclideanSpace ℝ (Fin d),
      IntervalIntegrable w volume 0 T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ev t = ev 0 + ∫ s in (0 : ℝ)..t, w s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ‖w t‖ ≤ Mev' := fun T hT ↦ by
    obtain ⟨hev'_int, hev_rep⟩ :=
      isAbsolutelyContinuousOn_of_hasDerivAt_cont hT.le hev_deriv hev'_cont
    refine ⟨ev', hev'_int, hev_rep, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hev'_bd s hs.1
  have hev_lim : Tendsto ev atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd hMev'_nn hev_ac hl2
  have hrem_lim : Tendsto (fun t ↦ -k₁ • ev t) atTop (𝓝 0) := by
    simpa [smul_zero] using hev_lim.const_smul (-k₁)
  have hz_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt ev ((∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i) + (-k₁ • ev t)) t := by
    intro t ht; convert hev_deriv t ht using 1
    dsimp only [ev']; rw [gradControl_def, sub_eq_add_neg, neg_smul]
  obtain ⟨ε, hε, hdist⟩ := cfg.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv
    (cfg.subgradientCondition_of_ne_of_eq hne₀ heq) hMδ_nn hδ_lip hne hz_deriv hev_lim hrem_lim
  let K_ev' : ℝ≥0 := ⟨(W_tot * (2 / ε)) * Mδ + k₁ * Mev', by positivity⟩
  have hev'_lip : LipschitzOnWith K_ev' ev' (Set.Ici (0 : ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq]
    have hev_lip_pt : ‖ev t₁ - ev t₂‖ ≤ Mev' * |t₁ - t₂| := by
      simpa [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hev_deriv s hs).hasDerivWithinAt) hev'_bd ht₂ ht₁
    have hS_lip_pt : ‖cfg.gradControl (δ t₁) - cfg.gradControl (δ t₂)‖ ≤
        (W_tot * (2 / ε)) * Mδ * |t₁ - t₂| := by
      calc
        ‖cfg.gradControl (δ t₁) - cfg.gradControl (δ t₂)‖
            ≤ (W_tot * (2 / ε)) * ‖δ t₁ - δ t₂‖ :=
              cfg.norm_gradControl_sub_le_of_dist_ge hε (hdist t₁ ht₁) (hdist t₂ ht₂)
        _ ≤ (W_tot * (2 / ε)) * (Mδ * |t₁ - t₂|) :=
            mul_le_mul_of_nonneg_left (hδ_lip t₁ ht₁ t₂ ht₂) (by positivity)
        _ = (W_tot * (2 / ε)) * Mδ * |t₁ - t₂| := by ring
    have hsplit : ev' t₁ - ev' t₂ =
        (cfg.gradControl (δ t₁) - cfg.gradControl (δ t₂)) - k₁ • (ev t₁ - ev t₂) := by
      dsimp only [ev', ev]; simp only [smul_sub]; abel
    rw [hsplit]
    calc
      ‖(cfg.gradControl (δ t₁) - cfg.gradControl (δ t₂)) - k₁ • (ev t₁ - ev t₂)‖
          ≤ ‖cfg.gradControl (δ t₁) - cfg.gradControl (δ t₂)‖ + ‖k₁ • (ev t₁ - ev t₂)‖ :=
            norm_sub_le _ _
      _ = ‖cfg.gradControl (δ t₁) - cfg.gradControl (δ t₂)‖ + k₁ * ‖ev t₁ - ev t₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hk₁.le]
      _ ≤ (W_tot * (2 / ε)) * Mδ * |t₁ - t₂| + k₁ * (Mev' * |t₁ - t₂|) :=
          add_le_add hS_lip_pt (mul_le_mul_of_nonneg_left hev_lip_pt hk₁.le)
      _ = (K_ev' : ℝ) * |t₁ - t₂| := by
          change (W_tot * (2 / ε)) * Mδ * |t₁ - t₂| + k₁ * (Mev' * |t₁ - t₂|) =
            ((W_tot * (2 / ε)) * Mδ + k₁ * Mev') * |t₁ - t₂|
          ring
  have hev'_lim := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt
    hev_lim hev_deriv hev'_lip.uniformContinuousOn
  have hS_lim : Tendsto (fun t ↦ cfg.gradControl (δ t)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t ↦ ev' t + k₁ • ev t) atTop
        (𝓝 (0 + k₁ • (0 : EuclideanSpace ℝ (Fin d)))) :=
      hev'_lim.add (hev_lim.const_smul k₁)
    rw [smul_zero, add_zero] at hlim0
    exact hlim0.congr fun t ↦ by dsimp only [ev']; rw [sub_add_cancel]
  have hp_track := cfg.tendsto_sub_eq_zero_of_gradControl_tendsto_zero hne₀ heq hδ_bd hS_lim
  have hδ_lim : Tendsto δ atTop (𝓝 pStar) := by
    have heq_fn : δ = fun t ↦ (δ t - pStar) + pStar := funext fun _ ↦ by abel
    rw [heq_fn]; simpa using hp_track.add_const pStar
  have hu_bd : ∀ t ≥ (0 : ℝ),
      ‖cfg.doubleIntegratorConstantVelControl k₁ k₂ (δ t) (v t) (vHat t)‖ ≤
        |k₂ + 1| * W_tot + k₁ * Mev := fun t ht ↦ by
    rw [doubleIntegratorConstantVelControl_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hk₁.le]
    exact add_le_add (mul_le_mul_of_nonneg_left (cfg.norm_gradControl_le (δ t)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hev_bd t ht) hk₁.le)
  have hw_uc : UniformContinuousOn (fun t ↦ v t - vStar) (Set.Ici (0 : ℝ)) :=
    (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (C := ⟨|k₂ + 1| * W_tot + k₁ * Mev, by positivity⟩) (convex_Ici 0)
      (fun t ht ↦ ((hsol t ht).2.sub_const vStar).hasDerivWithinAt)
      (fun t ht ↦ hu_bd t ht)).uniformContinuousOn
  have hw_lim := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hδ_lim hδ_deriv hw_uc
  have hv_lim : Tendsto v atTop (𝓝 vStar) := by
    have hv_eq : v = fun s ↦ (v s - vStar) + vStar := funext fun _ ↦ by abel
    rw [hv_eq]; simpa using hw_lim.add_const vStar
  have hvHat_lim : Tendsto vHat atTop (𝓝 vStar) := by
    have hvh_eq : vHat = fun s ↦ v s - ev s := funext fun _ ↦ by dsimp only [ev]; abel
    rw [hvh_eq]; simpa using hv_lim.sub hev_lim
  have hfn_track : (fun t ↦ p t - (pStar + t • vStar)) = fun t ↦ δ t - pStar :=
    funext fun _ ↦ by dsimp only [δ]; abel
  rw [hfn_track]
  exact ⟨hp_track, hv_lim, hvHat_lim⟩

/-- **Theorem 8** specialized to the unique initial Fermat–Weber point
`cfg.fermatWeberPoint hsub`. -/
theorem tendsto_fermatWeberPoint_of_doubleIntegratorConstantVelControl
    (hsub : cfg.SubgradientCondition) {vStar : EuclideanSpace ℝ (Fin d)}
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {p v vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDoubleIntegratorSol p v
      (fun t ↦ cfg.doubleIntegratorConstantVelControl k₁ k₂ (p t - t • vStar) (v t) (vHat t)))
    (hvHat : ∀ t ≥ (0 : ℝ), HasDerivAt vHat
      (cfg.doubleIntegratorConstantVelEstimatorRHS k₂ (p t - t • vStar)) t)
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t - t • vStar ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (cfg.fermatWeberPoint hsub + t • vStar)) atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 vStar) ∧ Tendsto vHat atTop (𝓝 vStar) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_doubleIntegratorConstantVelControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hk₁ hk₂ hsol hvHat hne

/-! ### Time-Varying Bounded-Velocity Beacons — Filippov SMC (Theorem 9, Eq. `(36)`) -/

/-- Auxiliary observer state derivative `q'(t) = gradControl(δ(t)) - v(t) + v*(t)`
(`autosam.tex`, Eq. `(36)`). -/
@[expose] noncomputable def doubleIntegratorBoundedObserverRHS
    (δ v vStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cfg.gradControl δ - v + vStar

theorem doubleIntegratorBoundedObserverRHS_def :
    cfg.doubleIntegratorBoundedObserverRHS =
      fun δ v vStar ↦ cfg.gradControl δ - v + vStar := rfl

@[simp, grind =]
theorem doubleIntegratorBoundedObserverRHS_apply (δ v vStar : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorBoundedObserverRHS δ v vStar = cfg.gradControl δ - v + vStar := rfl

/-- Filippov set-valued sliding-mode control law (`autosam.tex`, Eq. `(36)`):
`K[u](δ, q, v, v*) = { 2 • gradControl δ - 2 • (v - v*) + β • η_r | η_r ∈ Sgn(q - v + v*) }`. -/
@[expose] noncomputable def doubleIntegratorBoundedFilippovRHS (β : ℝ)
    (δ q v vStar : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { w | ∃ η_r ∈ ODE.euclideanSetValuedSgn (q - v + vStar),
      w = (2 : ℝ) • cfg.gradControl δ - (2 : ℝ) • (v - vStar) + β • η_r }

theorem doubleIntegratorBoundedFilippovRHS_def (β : ℝ) :
    cfg.doubleIntegratorBoundedFilippovRHS β = fun δ q v vStar ↦
      { w | ∃ η_r ∈ ODE.euclideanSetValuedSgn (q - v + vStar),
          w = (2 : ℝ) • cfg.gradControl δ - (2 : ℝ) • (v - vStar) + β • η_r } := rfl

@[simp, grind =]
theorem mem_doubleIntegratorBoundedFilippovRHS_iff {β : ℝ}
    {δ q v vStar w : EuclideanSpace ℝ (Fin d)} :
    w ∈ cfg.doubleIntegratorBoundedFilippovRHS β δ q v vStar ↔
      ∃ η_r ∈ ODE.euclideanSetValuedSgn (q - v + vStar),
        w = (2 : ℝ) • cfg.gradControl δ - (2 : ℝ) • (v - vStar) + β • η_r := Iff.rfl

/-- Composite Lyapunov function
`V(δ, q, v, v*) = V₀(δ) + (1 / 2) * ‖q‖² + (1 / 2) * ‖q - v + v*‖²`
(`autosam.tex`, line 774). -/
@[expose] noncomputable def doubleIntegratorBoundedLyap
    (pStar δ q v vStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cfg.bearingLyap pStar δ + (1 / 2 : ℝ) * ‖q‖ ^ 2 + (1 / 2 : ℝ) * ‖q - v + vStar‖ ^ 2

theorem doubleIntegratorBoundedLyap_def (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorBoundedLyap pStar = fun δ q v vStar ↦
      cfg.bearingLyap pStar δ + (1 / 2 : ℝ) * ‖q‖ ^ 2 + (1 / 2 : ℝ) * ‖q - v + vStar‖ ^ 2 := rfl

@[simp, grind =]
theorem doubleIntegratorBoundedLyap_apply (pStar δ q v vStar : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorBoundedLyap pStar δ q v vStar =
      cfg.bearingLyap pStar δ + (1 / 2 : ℝ) * ‖q‖ ^ 2 + (1 / 2 : ℝ) * ‖q - v + vStar‖ ^ 2 := rfl

theorem doubleIntegratorBoundedLyap_nonneg (pStar δ q v vStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cfg.doubleIntegratorBoundedLyap pStar δ q v vStar :=
  add_nonneg (add_nonneg (cfg.bearingLyap_nonneg pStar δ) (by positivity)) (by positivity)

/-- Absolute continuity and almost-everywhere dissipation inequality
`deriv V t ≤ -‖v(t) - v*(t)‖² - (β - η) * ∑ j, |(q(t) - v(t) + v*(t))_j|`
for the Filippov sliding-mode observer-controller Eq. `(36)` (`autosam.tex`, lines 775–782). -/
theorem ac_and_ae_deriv_le_doubleIntegratorBoundedLyap
    {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0) {β η : ℝ}
    {p c v vStar aStar q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ (0 : ℝ), HasDerivAt p (v t) t)
    (hc : ∀ t ≥ (0 : ℝ), HasDerivAt c (vStar t) t)
    (hvStar : ∀ t ≥ (0 : ℝ), HasDerivAt vStar (aStar t) t)
    (haStar_cont : ContinuousOn aStar (Set.Ici (0 : ℝ)))
    (haStar_bd : ∀ t ≥ (0 : ℝ), ∀ j : Fin d, |(aStar t).ofLp j| ≤ η)
    (hq : ∀ t ≥ (0 : ℝ), HasDerivAt q
      (cfg.doubleIntegratorBoundedObserverRHS (p t - c t) (v t) (vStar t)) t)
    (hv_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t vt ↦ cfg.doubleIntegratorBoundedFilippovRHS β (p t - c t) (q t) vt (vStar t)) 0 v)
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t - c t ≠ cfg.pos i) {T : ℝ} (hT : 0 ≤ T) :
    let V : ℝ → ℝ := fun t ↦
      cfg.doubleIntegratorBoundedLyap pStar (p t - c t) (q t) (v t) (vStar t)
    ODE.IsAbsolutelyContinuousOn V 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        deriv V t ≤ -‖v t - vStar t‖ ^ 2 -
          (β - η) * ∑ j : Fin d, |(q t - v t + vStar t).ofLp j| := by
  intro V
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ p t - c t
  let q' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    cfg.doubleIntegratorBoundedObserverRHS (δ t) (v t) (vStar t)
  let r : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q t - v t + vStar t
  have hδ_cont := continuousOn_Ici_of_hasDerivAt fun t ht ↦ (hp t ht).sub (hc t ht)
  have hvStar_cont := continuousOn_Ici_of_hasDerivAt hvStar
  have hS_cont : ContinuousOn (fun t ↦ cfg.gradControl (δ t)) (Set.Ici (0 : ℝ)) := by
    have hfn : (fun t ↦ cfg.gradControl (δ t)) =
        fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i :=
      funext fun t ↦ cfg.gradControl_def (δ t)
    rw [hfn]; exact cfg.continuousOn_sum_bearing_of_ne hδ_cont hne
  have hq'_cont : ContinuousOn q' (Set.Ici (0 : ℝ)) := by
    have hfn : q' = fun t ↦ cfg.gradControl (δ t) - v t + vStar t :=
      funext fun t ↦ cfg.doubleIntegratorBoundedObserverRHS_apply (δ t) (v t) (vStar t)
    rw [hfn]; exact (hS_cont.sub hv_sol.1).add hvStar_cont
  let V0 : ℝ → ℝ := fun t ↦ cfg.bearingLyap pStar (δ t)
  let V0' : ℝ → ℝ := fun t ↦ ⟪cfg.gradControl (δ t), vStar t - v t⟫_ℝ
  have hV0_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V0 (V0' t) t := fun t ht ↦ by
    dsimp only [V0, V0']; rw [gradControl_def]
    exact cfg.hasDerivAt_bearingLyap heq (hp t ht) (hc t ht) (hne t ht)
  obtain ⟨hV0'_int, hV0_rep⟩ := isAbsolutelyContinuousOn_of_hasDerivAt_cont hT hV0_deriv
    (hS_cont.inner (hvStar_cont.sub hv_sol.1))
  let V1 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖q t‖ ^ 2
  let V1' : ℝ → ℝ := fun t ↦ ⟪q t, q' t⟫_ℝ
  have hV1_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V1 (V1' t) t := fun t ht ↦ by
    convert hasDerivAt_half_norm_sq 0 (hq t ht) using 1
    · ext s; simp [V1]
    · simp [V1', q', δ]
  obtain ⟨hV1'_int, hV1_rep⟩ := isAbsolutelyContinuousOn_of_hasDerivAt_cont hT hV1_deriv
    ((continuousOn_Ici_of_hasDerivAt hq).inner hq'_cont)
  obtain ⟨hq'_int, hq_rep⟩ := isAbsolutelyContinuousOn_of_hasDerivAt_cont hT hq hq'_cont
  obtain ⟨haStar_int, hvStar_rep⟩ :=
    isAbsolutelyContinuousOn_of_hasDerivAt_cont hT hvStar haStar_cont
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨⟨0, intervalIntegrable_const, fun t ht ↦ by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; simp [ht0]⟩, by simp [Set.Icc_self]⟩
  · obtain ⟨u, hu_int, hv_rep, hu_ae⟩ := hv_sol.2 T hT_pos
    let r' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q' t - u t + aStar t
    have hr'_int : IntervalIntegrable r' volume 0 T := (hq'_int.sub hu_int).add haStar_int
    have hr_rep : ∀ t ∈ Set.Icc (0 : ℝ) T, r t = r 0 + ∫ s in (0 : ℝ)..t, r' s := fun t ht ↦ by
      have hsub_set : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
      have h1 := hq'_int.mono_set hsub_set; have h2 := hu_int.mono_set hsub_set
      have h3 := haStar_int.mono_set hsub_set; dsimp only [r, r']
      rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        hq_rep t ht, hv_rep t ht, hvStar_rep t ht]; abel
    obtain ⟨hV2_ac, _⟩ := ODE.norm_sq_sub_eq_intervalIntegral hT hr'_int hr_rep
    have hV_ac : ODE.IsAbsolutelyContinuousOn V 0 T := by
      have hsum_ac := isAbsolutelyContinuousOn_add_real
        (isAbsolutelyContinuousOn_add_real ⟨V0', hV0'_int, hV0_rep⟩ ⟨V1', hV1'_int, hV1_rep⟩)
        hV2_ac
      have hV_eq : V = fun t ↦ (V0 t + V1 t) + (1 / 2 : ℝ) * ‖r t‖ ^ 2 :=
        funext fun t ↦ by simp [V, V0, V1, r, δ, doubleIntegratorBoundedLyap_apply]
      rwa [hV_eq]
    refine ⟨hV_ac, ?_⟩
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hr'_int hr_rep, hu_ae,
      ae_restrict_mem measurableSet_Icc] with t hrt hut ht_mem
    have ht0 : 0 ≤ t := ht_mem.1
    have hV2_dt : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖r s‖ ^ 2) ⟪r t, r' t⟫_ℝ t := by
      convert hasDerivAt_half_norm_sq 0 hrt using 1 <;> simp
    have hV_dt : HasDerivAt V (V0' t + V1' t + ⟪r t, r' t⟫_ℝ) t := by
      convert ((hV0_deriv t ht0).add (hV1_deriv t ht0)).add hV2_dt using 1
      ext s; simp [V, V0, V1, r, δ, doubleIntegratorBoundedLyap_apply]
    rw [hV_dt.deriv]
    rcases (cfg.mem_doubleIntegratorBoundedFilippovRHS_iff).mp hut with ⟨η_r, hη_r, hu_eq⟩
    set S := cfg.gradControl (δ t)
    have hq'_eq : q' t = S - (v t - vStar t) := by
      dsimp only [q', δ, S]; rw [doubleIntegratorBoundedObserverRHS_apply]; abel
    have hr'_eq : r' t = -S + (v t - vStar t) - β • η_r + aStar t := by
      dsimp only [r']; rw [hq'_eq, hu_eq]; match_scalars <;> norm_num
    have hV0'_eq : V0' t = -⟪v t - vStar t, S⟫_ℝ := by
      dsimp only [V0', S]; rw [show vStar t - v t = -(v t - vStar t) by abel,
        inner_neg_right, real_inner_comm]
    have hV1'_eq : V1' t = ⟪q t, S - (v t - vStar t)⟫_ℝ := by dsimp only [V1']; rw [hq'_eq]
    have hr_sgn := ODE.inner_of_mem_euclideanSetValuedSgn hη_r
    have hr_ast := inner_le_sum_abs_mul_of_coord_le (r t) (aStar t) (haStar_bd t ht0)
    have halg : -⟪v t - vStar t, S⟫_ℝ + ⟪q t, S - (v t - vStar t)⟫_ℝ +
        ⟪r t, -S + (v t - vStar t) - β • η_r + aStar t⟫_ℝ =
        -‖v t - vStar t‖ ^ 2 - β * ⟪r t, η_r⟫_ℝ + ⟪r t, aStar t⟫_ℝ := by
      let wt := v t - vStar t
      have hwt : v t - vStar t = wt := rfl
      have hq_split : q t = r t + wt := by dsimp only [r, wt]; abel
      rw [hwt, hq_split]
      have h1 : ⟪r t + wt, S - wt⟫_ℝ = ⟪r t, S⟫_ℝ - ⟪r t, wt⟫_ℝ + ⟪wt, S⟫_ℝ - ‖wt‖ ^ 2 := by
        rw [inner_add_left, inner_sub_right (r t), inner_sub_right wt,
          real_inner_self_eq_norm_sq]; ring
      have h2 : ⟪r t, -S + wt - β • η_r + aStar t⟫_ℝ =
          -⟪r t, S⟫_ℝ + ⟪r t, wt⟫_ℝ - β * ⟪r t, η_r⟫_ℝ + ⟪r t, aStar t⟫_ℝ := by
        rw [inner_add_right, inner_sub_right, inner_add_right, inner_neg_right,
          real_inner_smul_right]
      linarith [h1, h2]
    rw [hV0'_eq, hV1'_eq, hr'_eq, halg]; dsimp only [r] at hr_sgn hr_ast; rw [hr_sgn]
    linarith [hr_ast]

/-- **Theorem 9** (, `autosam.tex:771-785`, Eq. `(36)`):
for time-varying beacons whose acceleration satisfies `‖v*'(t)‖_∞ ≤ η < β`, under collision
avoidance `p(t) - c(t) ≠ p_i` alone (with automatic uniform separation from
`BeaconSeparation.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv`),
`p(t) - (p*(0) + c(t)) → 0`, `v(t) - v*(t) → 0`, and `q(t) → 0` as `t → ∞`. -/
theorem tendsto_of_doubleIntegratorBoundedControl [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i : Fin n, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {β η : ℝ} (hη_nn : 0 ≤ η) (hβη : η < β)
    {p c v vStar aStar q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ (0 : ℝ), HasDerivAt p (v t) t)
    (hc : ∀ t ≥ (0 : ℝ), HasDerivAt c (vStar t) t)
    (hvStar : ∀ t ≥ (0 : ℝ), HasDerivAt vStar (aStar t) t)
    (haStar_cont : ContinuousOn aStar (Set.Ici (0 : ℝ)))
    (haStar_bd : ∀ t ≥ (0 : ℝ), ∀ j : Fin d, |(aStar t).ofLp j| ≤ η)
    (hq : ∀ t ≥ (0 : ℝ), HasDerivAt q
      (cfg.doubleIntegratorBoundedObserverRHS (p t - c t) (v t) (vStar t)) t)
    (hv_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t vt ↦ cfg.doubleIntegratorBoundedFilippovRHS β (p t - c t) (q t) vt (vStar t)) 0 v)
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t - c t ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (pStar + c t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ v t - vStar t) atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := by
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ p t - c t
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ v t - vStar t
  let r : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ q t - v t + vStar t
  let q' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    cfg.doubleIntegratorBoundedObserverRHS (δ t) (v t) (vStar t)
  let V : ℝ → ℝ := fun t ↦
    cfg.doubleIntegratorBoundedLyap pStar (δ t) (q t) (v t) (vStar t)
  have hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t :=
    fun t _ ↦ cfg.doubleIntegratorBoundedLyap_nonneg pStar (δ t) (q t) (v t) (vStar t)
  have hV_ac_diss : ∀ T ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn V 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        deriv V t ≤ -‖w t‖ ^ 2 - (β - η) * ∑ j : Fin d, |(r t).ofLp j| :=
    fun T hT ↦ cfg.ac_and_ae_deriv_le_doubleIntegratorBoundedLyap heq hp hc hvStar
      haStar_cont haStar_bd hq hv_sol hne hT
  have hβ_pos : 0 < β := lt_of_le_of_lt hη_nn hβη
  have hβη_pos : 0 < β - η := sub_pos.mpr hβη
  have hV_le : ∀ t ≥ (0 : ℝ), V t ≤ V 0 := fun t ht ↦ by
    obtain ⟨hVac, hdiss⟩ := hV_ac_diss t ht
    refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht hVac ?_
    filter_upwards [hdiss] with s hs
    nlinarith [sq_nonneg ‖w s‖, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      abs_nonneg ((r s).ofLp j)]
  let Mqr : ℝ := Real.sqrt (2 * V 0)
  have hq_bd : ∀ t ≥ (0 : ℝ), ‖q t‖ ≤ Mqr := fun t ht ↦ by
    have hVt := hV_le t ht; dsimp only [V] at hVt; rw [doubleIntegratorBoundedLyap_apply] at hVt
    exact Real.le_sqrt_of_sq_le (by
      linarith [cfg.bearingLyap_nonneg pStar (δ t),
        show 0 ≤ (1 / 2 : ℝ) * ‖q t - v t + vStar t‖ ^ 2 by positivity])
  have hr_bd : ∀ t ≥ (0 : ℝ), ‖r t‖ ≤ Mqr := fun t ht ↦ by
    have hVt := hV_le t ht; dsimp only [V] at hVt; rw [doubleIntegratorBoundedLyap_apply] at hVt
    exact Real.le_sqrt_of_sq_le (by
      dsimp only [r]
      linarith [cfg.bearingLyap_nonneg pStar (δ t),
        show 0 ≤ (1 / 2 : ℝ) * ‖q t‖ ^ 2 by positivity])
  let Mw : ℝ := 2 * Mqr
  have hMw_nn : 0 ≤ Mw := by dsimp only [Mw, Mqr]; positivity
  have hw_bd : ∀ t ≥ (0 : ℝ), ‖w t‖ ≤ Mw := fun t ht ↦ by
    have hsplit : w t = q t - r t := by dsimp only [w, r]; abel
    rw [hsplit]; linarith [norm_sub_le (q t) (r t), hq_bd t ht, hr_bd t ht]
  have hδ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt δ (w t) t :=
    fun t ht ↦ (hp t ht).sub (hc t ht)
  have hδ_lip : ∀ t₁ ≥ (0 : ℝ), ∀ t₂ ≥ (0 : ℝ), ‖δ t₁ - δ t₂‖ ≤ Mw * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hδ_deriv s hs).hasDerivWithinAt) hw_bd ht₂ ht₁
  have hδ_bd : ∀ t ≥ (0 : ℝ), ‖δ t - pStar‖ ≤ quadBoundRoot
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue (cfg.maxEqDist pStar) (V 0) :=
    fun t ht ↦ by
      have hVt := hV_le t ht; dsimp only [V] at hVt
      rw [doubleIntegratorBoundedLyap_apply] at hVt
      exact cfg.norm_sub_le_quadBoundRoot hne₀ (hV_nonneg 0 le_rfl) (by
        linarith [show 0 ≤ (1 / 2 : ℝ) * ‖q t‖ ^ 2 by positivity,
          show 0 ≤ (1 / 2 : ℝ) * ‖q t - v t + vStar t‖ ^ 2 by positivity])
  let Ma : ℝ := Real.sqrt (Fintype.card (Fin d)) * η
  have ha_norm_bd : ∀ t ≥ (0 : ℝ), ‖aStar t‖ ≤ Ma := fun t ht ↦ by
    refine le_of_sq_le_sq ?_ (by dsimp [Ma]; positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ j : Fin d, ‖(aStar t).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin d, η ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; nlinarith [haStar_bd t ht j, abs_nonneg ((aStar t).ofLp j)]
      _ = (Fintype.card (Fin d) : ℝ) * η ^ 2 := by simp
  let Wsum : ℝ := ∑ i : Fin n, cfg.weight i
  have hW_nn : 0 ≤ Wsum := Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le
  let Mu : ℝ := 2 * Wsum + 2 * Mw + β * Real.sqrt (Fintype.card (Fin d))
  have hu_mem_bd : ∀ t ≥ (0 : ℝ), ∀ ut ∈ cfg.doubleIntegratorBoundedFilippovRHS β
      (δ t) (q t) (v t) (vStar t), ‖ut‖ ≤ Mu := fun t ht ut hut ↦ by
    rcases (cfg.mem_doubleIntegratorBoundedFilippovRHS_iff).mp hut with ⟨η_r, hη_r, rfl⟩
    have hη_norm := ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη_r
    calc ‖(2 : ℝ) • cfg.gradControl (δ t) - (2 : ℝ) • (v t - vStar t) + β • η_r‖
        ≤ (‖(2 : ℝ) • cfg.gradControl (δ t)‖ + ‖(2 : ℝ) • (v t - vStar t)‖) + ‖β • η_r‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = 2 * ‖cfg.gradControl (δ t)‖ + 2 * ‖w t‖ + β * ‖η_r‖ := by
          simp only [w, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.norm_of_nonneg hβ_pos.le]
      _ ≤ 2 * Wsum + 2 * Mw + β * Real.sqrt (Fintype.card (Fin d)) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (cfg.norm_gradControl_le (δ t)) (by norm_num))
            (mul_le_mul_of_nonneg_left (hw_bd t ht) (by norm_num)))
            (mul_le_mul_of_nonneg_left hη_norm hβ_pos.le)
  have hvStar_cont := continuousOn_Ici_of_hasDerivAt hvStar
  have hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)) := hv_sol.1.sub hvStar_cont
  have hr_cont : ContinuousOn r (Set.Ici (0 : ℝ)) :=
    ((continuousOn_Ici_of_hasDerivAt hq).sub hv_sol.1).add hvStar_cont
  have hδ_cont := continuousOn_Ici_of_hasDerivAt hδ_deriv
  have hS_cont : ContinuousOn (fun t ↦ cfg.gradControl (δ t)) (Set.Ici (0 : ℝ)) := by
    have hfn : (fun t ↦ cfg.gradControl (δ t)) =
        fun t ↦ ∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i :=
      funext fun t ↦ cfg.gradControl_def (δ t)
    rw [hfn]; exact cfg.continuousOn_sum_bearing_of_ne hδ_cont hne
  have hq'_cont : ContinuousOn q' (Set.Ici (0 : ℝ)) := by
    have hfn : q' = fun t ↦ cfg.gradControl (δ t) - v t + vStar t :=
      funext fun t ↦ cfg.doubleIntegratorBoundedObserverRHS_apply (δ t) (v t) (vStar t)
    rw [hfn]; exact (hS_cont.sub hv_sol.1).add hvStar_cont
  have hw_l2 : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖w s‖ ^ 2 ≤ V 0 / 1 := fun T hT ↦ by
    obtain ⟨hVac, hdiss⟩ := hV_ac_diss T hT
    refine ODE.integral_norm_sq_le_of_lyapunov_dissipation hT zero_lt_one hVac (hV_nonneg T hT)
      ((hw_cont.mono Set.Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [hdiss] with t ht
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg ((r t).ofLp j)]
  let Mw' : ℝ := Mu + Ma
  have hMw'_nn : 0 ≤ Mw' := by dsimp [Mw', Mu, Ma]; positivity
  have hw_ac : ∀ T > (0 : ℝ), ∃ w' : ℝ → EuclideanSpace ℝ (Fin d),
      IntervalIntegrable w' volume 0 T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, w t = w 0 + ∫ s in (0 : ℝ)..t, w' s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ‖w' t‖ ≤ Mw' := fun T hT ↦ by
    obtain ⟨u, hu_int, hv_rep, hu_ae⟩ := hv_sol.2 T hT
    obtain ⟨ha_int, hvStar_rep⟩ :=
      isAbsolutelyContinuousOn_of_hasDerivAt_cont hT.le hvStar haStar_cont
    refine ⟨fun t ↦ u t - aStar t, hu_int.sub ha_int, fun t ht ↦ ?_, ?_⟩
    · have hsub_set : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
      rw [intervalIntegral.integral_sub (hu_int.mono_set hsub_set) (ha_int.mono_set hsub_set)]
      dsimp only [w]; rw [hv_rep t ht, hvStar_rep t ht]; abel
    · filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with t hut ht_mem
      exact (norm_sub_le _ _).trans
        (add_le_add (hu_mem_bd t ht_mem.1 (u t) hut) (ha_norm_bd t ht_mem.1))
  have hw_lim := ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd
    hMw'_nn hw_ac hw_l2
  let cr : ℝ := (β - η) / (Mqr + 1)
  have hcr_pos : 0 < cr := by dsimp [cr, Mqr]; positivity
  have hr_l2 : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖r s‖ ^ 2 ≤ V 0 / cr := fun T hT ↦ by
    obtain ⟨hVac, hdiss⟩ := hV_ac_diss T hT
    refine ODE.integral_norm_sq_le_of_lyapunov_dissipation hT hcr_pos hVac (hV_nonneg T hT)
      ((hr_cont.mono Set.Icc_subset_Ici_self).aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [hdiss, ae_restrict_mem measurableSet_Icc] with t ht ht_mem
    have hsq_le_l1 : ‖r t‖ ^ 2 ≤ (Mqr + 1) * ∑ j : Fin d, |(r t).ofLp j| := by
      rw [sq]; exact mul_le_mul (by linarith [hr_bd t ht_mem.1]) (norm_le_sum_abs_ofLp (r t))
        (norm_nonneg _) (by dsimp [Mqr]; positivity)
    have hpos : 0 < Mqr + 1 := by dsimp [Mqr]; positivity
    have hmul : cr * ‖r t‖ ^ 2 ≤ (β - η) * ∑ j : Fin d, |(r t).ofLp j| := by
      calc cr * ‖r t‖ ^ 2 ≤ cr * ((Mqr + 1) * ∑ j : Fin d, |(r t).ofLp j|) :=
            mul_le_mul_of_nonneg_left hsq_le_l1 hcr_pos.le
        _ = (β - η) * ∑ j : Fin d, |(r t).ofLp j| := by dsimp only [cr]; field_simp [hpos.ne']
    linarith [sq_nonneg ‖w t‖]
  let Mq' : ℝ := Wsum + Mw
  have hr_ac : ∀ T > (0 : ℝ), ∃ r' : ℝ → EuclideanSpace ℝ (Fin d),
      IntervalIntegrable r' volume 0 T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, r t = r 0 + ∫ s in (0 : ℝ)..t, r' s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ‖r' t‖ ≤ Mq' + Mw' := fun T hT ↦ by
    obtain ⟨hq'_int, hq_rep⟩ := isAbsolutelyContinuousOn_of_hasDerivAt_cont hT.le hq hq'_cont
    obtain ⟨w', hw'_int, hw_rep, hw'_ae⟩ := hw_ac T hT
    refine ⟨fun t ↦ q' t - w' t, hq'_int.sub hw'_int, fun t ht ↦ ?_, ?_⟩
    · have hsub_set : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
      rw [intervalIntegral.integral_sub (hq'_int.mono_set hsub_set) (hw'_int.mono_set hsub_set)]
      have hr_eq : ∀ s, r s = q s - w s := fun s ↦ by dsimp only [r, w]; abel
      rw [hr_eq t, hr_eq 0, hq_rep t ht, hw_rep t ht]; abel
    · filter_upwards [hw'_ae, ae_restrict_mem measurableSet_Icc] with t hwt ht_mem
      have hq't : ‖q' t‖ ≤ Mq' := by
        have hq'_eq : q' t = cfg.gradControl (δ t) - w t := by
          dsimp only [q', w]; rw [doubleIntegratorBoundedObserverRHS_apply]; abel
        rw [hq'_eq]
        exact (norm_sub_le _ _).trans
          (add_le_add (cfg.norm_gradControl_le (δ t)) (hw_bd t ht_mem.1))
      exact (norm_sub_le _ _).trans (add_le_add hq't hwt)
  have hr_lim := ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd
    (by dsimp [Mq']; positivity) hr_ac hr_l2
  have hq_lim : Tendsto q atTop (𝓝 0) := by
    have hq_eq : q = fun t ↦ r t + w t := funext fun _ ↦ by dsimp only [r, w]; abel
    rw [hq_eq]; simpa using hr_lim.add hw_lim
  have hrem_lim : Tendsto (fun t ↦ -w t) atTop (𝓝 0) := by
    simpa using hw_lim.neg
  have hqz_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt q ((∑ i : Fin n, cfg.weight i • cfg.bearing (δ t) i) + (-w t)) t := by
    intro t ht; convert hq t ht using 1
    dsimp only [w, δ]; rw [doubleIntegratorBoundedObserverRHS_apply, gradControl_def]; abel
  obtain ⟨ε, hε, hdist⟩ := cfg.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv
    (cfg.subgradientCondition_of_ne_of_eq hne₀ heq) hMw_nn hδ_lip hne hqz_deriv hq_lim hrem_lim
  let Mq'' : ℝ := (Wsum * (2 / ε)) * Mw + Mw'
  let K_q'' : ℝ≥0 := ⟨Mq'', by positivity⟩
  have hq'_lip : LipschitzOnWith K_q'' q' (Set.Ici (0 : ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
    let T := max s t + 1
    have hT_pos : 0 < T := by linarith [mem_Ici.mp hs, le_max_left s t]
    obtain ⟨w', hw'_int, hw_rep, hw'_ae⟩ := hw_ac T hT_pos
    have hw_lip_T := ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
      (M := ⟨Mw', hMw'_nn⟩) hw'_int hw_rep hw'_ae
    have hs_T : s ∈ Set.Icc (0 : ℝ) T := ⟨hs, by dsimp [T]; linarith [le_max_left s t]⟩
    have ht_T : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, by dsimp [T]; linarith [le_max_right s t]⟩
    have hd_S : ‖cfg.gradControl (δ s) - cfg.gradControl (δ t)‖ ≤
        (Wsum * (2 / ε)) * Mw * dist s t := by
      calc
        ‖cfg.gradControl (δ s) - cfg.gradControl (δ t)‖
            ≤ (Wsum * (2 / ε)) * ‖δ s - δ t‖ :=
              cfg.norm_gradControl_sub_le_of_dist_ge hε (hdist s hs) (hdist t ht)
        _ ≤ (Wsum * (2 / ε)) * (Mw * |s - t|) :=
            mul_le_mul_of_nonneg_left (hδ_lip s hs t ht) (by positivity)
        _ = (Wsum * (2 / ε)) * Mw * dist s t := by rw [Real.dist_eq]; ring
    have hd_w : ‖w s - w t‖ ≤ Mw' * dist s t := by
      have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hw_lip_T) s hs_T t ht_T
      rwa [dist_eq_norm] at h1
    have hq'_eq : ∀ τ, q' τ = cfg.gradControl (δ τ) - w τ := fun τ ↦ by
      dsimp only [q', w]; rw [doubleIntegratorBoundedObserverRHS_apply]; abel
    rw [dist_eq_norm, hq'_eq s, hq'_eq t]
    have hsplit : (cfg.gradControl (δ s) - w s) - (cfg.gradControl (δ t) - w t) =
        (cfg.gradControl (δ s) - cfg.gradControl (δ t)) - (w s - w t) := by abel
    rw [hsplit]
    have htri := norm_sub_le (cfg.gradControl (δ s) - cfg.gradControl (δ t)) (w s - w t)
    change _ ≤ Mq'' * dist s t
    dsimp only [Mq'']
    linarith
  have hq'_lim :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hq_lim hq hq'_lip.uniformContinuousOn
  have hS_lim : Tendsto (fun t ↦ cfg.gradControl (δ t)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t ↦ q' t + w t) atTop
        (𝓝 ((0 : EuclideanSpace ℝ (Fin d)) + 0)) := hq'_lim.add hw_lim
    rw [add_zero] at hlim0
    exact hlim0.congr fun t ↦ by
      dsimp only [q', w]; rw [doubleIntegratorBoundedObserverRHS_apply]; abel
  have hp_track := cfg.tendsto_sub_eq_zero_of_gradControl_tendsto_zero hne₀ heq hδ_bd hS_lim
  have hfn_track : (fun t ↦ p t - (pStar + c t)) = fun t ↦ δ t - pStar :=
    funext fun _ ↦ by dsimp only [δ]; abel
  rw [hfn_track]
  exact ⟨hp_track, hw_lim, hq_lim⟩

/-- **Theorem 9** specialized to the unique initial Fermat–Weber point
`cfg.fermatWeberPoint hsub`. -/
theorem tendsto_fermatWeberPoint_of_doubleIntegratorBoundedControl
    (hsub : cfg.SubgradientCondition) {β η : ℝ} (hη_nn : 0 ≤ η) (hβη : η < β)
    {p c v vStar aStar q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ (0 : ℝ), HasDerivAt p (v t) t)
    (hc : ∀ t ≥ (0 : ℝ), HasDerivAt c (vStar t) t)
    (hvStar : ∀ t ≥ (0 : ℝ), HasDerivAt vStar (aStar t) t)
    (haStar_cont : ContinuousOn aStar (Set.Ici (0 : ℝ)))
    (haStar_bd : ∀ t ≥ (0 : ℝ), ∀ j : Fin d, |(aStar t).ofLp j| ≤ η)
    (hq : ∀ t ≥ (0 : ℝ), HasDerivAt q
      (cfg.doubleIntegratorBoundedObserverRHS (p t - c t) (v t) (vStar t)) t)
    (hv_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t vt ↦ cfg.doubleIntegratorBoundedFilippovRHS β (p t - c t) (q t) vt (vStar t)) 0 v)
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t - c t ≠ cfg.pos i) :
    Tendsto (fun t ↦ p t - (cfg.fermatWeberPoint hsub + c t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ v t - vStar t) atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_doubleIntegratorBoundedControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hη_nn hβη hp hc hvStar haStar_cont haStar_bd
    hq hv_sol hne

end BeaconConfig

end Papers.arxiv_2410_18470

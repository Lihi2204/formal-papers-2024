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

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2410_18470.BeaconSeparation

/-!
# Double-Integrator Agent with Stationary Beacons (Theorem 7)

This module formalizes Section 2.2 (Eq. `(3)`) and Section 4.1 (Theorem 7,
, Eq. `(31)`) of Le-Phan, Nguyen, Ahn, and Trinh (`arXiv:2410.18470v1`,
`lines 173-178`, `lines 715-733`) for a double-integrator agent `p'(t) = v(t)`,
`v'(t) = u(t)` navigating to the Fermat–Weber point `p*` of stationary beacons:

1. **Double-integrator dynamics (`IsDoubleIntegratorSol`)**: `p'(t) = v(t)`, `v'(t) = u(t)`.
2. **PD-like control law (`BeaconConfig.doubleIntegratorStationaryControl`, Eq. `(31)`)**:
   `u(p, v) = ∑ i, ω_i • g_i(p) - k • v = gradControl p - k • v` (`k > 0`).
3. **Lyapunov dissipation (`BeaconConfig.doubleIntegratorStationaryLyap`)**:
   `V(p, v) = V₀(p) + (1 / 2) * ‖v‖²`, exact derivative `V'(t) = -k * ‖v(t)‖²`.
4. **Global asymptotic convergence (Theorem 7)**:
   `BeaconConfig.tendsto_of_doubleIntegratorStationaryControl` and
   `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorStationaryControl`: under
   collision avoidance `p(t) ≠ p_i` alone (via automatic uniform separation
   `BeaconSeparation.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv`),
   `v(t) → 0` and `p(t) → p*`.
5. **Global ODE existence and safe-ball invariance**:
   `BeaconConfig.exists_isDoubleIntegratorSol_stationaryControl`,
   `BeaconConfig.exists_isDoubleIntegratorSol_and_tendsto_stationaryControl`, and
   `BeaconConfig.exists_isDoubleIntegratorSol_fermatWeberPoint_stationaryControl`.

## Main declarations

- `Papers.arxiv_2410_18470.IsDoubleIntegratorSol`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorStationaryControl`
- `Papers.arxiv_2410_18470.BeaconConfig.doubleIntegratorStationaryLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.hasDerivAt_doubleIntegratorStationaryLyap`
- `Papers.arxiv_2410_18470.BeaconConfig.tendsto_of_doubleIntegratorStationaryControl`
- `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorStationaryControl`
- `Papers.arxiv_2410_18470.BeaconConfig.exists_isDoubleIntegratorSol_stationaryControl`
- `BeaconConfig.exists_isDoubleIntegratorSol_and_tendsto_stationaryControl`
- `BeaconConfig.exists_isDoubleIntegratorSol_fermatWeberPoint_stationaryControl`

## Source correspondence

- `autosam.tex`:
  - Section 2.2 (`lines 173-178`, Eq. `(3)`): `IsDoubleIntegratorSol`.
  - Section 4.1 & Theorem 7 (`lines 716-733`, Eq. `(31)`, ):
    `BeaconConfig.doubleIntegratorStationaryControl`,
    `BeaconConfig.doubleIntegratorStationaryLyap`,
    `BeaconConfig.hasDerivAt_doubleIntegratorStationaryLyap`,
    `BeaconConfig.tendsto_of_doubleIntegratorStationaryControl`,
    `BeaconConfig.tendsto_fermatWeberPoint_of_doubleIntegratorStationaryControl`,
    `BeaconConfig.exists_isDoubleIntegratorSol_stationaryControl`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

/-! ### Double-Integrator Dynamics (`autosam.tex`, Eq. `(3)`) -/

/-- Double-integrator agent dynamics Eq. `(3)`: `p'(t) = v(t)` and `v'(t) = u(t)` for all
`t ≥ 0` (`autosam.tex:173-178`). -/
@[expose] def IsDoubleIntegratorSol {d : ℕ} (p v u : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t

/-- Characterization of `IsDoubleIntegratorSol`. -/
@[simp, grind =]
theorem isDoubleIntegratorSol_iff {d : ℕ} {p v u : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsDoubleIntegratorSol p v u ↔
      ∀ t ≥ (0 : ℝ), HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t := Iff.rfl

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-! ### Stationary Beacons — PD-Like Control Law (Theorem 7, Eq. `(31)`) -/

/-- PD-like bearing-only control law for a double-integrator agent with stationary beacons
(`autosam.tex`, Eq. `(31)`): `u(p, v) = ∑ i, ω_i • g_i(p) - k • v`. -/
@[expose] noncomputable def doubleIntegratorStationaryControl (k : ℝ)
    (p v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cfg.gradControl p - k • v

theorem doubleIntegratorStationaryControl_def (k : ℝ) :
    cfg.doubleIntegratorStationaryControl k = fun p v ↦ cfg.gradControl p - k • v := rfl

@[simp, grind =]
theorem doubleIntegratorStationaryControl_apply (k : ℝ)
    (p v : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorStationaryControl k p v = cfg.gradControl p - k • v := rfl

theorem doubleIntegratorStationaryControl_eq_sum (k : ℝ)
    (p v : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorStationaryControl k p v =
      (∑ i : Fin n, cfg.weight i • cfg.bearing p i) - k • v := by
  rw [doubleIntegratorStationaryControl_apply, gradControl_def]

/-- Lyapunov function `V(p, v) = V₀(p) + (1 / 2) * ‖v‖²` for the stationary double-integrator
PD-like control law (`autosam.tex`, line 724). -/
@[expose] noncomputable def doubleIntegratorStationaryLyap
    (pStar p v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cfg.bearingLyap pStar p + (1 / 2 : ℝ) * ‖v‖ ^ 2

theorem doubleIntegratorStationaryLyap_def (pStar : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorStationaryLyap pStar =
      fun p v ↦ cfg.bearingLyap pStar p + (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

@[simp, grind =]
theorem doubleIntegratorStationaryLyap_apply (pStar p v : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorStationaryLyap pStar p v =
      cfg.bearingLyap pStar p + (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

theorem doubleIntegratorStationaryLyap_nonneg (pStar p v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cfg.doubleIntegratorStationaryLyap pStar p v :=
  add_nonneg (cfg.bearingLyap_nonneg pStar p) (by positivity)

theorem doubleIntegratorStationaryLyap_eq_zero_iff
    {pStar : EuclideanSpace ℝ (Fin d)} (hne : ∀ i, pStar ≠ cfg.pos i)
    (p v : EuclideanSpace ℝ (Fin d)) :
    cfg.doubleIntegratorStationaryLyap pStar p v = 0 ↔ p = pStar ∧ v = 0 := by
  rw [doubleIntegratorStationaryLyap_apply]
  have h1 := cfg.bearingLyap_nonneg pStar p
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by positivity
  refine ⟨fun h ↦ ⟨(cfg.bearingLyap_eq_zero_iff hne p).mp (by linarith),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩, fun ⟨hp, hv⟩ ↦ ?_⟩
  subst hp hv; simp [cfg.bearingLyap_self _ hne]

/-- Exact Lyapunov derivative `V'(t) = -k * ‖v(t)‖²` along Eq. `(31)`
(`autosam.tex`, lines 725–731). -/
theorem hasDerivAt_doubleIntegratorStationaryLyap
    {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {k : ℝ} {p v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hp : HasDerivAt p (v t) t)
    (hv : HasDerivAt v (cfg.doubleIntegratorStationaryControl k (p t) (v t)) t)
    (hne : ∀ i : Fin n, p t ≠ cfg.pos i) :
    HasDerivAt (fun s ↦ cfg.doubleIntegratorStationaryLyap pStar (p s) (v s))
      (-k * ‖v t‖ ^ 2) t := by
  have hc0 : HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) 0 t := hasDerivAt_const t 0
  convert (cfg.hasDerivAt_bearingLyap heq hp hc0 (by simpa using hne)).add
    (hasDerivAt_half_norm_sq 0 hv) using 1
  · ext s; simp [doubleIntegratorStationaryLyap_apply]
  · simp only [sub_zero, zero_sub, doubleIntegratorStationaryControl_eq_sum]
    rw [inner_neg_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (v t)]; ring

/-- Nonincrease of `doubleIntegratorStationaryLyap` along collision-free solutions of Eq. `(31)`. -/
theorem doubleIntegratorStationaryLyap_le_initial
    {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {k : ℝ} (hk : 0 ≤ k) {p v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDoubleIntegratorSol p v
      (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)))
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t ≠ cfg.pos i)
    {t : ℝ} (ht : 0 ≤ t) :
    cfg.doubleIntegratorStationaryLyap pStar (p t) (v t) ≤
      cfg.doubleIntegratorStationaryLyap pStar (p 0) (v 0) := by
  let V : ℝ → ℝ := fun s ↦ cfg.doubleIntegratorStationaryLyap pStar (p s) (v s)
  let V' : ℝ → ℝ := fun s ↦ -k * ‖v s‖ ^ 2
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s :=
    fun s hs ↦ (cfg.hasDerivAt_doubleIntegratorStationaryLyap heq
      (hsol s hs).1 (hsol s hs).2 (hne s hs)).hasDerivWithinAt
  have hVcont : ContinuousOn V (Set.Ici (0 : ℝ)) := fun s hs ↦
    (cfg.hasDerivAt_doubleIntegratorStationaryLyap heq
      (hsol s hs).1 (hsol s hs).2 (hne s hs)).continuousAt.continuousWithinAt
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -(0 : ℝ) * V s := fun s _ ↦ by
    dsimp only [V']; rw [neg_zero, zero_mul]; nlinarith [sq_nonneg ‖v s‖]
  simpa [V] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hVcont hVd hle ht

/-- **Theorem 7** (, `autosam.tex:721-733`, Eq. `(31)`):
for stationary beacons and a double-integrator agent under the PD-like control law Eq. `(31)`
(`k > 0`), under collision avoidance `p(t) ≠ p_i` alone (with automatic uniform beacon separation
from `BeaconSeparation.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv`),
`v(t) → 0` and `p(t) → p*` as `t → ∞`. -/
theorem tendsto_of_doubleIntegratorStationaryControl [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i : Fin n, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {k : ℝ} (hk : 0 < k) {p v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDoubleIntegratorSol p v
      (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)))
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t ≠ cfg.pos i) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 pStar) := by
  let V : ℝ → ℝ := fun t ↦ cfg.doubleIntegratorStationaryLyap pStar (p t) (v t)
  have hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t :=
    fun t _ ↦ cfg.doubleIntegratorStationaryLyap_nonneg pStar (p t) (v t)
  have hV_le : ∀ t ≥ (0 : ℝ), V t ≤ V 0 :=
    fun t ht ↦ cfg.doubleIntegratorStationaryLyap_le_initial heq hk.le hsol hne ht
  let M_v : ℝ := Real.sqrt (2 * V 0)
  have hM_v_nn : 0 ≤ M_v := Real.sqrt_nonneg _
  have hv_bd : ∀ t ≥ (0 : ℝ), ‖v t‖ ≤ M_v := fun t ht ↦ by
    have hVt := hV_le t ht
    dsimp only [V] at hVt
    rw [doubleIntegratorStationaryLyap_apply] at hVt
    exact Real.le_sqrt_of_sq_le (by linarith [cfg.bearingLyap_nonneg pStar (p t)])
  let M_rad : ℝ := quadBoundRoot
    (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue (cfg.maxEqDist pStar) (V 0)
  have hp_bd : ∀ t ≥ (0 : ℝ), ‖p t - pStar‖ ≤ M_rad := fun t ht ↦ by
    have hVt := hV_le t ht
    dsimp only [V] at hVt
    rw [doubleIntegratorStationaryLyap_apply] at hVt
    exact cfg.norm_sub_le_quadBoundRoot hne₀ (hV_nonneg 0 le_rfl)
      (by linarith [show 0 ≤ (1 / 2 : ℝ) * ‖v t‖ ^ 2 by positivity])
  have hp_lip : ∀ t₁ ≥ (0 : ℝ), ∀ t₂ ≥ (0 : ℝ), ‖p t₁ - p t₂‖ ≤ M_v * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hsol s hs).1.hasDerivWithinAt) hv_bd ht₂ ht₁
  let W_tot : ℝ := ∑ i : Fin n, cfg.weight i
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le
  let M_v' : ℝ := W_tot + k * M_v
  have hM_v'_nn : 0 ≤ M_v' := by dsimp only [M_v']; positivity
  have hv'_bd : ∀ t ≥ (0 : ℝ), ‖cfg.doubleIntegratorStationaryControl k (p t) (v t)‖ ≤ M_v' :=
    fun t ht ↦ by
      rw [doubleIntegratorStationaryControl_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hk.le]
      exact add_le_add (cfg.norm_gradControl_le (p t))
        (mul_le_mul_of_nonneg_left (hv_bd t ht) hk.le)
  have hv'_cont : ContinuousOn
      (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)) (Set.Ici (0 : ℝ)) := by
    have hfn : (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)) =
        fun t ↦ (∑ i : Fin n, cfg.weight i • cfg.bearing (p t) i) - k • v t :=
      funext fun t ↦ cfg.doubleIntegratorStationaryControl_eq_sum k (p t) (v t)
    rw [hfn]
    have hp_cont : ContinuousOn p (Set.Ici (0 : ℝ)) :=
      fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt
    have hv_cont : ContinuousOn v (Set.Ici (0 : ℝ)) :=
      fun t ht ↦ (hsol t ht).2.continuousAt.continuousWithinAt
    exact (cfg.continuousOn_sum_bearing_of_ne hp_cont hne).sub
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ k) (Set.Ici 0)).smul hv_cont)
  have hl2_v : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 ≤ V 0 / k := by
    intro T hT
    have hsub : Set.uIcc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hT]; exact fun s hs ↦ hs.1
    have hv_cont : ContinuousOn v (Set.Ici (0 : ℝ)) :=
      fun t ht ↦ (hsol t ht).2.continuousAt.continuousWithinAt
    have hVd : ∀ s ∈ Set.uIcc (0 : ℝ) T, HasDerivAt V (-k * ‖v s‖ ^ 2) s := fun s hs ↦
      cfg.hasDerivAt_doubleIntegratorStationaryLyap heq
        (hsol s (hsub hs)).1 (hsol s (hsub hs)).2 (hne s (hsub hs))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hVd
      (((hv_cont.mono hsub).norm.pow 2).intervalIntegrable.const_mul (-k))
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [le_div_iff₀ hk]; nlinarith [hV_nonneg T hT]
  have hv_ac : ∀ T > (0 : ℝ), ∃ w : ℝ → EuclideanSpace ℝ (Fin d),
      IntervalIntegrable w volume 0 T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, v t = v 0 + ∫ s in (0 : ℝ)..t, w s) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ‖w t‖ ≤ M_v' := by
    intro T hT
    let u : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
      cfg.doubleIntegratorStationaryControl k (p t) (v t)
    have hsub_T : Set.uIcc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := by
      rw [Set.uIcc_of_le hT.le]; exact fun s hs ↦ hs.1
    refine ⟨u, (hv'_cont.mono hsub_T).intervalIntegrable, fun t ht ↦ ?_, ?_⟩
    · have hsub_t : Set.uIcc (0 : ℝ) t ⊆ Set.Ici (0 : ℝ) := by
        rw [Set.uIcc_of_le ht.1]; exact fun s hs ↦ hs.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ (hsol s (hsub_t hs)).2) ((hv'_cont.mono hsub_t).intervalIntegrable),
        add_sub_cancel]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hv'_bd s hs.1
  have hv_lim : Tendsto v atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isAbsolutelyContinuousOn_l2_and_ae_deriv_bdd hM_v'_nn hv_ac hl2_v
  have hrem_lim : Tendsto (fun t ↦ -k • v t) atTop (𝓝 0) := by
    simpa [smul_zero] using hv_lim.const_smul (-k)
  have hz_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v ((∑ i : Fin n, cfg.weight i • cfg.bearing (p t) i) + (-k • v t)) t := by
    intro t ht
    convert (hsol t ht).2 using 1
    dsimp only; rw [doubleIntegratorStationaryControl_eq_sum, sub_eq_add_neg, neg_smul]
  obtain ⟨ε, hε, hdist⟩ := cfg.exists_pos_distTo_le_of_lipschitz_of_tendsto_antideriv
    (cfg.subgradientCondition_of_ne_of_eq hne₀ heq) hM_v_nn hp_lip hne hz_deriv hv_lim hrem_lim
  let v' : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)
  let K_v' : ℝ≥0 := ⟨(W_tot * (2 / ε)) * M_v + k * M_v', by positivity⟩
  have hv'_lip : LipschitzOnWith K_v' v' (Set.Ici (0 : ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, Real.dist_eq]
    have hv_lip_pt : ‖v t₁ - v t₂‖ ≤ M_v' * |t₁ - t₂| := by
      simpa [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hsol s hs).2.hasDerivWithinAt) hv'_bd ht₂ ht₁
    have hs_lip_pt : ‖cfg.gradControl (p t₁) - cfg.gradControl (p t₂)‖ ≤
        (W_tot * (2 / ε)) * M_v * |t₁ - t₂| := by
      calc
        ‖cfg.gradControl (p t₁) - cfg.gradControl (p t₂)‖
            ≤ (W_tot * (2 / ε)) * ‖p t₁ - p t₂‖ :=
              cfg.norm_gradControl_sub_le_of_dist_ge hε (hdist t₁ ht₁) (hdist t₂ ht₂)
        _ ≤ (W_tot * (2 / ε)) * (M_v * |t₁ - t₂|) :=
            mul_le_mul_of_nonneg_left (hp_lip t₁ ht₁ t₂ ht₂) (by positivity)
        _ = (W_tot * (2 / ε)) * M_v * |t₁ - t₂| := by ring
    have hsplit : v' t₁ - v' t₂ =
        (cfg.gradControl (p t₁) - cfg.gradControl (p t₂)) - k • (v t₁ - v t₂) := by
      dsimp only [v']; simp only [doubleIntegratorStationaryControl_apply, smul_sub]; abel
    rw [hsplit]
    calc
      ‖(cfg.gradControl (p t₁) - cfg.gradControl (p t₂)) - k • (v t₁ - v t₂)‖
          ≤ ‖cfg.gradControl (p t₁) - cfg.gradControl (p t₂)‖ + ‖k • (v t₁ - v t₂)‖ :=
            norm_sub_le _ _
      _ = ‖cfg.gradControl (p t₁) - cfg.gradControl (p t₂)‖ + k * ‖v t₁ - v t₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hk.le]
      _ ≤ (W_tot * (2 / ε)) * M_v * |t₁ - t₂| + k * (M_v' * |t₁ - t₂|) :=
          add_le_add hs_lip_pt (mul_le_mul_of_nonneg_left hv_lip_pt hk.le)
      _ = (K_v' : ℝ) * |t₁ - t₂| := by
          change (W_tot * (2 / ε)) * M_v * |t₁ - t₂| + k * (M_v' * |t₁ - t₂|) =
            ((W_tot * (2 / ε)) * M_v + k * M_v') * |t₁ - t₂|
          ring
  have hv'_lim := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt
    hv_lim (fun t ht ↦ (hsol t ht).2) hv'_lip.uniformContinuousOn
  have hs_lim : Tendsto (fun t ↦ cfg.gradControl (p t)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun t ↦ v' t + k • v t) atTop
        (𝓝 (0 + k • (0 : EuclideanSpace ℝ (Fin d)))) :=
      hv'_lim.add (hv_lim.const_smul k)
    rw [smul_zero, add_zero] at hlim0
    exact hlim0.congr fun t ↦ by
      dsimp only [v']; rw [doubleIntegratorStationaryControl_apply, sub_add_cancel]
  have hp_sub_lim := cfg.tendsto_sub_eq_zero_of_gradControl_tendsto_zero hne₀ heq hp_bd hs_lim
  exact ⟨hv_lim,
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hp_sub_lim)⟩

/-- **Theorem 7** specialized to the unique Fermat–Weber point `cfg.fermatWeberPoint hsub`. -/
theorem tendsto_fermatWeberPoint_of_doubleIntegratorStationaryControl
    (hsub : cfg.SubgradientCondition) {k : ℝ} (hk : 0 < k)
    {p v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDoubleIntegratorSol p v
      (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)))
    (hne : ∀ t ≥ (0 : ℝ), ∀ i : Fin n, p t ≠ cfg.pos i) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 (cfg.fermatWeberPoint hsub)) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.tendsto_of_doubleIntegratorStationaryControl (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hk hsol hne

private lemma locallyLipschitzOn_doubleIntegratorStationaryRHS (k : ℝ) :
    LocallyLipschitzOn
      {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ∀ i : Fin n, z.1 ≠ cfg.pos i}
      (fun z ↦ (z.2, cfg.doubleIntegratorStationaryControl k z.1 z.2)) := by
  intro z hz
  let i₀ : Fin n := ⟨0, by have := cfg.three_le_n; omega⟩
  let d_min : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (cfg.distTo z.1)
  have hd_pos : 0 < d_min :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ cfg.distTo_pos_iff.mpr (hz i)
  let r : ℝ := d_min / 2
  have hr_pos : 0 < r := half_pos hd_pos
  let W_tot : ℝ := ∑ i : Fin n, cfg.weight i
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg fun i _ ↦ (cfg.weight_pos i).le
  have hW2_nn : 0 ≤ W_tot * (2 / r) := by positivity
  let L : ℝ := max 1 (W_tot * (2 / r) + |k|)
  refine ⟨⟨L, le_max_of_le_left zero_le_one⟩, Metric.ball z r,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr_pos),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hdist : ∀ w ∈ Metric.ball z r, ∀ i : Fin n, r ≤ cfg.distTo w.1 i := by
    intro w hw i
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hwr : ‖w - z‖ < d_min / 2 := hw
    have hfst : ‖w.1 - z.1‖ ≤ ‖w - z‖ := norm_fst_le (w - z)
    have htri : cfg.distTo z.1 i ≤ cfg.distTo w.1 i + ‖w.1 - z.1‖ := by
      rw [distTo_def, distTo_def]
      exact norm_sub_le_norm_sub_add_norm_sub (cfg.pos i) w.1 z.1
    have hmin : d_min ≤ cfg.distTo z.1 i := Finset.inf'_le _ (Finset.mem_univ i)
    change d_min / 2 ≤ cfg.distTo w.1 i
    linarith
  have h1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have hgrad : ‖cfg.gradControl x.1 - cfg.gradControl y.1‖ ≤ (W_tot * (2 / r)) * ‖x - y‖ :=
    (cfg.norm_gradControl_sub_le_of_dist_ge hr_pos (hdist x hx) (hdist y hy)).trans
      (mul_le_mul_of_nonneg_left h1 hW2_nn)
  have hctrl : ‖cfg.doubleIntegratorStationaryControl k x.1 x.2 -
      cfg.doubleIntegratorStationaryControl k y.1 y.2‖ ≤
      (W_tot * (2 / r) + |k|) * ‖x - y‖ := by
    have hsplit : cfg.doubleIntegratorStationaryControl k x.1 x.2 -
        cfg.doubleIntegratorStationaryControl k y.1 y.2 =
        (cfg.gradControl x.1 - cfg.gradControl y.1) - k • (x.2 - y.2) := by
      simp only [doubleIntegratorStationaryControl_apply, smul_sub]
      abel
    rw [hsplit]
    calc
      ‖(cfg.gradControl x.1 - cfg.gradControl y.1) - k • (x.2 - y.2)‖
          ≤ ‖cfg.gradControl x.1 - cfg.gradControl y.1‖ + ‖k • (x.2 - y.2)‖ := norm_sub_le _ _
      _ = ‖cfg.gradControl x.1 - cfg.gradControl y.1‖ + |k| * ‖x.2 - y.2‖ := by
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (W_tot * (2 / r)) * ‖x - y‖ + |k| * ‖x - y‖ :=
            add_le_add hgrad (mul_le_mul_of_nonneg_left h2 (abs_nonneg k))
      _ = (W_tot * (2 / r) + |k|) * ‖x - y‖ := by ring
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖x.2 - y.2‖ ≤ L * ‖x - y‖
    exact h2.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  · change ‖cfg.doubleIntegratorStationaryControl k x.1 x.2 -
      cfg.doubleIntegratorStationaryControl k y.1 y.2‖ ≤ L * ‖x - y‖
    exact hctrl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma hasFDerivAt_doubleIntegratorStationaryLyap
    {pStar : EuclideanSpace ℝ (Fin d)}
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {p v : EuclideanSpace ℝ (Fin d)} (hne : ∀ i : Fin n, p ≠ cfg.pos i) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        cfg.doubleIntegratorStationaryLyap pStar z.1 z.2)
      ((∑ i : Fin n, (-cfg.weight i) • innerSL ℝ (cfg.bearing p i)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) +
        (innerSL ℝ v).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
      (p, v) := by
  have hfn : cfg.bearingLyap pStar = fun q ↦
      cfg.cost q - ∑ i : Fin n, cfg.weight i * ⟪cfg.pos i, cfg.bearing pStar i⟫_ℝ := by
    ext q
    rw [cfg.bearingLyap_eq_sum_norm_sub_inner, cost_def]
    have hzero : ∑ i : Fin n, cfg.weight i * ⟪q, cfg.bearing pStar i⟫_ℝ = 0 := by
      have h1 : ⟪q, ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i⟫_ℝ = 0 := by
        rw [heq, inner_zero_right]
      simpa only [inner_sum, real_inner_smul_right] using h1
    calc
      ∑ i : Fin n, cfg.weight i * (‖cfg.pos i - q‖ - ⟪cfg.pos i - q, cfg.bearing pStar i⟫_ℝ)
          = ∑ i : Fin n, (cfg.weight i * ‖q - cfg.pos i‖ -
              cfg.weight i * ⟪cfg.pos i, cfg.bearing pStar i⟫_ℝ +
              cfg.weight i * ⟪q, cfg.bearing pStar i⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_sub_rev, inner_sub_left]
            ring
      _ = (∑ i : Fin n, cfg.weight i * ‖q - cfg.pos i‖) -
            (∑ i : Fin n, cfg.weight i * ⟪cfg.pos i, cfg.bearing pStar i⟫_ℝ) +
            ∑ i : Fin n, cfg.weight i * ⟪q, cfg.bearing pStar i⟫_ℝ := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, cfg.weight i * ‖q - cfg.pos i‖) -
            ∑ i : Fin n, cfg.weight i * ⟪cfg.pos i, cfg.bearing pStar i⟫_ℝ := by
            rw [hzero, add_zero]
  have hV0 : HasFDerivAt (cfg.bearingLyap pStar)
      (∑ i : Fin n, (-cfg.weight i) • innerSL ℝ (cfg.bearing p i)) p := by
    rw [hfn]
    exact (cfg.hasFDerivAt_cost_of_ne hne).sub_const _
  have hvel : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (innerSL ℝ v) v := by
    rw [hasFDerivAt_iff_tendsto]
    have hlim : Tendsto (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖w - v‖)
        (𝓝 v) (𝓝 0) := by
      simpa using (tendsto_norm_sub_self v).const_mul (1 / 2 : ℝ)
    refine hlim.congr' (Eventually.of_forall fun w ↦ ?_)
    have hid : (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 - innerSL ℝ v (w - v) =
        (1 / 2 : ℝ) * ‖w - v‖ ^ 2 := by
      rw [innerSL_apply_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm v w]
      ring
    dsimp only
    rw [hid, Real.norm_of_nonneg (by positivity)]
    by_cases hw : w = v
    · subst hw; simp
    · have hn : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
      field_simp [hn]
  have hfst : HasFDerivAt
      (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (p, v) := hasFDerivAt_fst
  have hsnd : HasFDerivAt
      (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (p, v) := hasFDerivAt_snd
  exact (hV0.comp (p, v) hfst).add (hvel.comp (p, v) hsnd)

/-- Global existence and safe-ball forward invariance for the stationary double-integrator PD-like
control law Eq. `(31)` (`k ≥ 0`): whenever the initial total Lyapunov energy
`V(p₀, v₀) = V₀(p₀) + (1 / 2) * ‖v₀‖²` lies strictly below the safe-ball threshold
`λ_min(M*) R² / (2 (R + max_i d_i*))` (`R = min_i d_i* - ε`), there exists a global
collision-free solution `(p, v)` on `[0, ∞)` remaining inside `B_R` for all `t ≥ 0`. -/
theorem exists_isDoubleIntegratorSol_stationaryControl [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i : Fin n, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε k : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) (hk : 0 ≤ k)
    (p₀ v₀ : EuclideanSpace ℝ (Fin d))
    (hV0 : cfg.doubleIntegratorStationaryLyap pStar p₀ v₀ <
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
        (2 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar))) :
    ∃ p v : ℝ → EuclideanSpace ℝ (Fin d),
      p 0 = p₀ ∧ v 0 = v₀ ∧
      IsDoubleIntegratorSol p v (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)) ∧
      (∀ t ≥ (0 : ℝ), p t ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, p t ≠ cfg.pos i) := by
  let E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let F : E → E := fun z ↦ (z.2, cfg.doubleIntegratorStationaryControl k z.1 z.2)
  let Ω : Set E := {z : E | ∀ i : Fin n, z.1 ≠ cfg.pos i}
  have hΩ_eq : Ω = ⋂ i : Fin n, Prod.fst ⁻¹' ({cfg.pos i}ᶜ) := by ext z; simp [Ω]
  have hΩ : IsOpen Ω := hΩ_eq ▸
    isOpen_iInter_of_finite fun i ↦ isClosed_singleton.isOpen_compl.preimage continuous_fst
  have hv : LocallyLipschitzOn Ω F := cfg.locallyLipschitzOn_doubleIntegratorStationaryRHS k
  let V₀_val : ℝ := cfg.doubleIntegratorStationaryLyap pStar p₀ v₀
  have hV₀_nn : 0 ≤ V₀_val := cfg.doubleIntegratorStationaryLyap_nonneg pStar p₀ v₀
  let lMin : ℝ := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  have hlMin_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hne₀).minEigenvalue_pos
  let dMax : ℝ := cfg.maxEqDist pStar
  have hdMax_pos : 0 < dMax :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne₀) (cfg.minEqDist_le_maxEqDist pStar)
  let R : ℝ := cfg.safeRadius pStar ε
  have hR_pos : 0 < R := cfg.safeRadius_pos hεR
  let R₀ : ℝ := quadBoundRoot lMin dMax V₀_val
  have hR₀_lt : R₀ < R := quadBoundRoot_lt_of_lt hlMin_pos hdMax_pos hR_pos hV₀_nn hV0
  let M_v : ℝ := Real.sqrt (2 * V₀_val)
  let K : Set E := Metric.closedBall pStar R₀ ×ˢ Metric.closedBall 0 M_v
  have hK_comp : IsCompact K := (isCompact_closedBall pStar R₀).prod (isCompact_closedBall 0 M_v)
  have hK_safe : ∀ z ∈ K, z.1 ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, z.1 ≠ cfg.pos i := by
    intro z hz
    have hz1 : ‖z.1 - pStar‖ ≤ R₀ := by
      simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz.1
    have hsafe : z.1 ∈ cfg.safeBall pStar ε := by
      rw [safeBall_def, Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hz1 hR₀_lt
    exact ⟨hsafe, fun i ↦ cfg.ne_pos_of_mem_safeBall hε0.le hsafe i⟩
  have hKΩ : K ⊆ Ω := fun z hz ↦ (hK_safe z hz).2
  let V_prod : E → ℝ := fun z ↦ cfg.doubleIntegratorStationaryLyap pStar z.1 z.2
  have hmem_K : ∀ z : E, V_prod z ≤ V₀_val → z ∈ K := by
    intro z hz
    dsimp only [V_prod] at hz
    rw [doubleIntegratorStationaryLyap_apply] at hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact cfg.norm_sub_le_quadBoundRoot hne₀ hV₀_nn
        (by linarith [show 0 ≤ (1 / 2 : ℝ) * ‖z.2‖ ^ 2 by positivity])
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le (by linarith [cfg.bearingLyap_nonneg pStar z.1])
  have hx₀ : (p₀, v₀) ∈ Ω := hKΩ (hmem_K (p₀, v₀) le_rfl)
  have hsub : {z ∈ Ω | V_prod z ≤ V_prod (p₀, v₀)} ⊆ K := fun z hz ↦ hmem_K z hz.2
  let V' : E → E →L[ℝ] ℝ := fun z ↦
    (∑ i : Fin n, (-cfg.weight i) • innerSL ℝ (cfg.bearing z.1 i)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) +
      (innerSL ℝ z.2).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
  have hV' : ∀ z ∈ Ω, HasFDerivAt V_prod (V' z) z := fun z hz ↦
    cfg.hasFDerivAt_doubleIntegratorStationaryLyap heq hz
  have hdiss : ∀ z ∈ Ω, V' z (F z) ≤ 0 := by
    intro z _
    change (∑ i : Fin n, (-cfg.weight i) • innerSL ℝ (cfg.bearing z.1 i)) z.2 +
      innerSL ℝ z.2 (cfg.doubleIntegratorStationaryControl k z.1 z.2) ≤ 0
    rw [doubleIntegratorStationaryControl_apply, gradControl_def]
    simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_sub_right, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hval :
        (∑ i : Fin n, -cfg.weight i * ⟪cfg.bearing z.1 i, z.2⟫_ℝ) +
          ((∑ i : Fin n, cfg.weight i * ⟪z.2, cfg.bearing z.1 i⟫_ℝ) - k * ‖z.2‖ ^ 2) =
        -k * ‖z.2‖ ^ 2 := by
      have hcancel :
          (∑ i : Fin n, -cfg.weight i * ⟪cfg.bearing z.1 i, z.2⟫_ℝ) +
            ∑ i : Fin n, cfg.weight i * ⟪z.2, cfg.bearing z.1 i⟫_ℝ = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [real_inner_comm (cfg.bearing z.1 i) z.2]
        ring
      linarith
    rw [hval]
    nlinarith [sq_nonneg ‖z.2‖]
  obtain ⟨x, hx_sol, hx_K, _, _⟩ :=
    ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt hΩ hv hK_comp hKΩ hx₀ hsub hV' hdiss
  let xExt : ℝ → E := fun t ↦ if 0 ≤ t then x t else (p₀, v₀) + t • F (p₀, v₀)
  have hxExt_nonneg : ∀ {s : ℝ}, 0 ≤ s → xExt s = x s := fun {s} hs ↦
    ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  have hxExt_neg : ∀ {s : ℝ}, s < 0 → xExt s = (p₀, v₀) + s • F (p₀, v₀) := fun {s} hs ↦
    ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hs) h).elim
  refine ⟨fun t ↦ (xExt t).1, fun t ↦ (xExt t).2, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hxExt_nonneg le_rfl, hx_sol.apply_zero]
  · dsimp only; rw [hxExt_nonneg le_rfl, hx_sol.apply_zero]
  · rw [isDoubleIntegratorSol_iff]
    intro t ht
    have hxt : HasDerivAt xExt (F (xExt t)) t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have hxExt0 : xExt 0 = (p₀, v₀) := by rw [hxExt_nonneg le_rfl, hx_sol.apply_zero]
        have hd_ici : HasDerivWithinAt xExt (F (p₀, v₀)) (Ici 0) 0 := by
          have hd0 := hx_sol.hasDerivWithinAt le_rfl
          rw [hx_sol.apply_zero] at hd0
          exact hd0.congr (fun s hs ↦ hxExt_nonneg hs) (hxExt_nonneg le_rfl)
        have hd_iic : HasDerivWithinAt xExt (F (p₀, v₀)) (Iic 0) 0 := by
          let g : ℝ → E := fun s ↦ (p₀, v₀) + s • F (p₀, v₀)
          have hg : HasDerivAt g (F (p₀, v₀)) 0 := by
            simpa [g] using
              ((hasDerivAt_id' (0 : ℝ)).smul_const (F (p₀, v₀))).const_add (p₀, v₀)
          refine hg.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [g, hxExt0])
          rcases eq_or_lt_of_le hs with rfl | hs_neg
          · simp [g, hxExt0]
          · exact hxExt_neg hs_neg
        rw [hxExt0]
        exact (hd_ici.union hd_iic).hasDerivAt (by rw [Set.Ici_union_Iic]; exact Filter.univ_mem)
      · have hxExt_t : xExt t = x t := hxExt_nonneg ht_pos.le
        rw [hxExt_t]
        exact (hx_sol.hasDerivAt ht_pos).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun s hs ↦ hxExt_nonneg hs.le)
    have hfst : HasFDerivAt
        (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (xExt t) := hasFDerivAt_fst
    have hsnd : HasFDerivAt
        (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (xExt t) := hasFDerivAt_snd
    exact ⟨hfst.comp_hasDerivAt t hxt, hsnd.comp_hasDerivAt t hxt⟩
  · intro t ht
    dsimp only
    rw [hxExt_nonneg ht]
    exact hK_safe (x t) (hx_K t ht)

/-- Global existence, safe-ball forward invariance, and asymptotic convergence (**Theorem 7**)
for the stationary double-integrator PD-like control law Eq. `(31)` (`k > 0`). -/
theorem exists_isDoubleIntegratorSol_and_tendsto_stationaryControl [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i : Fin n, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε k : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) (hk : 0 < k)
    (p₀ v₀ : EuclideanSpace ℝ (Fin d))
    (hV0 : cfg.doubleIntegratorStationaryLyap pStar p₀ v₀ <
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
        (2 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar))) :
    ∃ p v : ℝ → EuclideanSpace ℝ (Fin d),
      p 0 = p₀ ∧ v 0 = v₀ ∧
      IsDoubleIntegratorSol p v (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)) ∧
      (∀ t ≥ (0 : ℝ), p t ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, p t ≠ cfg.pos i) ∧
      Tendsto v atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 pStar) := by
  obtain ⟨p, v, hp0, hv0, hsol, hsafe⟩ :=
    cfg.exists_isDoubleIntegratorSol_stationaryControl hne₀ heq hε0 hεR hk.le p₀ v₀ hV0
  obtain ⟨hv_lim, hp_lim⟩ :=
    cfg.tendsto_of_doubleIntegratorStationaryControl hne₀ heq hk hsol fun t ht ↦ (hsafe t ht).2
  exact ⟨p, v, hp0, hv0, hsol, hsafe, hv_lim, hp_lim⟩

/-- Global existence, safe-ball forward invariance, and asymptotic convergence (**Theorem 7**)
specialized to the unique Fermat–Weber point `cfg.fermatWeberPoint hsub`. -/
theorem exists_isDoubleIntegratorSol_fermatWeberPoint_stationaryControl [NeZero d]
    (hsub : cfg.SubgradientCondition)
    {ε k : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub)) (hk : 0 < k)
    (p₀ v₀ : EuclideanSpace ℝ (Fin d))
    (hV0 : cfg.doubleIntegratorStationaryLyap (cfg.fermatWeberPoint hsub) p₀ v₀ <
      (cfg.eqProjMatrix_isHermitian (cfg.fermatWeberPoint hsub)).minEigenvalue *
        (cfg.safeRadius (cfg.fermatWeberPoint hsub) ε) ^ 2 /
        (2 * (cfg.safeRadius (cfg.fermatWeberPoint hsub) ε +
          cfg.maxEqDist (cfg.fermatWeberPoint hsub)))) :
    ∃ p v : ℝ → EuclideanSpace ℝ (Fin d),
      p 0 = p₀ ∧ v 0 = v₀ ∧
      IsDoubleIntegratorSol p v (fun t ↦ cfg.doubleIntegratorStationaryControl k (p t) (v t)) ∧
      (∀ t ≥ (0 : ℝ),
        p t ∈ cfg.safeBall (cfg.fermatWeberPoint hsub) ε ∧ ∀ i : Fin n, p t ≠ cfg.pos i) ∧
      Tendsto v atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 (cfg.fermatWeberPoint hsub)) :=
  cfg.exists_isDoubleIntegratorSol_and_tendsto_stationaryControl
    (cfg.fermatWeberPoint_ne_pos hsub) (cfg.sum_weight_smul_bearing_eq_zero hsub)
    hε0 hεR hk p₀ v₀ hV0

end BeaconConfig

end Papers.arxiv_2410_18470

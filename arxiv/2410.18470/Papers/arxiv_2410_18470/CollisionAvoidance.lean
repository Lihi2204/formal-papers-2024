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

public import Papers.arxiv_2410_18470.SingleIntegratorAdaptive

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Collision Avoidance for Single-Integrator Control Laws (Lemma 6)

This module formalizes Lemma 6 (, `autosam.tex:710-714`) of Le-Phan,
Nguyen, Ahn, and Trinh (`arXiv:2410.18470v1`), proving unconditional forward invariance of the
safe ball `B_R` (and uniform beacon clearance `ε < d_i`) whenever `V(0) ≤ α` for an explicit
positive sublevel threshold `α = λ_min(M*) R² / (4 (R + max_i d_i*))` across all four
single-integrator controllers without assuming collision avoidance a priori:

1. `BeaconConfig.collisionAvoidance_of_finiteTimeControl`: finite-time controller Eq. `(19)`.
2. `BeaconConfig.collisionAvoidance_of_piControl`: constant-velocity PI controller Eq. `(24)`.
3. `BeaconConfig.collisionAvoidance_of_boundedSMC`: bounded-velocity Filippov SMC Eq. `(26)`.
4. `BeaconConfig.collisionAvoidance_of_adaptiveSMC`: adaptive SMC Eq. `(28)` (additionally requiring
   the steady-state gain threshold `τ_β β̄² / (2 ϱ) ≤ α`).
5. `BeaconConfig.collisionAvoidance_of_singleIntegratorLaws` and
   `BeaconConfig.collisionAvoidance_fermatWeberPoint_of_singleIntegratorLaws`: unified Lemma 6
   witnessing a common `α > 0` across all four laws.

## Main declarations

- `Papers.arxiv_2410_18470.BeaconConfig.quarterSafeThresh`
- `Papers.arxiv_2410_18470.BeaconConfig.collisionAvoidance_of_finiteTimeControl`
- `Papers.arxiv_2410_18470.BeaconConfig.collisionAvoidance_of_piControl`
- `Papers.arxiv_2410_18470.BeaconConfig.collisionAvoidance_of_boundedSMC`
- `Papers.arxiv_2410_18470.BeaconConfig.collisionAvoidance_of_adaptiveSMC`
- `Papers.arxiv_2410_18470.BeaconConfig.collisionAvoidance_of_singleIntegratorLaws`
- `BeaconConfig.collisionAvoidance_fermatWeberPoint_of_singleIntegratorLaws`

## Source correspondence

- `autosam.tex`:
  - Lemma 6 (, `lines 710-714`):
    `BeaconConfig.quarterSafeThresh`,
    `BeaconConfig.collisionAvoidance_of_finiteTimeControl`,
    `BeaconConfig.collisionAvoidance_of_piControl`,
    `BeaconConfig.collisionAvoidance_of_boundedSMC`,
    `BeaconConfig.collisionAvoidance_of_adaptiveSMC`,
    `BeaconConfig.collisionAvoidance_of_singleIntegratorLaws`,
    `BeaconConfig.collisionAvoidance_fermatWeberPoint_of_singleIntegratorLaws`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2410_18470

namespace BeaconConfig

variable {d n : ℕ} (cfg : BeaconConfig d n)

/-- Explicit positive sublevel threshold `α = λ_min(M*) R² / (4 (R + max_i d_i*))` strictly below
the safe-ball threshold `λ_min(M*) R² / (2 (R + max_i d_i*))` for Lemma 6. -/
@[expose] noncomputable def quarterSafeThresh [NeZero d] (pStar : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) : ℝ :=
  let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  let dMax := cfg.maxEqDist pStar
  let R := cfg.safeRadius pStar ε
  lMin * R ^ 2 / (4 * (R + dMax))

theorem quarterSafeThresh_def [NeZero d] (pStar : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    cfg.quarterSafeThresh pStar ε =
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
        (4 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar)) := rfl

theorem quarterSafeThresh_pos [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar ≠ cfg.pos i) {ε : ℝ} (hεR : ε < cfg.minEqDist pStar) :
    0 < cfg.quarterSafeThresh pStar ε := by
  rw [quarterSafeThresh_def]
  have hlMin_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue :=
    (cfg.posDef_eqProjMatrix hne₀).minEigenvalue_pos
  have hdMax_pos : 0 < cfg.maxEqDist pStar :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne₀) (cfg.minEqDist_le_maxEqDist pStar)
  have hR_pos : 0 < cfg.safeRadius pStar ε := cfg.safeRadius_pos hεR
  positivity

private lemma quarterSafeThresh_lt_halfThresh [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar ≠ cfg.pos i) {ε : ℝ} (hεR : ε < cfg.minEqDist pStar) :
    cfg.quarterSafeThresh pStar ε <
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
        (2 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar)) := by
  rw [quarterSafeThresh_def]
  have hlMin_pos : 0 < (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue :=
    (cfg.posDef_eqProjMatrix hne₀).minEigenvalue_pos
  have hdMax_pos : 0 < cfg.maxEqDist pStar :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne₀) (cfg.minEqDist_le_maxEqDist pStar)
  have hR_pos : 0 < cfg.safeRadius pStar ε := cfg.safeRadius_pos hεR
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hlMin_pos (sq_pos_of_pos hR_pos)]

private lemma mem_safeBall_of_bearingLyap_lt_halfThresh [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)} (hne₀ : ∀ i, pStar ≠ cfg.pos i)
    {ε : ℝ} (hεR : ε < cfg.minEqDist pStar) {x : EuclideanSpace ℝ (Fin d)}
    (hV : cfg.bearingLyap pStar x <
      (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
        (2 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar))) :
    x ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, ε < cfg.distTo x i := by
  let lMin := (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue
  let dMax := cfg.maxEqDist pStar
  let R := cfg.safeRadius pStar ε
  have hlMin_pos : 0 < lMin := (cfg.posDef_eqProjMatrix hne₀).minEigenvalue_pos
  have hdMax_pos : 0 < dMax :=
    lt_of_lt_of_le (cfg.minEqDist_pos hne₀) (cfg.minEqDist_le_maxEqDist pStar)
  have hR_pos : 0 < R := cfg.safeRadius_pos hεR
  have hrad := cfg.norm_sub_le_quadBoundRoot hne₀ (cfg.bearingLyap_nonneg pStar x) le_rfl
  have hlt_R := quadBoundRoot_lt_of_lt hlMin_pos hdMax_pos hR_pos
    (cfg.bearingLyap_nonneg pStar x) hV
  have hmem : x ∈ cfg.safeBall pStar ε := by
    rw [safeBall_def, Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hrad hlt_R
  exact ⟨hmem, fun i ↦ cfg.lt_distTo_of_mem_safeBall hmem i⟩

private lemma collisionAvoidance_finiteTime_at_thresh [NeZero d]
    {pStar : EuclideanSpace ℝ (Fin d)} (hne₀ : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t)
    (hV0 : cfg.bearingLyap pStar (p 0) ≤ cfg.quarterSafeThresh pStar ε)
    {t : ℝ} (ht : 0 ≤ t) :
    p t ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t) i := by
  let α := cfg.quarterSafeThresh pStar ε
  let thresh :=
    (cfg.eqProjMatrix_isHermitian pStar).minEigenvalue * (cfg.safeRadius pStar ε) ^ 2 /
      (2 * (cfg.safeRadius pStar ε + cfg.maxEqDist pStar))
  let V : ℝ → ℝ := fun s ↦ cfg.bearingLyap pStar (p s)
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    cfg.continuousOn_bearingLyap_comp pStar fun s hs ↦ (hp s hs).continuousAt.continuousWithinAt
  have hVt_le : V t ≤ α := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ⟨ht₁_pos, _⟩, hlt_thresh, ht₁_gt⟩ := exists_first_exit_lt_thresh hV_cont hV0
      (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR) ht hnot
    have hne_t₁ : ∀ s ∈ Set.Icc (0 : ℝ) t₁, ∀ i, p s ≠ cfg.pos i := fun s hs i ↦
      cfg.ne_pos_of_mem_safeBall hε0.le
        (cfg.mem_safeBall_of_bearingLyap_lt_halfThresh hne₀ hεR (hlt_thresh s hs)).1 i
    let V' : ℝ → ℝ := fun s ↦ -∑ k : Fin d, |(cfg.gradControl (p s)).ofLp k| ^ (a + 1)
    have hVd : ∀ s ∈ Set.Ico (0 : ℝ) t₁, HasDerivWithinAt V (V' s) (Set.Ici s) s :=
      fun s hs ↦ (cfg.hasDerivAt_bearingLyap_finiteTimeControl heq ⟨ha0, ha1⟩ (hp s hs.1)
        (hne_t₁ s ⟨hs.1, hs.2.le⟩)).1.hasDerivWithinAt
    have hle : ∀ s ∈ Set.Ico (0 : ℝ) t₁, V' s ≤ -(0 : ℝ) * V s := fun s _ ↦ by
      dsimp only [V']; rw [neg_zero, zero_mul, neg_nonpos]
      exact Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hV_bound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV_cont.mono Set.Icc_subset_Ici_self) hVd hle ⟨ht₁_pos.le, le_rfl⟩
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_bound
    linarith
  exact cfg.mem_safeBall_of_bearingLyap_lt_halfThresh hne₀ hεR
    (lt_of_le_of_lt hVt_le (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR))

private lemma collisionAvoidance_pi_at_thresh [NeZero d]
    {pStar₀ vStar : EuclideanSpace ℝ (Fin d)} (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε k : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀) (hk : 0 < k)
    {p vHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t)
    (hvHat : ∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t)
    (hV0 : cfg.piLyap pStar₀ vStar k (p 0) (vHat 0) 0 ≤ cfg.quarterSafeThresh pStar₀ ε)
    {t : ℝ} (ht : 0 ≤ t) :
    p t - t • vStar ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t - t • vStar) i := by
  let V : ℝ → ℝ := fun s ↦ cfg.piLyap pStar₀ vStar k (p s) (vHat s) s
  have hδ_cont : ContinuousOn (fun s ↦ p s - s • vStar) (Set.Ici 0) :=
    fun s hs ↦ ((hp s hs).sub (by simpa using (hasDerivAt_id' s).smul_const vStar)).continuousAt
      |>.continuousWithinAt
  have hvHat_cont : ContinuousOn vHat (Set.Ici 0) :=
    fun s hs ↦ (hvHat s hs).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn (fun s ↦ (1 / (2 * k)) * ‖vHat s - vStar‖ ^ 2) (Set.Ici 0) :=
    continuousOn_const.mul ((hvHat_cont.sub continuousOn_const).norm.pow 2)
  have hV_cont : ContinuousOn V (Set.Ici 0) := by
    have hfn : V = fun s ↦ cfg.bearingLyap pStar₀ (p s - s • vStar) +
        (1 / (2 * k)) * ‖vHat s - vStar‖ ^ 2 := by
      ext s; exact cfg.piLyap_def pStar₀ vStar k (p s) (vHat s) s
    rw [hfn]; exact (cfg.continuousOn_bearingLyap_comp pStar₀ hδ_cont).add hv_cont
  have hVt_le : V t ≤ cfg.quarterSafeThresh pStar₀ ε := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ⟨ht₁_pos, _⟩, hlt_thresh, ht₁_gt⟩ := exists_first_exit_lt_thresh hV_cont hV0
      (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR) ht hnot
    have hne_t₁ : ∀ s ∈ Set.Icc (0 : ℝ) t₁, ∀ i, p s - s • vStar ≠ cfg.pos i := fun s hs i ↦ by
      have h0_le : cfg.bearingLyap pStar₀ (p s - s • vStar) ≤ V s :=
        cfg.bearingLyap_le_piLyap hk pStar₀ vStar (p s) (vHat s) s
      exact cfg.ne_pos_of_mem_safeBall hε0.le
        (cfg.mem_safeBall_of_bearingLyap_lt_halfThresh hne₀ hεR
          (lt_of_le_of_lt h0_le (hlt_thresh s hs))).1 i
    let V' : ℝ → ℝ := fun s ↦ -‖cfg.gradControl (p s - s • vStar)‖ ^ 2
    have hVd : ∀ s ∈ Set.Ico (0 : ℝ) t₁, HasDerivWithinAt V (V' s) (Set.Ici s) s :=
      fun s hs ↦ (cfg.hasDerivAt_piLyap heq hk (hp s hs.1) (hvHat s hs.1)
        (hne_t₁ s ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt
    have hle : ∀ s ∈ Set.Ico (0 : ℝ) t₁, V' s ≤ -(0 : ℝ) * V s := fun s _ ↦ by
      dsimp only [V']; rw [neg_zero, zero_mul, neg_nonpos]; exact sq_nonneg _
    have hV_bound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hV_cont.mono Set.Icc_subset_Ici_self) hVd hle ⟨ht₁_pos.le, le_rfl⟩
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_bound
    linarith
  have h0_le := (cfg.bearingLyap_le_piLyap hk pStar₀ vStar (p t) (vHat t) t).trans hVt_le
  exact cfg.mem_safeBall_of_bearingLyap_lt_halfThresh hne₀ hεR
    (lt_of_le_of_lt h0_le (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR))

private lemma collisionAvoidance_boundedSMC_at_thresh [NeZero d]
    {pStar₀ : EuclideanSpace ℝ (Fin d)} (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε k β η_v : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀)
    (hk : 0 ≤ k) (hβ : η_v < β)
    {c vStar : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc0 : c 0 = 0) (hc : ∀ t ≥ 0, HasDerivAt c (vStar t) t)
    (hv_cont : ContinuousOn vStar (Set.Ici 0))
    (hv_bound : ∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v)
    {p : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p)
    (hV0 : cfg.bearingLyap pStar₀ (p 0) ≤ cfg.quarterSafeThresh pStar₀ ε)
    {t : ℝ} (ht : 0 ≤ t) :
    p t - c t ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t - c t) i := by
  let δ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ p s - c s
  let V : ℝ → ℝ := fun s ↦ cfg.bearingLyap pStar₀ (δ s)
  have hδ_cont : ContinuousOn δ (Set.Ici 0) :=
    hp.1.sub fun s hs ↦ (hc s hs).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn V (Set.Ici 0) := cfg.continuousOn_bearingLyap_comp pStar₀ hδ_cont
  have hV0' : V 0 ≤ cfg.quarterSafeThresh pStar₀ ε := by simpa [V, δ, hc0] using hV0
  have hVt_le : V t ≤ cfg.quarterSafeThresh pStar₀ ε := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ⟨ht₁_pos, _⟩, hlt_thresh, ht₁_gt⟩ := exists_first_exit_lt_thresh hV_cont hV0'
      (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR) ht hnot
    have hne_t₁ : ∀ s ∈ Set.Icc (0 : ℝ) t₁, ∀ i, δ s ≠ cfg.pos i := fun s hs i ↦
      cfg.ne_pos_of_mem_safeBall hε0.le
        (cfg.mem_safeBall_of_bearingLyap_lt_halfThresh hne₀ hεR (hlt_thresh s hs)).1 i
    obtain ⟨w, M, hM_nn, hw_int, hrep_δ, hae_δ⟩ :=
      cfg.relError_ac_and_ae_deriv_of_smcSol continuousOn_const hc hv_cont hp ht₁_pos
    have hlip_δ : LipschitzOnWith ⟨M, hM_nn⟩ δ (Set.Icc 0 t₁) :=
      ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hw_int hrep_δ
        (hae_δ.mono fun _ h ↦ h.2.1)
    have hVac := cfg.isAbsolutelyContinuousOn_bearingLyap_of_lipschitzOn pStar₀ hM_nn ht₁_pos hlip_δ
    have hae_nonpos : ∀ᵐ r ∂(volume.restrict (Set.Icc 0 t₁)), deriv V r ≤ 0 := by
      filter_upwards [hae_δ, ae_restrict_mem measurableSet_Icc] with
          r ⟨hdr, _, η, hη_mem, hweq⟩ hr_mem
      have hp_r : HasDerivAt p (w r + vStar r) r := by
        convert hdr.add (hc r hr_mem.1) using 1; ext u; simp
      have hVd := cfg.hasDerivAt_bearingLyap heq hp_r (hc r hr_mem.1) (hne_t₁ r hr_mem)
      rw [hVd.deriv, ← gradControl_def]
      let Sr := cfg.gradControl (δ r)
      have hsub_v : vStar r - (w r + vStar r) = vStar r - (k • Sr + β • η) := by
        rw [hweq]; dsimp only [Sr, δ]; abel
      change ⟪Sr, vStar r - (w r + vStar r)⟫_ℝ ≤ 0
      rw [hsub_v, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        ODE.inner_of_mem_euclideanSetValuedSgn hη_mem]
      have hv_in := inner_le_sum_abs_mul_of_coord_le Sr (vStar r) (hv_bound r hr_mem.1)
      have hl1_nn : 0 ≤ ∑ j : Fin d, |Sr.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [sq_nonneg ‖Sr‖]
    have hanti :=
      ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht₁_pos.le hVac hae_nonpos
    linarith
  exact cfg.mem_safeBall_of_bearingLyap_lt_halfThresh hne₀ hεR
    (lt_of_le_of_lt hVt_le (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR))

private lemma collisionAvoidance_adaptiveSMC_at_thresh [NeZero d]
    {pStar₀ : EuclideanSpace ℝ (Fin d)} (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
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
    (hV0 : cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0) ≤
      cfg.quarterSafeThresh pStar₀ ε)
    (heq_le : τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β) ≤
      cfg.quarterSafeThresh pStar₀ ε)
    {t : ℝ} (ht : 0 ≤ t) :
    p t - c t ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t - c t) i := by
  have hinit := lt_of_le_of_lt (max_le hV0 heq_le) (cfg.quarterSafeThresh_lt_halfThresh hne₀ hεR)
  exact (cfg.uub_of_adaptiveSMC_sublevel hne₀ heq hε0 hεR hk hk_β hτ_β hβBar
    hc hv_cont hv_bound hp hβ_deriv hinit).1 t ht

/-- **Lemma 6(a)** (, `autosam.tex:710-714`): unconditional collision
avoidance under the finite-time stationary control law Eq. `(19)`
(`u(p) = cfg.finiteTimeControl a p`, `a ∈ (0, 1)`) when `V₀(p(0)) ≤ α`. -/
theorem collisionAvoidance_of_finiteTimeControl [NeZero d] {pStar : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar) :
    ∃ α > 0, ∀ {a : ℝ}, 0 < a → a < 1 →
      ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
        (∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t) →
        cfg.bearingLyap pStar (p 0) ≤ α →
        ∀ t ≥ 0, p t ∈ cfg.safeBall pStar ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t) i :=
  ⟨cfg.quarterSafeThresh pStar ε, cfg.quarterSafeThresh_pos hne₀ hεR,
    fun {_} ha0 ha1 {_} hp hV0 _ ht ↦
      cfg.collisionAvoidance_finiteTime_at_thresh hne₀ heq hε0 hεR ha0 ha1 hp hV0 ht⟩

/-- **Lemma 6(b)** (, `autosam.tex:710-714`): unconditional collision
avoidance under the constant-velocity PI control law Eq. `(24)` when `V(0) ≤ α`. -/
theorem collisionAvoidance_of_piControl [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀) :
    ∃ α > 0, ∀ {k : ℝ}, 0 < k → ∀ {vStar : EuclideanSpace ℝ (Fin d)},
      ∀ {p vHat : ℝ → EuclideanSpace ℝ (Fin d)},
        (∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t) →
        (∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t) →
        cfg.piLyap pStar₀ vStar k (p 0) (vHat 0) 0 ≤ α →
        ∀ t ≥ 0, p t - t • vStar ∈ cfg.safeBall pStar₀ ε ∧
          ∀ i : Fin n, ε < cfg.distTo (p t - t • vStar) i :=
  ⟨cfg.quarterSafeThresh pStar₀ ε, cfg.quarterSafeThresh_pos hne₀ hεR,
    fun {_} hk {_ _ _} hp hvHat hV0 _ ht ↦
      cfg.collisionAvoidance_pi_at_thresh hne₀ heq hε0 hεR hk hp hvHat hV0 ht⟩

/-- **Lemma 6(c)** (, `autosam.tex:710-714`): unconditional collision
avoidance under the bounded-velocity Filippov sliding-mode control law Eq. `(26)` when
`V₀(p(0)) ≤ α`. -/
theorem collisionAvoidance_of_boundedSMC [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀) :
    ∃ α > 0, ∀ {k β η_v : ℝ}, 0 ≤ k → η_v < β →
      ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin d)},
        c 0 = 0 → (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
        ContinuousOn vStar (Set.Ici 0) →
        (∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v) →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
          ODE.IsNonautDiffInclusionSolFrom
            (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p →
          cfg.bearingLyap pStar₀ (p 0) ≤ α →
          ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧
            ∀ i : Fin n, ε < cfg.distTo (p t - c t) i :=
  ⟨cfg.quarterSafeThresh pStar₀ ε, cfg.quarterSafeThresh_pos hne₀ hεR,
    fun {_ _ _} hk hβ {_ _} hc0 hc hv_cont hv_bound {_} hp hV0 _ ht ↦
      cfg.collisionAvoidance_boundedSMC_at_thresh hne₀ heq hε0 hεR hk hβ hc0 hc hv_cont
        hv_bound hp hV0 ht⟩

/-- **Lemma 6(d)** (, `autosam.tex:710-714`): collision avoidance
under the adaptive sliding-mode control law Eq. `(28)` when `V(0) ≤ α` and
`τ_β β̄² / (2 ϱ) ≤ α`. -/
theorem collisionAvoidance_of_adaptiveSMC [NeZero d] {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀) :
    ∃ α > 0, ∀ {k k_β τ_β βBar η_v : ℝ},
      0 < k → 0 < k_β → 0 < τ_β → η_v < βBar →
      ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin d)},
        (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
        ContinuousOn vStar (Set.Ici 0) →
        (∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v) →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ},
          ODE.IsNonautDiffInclusionSolFrom
            (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p →
          (∀ t ≥ 0, HasDerivAt β
            (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t) →
          cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0) ≤ α →
          τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β) ≤ α →
          ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧
            ∀ i : Fin n, ε < cfg.distTo (p t - c t) i :=
  ⟨cfg.quarterSafeThresh pStar₀ ε, cfg.quarterSafeThresh_pos hne₀ hεR,
    fun {_ _ _ _ _} hk hk_β hτ_β hβBar {_ _} hc hv_cont hv_bound {_ _} hp
        hβ_deriv hV0 heq_le _ ht ↦
      cfg.collisionAvoidance_adaptiveSMC_at_thresh hne₀ heq hε0 hεR
        hk hk_β hτ_β hβBar hc hv_cont hv_bound hp hβ_deriv hV0 heq_le ht⟩

/-- **Lemma 6** (, `autosam.tex:710-714`): unified collision
avoidance across all four single-integrator control laws Eqs. `(19)`, `(24)`, `(26)`, and
`(28)` with a common positive sublevel threshold `α > 0`. -/
theorem collisionAvoidance_of_singleIntegratorLaws [NeZero d]
    {pStar₀ : EuclideanSpace ℝ (Fin d)}
    (hne₀ : ∀ i, pStar₀ ≠ cfg.pos i)
    (heq : ∑ i : Fin n, cfg.weight i • cfg.bearing pStar₀ i = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist pStar₀) :
    ∃ α > 0,
      (∀ {a : ℝ}, 0 < a → a < 1 →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
          (∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t) →
          cfg.bearingLyap pStar₀ (p 0) ≤ α →
          ∀ t ≥ 0, p t ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t) i) ∧
      (∀ {k : ℝ}, 0 < k → ∀ {vStar : EuclideanSpace ℝ (Fin d)},
        ∀ {p vHat : ℝ → EuclideanSpace ℝ (Fin d)},
          (∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t) →
          (∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t) →
          cfg.piLyap pStar₀ vStar k (p 0) (vHat 0) 0 ≤ α →
          ∀ t ≥ 0, p t - t • vStar ∈ cfg.safeBall pStar₀ ε ∧
            ∀ i : Fin n, ε < cfg.distTo (p t - t • vStar) i) ∧
      (∀ {k β η_v : ℝ}, 0 ≤ k → η_v < β →
        ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin d)},
          c 0 = 0 → (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
          ContinuousOn vStar (Set.Ici 0) →
          (∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v) →
          ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
            ODE.IsNonautDiffInclusionSolFrom
              (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p →
            cfg.bearingLyap pStar₀ (p 0) ≤ α →
            ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧
              ∀ i : Fin n, ε < cfg.distTo (p t - c t) i) ∧
      (∀ {k k_β τ_β βBar η_v : ℝ},
        0 < k → 0 < k_β → 0 < τ_β → η_v < βBar →
        ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin d)},
          (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
          ContinuousOn vStar (Set.Ici 0) →
          (∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v) →
          ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ},
            ODE.IsNonautDiffInclusionSolFrom
              (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p →
            (∀ t ≥ 0, HasDerivAt β
              (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t) →
            cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0) ≤ α →
            τ_β * βBar ^ 2 / (2 * cfg.adaptiveSMCDecayRate pStar₀ ε k k_β τ_β) ≤ α →
            ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧
              ∀ i : Fin n, ε < cfg.distTo (p t - c t) i) :=
  ⟨cfg.quarterSafeThresh pStar₀ ε, cfg.quarterSafeThresh_pos hne₀ hεR,
    fun {_} ha0 ha1 {_} hp hV0 _ ht ↦
      cfg.collisionAvoidance_finiteTime_at_thresh hne₀ heq hε0 hεR ha0 ha1 hp hV0 ht,
    fun {_} hk {_ _ _} hp hvHat hV0 _ ht ↦
      cfg.collisionAvoidance_pi_at_thresh hne₀ heq hε0 hεR hk hp hvHat hV0 ht,
    fun {_ _ _} hk hβ {_ _} hc0 hc hv_cont hv_bound {_} hp hV0 _ ht ↦
      cfg.collisionAvoidance_boundedSMC_at_thresh hne₀ heq hε0 hεR hk hβ hc0 hc hv_cont
        hv_bound hp hV0 ht,
    fun {_ _ _ _ _} hk hk_β hτ_β hβBar {_ _} hc hv_cont hv_bound {_ _} hp
        hβ_deriv hV0 heq_le _ ht ↦
      cfg.collisionAvoidance_adaptiveSMC_at_thresh hne₀ heq hε0 hεR
        hk hk_β hτ_β hβBar hc hv_cont hv_bound hp hβ_deriv hV0 heq_le ht⟩

/-- **Lemma 6** specialized to the unique Fermat–Weber point `cfg.fermatWeberPoint hsub`. -/
theorem collisionAvoidance_fermatWeberPoint_of_singleIntegratorLaws
    (hsub : cfg.SubgradientCondition)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < cfg.minEqDist (cfg.fermatWeberPoint hsub)) :
    let pStar₀ := cfg.fermatWeberPoint hsub
    ∃ α > 0,
      (∀ {a : ℝ}, 0 < a → a < 1 →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
          (∀ t ≥ 0, HasDerivAt p (cfg.finiteTimeControl a (p t)) t) →
          cfg.bearingLyap pStar₀ (p 0) ≤ α →
          ∀ t ≥ 0, p t ∈ cfg.safeBall pStar₀ ε ∧ ∀ i : Fin n, ε < cfg.distTo (p t) i) ∧
      (∀ {k : ℝ}, 0 < k → ∀ {vStar : EuclideanSpace ℝ (Fin d)},
        ∀ {p vHat : ℝ → EuclideanSpace ℝ (Fin d)},
          (∀ t ≥ 0, HasDerivAt p (cfg.gradControl (p t - t • vStar) + vHat t) t) →
          (∀ t ≥ 0, HasDerivAt vHat (k • cfg.gradControl (p t - t • vStar)) t) →
          cfg.piLyap pStar₀ vStar k (p 0) (vHat 0) 0 ≤ α →
          ∀ t ≥ 0, p t - t • vStar ∈ cfg.safeBall pStar₀ ε ∧
            ∀ i : Fin n, ε < cfg.distTo (p t - t • vStar) i) ∧
      (∀ {k β η_v : ℝ}, 0 ≤ k → η_v < β →
        ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin d)},
          c 0 = 0 → (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
          ContinuousOn vStar (Set.Ici 0) →
          (∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v) →
          ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)},
            ODE.IsNonautDiffInclusionSolFrom
              (fun t x ↦ cfg.filippovSMCControlSet k β (x - c t)) 0 p →
            cfg.bearingLyap pStar₀ (p 0) ≤ α →
            ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧
              ∀ i : Fin n, ε < cfg.distTo (p t - c t) i) ∧
      (∀ {k k_β τ_β βBar η_v : ℝ},
        0 < k → 0 < k_β → 0 < τ_β → η_v < βBar →
        ∀ {c vStar : ℝ → EuclideanSpace ℝ (Fin d)},
          (∀ t ≥ 0, HasDerivAt c (vStar t) t) →
          ContinuousOn vStar (Set.Ici 0) →
          (∀ t ≥ 0, ∀ j : Fin d, |(vStar t).ofLp j| ≤ η_v) →
          ∀ {p : ℝ → EuclideanSpace ℝ (Fin d)} {β : ℝ → ℝ},
            ODE.IsNonautDiffInclusionSolFrom
              (fun t x ↦ cfg.filippovSMCControlSet k (β t) (x - c t)) 0 p →
            (∀ t ≥ 0, HasDerivAt β
              (k_β * ((∑ j : Fin d, |(cfg.gradControl (p t - c t)).ofLp j|) - τ_β * β t)) t) →
            cfg.adaptiveSMCLyap pStar₀ k_β βBar (p 0 - c 0) (β 0) ≤ α →
            τ_β * βBar ^ 2 /
              (2 * (@adaptiveSMCDecayRate d n cfg (neZero_dim cfg) pStar₀ ε k k_β τ_β)) ≤ α →
            ∀ t ≥ 0, p t - c t ∈ cfg.safeBall pStar₀ ε ∧
              ∀ i : Fin n, ε < cfg.distTo (p t - c t) i) := by
  have : NeZero d := neZero_dim cfg
  exact cfg.collisionAvoidance_of_singleIntegratorLaws (cfg.fermatWeberPoint_ne_pos hsub)
    (cfg.sum_weight_smul_bearing_eq_zero hsub) hε0 hεR

end BeaconConfig

end Papers.arxiv_2410_18470

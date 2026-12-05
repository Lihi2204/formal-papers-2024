module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00646.PeriodicOrbits

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Tangency Curves `T⁻`, `T⁺` and Appendix A Periodic Boundary-Value Problem

This module formalizes Section 5.1 ("Tangencies of periodic solution with `L±`") and Appendix A
("Computing tangency curves", Eqs. (11)–(12)) of Bailie, Dijkstra, and Krauskopf
(`arXiv:2406.00646v1`):

1. **Geometric tangencies with the switching boundaries `Σ⁻` and `Σ⁺`**: `IsTangentToLowerBoundary`
   (`T⁻`) and `IsTangentToUpperBoundary` (`T⁺`), and boundary characterization
   `tangencyUpper_of_no_deepCoupling_mem` and `tangencyLower_of_no_deepDecoupling_mem` proving that
   when a trajectory transitions across the threshold without entering `zoneR2` (respectively
   `zoneR1`), any contact with `Σ⁺` (respectively `Σ⁻`) is necessarily a geometric tangency.
2. **Global forward and backward ODE uniqueness on `ℝ`**: `welanderField_eqOn_of_hasDerivAt`
   proving uniqueness of global `HasDerivAt` solutions of `welanderField` across all `t ∈ ℝ`.
3. **Appendix A rescaled period-1 boundary-value problem (Eqs. (11)–(12))**:
   `SolvesRescaledPeriodicBVP` enforcing `u'(s) = T_Γ • welanderField (u(s))`, periodicity
   `u(0) = u(1)`, and phase condition `G(ρ(u(0))) = 0`, together with the exact equivalence
   `rescaledBVP_iff_periodicOrbit` and the fold / tangency equivalence
   `bvp_phase_fold_iff_tangency`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsTangentToLowerBoundary`, `IsTangentToUpperBoundary`, `tangencyUpper_of_no_deepCoupling_mem`,
  `tangencyLower_of_no_deepDecoupling_mem`.
* `welanderField_eqOn_of_hasDerivAt`, `SolvesRescaledPeriodicBVP`,
  `rescaledBVP_iff_periodicOrbit`, `bvp_phase_fold_iff_tangency`.

## Source correspondence

* Section 5.1 (`\label{sec:tangencies}`) and Appendix A (`\label{sec:computeT}`, Eqs. (11)–(12))
  of `BDK_AMOC_ARVIX.tex`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Tangencies `T⁻` and `T⁺` with the Switching Boundaries -/

section Tangencies

/-- Geometric tangency `T⁻` of trajectory `z` with the lower switching boundary `Σ⁻` (`K_ε = L⁻`)
at time `t₀`. -/
def IsTangentToLowerBoundary (κ₁ κ₂ eps η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop :=
  z t₀ ∈ switchingBoundaryLower κ₁ κ₂ eps η ∧
    deriv (fun t ↦ density (z t)) t₀ = 0

/-- Geometric tangency `T⁺` of trajectory `z` with the upper switching boundary `Σ⁺` (`K_ε = L⁺`)
at time `t₀`. -/
def IsTangentToUpperBoundary (κ₁ κ₂ eps η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) : Prop :=
  z t₀ ∈ switchingBoundaryUpper κ₁ κ₂ eps η ∧
    deriv (fun t ↦ density (z t)) t₀ = 0

private lemma hasDerivAt_density_comp {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ} (hz : HasDerivAt z v t₀) :
    HasDerivAt (fun t ↦ density (z t)) (v 1 - v 0) t₀ := by
  have h0 := (hasDerivAt_euclideanSpace_fin2_iff.mp hz).1
  have h1 := (hasDerivAt_euclideanSpace_fin2_iff.mp hz).2
  have heq : (fun t ↦ density (z t)) = fun t ↦ z t 1 - z t 0 := funext fun t ↦ density_def (z t)
  rw [heq]
  exact h1.sub h0

/-- **Upper tangency `T⁺` boundary characterization (Section 5.1, Fig. 5(a))**: if `z` has no
deep-coupling phase (`¬ HasDeepCouplingPhase`, i.e., `z t ∉ zoneR2` for all `t`) and touches
`switchingBoundaryUpper` at `t₀`, then `z` is tangent to `Σ⁺` at `t₀`
(`IsTangentToUpperBoundary`). -/
theorem tangencyUpper_of_no_deepCoupling_mem {κ₁ κ₂ eps : ℝ}
    (hκ : κ₁ < κ₂) (heps : 0 < eps) {η t₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hz : HasDerivAt z v t₀)
    (hnoR2 : ¬ HasDeepCouplingPhase κ₁ κ₂ eps η z)
    (hmem : z t₀ ∈ switchingBoundaryUpper κ₁ κ₂ eps η) :
    IsTangentToUpperBoundary κ₁ κ₂ eps η z t₀ := by
  refine ⟨hmem, ?_⟩
  have hρ₀ : density (z t₀) = upperCurvatureRho κ₁ κ₂ eps η :=
    (mem_switchingBoundaryUpper_iff_density_eq hκ heps).mp hmem
  have hmax : IsLocalMax (fun t ↦ density (z t)) t₀ :=
    Filter.Eventually.of_forall fun t ↦ by
      have hnot : ¬ (upperCurvatureRho κ₁ κ₂ eps η < density (z t)) := by
        rw [← mem_zoneR2_iff_density_gt hκ heps]
        exact fun ht ↦ hnoR2 ⟨t, ht⟩
      linarith [not_lt.mp hnot]
  rw [(hasDerivAt_density_comp hz).deriv]
  exact hmax.hasDerivAt_eq_zero (hasDerivAt_density_comp hz)

/-- **Lower tangency `T⁻` boundary characterization (Section 5.1, Fig. 5(b))**: if `z` has no
deep-decoupling phase (`¬ HasDeepDecouplingPhase`, i.e., `z t ∉ zoneR1` for all `t`) and touches
`switchingBoundaryLower` at `t₀`, then `z` is tangent to `Σ⁻` at `t₀`
(`IsTangentToLowerBoundary`). -/
theorem tangencyLower_of_no_deepDecoupling_mem {κ₁ κ₂ eps : ℝ}
    (hκ : κ₁ < κ₂) (heps : 0 < eps) {η t₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hz : HasDerivAt z v t₀)
    (hnoR1 : ¬ HasDeepDecouplingPhase κ₁ κ₂ eps η z)
    (hmem : z t₀ ∈ switchingBoundaryLower κ₁ κ₂ eps η) :
    IsTangentToLowerBoundary κ₁ κ₂ eps η z t₀ := by
  refine ⟨hmem, ?_⟩
  have hρ₀ : density (z t₀) = lowerCurvatureRho κ₁ κ₂ eps η :=
    (mem_switchingBoundaryLower_iff_density_eq hκ heps).mp hmem
  have hmin : IsLocalMin (fun t ↦ density (z t)) t₀ :=
    Filter.Eventually.of_forall fun t ↦ by
      have hnot : ¬ (density (z t) < lowerCurvatureRho κ₁ κ₂ eps η) := by
        rw [← mem_zoneR1_iff_density_lt hκ heps]
        exact fun ht ↦ hnoR1 ⟨t, ht⟩
      linarith [not_lt.mp hnot]
  rw [(hasDerivAt_density_comp hz).deriv]
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_density_comp hz)

end Tangencies

/-! ## 2. Appendix A Rescaled Period-1 Boundary-Value Problem -/

section AppendixABVP

/-- **Appendix A rescaled period-1 boundary-value problem (Eqs. (4), (11), (12))**: `u` satisfies
`u'(s) = T_Γ • welanderField (u(s))` on `ℝ` with periodicity `u(0) = u(1)` and phase condition
`G(ρ(u(0))) = 0`. -/
def SolvesRescaledPeriodicBVP (κ₁ κ₂ eps μ η T_Γ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < T_Γ ∧
    (∀ s : ℝ, HasDerivAt u (T_Γ • welanderField κ₁ κ₂ eps μ η (u s)) s) ∧
    u 0 = u 1 ∧
    curvatureRootFun κ₁ κ₂ eps η (density (u 0)) = 0

private def radialClamp (R : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ‖w‖ ≤ R then w else (R / ‖w‖) • w

private lemma radialClamp_mem {R : ℝ} (hR : 0 < R) (w : EuclideanSpace ℝ (Fin 2)) :
    radialClamp R w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  dsimp [radialClamp]
  split_ifs with hw
  · simpa [Metric.mem_closedBall, dist_zero_right] using hw
  · have hw_pos : 0 < ‖w‖ := by linarith [not_le.mp hw]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hw_pos), div_mul_cancel₀ _ hw_pos.ne']

private lemma radialClamp_eq_self {R : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    radialClamp R w = w := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  simp [radialClamp, hw]

private lemma lipschitzWith_radialClamp {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (radialClamp R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hu : ‖u‖ ≤ R <;> by_cases hv : ‖v‖ ≤ R
  · simp [radialClamp, hu, hv]
    linarith [norm_nonneg (u - v)]
  · have hv_pos : 0 < ‖v‖ := by linarith [not_le.mp hv]
    have hstep : ‖u - (R / ‖v‖) • v‖ ≤ ‖u - v‖ + ‖v - (R / ‖v‖) • v‖ := by
      calc ‖u - (R / ‖v‖) • v‖
          = ‖(u - v) + (v - (R / ‖v‖) • v)‖ := by congr 1; abel
        _ ≤ ‖u - v‖ + ‖v - (R / ‖v‖) • v‖ := norm_add_le _ _
    have htail : ‖v - (R / ‖v‖) • v‖ = ‖v‖ - R := by
      have heq : v - (R / ‖v‖) • v = (1 - R / ‖v‖) • v := by rw [sub_smul, one_smul]
      have h1 : 0 ≤ 1 - R / ‖v‖ := by
        rw [sub_nonneg, div_le_one hv_pos]; linarith [not_le.mp hv]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, sub_mul, one_mul,
        div_mul_cancel₀ _ hv_pos.ne']
    have hdiff : ‖v‖ - R ≤ ‖u - v‖ := by
      have := norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith
    simp only [radialClamp, hu, hv, ↓reduceIte]
    norm_num
    linarith
  · have hu_pos : 0 < ‖u‖ := by linarith [not_le.mp hu]
    have hstep : ‖(R / ‖u‖) • u - v‖ ≤ ‖(R / ‖u‖) • u - u‖ + ‖u - v‖ := by
      calc ‖(R / ‖u‖) • u - v‖
          = ‖((R / ‖u‖) • u - u) + (u - v)‖ := by congr 1; abel
        _ ≤ ‖(R / ‖u‖) • u - u‖ + ‖u - v‖ := norm_add_le _ _
    have htail : ‖(R / ‖u‖) • u - u‖ = ‖u‖ - R := by
      rw [norm_sub_rev]
      have heq : u - (R / ‖u‖) • u = (1 - R / ‖u‖) • u := by rw [sub_smul, one_smul]
      have h1 : 0 ≤ 1 - R / ‖u‖ := by
        rw [sub_nonneg, div_le_one hu_pos]; linarith [not_le.mp hu]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1, sub_mul, one_mul,
        div_mul_cancel₀ _ hu_pos.ne']
    have hdiff : ‖u‖ - R ≤ ‖u - v‖ := by
      have := norm_sub_norm_le u v; linarith
    simp only [radialClamp, hu, hv, ↓reduceIte]
    norm_num
    linarith
  · have hu_pos : 0 < ‖u‖ := by linarith [not_le.mp hu]
    have hv_pos : 0 < ‖v‖ := by linarith [not_le.mp hv]
    have heq : (R / ‖u‖) • u - (R / ‖v‖) • v =
        (R / ‖u‖) • (u - v) + ((R / ‖u‖ - R / ‖v‖) • v) := by
      rw [smul_sub, sub_smul]; abel
    have h1 : ‖(R / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hu_pos)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one hu_pos).mpr (by linarith [not_le.mp hu]))
    have h2 : ‖(R / ‖u‖ - R / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdiff_eq : R / ‖u‖ - R / ‖v‖ = R * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
        field_simp [hu_pos.ne', hv_pos.ne']
      rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hu_pos hv_pos)]
      have htri : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
      calc R * |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖
          = (R / ‖u‖) * |‖v‖ - ‖u‖| := by field_simp [hu_pos.ne', hv_pos.ne']
        _ ≤ 1 * ‖u - v‖ := mul_le_mul ((div_le_one hu_pos).mpr (by linarith [not_le.mp hu]))
            htri (abs_nonneg _) zero_le_one
        _ = ‖u - v‖ := one_mul _
    simp only [radialClamp, hu, hv, ↓reduceIte]
    have hsum : ‖(R / ‖u‖) • u - (R / ‖v‖) • v‖ ≤ ‖u - v‖ + ‖u - v‖ := by
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    norm_num
    linarith

private lemma autonomous_eqOn_Icc_of_locallyLipschitz
    {V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hV_cont : Continuous V) (hV_lip : LocallyLipschitz V)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₁ : ∀ s : ℝ, HasDerivAt z₁ (V (z₁ s)) s)
    (hz₂ : ∀ s : ℝ, HasDerivAt z₂ (V (z₂ s)) s)
    (h0 : z₁ 0 = z₂ 0) {t : ℝ} (ht : 0 ≤ t) :
    z₁ t = z₂ t := by
  have hz₁_cont : Continuous z₁ := continuous_iff_continuousAt.mpr fun s ↦ (hz₁ s).continuousAt
  have hz₂_cont : Continuous z₂ := continuous_iff_continuousAt.mpr fun s ↦ (hz₂ s).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz₁_cont.norm.add hz₂_cont.norm).continuousOn
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  have hV_lipOn : LocallyLipschitzOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) V := by
    intro x _
    obtain ⟨K, t, ht, hKt⟩ := hV_lip x
    exact ⟨K, t, nhdsWithin_le_nhds ht, hKt⟩
  obtain ⟨K_ball, hK_V⟩ := hV_lipOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
  let Fc : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ w ↦ V (radialClamp R w)
  have hFc_cont : ContinuousOn (Function.uncurry Fc) (Set.Icc 0 t ×ˢ Set.univ) :=
    (hV_cont.comp ((lipschitzWith_radialClamp hR).continuous.comp continuous_snd)).continuousOn
  have hFc_lip : ∀ s ∈ Set.Icc 0 t, ∀ u v,
      ‖Fc s u - Fc s v‖ ≤ (K_ball * 2 : ℝ≥0) * ‖u - v‖ := by
    intro s _ u v
    have hd := hK_V.dist_le_mul
      (radialClamp R u) (radialClamp_mem hR u) (radialClamp R v) (radialClamp_mem hR v)
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hcl := (lipschitzWith_radialClamp hR).dist_le_mul u v
    rw [dist_eq_norm, dist_eq_norm] at hcl
    dsimp [Fc]
    calc ‖V (radialClamp R u) - V (radialClamp R v)‖
        ≤ (K_ball : ℝ) * ‖radialClamp R u - radialClamp R v‖ := hd
      _ ≤ (K_ball : ℝ) * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left hcl (NNReal.coe_nonneg _)
      _ = (K_ball : ℝ) * 2 * ‖u - v‖ := by ring
  have hz₁_ball : ∀ s ∈ Set.Icc 0 t, z₁ s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb := hM s hs; simp only [Pi.add_apply, Real.norm_eq_abs] at hb
    have h12 : ‖z₁ s‖ + ‖z₂ s‖ ≤ M := (le_abs_self _).trans hb
    linarith [norm_nonneg (z₂ s), le_max_left M 0]
  have hz₂_ball : ∀ s ∈ Set.Icc 0 t, z₂ s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb := hM s hs; simp only [Pi.add_apply, Real.norm_eq_abs] at hb
    have h12 : ‖z₁ s‖ + ‖z₂ s‖ ≤ M := (le_abs_self _).trans hb
    linarith [norm_nonneg (z₁ s), le_max_left M 0]
  have heq1 := ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht⟩ hFc_cont hFc_lip
    hz₁_cont.continuousOn rfl
    (fun s hs ↦ by
      dsimp [Fc]; rw [radialClamp_eq_self (hz₁_ball s hs)]; exact (hz₁ s).hasDerivWithinAt)
    ⟨ht, le_rfl⟩
  have heq2 := ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, ht⟩ hFc_cont hFc_lip
    hz₂_cont.continuousOn h0.symm
    (fun s hs ↦ by
      dsimp [Fc]; rw [radialClamp_eq_self (hz₂_ball s hs)]; exact (hz₂ s).hasDerivWithinAt)
    ⟨ht, le_rfl⟩
  exact heq1.trans heq2.symm

/-- Global forward and backward uniqueness on `ℝ` for `HasDerivAt` solutions of `welanderField`
when `eps ≠ 0`. -/
theorem welanderField_eqOn_of_hasDerivAt {κ₁ κ₂ eps : ℝ} (heps : eps ≠ 0) (μ η : ℝ)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz₁ : ∀ t : ℝ, HasDerivAt z₁ (welanderField κ₁ κ₂ eps μ η (z₁ t)) t)
    (hz₂ : ∀ t : ℝ, HasDerivAt z₂ (welanderField κ₁ κ₂ eps μ η (z₂ t)) t)
    (h0 : z₁ 0 = z₂ 0) (t : ℝ) :
    z₁ t = z₂ t := by
  have hcont : Continuous (welanderField κ₁ κ₂ eps μ η) :=
    (contDiff_welanderField κ₁ κ₂ eps μ η heps).continuous
  rcases le_total 0 t with ht_pos | ht_neg
  · exact autonomous_eqOn_Icc_of_locallyLipschitz hcont
      (locallyLipschitz_welanderField κ₁ κ₂ eps μ η heps) hz₁ hz₂ h0 ht_pos
  · let w₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ z₁ (-s)
    let w₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ z₂ (-s)
    have hw₁ : ∀ s : ℝ, HasDerivAt w₁ (-welanderField κ₁ κ₂ eps μ η (w₁ s)) s := fun s ↦ by
      have hd := (hz₁ (-s)).scomp s (hasDerivAt_neg s)
      exact hd.congr_deriv (neg_one_smul ℝ _)
    have hw₂ : ∀ s : ℝ, HasDerivAt w₂ (-welanderField κ₁ κ₂ eps μ η (w₂ s)) s := fun s ↦ by
      have hd := (hz₂ (-s)).scomp s (hasDerivAt_neg s)
      exact hd.congr_deriv (neg_one_smul ℝ _)
    have hwt := autonomous_eqOn_Icc_of_locallyLipschitz hcont.neg
      (locallyLipschitz_welanderField κ₁ κ₂ eps μ η heps).neg
      hw₁ hw₂ (by simp [w₁, w₂, h0]) (neg_nonneg.mpr ht_neg)
    simpa [w₁, w₂] using hwt

/-- **Appendix A BVP equivalence (Eqs. (4), (11), (12))**: for `0 < κ₁`, `κ₁ < κ₂`, `0 < eps`,
and `0 < T_Γ`, a curve `u` solves the rescaled period-1 BVP if and only if `z(t) := u(t / T_Γ)` is
a global `T_Γ`-periodic solution of `welanderField` initialized on `Σ⁻ ∪ Σ⁺`. -/
theorem rescaledBVP_iff_periodicOrbit {κ₁ κ₂ eps μ η T_Γ : ℝ}
    (hκ : κ₁ < κ₂) (heps : 0 < eps) (hT : 0 < T_Γ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    SolvesRescaledPeriodicBVP κ₁ κ₂ eps μ η T_Γ u ↔
      let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u (t / T_Γ)
      (∀ t : ℝ, HasDerivAt z (welanderField κ₁ κ₂ eps μ η (z t)) t) ∧
      (∀ t : ℝ, z (t + T_Γ) = z t) ∧
      (z 0 ∈ switchingBoundaryLower κ₁ κ₂ eps η ∪ switchingBoundaryUpper κ₁ κ₂ eps η) := by
  dsimp only
  constructor
  · rintro ⟨_, hu_deriv, hu_per, hu_phase⟩
    have hz_deriv : ∀ t : ℝ,
        HasDerivAt (fun s ↦ u (s / T_Γ)) (welanderField κ₁ κ₂ eps μ η (u (t / T_Γ))) t := by
      intro t
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / T_Γ) (1 / T_Γ) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const T_Γ⁻¹
      have hc := (hu_deriv (t / T_Γ)).scomp t hdiv
      have hval : (1 / T_Γ) • (T_Γ • welanderField κ₁ κ₂ eps μ η (u (t / T_Γ))) =
          welanderField κ₁ κ₂ eps μ η (u (t / T_Γ)) := by
        rw [smul_smul, one_div_mul_cancel hT.ne', one_smul]
      rwa [hval] at hc
    have hz_shift_deriv : ∀ t : ℝ,
        HasDerivAt (fun s ↦ u ((s + T_Γ) / T_Γ))
          (welanderField κ₁ κ₂ eps μ η (u ((t + T_Γ) / T_Γ))) t := by
      intro t
      have hadd : HasDerivAt (fun s : ℝ ↦ s + T_Γ) 1 t := (hasDerivAt_id' t).add_const T_Γ
      have hc := (hz_deriv (t + T_Γ)).scomp t hadd
      exact hc.congr_deriv (one_smul ℝ _)
    have hz_0 : u ((0 + T_Γ) / T_Γ) = u (0 / T_Γ) := by
      rw [zero_add, div_self hT.ne', zero_div]
      exact hu_per.symm
    have hz_per : ∀ t : ℝ, u ((t + T_Γ) / T_Γ) = u (t / T_Γ) :=
      welanderField_eqOn_of_hasDerivAt heps.ne' μ η hz_shift_deriv hz_deriv hz_0
    have hphase : u (0 / T_Γ) ∈
        switchingBoundaryLower κ₁ κ₂ eps η ∪ switchingBoundaryUpper κ₁ κ₂ eps η := by
      rw [zero_div]
      rcases (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η (density (u 0)) heps.ne').mp hu_phase with
        hlo | hhi
      · exact Or.inl ((mem_switchingBoundaryLower_iff_density_eq hκ heps).mpr hlo)
      · exact Or.inr ((mem_switchingBoundaryUpper_iff_density_eq hκ heps).mpr hhi)
    exact ⟨hz_deriv, hz_per, hphase⟩
  · rintro ⟨hz_deriv, hz_per, hz_phase⟩
    refine ⟨hT, ?_, ?_, ?_⟩
    · intro s
      have hmul : HasDerivAt (fun r : ℝ ↦ r * T_Γ) T_Γ s := by
        simpa using (hasDerivAt_id' s).mul_const T_Γ
      have hc := (hz_deriv (s * T_Γ)).scomp s hmul
      have hfun : (fun r : ℝ ↦ u ((r * T_Γ) / T_Γ)) = u := funext fun r ↦ by
        rw [mul_div_cancel_right₀ r hT.ne']
      simpa only [Function.comp_def, hfun, mul_div_cancel_right₀ s hT.ne'] using hc
    · have h1 := hz_per 0
      rw [zero_add, div_self hT.ne', zero_div] at h1
      exact h1.symm
    · rw [zero_div] at hz_phase
      rw [curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η (density (u 0)) heps.ne']
      rcases hz_phase with hlo | hhi
      · exact Or.inl ((mem_switchingBoundaryLower_iff_density_eq hκ heps).mp hlo)
      · exact Or.inr ((mem_switchingBoundaryUpper_iff_density_eq hκ heps).mp hhi)

private lemma deriv_curvatureRootFun_ne_zero_of_eq_zero {κ₁ κ₂ eps : ℝ}
    (hκ : κ₁ ≠ κ₂) (heps : eps ≠ 0) {η ρ : ℝ}
    (hzero : curvatureRootFun κ₁ κ₂ eps η ρ = 0) :
    deriv (curvatureRootFun κ₁ κ₂ eps η) ρ ≠ 0 := by
  let P : ℝ → ℝ := fun w ↦
    -32 * eps ^ 2 * w ^ 3 + 48 * eps ^ 2 * w ^ 2 +
      16 * (κ₁ - κ₂) ^ 2 * w - 12 * (κ₁ - κ₂) ^ 2
  let P' : ℝ → ℝ := fun w ↦
    -96 * eps ^ 2 * w ^ 2 + 96 * eps ^ 2 * w + 16 * (κ₁ - κ₂) ^ 2
  have hP_deriv : ∀ w : ℝ, HasDerivAt P (P' w) w := fun w ↦ by
    have h3 := ((hasDerivAt_id' w).pow 3).const_mul (-32 * eps ^ 2)
    have h2 := ((hasDerivAt_id' w).pow 2).const_mul (48 * eps ^ 2)
    have h1 := (hasDerivAt_id' w).const_mul (16 * (κ₁ - κ₂) ^ 2)
    have hfull := ((h3.add h2).add h1).sub_const (12 * (κ₁ - κ₂) ^ 2)
    have hfun : (fun x : ℝ ↦ -32 * eps ^ 2 * x ^ 3 + 48 * eps ^ 2 * x ^ 2 +
        16 * (κ₁ - κ₂) ^ 2 * x - 12 * (κ₁ - κ₂) ^ 2) = P := rfl
    refine hfull.congr_deriv ?_
    dsimp [P']
    ring
  let g : ℝ → ℝ := fun r ↦ Real.cosh ((r - η) / eps) ^ 2
  have hg_deriv : ∀ r : ℝ,
      HasDerivAt g (2 * Real.cosh ((r - η) / eps) *
        (Real.sinh ((r - η) / eps) * (1 / eps))) r := fun r ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - η) / eps) (1 / eps) r := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' r).sub_const η).mul_const eps⁻¹
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cosh ((s - η) / eps))
        (Real.sinh ((r - η) / eps) * (1 / eps)) r :=
      (Real.hasDerivAt_cosh _).comp r hlin
    exact (hc.pow 2).congr_deriv (by norm_num)
  have hG_eq : curvatureRootFun κ₁ κ₂ eps η = P ∘ g := by
    ext r
    dsimp [Function.comp, P, g]
    rw [curvatureRootFun_def]
    have h2 : 2 * (r - η) / eps = 2 * ((r - η) / eps) := by ring
    have h6 : 6 * (r - η) / eps = 3 * (2 * ((r - η) / eps)) := by ring
    have hcosh2 : Real.cosh (2 * ((r - η) / eps)) = 2 * Real.cosh ((r - η) / eps) ^ 2 - 1 := by
      rw [two_mul, Real.cosh_add]
      have hs := Real.sinh_sq ((r - η) / eps)
      nlinarith
    have hcosh3 : ∀ x : ℝ, Real.cosh (3 * x) = 4 * Real.cosh x ^ 3 - 3 * Real.cosh x := by
      intro x
      rw [show (3 : ℝ) * x = 2 * x + x by ring, Real.cosh_add,
        show (2 : ℝ) * x = x + x by ring, Real.cosh_add, Real.sinh_add]
      have hs := Real.sinh_sq x
      calc (Real.cosh x * Real.cosh x + Real.sinh x * Real.sinh x) * Real.cosh x +
              (Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x) * Real.sinh x
          = Real.cosh x ^ 3 + 3 * Real.cosh x * (Real.sinh x ^ 2) := by ring
        _ = Real.cosh x ^ 3 + 3 * Real.cosh x * (Real.cosh x ^ 2 - 1) := by rw [hs]
        _ = 4 * Real.cosh x ^ 3 - 3 * Real.cosh x := by ring
    rw [h2, h6, hcosh3, hcosh2]
    ring
  have hG_deriv : HasDerivAt (curvatureRootFun κ₁ κ₂ eps η)
      (P' (g ρ) * (2 * Real.cosh ((ρ - η) / eps) *
        (Real.sinh ((ρ - η) / eps) * (1 / eps)))) ρ := by
    rw [hG_eq]
    exact (hP_deriv (g ρ)).comp ρ (hg_deriv ρ)
  rw [hG_deriv.deriv]
  have hP0 : P (g ρ) = 0 := by
    have := congrFun hG_eq ρ
    rw [this] at hzero
    exact hzero
  have hg_ge1 : 1 ≤ g ρ := by
    dsimp [g]
    simpa using pow_le_pow_left₀ zero_le_one (Real.one_le_cosh ((ρ - η) / eps)) 2
  have heps2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  have hκ2 : 0 < (κ₁ - κ₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hκ)
  have hg_gt : 3 / 2 < g ρ := by
    have hfac : 16 * eps ^ 2 * g ρ ^ 2 * (3 - 2 * g ρ) +
        4 * (κ₁ - κ₂) ^ 2 * (4 * g ρ - 3) = 0 := by
      dsimp [P] at hP0
      linarith
    have hterm2 : 0 < 4 * (κ₁ - κ₂) ^ 2 * (4 * g ρ - 3) := by nlinarith
    have hterm1_pos : 0 < 16 * eps ^ 2 * g ρ ^ 2 := by positivity
    have hneg_fac : 3 - 2 * g ρ < 0 := by nlinarith
    linarith
  have hP'_neg : P' (g ρ) < 0 := by
    have hid : g ρ * P' (g ρ) - 3 * P (g ρ) =
        -48 * eps ^ 2 * g ρ ^ 2 - 4 * (κ₁ - κ₂) ^ 2 * (8 * g ρ - 9) := by
      dsimp [P, P']
      ring
    have hmul_neg : g ρ * P' (g ρ) < 0 := by
      nlinarith [sq_pos_of_pos (zero_lt_one.trans_le hg_ge1)]
    exact neg_of_mul_neg_right hmul_neg (zero_le_one.trans hg_ge1)
  have hsinh_ne : Real.sinh ((ρ - η) / eps) ≠ 0 := by
    intro h0
    have harg0 : (ρ - η) / eps = 0 := Real.sinh_eq_zero.mp h0
    have hg1 : g ρ = 1 := by dsimp [g]; rw [harg0, Real.cosh_zero]; norm_num
    linarith
  exact mul_ne_zero hP'_neg.ne
    (mul_ne_zero (mul_ne_zero two_ne_zero (Real.cosh_pos _).ne')
      (mul_ne_zero hsinh_ne (one_div_ne_zero heps)))

/-- **Appendix A fold / tangency criterion (Section 5.1 & Appendix A)**: along a periodic orbit
solution `u` of `SolvesRescaledPeriodicBVP` (`0 < κ₁ < κ₂`, `0 < eps`), the phase condition
`s ↦ G(ρ(u(s)))` has a double root at `s = 0` (`deriv (G ∘ ρ ∘ u) 0 = 0`, detected as a fold in
parameter continuation) if and only if `u` is tangent to `switchingBoundaryLower` (`L⁻`) or
`switchingBoundaryUpper` (`L⁺`) at `s = 0`. -/
theorem bvp_phase_fold_iff_tangency {κ₁ κ₂ eps μ η T_Γ : ℝ}
    (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hbvp : SolvesRescaledPeriodicBVP κ₁ κ₂ eps μ η T_Γ u) :
    deriv (fun s ↦ curvatureRootFun κ₁ κ₂ eps η (density (u s))) 0 = 0 ↔
      IsTangentToLowerBoundary κ₁ κ₂ eps η u 0 ∨
      IsTangentToUpperBoundary κ₁ κ₂ eps η u 0 := by
  obtain ⟨_, hu_deriv, _, hu_phase⟩ := hbvp
  have hρ_deriv : HasDerivAt (fun s ↦ density (u s))
      ((T_Γ • welanderField κ₁ κ₂ eps μ η (u 0)) 1 -
        (T_Γ • welanderField κ₁ κ₂ eps μ η (u 0)) 0) 0 :=
    hasDerivAt_density_comp (hu_deriv 0)
  have hG_diff : DifferentiableAt ℝ (curvatureRootFun κ₁ κ₂ eps η) (density (u 0)) := by
    have hG_eq : curvatureRootFun κ₁ κ₂ eps η = fun r ↦
        8 * eps ^ 2 - 4 * (κ₁ - κ₂) ^ 2 +
          (9 * eps ^ 2 + 8 * (κ₁ - κ₂) ^ 2) * Real.cosh (2 * (r - η) / eps) -
          eps ^ 2 * Real.cosh (6 * (r - η) / eps) :=
      funext (curvatureRootFun_def κ₁ κ₂ eps η)
    rw [hG_eq]
    fun_prop
  have hcomp : HasDerivAt (fun s ↦ curvatureRootFun κ₁ κ₂ eps η (density (u s)))
      (deriv (curvatureRootFun κ₁ κ₂ eps η) (density (u 0)) *
        deriv (fun s ↦ density (u s)) 0) 0 := by
    rw [hρ_deriv.deriv]
    exact hG_diff.hasDerivAt.comp 0 hρ_deriv
  have hG'_ne : deriv (curvatureRootFun κ₁ κ₂ eps η) (density (u 0)) ≠ 0 :=
    deriv_curvatureRootFun_ne_zero_of_eq_zero hκ.ne heps.ne' hu_phase
  rw [hcomp.deriv, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hG'_ne)]
  rcases (curvatureRootFun_eq_zero_iff κ₁ κ₂ eps η (density (u 0)) heps.ne').mp hu_phase with
    hlo | hhi
  · have hmem : u 0 ∈ switchingBoundaryLower κ₁ κ₂ eps η :=
      (mem_switchingBoundaryLower_iff_density_eq hκ heps).mpr hlo
    constructor
    · intro hd0
      exact Or.inl ⟨hmem, hd0⟩
    · rintro (⟨_, hd0⟩ | ⟨hmem_hi, _⟩)
      · exact hd0
      · exact absurd hmem_hi
          (Set.disjoint_left.mp
            (disjoint_switchingBoundaryLower_switchingBoundaryUpper hκ heps η) hmem)
  · have hmem : u 0 ∈ switchingBoundaryUpper κ₁ κ₂ eps η :=
      (mem_switchingBoundaryUpper_iff_density_eq hκ heps).mpr hhi
    constructor
    · intro hd0
      exact Or.inr ⟨hmem, hd0⟩
    · rintro (⟨hmem_lo, _⟩ | ⟨_, hd0⟩)
      · exact absurd hmem_lo
          (Set.disjoint_right.mp
            (disjoint_switchingBoundaryLower_switchingBoundaryUpper hκ heps η) hmem)
      · exact hd0

end AppendixABVP

end Papers.arxiv_2406_00646

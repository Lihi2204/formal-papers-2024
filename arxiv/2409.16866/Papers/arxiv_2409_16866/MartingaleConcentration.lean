module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.ComparatorMismatch
public import Papers.arxiv_2409_16866.CvarSmoothing
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Geometric, Measurability, and Martingale Concentration Helpers

This module collects paper-specific analytic, geometric, measurability, projected-gradient
telescoping, product-slice integration, and causal sub-Gaussian martingale concentration lemmas
shared by both the one-point and two-point regret analyses in S. Wang, Z. Wang, S. Hirche, and
K. H. Johansson, *Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16866».nontrivial_euclideanSpace_of_one_le`,
  `Papers.«arxiv-2409.16866».comparatorPathLength_nonneg`,
  `Papers.«arxiv-2409.16866».diam_nonneg_of_nonempty`: basic geometric and path-length properties.
- `Papers.«arxiv-2409.16866».lipschitzWith_empiricalCvar`,
  `Papers.«arxiv-2409.16866».measurable_cost_on_subtype`,
  `Papers.«arxiv-2409.16866».cvarCost_lip_bound`,
  `Papers.«arxiv-2409.16866».continuousOn_smoothedCvarGrad`: empirical CVaR Lipschitz continuity,
  joint measurability of Carathéodory costs on `X`, CVaR regularity, and continuity of
  `smoothedCvarGrad` on `shrunkenSet X r δ`.
- `Papers.«arxiv-2409.16866».virtualProj_gd_step_le`,
  `Papers.«arxiv-2409.16866».sum_telescoping_virtualProjSeq_le`: one-step projected gradient descent
  inequality and dynamic comparator telescoping bound along the virtual timeline.
- `Papers.«arxiv-2409.16866».piFinSuccAbove_symm_eq_update`,
  `Papers.«arxiv-2409.16866».integral_piFinSuccAbove_slot_le`,
  `Papers.«arxiv-2409.16866».hasSubgaussianMGF_add_of_update_invariant`,
  `Papers.«arxiv-2409.16866».hasSubgaussianMGF_sum_of_causal`,
  `Papers.«arxiv-2409.16866».integral_sum_of_causal_eq_zero`,
  `Papers.«arxiv-2409.16866».measureReal_sum_of_causal_ge_le`: product-measure conditioning and
  Azuma–Hoeffding sub-Gaussian concentration for causal sequences on product spaces.

## Source correspondence

Supports the shared analytic and martingale steps in `3one-point.tex` and `3two-point.tex` of
`arXiv:2409.16866v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set PaperLib
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Basic Geometry, Empirical CVaR Continuity, and Measurability -/

section SharedAnalytic

/-- Whenever `1 ≤ d`, `EuclideanSpace ℝ (Fin d)` is nontrivial. -/
theorem nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  simp at h0

/-- The comparator path length is nonnegative. -/
theorem comparatorPathLength_nonneg {d : ℕ} (T : ℕ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ comparatorPathLength T xStar := by
  rw [comparatorPathLength_apply]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Any diameter upper bound `D_x` on a nonempty set `X` is nonnegative. -/
theorem diam_nonneg_of_nonempty {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_ne : X.Nonempty) {D_x : ℝ} (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) :
    0 ≤ D_x := by
  rcases hX_ne with ⟨x, hx⟩
  simpa using hD_x x hx x hx

/-- For any `α ∈ (0, 1]`, `empiricalCvar α : (Fin m → ℝ) → ℝ` is `1`-Lipschitz in the supremum
norm on `Fin m → ℝ`. -/
theorem lipschitzWith_empiricalCvar {m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    LipschitzWith 1 (empiricalCvar (m := m) α) := by
  by_cases hm : 0 < m
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let Q : Measure (Fin m) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
    have : IsProbabilityMeasure Q :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, empiricalCvar_apply, empiricalCvar_apply,
      empiricalSampleMeasure_of_pos hm, empiricalSampleMeasure_of_pos hm,
      TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
      TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
      ← ProbabilityTheory.rvExpectedShortfall_apply,
      ← ProbabilityTheory.rvExpectedShortfall_apply]
    exact ProbabilityTheory.abs_rvExpectedShortfall_sub_le_of_ae_abs_sub_le
      Integrable.of_finite Integrable.of_finite
      (Filter.Eventually.of_forall fun i ↦ dist_le_pi_dist x y i)
      ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩
  · refine LipschitzWith.of_dist_le_mul fun _ _ ↦ ?_
    simp [empiricalCvar_apply, empiricalSampleMeasure_def, hm]

/-- Carathéodory joint measurability on `↥X × Ξ`: if `X` contains `closedBall 0 r` (`0 < r`),
`J_t x` is measurable in `ξ` for each `x ∈ X`, and `J_t · ξ` is `L₀`-Lipschitz on `X` for each
`ξ`, then `fun p : ↥X × Ξ ↦ J_t p.1.1 p.2` is jointly measurable. -/
theorem measurable_cost_on_subtype {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {X : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r)
    {L₀ : ℝ≥0} {J_t : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ x ∈ X, Measurable (J_t x))
    (hJ_lip : ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J_t x ξ) X) :
    Measurable (fun p : ↥X × Ξ ↦ J_t p.1.1 p.2) := by
  let _ : Nonempty ↥X := ⟨⟨0, hball (Metric.mem_closedBall_self hr.le)⟩⟩
  let dSeq : ℕ → ↥X := TopologicalSpace.denseSeq ↥X
  have hd_dense : DenseRange dSeq := TopologicalSpace.denseRange_denseSeq ↥X
  have hex : ∀ (n : ℕ) (x : ↥X), ∃ i : ℕ, dist x (dSeq i) < ((n : ℝ) + 1)⁻¹ :=
    fun n x ↦ Metric.denseRange_iff.mp hd_dense x (((n : ℝ) + 1)⁻¹) (by positivity)
  let idx : ℕ → ↥X → ℕ := fun n x ↦ @Nat.find _ (Classical.decPred _) (hex n x)
  have hidx_meas : ∀ n : ℕ, Measurable (idx n) := by
    intro n
    refine measurable_to_countable' fun i ↦ ?_
    have hpre : idx n ⁻¹' {i} = Metric.ball (dSeq i) (((n : ℝ) + 1)⁻¹) \
        ⋃ j < i, Metric.ball (dSeq j) (((n : ℝ) + 1)⁻¹) := by
      ext x
      simp only [idx, Set.mem_preimage, Set.mem_singleton_iff, Nat.find_eq_iff,
        Set.mem_sdiff, Metric.mem_ball, Set.mem_iUnion, exists_prop, not_exists, not_and, not_lt]
    rw [hpre]
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  let approx : ℕ → ↥X × Ξ → ℝ := fun n p ↦ J_t (dSeq (idx n p.1)).1 p.2
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
    intro n s hs
    have hpre : approx n ⁻¹' s =
        ⋃ i : ℕ, (idx n ⁻¹' {i}) ×ˢ ((fun ξ : Ξ ↦ J_t (dSeq i).1 ξ) ⁻¹' s) := by
      ext ⟨x, ξ⟩
      simp only [approx, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨idx n x, rfl, h⟩, fun ⟨_, hi, h⟩ ↦ hi ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      (hidx_meas n (measurableSet_singleton i)).prod (hJ_meas _ (dSeq i).2 hs)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hcont : Continuous (fun y : ↥X ↦ J_t y.1 p.2) :=
    (hJ_lip p.2).continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2
  refine hcont.continuousAt.tendsto.comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]
  refine (Nat.find_spec (hex n p.1)).trans_le ?_
  have hN' : ε⁻¹ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  exact ((inv_lt_comm₀ hε (by positivity)).mp hN').le

/-- Uniform Lipschitz continuity and magnitude bound for `cvarCost P α (J t)` across `t : Fin T`
from sample-wise measurability, boundedness, and Lipschitz continuity on `X`. -/
theorem cvarCost_lip_bound {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {α U : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {L₀ : ℝ≥0}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ : Ξ, |J t x ξ| ≤ U)
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X) :
    (∀ t : Fin T, LipschitzOnWith L₀ (cvarCost P α (J t)) X) ∧
    (∀ t : Fin T, ∀ y ∈ X, |cvarCost P α (J t) y| ≤ U) := by
  have hJ_int : ∀ t : Fin T, ∀ x ∈ X, Integrable (J t x) P := fun t x hx ↦
    (integrable_const U).mono' (hJ_meas t x hx).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hJ_bound t x hx ξ)
  exact ⟨fun t ↦ lipschitzOnWith_cvarCost hα (hJ_int t) (Filter.Eventually.of_forall (hJ_lip t)),
    fun t y hy ↦ abs_cvarCost_le hU hα (hJ_meas t y hy).aemeasurable
      (Filter.Eventually.of_forall (hJ_bound t y hy))⟩

/-- Continuity of `smoothedCvarGrad P α δ J` on the shrunken projection set `shrunkenSet X r δ`
when `cvarCost P α J` is `L₀`-Lipschitz on `X`. -/
theorem continuousOn_smoothedCvarGrad {d : ℕ} (hd : 1 ≤ d) {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X) :
    ContinuousOn (smoothedCvarGrad P α δ J) (shrunkenSet X r δ) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  let E := EuclideanSpace ℝ (Fin d)
  let μS := TauCeti.Probability.uniformSphereMeasure E
  let K : ℝ≥0 := ⟨(d : ℝ) / δ, by positivity⟩
  refine LipschitzOnWith.continuousOn (K := K * L₀) ?_
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, smoothedCvarGrad_apply, smoothedCvarGrad_apply]
  have hint (z : E) (hz : z ∈ shrunkenSet X r δ) : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      ((d : ℝ) / δ * cvarCost P α J (z + δ • (u : E))) • (u : E)) μS := by
    have hcont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
        ((d : ℝ) / δ * cvarCost P α J (z + δ • (u : E))) • (u : E)) :=
      (continuous_const.mul (hC_lip.continuousOn.comp_continuous
        ((continuous_subtype_val.const_smul δ).const_add z) fun u ↦
          add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hz
            (norm_eq_of_mem_sphere u).le)).smul continuous_subtype_val
    obtain ⟨M, hM⟩ := (isCompact_iff_isCompact_univ.mp
      (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun u ↦ hM u trivial)
  rw [← integral_sub (hint x hx) (hint y hy)]
  have hae : ∀ᵐ u : Metric.sphere (0 : E) 1 ∂μS,
      ‖((d : ℝ) / δ * cvarCost P α J (x + δ • (u : E))) • (u : E) -
        ((d : ℝ) / δ * cvarCost P α J (y + δ • (u : E))) • (u : E)‖ ≤
        ((K * L₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [← sub_smul, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ)]
    have hd_le := lipschitzOnWith_iff_dist_le_mul.mp hC_lip (x + δ • (u : E))
      (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hx (norm_eq_of_mem_sphere u).le)
      (y + δ • (u : E)) (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hy
        (norm_eq_of_mem_sphere u).le)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] at hd_le
    calc (d : ℝ) / δ * |cvarCost P α J (x + δ • (u : E)) - cvarCost P α J (y + δ • (u : E))|
        ≤ (d : ℝ) / δ * ((L₀ : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = ((K * L₀ : ℝ≥0) : ℝ) * ‖x - y‖ := by
          rw [NNReal.coe_mul]
          change (d : ℝ) / δ * ((L₀ : ℝ) * ‖x - y‖) = ((d : ℝ) / δ) * (L₀ : ℝ) * ‖x - y‖; ring
  exact (norm_integral_le_of_norm_le_const hae).trans_eq (by simp)

end SharedAnalytic

/-! ### 2. Projected Gradient Descent and Dynamic Comparator Telescoping -/

section ProjectedGD

/-- Fundamental one-step inequality for projected gradient descent on a nonempty closed convex set
`C`: for `y ∈ C` and `0 < η`, `⟪g, x - y⟫ ≤ (‖x - y‖² - ‖Π_C(x - η g) - y‖²) / (2 η) + (η / 2)
‖g‖²`. -/
theorem virtualProj_gd_step_le {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) {η : ℝ} (hη : 0 < η)
    (x g : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ C) :
    ⟪g, x - y⟫ ≤
      (‖x - y‖ ^ 2 - ‖Optimization.convexProj C (x - η • g) - y‖ ^ 2) / (2 * η) +
        (η / 2) * ‖g‖ ^ 2 := by
  have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hC (x - η • g) hy
  have hle : ‖Optimization.convexProj C (x - η • g) - y‖ ^ 2 ≤ ‖(x - y) - η • g‖ ^ 2 := by
    rw [show (x - y) - η • g = (x - η • g) - y by abel]
    linarith [sq_nonneg ‖Optimization.convexProj C (x - η • g) - (x - η • g)‖]
  have hexp : ‖(x - y) - η • g‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * η * ⟪g, x - y⟫ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm g (x - y), norm_smul,
      Real.norm_of_nonneg hη.le, mul_pow]
    ring
  rw [hexp] at hle
  have hmul : (2 * η) * ⟪g, x - y⟫ ≤
      (‖x - y‖ ^ 2 - ‖Optimization.convexProj C (x - η • g) - y‖ ^ 2) + η ^ 2 * ‖g‖ ^ 2 := by
    linarith
  exact ((le_div_iff₀' (by positivity : 0 < 2 * η)).mpr hmul).trans_eq (by field_simp [hη.ne'])

/-- Telescoping dynamic-comparator sum along `virtualProjSeq` (`eq:R21` in `3one-point.tex`),
bounded by `(3 D_x² + 2 D_x max(1, 2 dBar) P_T) / (2 η)` using the out-of-order consecutive
comparator mismatch bound `sum_norm_virtualToReal_adj_le_max`. -/
theorem sum_telescoping_virtualProjSeq_le {d T dBar : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ η D_x : ℝ} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) (hη : 0 < η)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) {delays : Fin T → ℕ} (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (slotGrad : Fin T → EuclideanSpace ℝ (Fin d)) {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ X) :
    (∑ τ : Fin (totalArrivals delays),
      (‖virtualProjSeq (shrunkenSet X r δ) η x₀ delays slotGrad τ.val -
          shrunkenPoint r δ (xStar (virtualToReal delays τ).val)‖ ^ 2 -
        ‖virtualProjSeq (shrunkenSet X r δ) η x₀ delays slotGrad (τ.val + 1) -
          shrunkenPoint r δ (xStar (virtualToReal delays τ).val)‖ ^ 2) / (2 * η)) ≤
      (3 * D_x ^ 2 +
        2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  have hDx_nn : 0 ≤ D_x := by simpa using hdiam 0 h0 0 h0
  have hPT_nn : 0 ≤ comparatorPathLength T xStar := comparatorPathLength_nonneg T xStar
  set L := totalArrivals delays
  set C := shrunkenSet X r δ
  let xVirt := virtualProjSeq C η x₀ delays slotGrad
  have hxVirt_X : ∀ m, xVirt m ∈ X := fun m ↦ shrunkenSet_subset X r δ
    (virtualProjSeq_mem (shrunkenSet_nonempty h0 r δ) (isClosed_shrunkenSet hX_cl r δ)
      (convex_shrunkenSet hX_conv r δ) η hx₀ delays slotGrad m)
  have hy_X : ∀ τ : Fin L, shrunkenPoint r δ (xStar (virtualToReal delays τ).val) ∈ X :=
    fun τ ↦ shrunkenSet_subset X r δ (shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0 hδr
      (hxStar _ (virtualToReal delays τ).isLt))
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  cases hL : L with
  | zero =>
    rw [Finset.sum_eq_zero fun τ _ ↦ absurd (Nat.lt_of_lt_of_eq τ.isLt hL) (Nat.not_lt_zero _)]
    positivity
  | succ K =>
    let y : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦
      if hj : j < L then shrunkenPoint r δ (xStar (virtualToReal delays ⟨j, hj⟩).val) else 0
    have hsum_range : (∑ τ : Fin L, (‖xVirt τ.val - shrunkenPoint r δ
          (xStar (virtualToReal delays τ).val)‖ ^ 2 - ‖xVirt (τ.val + 1) -
          shrunkenPoint r δ (xStar (virtualToReal delays τ).val)‖ ^ 2)) =
        ∑ j ∈ Finset.range (K + 1), (‖xVirt j - y j‖ ^ 2 - ‖xVirt (j + 1) - y j‖ ^ 2) := by
      have hfin : (∑ τ : Fin L, (‖xVirt τ.val - shrunkenPoint r δ
            (xStar (virtualToReal delays τ).val)‖ ^ 2 - ‖xVirt (τ.val + 1) -
            shrunkenPoint r δ (xStar (virtualToReal delays τ).val)‖ ^ 2)) =
          ∑ τ : Fin L, (‖xVirt τ.val - y τ.val‖ ^ 2 - ‖xVirt (τ.val + 1) - y τ.val‖ ^ 2) :=
        Finset.sum_congr rfl fun τ _ ↦ by simp only [y, dite_eq_left τ.isLt, Fin.eta]
      rw [hfin, Fin.sum_univ_eq_sum_range (fun j ↦ ‖xVirt j - y j‖ ^ 2 - ‖xVirt (j + 1) - y j‖ ^ 2),
        hL]
    have htele : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (‖xVirt j - y j‖ ^ 2 - ‖xVirt (j + 1) - y j‖ ^ 2) =
          ‖xVirt 0 - y 0‖ ^ 2 - ‖xVirt (n + 1) - y n‖ ^ 2 +
            ∑ j ∈ Finset.range n,
              (‖xVirt (j + 1) - y (j + 1)‖ ^ 2 - ‖xVirt (j + 1) - y j‖ ^ 2) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [hsum_range, htele K]
    have h0_lt : 0 < L := by omega
    have h0_le : ‖xVirt 0 - y 0‖ ^ 2 ≤ 3 * D_x ^ 2 := by
      have hd0 : ‖xVirt 0 - y 0‖ ≤ D_x := by
        simp only [y, dite_eq_left h0_lt]; exact hdiam _ (hxVirt_X 0) _ (hy_X ⟨0, h0_lt⟩)
      nlinarith [norm_nonneg (xVirt 0 - y 0)]
    have hstep_le : ∑ j ∈ Finset.range K,
          (‖xVirt (j + 1) - y (j + 1)‖ ^ 2 - ‖xVirt (j + 1) - y j‖ ^ 2) ≤
        2 * D_x * ∑ j ∈ Finset.range (L - 1), if hj : j + 1 < L then
          ‖xStar (virtualToReal delays ⟨j, Nat.lt_of_succ_lt hj⟩).val -
            xStar (virtualToReal delays ⟨j + 1, hj⟩).val‖ else 0 := by
      rw [show K = L - 1 by omega, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : j + 1 < L := by have := Finset.mem_range.mp hj; omega
      have hj0 : j < L := Nat.lt_of_succ_lt hj1
      simp only [y, dite_eq_left hj1, dite_eq_left hj0]
      set a := xVirt (j + 1) - shrunkenPoint r δ (xStar (virtualToReal delays ⟨j + 1, hj1⟩).val)
      set b := xVirt (j + 1) - shrunkenPoint r δ (xStar (virtualToReal delays ⟨j, hj0⟩).val)
      have ha_le : ‖a‖ ≤ D_x := hdiam _ (hxVirt_X (j + 1)) _ (hy_X ⟨j + 1, hj1⟩)
      have hb_le : ‖b‖ ≤ D_x := hdiam _ (hxVirt_X (j + 1)) _ (hy_X ⟨j, hj0⟩)
      have hsh_le : ‖a - b‖ ≤ ‖xStar (virtualToReal delays ⟨j, hj0⟩).val -
          xStar (virtualToReal delays ⟨j + 1, hj1⟩).val‖ := by
        rw [show a - b = shrunkenPoint r δ (xStar (virtualToReal delays ⟨j, hj0⟩).val) -
          shrunkenPoint r δ (xStar (virtualToReal delays ⟨j + 1, hj1⟩).val) by simp [a, b]]
        exact norm_shrunkenPoint_sub_le hr hδ0 hδr.le _ _
      calc ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
        _ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (abs_norm_sub_norm_le a b)) (by positivity)
        _ ≤ ‖xStar (virtualToReal delays ⟨j, hj0⟩).val -
              xStar (virtualToReal delays ⟨j + 1, hj1⟩).val‖ * (2 * D_x) :=
            mul_le_mul hsh_le (by linarith) (by positivity) (norm_nonneg _)
        _ = 2 * D_x * _ := by ring
    have hadj := mul_le_mul_of_nonneg_left (sum_norm_virtualToReal_adj_le_max hd_le xStar)
      (by positivity : 0 ≤ 2 * D_x)
    linarith [sq_nonneg ‖xVirt (K + 1) - y K‖]

end ProjectedGD

/-! ### 3. Product-Space Conditioning and Causal Sub-Gaussian Martingale Concentration -/

section CausalMartingale

/-- Rewriting `(MeasurableEquiv.piFinSuccAbove α s).symm (z, rest)` as an explicit
`Function.update` at coordinate `s`. -/
theorem piFinSuccAbove_symm_eq_update {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (s : Fin (N + 1)) (z z₀ : α s)
    (rest : ∀ j : Fin N, α (s.succAbove j)) :
    (MeasurableEquiv.piFinSuccAbove α s).symm (z, rest) =
      Function.update ((MeasurableEquiv.piFinSuccAbove α s).symm (z₀, rest)) s z := by
  let e := MeasurableEquiv.piFinSuccAbove α s
  have hz := e.apply_symm_apply (z, rest)
  have hz₀ := e.apply_symm_apply (z₀, rest)
  ext q
  by_cases hqs : q = s
  · subst hqs; rw [Function.update_self]; exact congrArg Prod.fst hz
  · rw [Function.update_of_ne hqs]
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hqs
    exact (congrFun (congrArg Prod.snd hz) j).trans (congrFun (congrArg Prod.snd hz₀) j).symm

/-- Disintegration upper bound on a product probability measure: if `f` is bounded, measurable, and
has slice integral at most `C` along coordinate `t` for every `rest` in the remaining coordinates,
then its full product integral is at most `C`. -/
theorem integral_piFinSuccAbove_slot_le {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (t : Fin (N + 1)) {f : (∀ i, α i) → ℝ} (B C : ℝ)
    (hf_meas : Measurable f) (hf_bd : ∀ ω, |f ω| ≤ B) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hslice : ∀ rest : ∀ j : Fin N, α (t.succAbove j),
      ∫ z : α t,
        f ((MeasurableEquiv.piFinSuccAbove α t).symm (z, rest)) ∂(ν t) ≤ C) :
    ∫ ω : ∀ i, α i, f ω ∂Measure.pi ν ≤ C := by
  let μRest : Measure (∀ j : Fin N, α (t.succAbove j)) := Measure.pi fun j ↦ ν (t.succAbove j)
  let e := MeasurableEquiv.piFinSuccAbove α t
  have hmp := measurePreserving_piFinSuccAbove ν t
  have hint_prod : Integrable (f ∘ e.symm) ((ν t).prod μRest) :=
    Integrable.of_bound (hf_meas.comp e.symm.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hf_bd (e.symm p))
  have hpi_eq : ∫ ω, f ω ∂Measure.pi ν = ∫ p, (f ∘ e.symm) p ∂((ν t).prod μRest) :=
    (hmp.symm.integral_comp' f).symm
  rw [hpi_eq, integral_prod_symm _ hint_prod]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun rest ↦
      integral_nonneg fun _ ↦ hf_nn _) (integrable_const C)
    (Filter.Eventually.of_forall hslice)).trans_eq (by simp [probReal_univ])

/-- Sub-Gaussian MGF inductive step on a finite product probability space: if `S` does not depend on
coordinate `s` and `Δ` is measurable, bounded by `B`, and has conditional mean `0` along `s`, then
`S + Δ` is sub-Gaussian with parameter `c + B²`. -/
theorem hasSubgaussianMGF_add_of_update_invariant {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (s : Fin (N + 1)) {S Δ : (∀ i, α i) → ℝ} {c : ℝ≥0} {B : ℝ}
    (hS : ProbabilityTheory.HasSubgaussianMGF S c (Measure.pi ν))
    (hΔ_meas : Measurable Δ) (hS_inv : ∀ ω z, S (Function.update ω s z) = S ω)
    (hΔ_bdd : ∀ ω, |Δ ω| ≤ B) (hΔ_zero : ∀ ω, ∫ z, Δ (Function.update ω s z) ∂(ν s) = 0) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ S ω + Δ ω)
      (c + ⟨B ^ 2, sq_nonneg B⟩) (Measure.pi ν) := by
  let μPi := Measure.pi ν
  let μRest := Measure.pi fun j : Fin N ↦ ν (s.succAbove j)
  let e := (MeasurableEquiv.piFinSuccAbove α s).symm
  have he_mp : MeasurePreserving e ((ν s).prod μRest) μPi :=
    (measurePreserving_piFinSuccAbove ν s).symm
  obtain ⟨z₀, _⟩ : (Set.univ : Set (α s)).Nonempty :=
    nonempty_of_measure_ne_zero (by simp : (ν s) Set.univ ≠ 0)
  have hint_prod (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * S ω) * Real.exp (t * Δ ω)) μPi :=
    (hS.integrable_exp_mul t).mul_bdd (c := Real.exp (|t| * B))
      (Real.continuous_exp.measurable.comp (hΔ_meas.const_mul t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (hΔ_bdd ω) (abs_nonneg t))))
  refine ⟨fun t ↦ by simpa [mul_add, Real.exp_add] using hint_prod t, fun t ↦ ?_⟩
  have hS_const (rest) : (fun z : α s ↦ Real.exp (t * S (e (z, rest)))) =
      fun _ ↦ Real.exp (t * S (e (z₀, rest))) :=
    funext fun z ↦ by rw [piFinSuccAbove_symm_eq_update s z z₀ rest, hS_inv]
  have hfiber (rest) : ∫ z : α s, Real.exp (t * Δ (e (z, rest))) ∂(ν s) ≤
      Real.exp (B ^ 2 * t ^ 2 / 2) := by
    have hfn : (fun z : α s ↦ Δ (e (z, rest))) =
        fun z ↦ Δ (Function.update (e (z₀, rest)) s z) :=
      funext fun z ↦ by rw [← piFinSuccAbove_symm_eq_update s z z₀ rest]
    have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hΔ_meas.comp (e.measurable.comp (measurable_id.prodMk measurable_const))).aemeasurable
      (Filter.Eventually.of_forall fun z ↦ abs_le.mp (hΔ_bdd (e (z, rest))))
      (by simpa [hfn] using hΔ_zero (e (z₀, rest)))
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hΔ_bdd (e (z₀, rest)))
    have hnn : (‖B - -B‖ / 2) ^ 2 = B ^ 2 := by
      rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
    have hmgf := hsub.mgf_le t
    simp only [ProbabilityTheory.mgf, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnNorm] at hmgf
    rwa [hnn] at hmgf
  have hj := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (hint_prod t)
  have hs := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr (hS.integrable_exp_mul t)
  have hint_S_rest : Integrable (fun rest ↦ Real.exp (t * S (e (z₀, rest)))) μRest := by
    have h1 := hs.integral_prod_right
    have heq : (fun rest ↦ ∫ z : α s, ((fun ω ↦ Real.exp (t * S ω)) ∘ e) (z, rest) ∂(ν s)) =
        fun rest ↦ Real.exp (t * S (e (z₀, rest))) := funext fun rest ↦ by
      dsimp only [Function.comp_apply]
      rw [hS_const rest, integral_const, probReal_univ, one_smul]
    rwa [heq] at h1
  have hint_lhs : Integrable (fun rest ↦ Real.exp (t * S (e (z₀, rest))) *
      ∫ z, Real.exp (t * Δ (e (z, rest))) ∂(ν s)) μRest := by
    have h1 := hj.integral_prod_right
    have heq : (fun rest ↦
          ∫ z : α s, ((fun ω ↦ Real.exp (t * S ω) * Real.exp (t * Δ ω)) ∘ e) (z, rest) ∂(ν s)) =
        fun rest ↦
          Real.exp (t * S (e (z₀, rest))) * ∫ z, Real.exp (t * Δ (e (z, rest))) ∂(ν s) :=
      funext fun rest ↦ by
        dsimp only [Function.comp_apply]
        have hf : (fun z : α s ↦ Real.exp (t * S (e (z, rest))) *
              Real.exp (t * Δ (e (z, rest)))) =
            fun z ↦ Real.exp (t * S (e (z₀, rest))) * Real.exp (t * Δ (e (z, rest))) :=
          funext fun z ↦ by rw [congrFun (hS_const rest) z]
        rw [hf, integral_const_mul]
    rwa [heq] at h1
  have hS_int_eq : (∫ rest, Real.exp (t * S (e (z₀, rest))) ∂μRest) =
      ∫ ω, Real.exp (t * S ω) ∂μPi := by
    rw [← he_mp.integral_comp' (fun ω ↦ Real.exp (t * S ω))]
    change (∫ rest, Real.exp (t * S (e (z₀, rest))) ∂μRest) =
      ∫ p : α s × (∀ j : Fin N, α (s.succAbove j)), Real.exp (t * S (e p)) ∂((ν s).prod μRest)
    rw [integral_prod_symm (fun p ↦ Real.exp (t * S (e p))) hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
    dsimp only; rw [hS_const rest, integral_const, probReal_univ, one_smul]
  calc ProbabilityTheory.mgf (fun ω ↦ S ω + Δ ω) μPi t
      = ∫ p, Real.exp (t * S (e p)) * Real.exp (t * Δ (e p)) ∂((ν s).prod μRest) := by
        simp_rw [ProbabilityTheory.mgf, mul_add, Real.exp_add]
        exact (he_mp.integral_comp' (fun ω ↦ Real.exp (t * S ω) * Real.exp (t * Δ ω))).symm
    _ = ∫ rest, Real.exp (t * S (e (z₀, rest))) *
          (∫ z, Real.exp (t * Δ (e (z, rest))) ∂(ν s)) ∂μRest := by
        rw [integral_prod_symm (fun p ↦ Real.exp (t * S (e p)) * Real.exp (t * Δ (e p))) hj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
        dsimp only
        have hf : (fun z : α s ↦ Real.exp (t * S (e (z, rest))) *
              Real.exp (t * Δ (e (z, rest)))) =
            fun z ↦ Real.exp (t * S (e (z₀, rest))) * Real.exp (t * Δ (e (z, rest))) :=
          funext fun z ↦ by rw [congrFun (hS_const rest) z]
        rw [hf, integral_const_mul]
    _ ≤ ∫ rest, Real.exp (t * S (e (z₀, rest))) * Real.exp (B ^ 2 * t ^ 2 / 2) ∂μRest :=
        integral_mono hint_lhs (hint_S_rest.mul_const _) fun rest ↦
          mul_le_mul_of_nonneg_left (hfiber rest) (Real.exp_pos _).le
    _ = (∫ ω, Real.exp (t * S ω) ∂μPi) * Real.exp (B ^ 2 * t ^ 2 / 2) := by
        rw [integral_mul_const, hS_int_eq]
    _ ≤ Real.exp (c * t ^ 2 / 2) * Real.exp (B ^ 2 * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hS.mgf_le t) (Real.exp_pos _).le
    _ = Real.exp (((c + ⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1
        change (c : ℝ) * t ^ 2 / 2 + B ^ 2 * t ^ 2 / 2 = ((c : ℝ) + B ^ 2) * t ^ 2 / 2
        ring

/-- Any causal sequence `term : Fin L → (∀ i : Fin N, α i) → ℝ` with uniform bound `B` and zero
slice integrals has sub-Gaussian sum with variance proxy `L * B²`. -/
theorem hasSubgaussianMGF_sum_of_causal {N L : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (slot : Fin L → Fin N) (term : Fin L → (∀ i, α i) → ℝ) {B : ℝ}
    (h_meas : ∀ τ : Fin L, Measurable (term τ))
    (h_bdd : ∀ τ : Fin L, ∀ ω, |term τ ω| ≤ B)
    (h_past : ∀ τ : Fin L, ∀ (k : ℕ), k < τ.val → ∀ (hkL : k < L) ω z,
      term ⟨k, hkL⟩ (Function.update ω (slot τ) z) = term ⟨k, hkL⟩ ω)
    (h_zero : ∀ τ : Fin L, ∀ ω, ∫ z, term τ (Function.update ω (slot τ) z) ∂(ν (slot τ)) = 0) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ∑ τ : Fin L, term τ ω)
      (⟨(L : ℝ) * B ^ 2, by positivity⟩) (Measure.pi ν) := by
  let μPi := Measure.pi ν
  have hprefix : ∀ k ≤ L,
      ProbabilityTheory.HasSubgaussianMGF
        (fun ω ↦ ∑ j ∈ Finset.range k, if hj : j < L then term ⟨j, hj⟩ ω else 0)
        (⟨(k : ℝ) * B ^ 2, by positivity⟩) μPi := by
    intro k hk
    induction k with
    | zero =>
      have hz := ProbabilityTheory.HasSubgaussianMGF.fun_zero (μ := μPi)
      have hfn : (fun ω ↦ ∑ j ∈ Finset.range 0, if hj : j < L then term ⟨j, hj⟩ ω else 0) =
          fun _ ↦ 0 := by funext _; simp
      have hc0 : (⟨((0 : ℕ) : ℝ) * B ^ 2, by positivity⟩ : ℝ≥0) = 0 := by ext; simp
      rw [hfn, hc0]; exact hz
    | succ k ih =>
      have hk_lt : k < L := Nat.lt_of_succ_le hk
      have ih' := ih hk_lt.le
      have hN_pos : 0 < N := Fin.pos (slot ⟨k, hk_lt⟩)
      obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
      subst hM
      let τ : Fin L := ⟨k, hk_lt⟩
      let s := slot τ
      let prev : (∀ i : Fin (M + 1), α i) → ℝ := fun ω ↦
        ∑ j ∈ Finset.range k, if hj : j < L then term ⟨j, hj⟩ ω else 0
      let curr : (∀ i : Fin (M + 1), α i) → ℝ := term τ
      have hprev_inv : ∀ ω z, prev (Function.update ω s z) = prev ω := fun ω z ↦ by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < τ.val := Finset.mem_range.mp hj
        have hjL : j < L := lt_trans hjk hk_lt
        simp only [dite_eq_left hjL]
        exact h_past τ j hjk hjL ω z
      have hadd := hasSubgaussianMGF_add_of_update_invariant ν s ih' (h_meas τ) hprev_inv
        (h_bdd τ) (h_zero τ)
      have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range (k + 1),
          if hj : j < L then term ⟨j, hj⟩ ω else 0) = fun ω ↦ prev ω + curr ω := by
        ext ω; rw [Finset.sum_range_succ, dite_eq_left hk_lt]
      have hc_eq : (⟨(k : ℝ) * B ^ 2, by positivity⟩ + ⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) =
          ⟨((k + 1 : ℕ) : ℝ) * B ^ 2, by positivity⟩ := by
        apply NNReal.eq
        change (k : ℝ) * B ^ 2 + B ^ 2 = ((k + 1 : ℕ) : ℝ) * B ^ 2
        push_cast; ring
      rw [hsum_eq, ← hc_eq]; exact hadd
  have hM_eq : (fun ω ↦ ∑ τ : Fin L, term τ ω) =
      fun ω ↦ ∑ j ∈ Finset.range L, if hj : j < L then term ⟨j, hj⟩ ω else 0 := by
    ext ω
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < L then term ⟨j, hj⟩ ω else 0)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [dite_eq_left τ.isLt, Fin.eta]
  rw [hM_eq]; exact hprefix L le_rfl

/-- Zero expectation for any bounded measurable causal sequence and its sum on a product space. -/
theorem integral_sum_of_causal_eq_zero {N L : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (slot : Fin L → Fin N) (term : Fin L → (∀ i, α i) → ℝ) {B : ℝ}
    (h_meas : ∀ τ : Fin L, Measurable (term τ))
    (h_bdd : ∀ τ : Fin L, ∀ ω, |term τ ω| ≤ B)
    (h_zero : ∀ τ : Fin L, ∀ ω, ∫ z, term τ (Function.update ω (slot τ) z) ∂(ν (slot τ)) = 0) :
    ∫ ω, (∑ τ : Fin L, term τ ω) ∂Measure.pi ν = 0 := by
  have hint (τ : Fin L) : Integrable (term τ) (Measure.pi ν) :=
    Integrable.of_bound (h_meas τ).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact h_bdd τ ω)
  rw [integral_finsetSum Finset.univ fun τ _ ↦ hint τ]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hN_pos : 0 < N := Fin.pos (slot τ)
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  subst hM
  let s := slot τ
  let e := MeasurableEquiv.piFinSuccAbove α s
  have hmp := measurePreserving_piFinSuccAbove ν s
  obtain ⟨z₀, _⟩ : (Set.univ : Set (α s)).Nonempty :=
    nonempty_of_measure_ne_zero (by simp : (ν s) Set.univ ≠ 0)
  have hint_e : Integrable (fun p ↦ term τ (e.symm p))
      ((ν s).prod (Measure.pi fun j : Fin M ↦ ν (s.succAbove j))) :=
    Integrable.of_bound ((h_meas τ).comp e.symm.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact h_bdd τ (e.symm p))
  have hpi_eq : ∫ ω, term τ ω ∂Measure.pi ν =
      ∫ p, term τ (e.symm p) ∂((ν s).prod (Measure.pi fun j : Fin M ↦ ν (s.succAbove j))) :=
    (hmp.symm.integral_comp' (term τ)).symm
  rw [hpi_eq, integral_prod_symm _ hint_e]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have heq : (fun z : α s ↦ term τ (e.symm (z, w))) =
      fun z ↦ term τ (Function.update (e.symm (z₀, w)) s z) :=
    funext fun z ↦ congrArg _ (piFinSuccAbove_symm_eq_update (α := α) s z z₀ w)
  rw [heq]; exact h_zero τ (e.symm (z₀, w))

/-- Azuma–Hoeffding tail probability bound for a causal sequence of length `L ≤ T` with uniform
increment bound `B ≥ 0`, yielding failure probability at most `γ'` (`γ' ∈ (0, 1]`). -/
theorem measureReal_sum_of_causal_ge_le {N L T : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (slot : Fin L → Fin N) (term : Fin L → (∀ i, α i) → ℝ) {B γ' : ℝ}
    (hB : 0 ≤ B) (hLT : L ≤ T) (hγ' : γ' ∈ Set.Ioc 0 1)
    (h_meas : ∀ τ : Fin L, Measurable (term τ))
    (h_bdd : ∀ τ : Fin L, ∀ ω, |term τ ω| ≤ B)
    (h_past : ∀ τ : Fin L, ∀ (k : ℕ), k < τ.val → ∀ (hkL : k < L) ω z,
      term ⟨k, hkL⟩ (Function.update ω (slot τ) z) = term ⟨k, hkL⟩ ω)
    (h_zero : ∀ τ : Fin L, ∀ ω, ∫ z, term τ (Function.update ω (slot τ) z) ∂(ν (slot τ)) = 0) :
    (Measure.pi ν).real
      {ω | B * Real.sqrt (2 * (T : ℝ) * Real.log (1 / γ')) < ∑ τ : Fin L, term τ ω} ≤ γ' := by
  let μPi := Measure.pi ν
  let M : (∀ i, α i) → ℝ := fun ω ↦ ∑ τ : Fin L, term τ ω
  let ε : ℝ := B * Real.sqrt (2 * (T : ℝ) * Real.log (1 / γ'))
  have hε_nn : 0 ≤ ε := mul_nonneg hB (Real.sqrt_nonneg _)
  by_cases hLB0 : (L : ℝ) * B ^ 2 = 0
  · have hset : {ω | ε < M ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω
      rcases mul_eq_zero.mp hLB0 with hL0 | hB20
      · have hLz : L = 0 := Nat.cast_eq_zero.mp hL0
        have hMz : M ω = 0 := by simp [M, hLz]
        rw [hMz] at hω; linarith [hε_nn]
      · have hBz : B = 0 := sq_eq_zero_iff.mp hB20
        have hMz : M ω = 0 := Finset.sum_eq_zero fun τ _ ↦ abs_nonpos_iff.mp
          ((h_bdd τ ω).trans_eq hBz)
        have hεz : ε = 0 := by simp [ε, hBz]
        rw [hMz, hεz] at hω; exact lt_irrefl 0 hω
    change μPi.real {ω | ε < M ω} ≤ γ'
    rw [hset, measureReal_empty]; exact hγ'.1.le
  · have hsubg := hasSubgaussianMGF_sum_of_causal ν slot term h_meas h_bdd h_past h_zero
    refine (measureReal_mono fun _ h ↦ ?_).trans ((hsubg.measure_ge_le hε_nn).trans ?_)
    · simpa only [Set.mem_ofPred_eq, M] using le_of_lt h
    have hLB_pos : 0 < (L : ℝ) * B ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hLB0)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      by_contra hle; push Not at hle
      have : (L : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      simp [this] at hLB_pos
    have hB_pos : 0 < B := by
      by_contra hle
      have : B = 0 := le_antisymm (not_lt.mp hle) hB
      simp [this] at hLB_pos
    have hlog_nn : 0 ≤ Real.log (1 / γ') :=
      Real.log_nonneg ((one_le_div hγ'.1).mpr hγ'.2)
    have hε_sq : ε ^ 2 = B ^ 2 * (2 * (T : ℝ) * Real.log (1 / γ')) := by
      dsimp only [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hL_le : (L : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hLT
    have hexp_le : -ε ^ 2 / (2 * ((L : ℝ) * B ^ 2)) ≤ -Real.log (1 / γ') := by
      rw [hε_sq, neg_div, neg_le_neg_iff]
      calc Real.log (1 / γ')
          = (B ^ 2 * (2 * (L : ℝ) * Real.log (1 / γ'))) / (2 * ((L : ℝ) * B ^ 2)) := by
            field_simp [hB_pos.ne', hL_pos.ne']
        _ ≤ (B ^ 2 * (2 * (T : ℝ) * Real.log (1 / γ'))) / (2 * ((L : ℝ) * B ^ 2)) := by gcongr
    change Real.exp (-ε ^ 2 / (2 * ((L : ℝ) * B ^ 2))) ≤ γ'
    calc Real.exp (-ε ^ 2 / (2 * ((L : ℝ) * B ^ 2)))
        ≤ Real.exp (-Real.log (1 / γ')) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log (1 / γ')))⁻¹ := Real.exp_neg _
      _ = γ' := by rw [Real.exp_log (div_pos zero_lt_one hγ'.1), one_div, inv_inv]

end CausalMartingale

end Papers.arxiv_2409_16866

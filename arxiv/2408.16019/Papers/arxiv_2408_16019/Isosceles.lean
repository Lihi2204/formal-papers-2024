module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "A piecewise contractive
   map on triangles", arXiv:2408.16019, https://arxiv.org/abs/2408.16019. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2408_16019.IsoscelesGeometry
public import Papers.arxiv_2408_16019.IsoscelesOrbits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Period Variation, Stability Intervals, Bifurcations, and Orientations in Isosceles Triangles

Asymptotic and parameter-dependent dynamics of the projection map $T$ and its boundary restriction
$T_{\partial Q}$ on isosceles triangles, formalized under standard Lean axioms: unbounded period
variation as the apex angle $\alpha$ decreases, open-interval persistence of each $k$-bounce
periodic-orbit branch, coexistence of distinct minimal periods on overlapping stability intervals,
exact characterization of pointwise orbit convergence (occurring if and only if the orbit reaches
`fixedSet` in finitely many iterations), saddle-node bifurcation behavior at
`alphaBifurcationOne`, and reflected twin orientations of odd-period orbits.

## Main declarations

* `Papers.arxiv_2408_16019.exists_smaller_angle_distinct_period`,
  `Papers.arxiv_2408_16019.infinite_minimalPeriods_isoscelesArrangement`.
* `Papers.arxiv_2408_16019.exists_open_interval_same_kBounce_period`,
  `Papers.arxiv_2408_16019.alphaPeriodFourThreshold`,
  `Papers.arxiv_2408_16019.minimalPeriod_four_of_gt_alphaPeriodFourThreshold`,
  `Papers.arxiv_2408_16019.alphaCoexistence`,
  `Papers.arxiv_2408_16019.counterexample_prop3_coexisting_periods_three_and_eight`.
* `TriangleArrangement.tendsto_iterate_projMap_iff_eventually_eq`,
  `TriangleArrangement.not_tendsto_iterate_projMap_of_notMem_preimageClosure`,
  `Papers.arxiv_2408_16019.alphaBifurcationOne`,
  `Papers.arxiv_2408_16019.kBounce_one_eq_bisector_at_alphaBifurcationOne`,
  `Papers.arxiv_2408_16019.bifurcationOnePeriodEightPt`,
  `Papers.arxiv_2408_16019.minimalPeriod_bifurcationOnePeriodEightPt`,
  `Papers.arxiv_2408_16019.minimalPeriod_three_of_mem_Ioo_alphaBifurcationOne`,
  `Papers.arxiv_2408_16019.counterexample_lem10_bifurcation_not_tendsto_bisectorPoint`.
* `Papers.arxiv_2408_16019.exists_two_orientations_odd_period_isosceles`,
  `Papers.arxiv_2408_16019.exists_two_orientations_odd_period_boundaryProjMap_isosceles`.

## Source correspondence

* `main.tex` (`\label{sec3}`, lines 242--289):
  - `\label{lem6}` (lines 242--247, existence of $\mu \in (0, \alpha)$ with distinct period at
    $\alpha - \mu$): `exists_smaller_angle_distinct_period`,
    `infinite_minimalPeriods_isoscelesArrangement`.
  - `\label{prop3}` (lines 251--255, open parameter intervals of periodic-orbit persistence and
    bifurcation thresholds): `exists_open_interval_same_kBounce_period`,
    `alphaPeriodFourThreshold`, `alphaBifurcationOne`,
    `minimalPeriod_three_of_mem_Ioo_alphaBifurcationOne`.
  - `\label{lem10}` (lines 257--262, bifurcation behavior relative to bisector points):
    `TriangleArrangement.tendsto_iterate_projMap_iff_eventually_eq`,
    `kBounce_one_eq_bisector_at_alphaBifurcationOne`,
    `counterexample_lem10_bifurcation_not_tendsto_bisectorPoint`.
  - Lines 284--286 (Remark on two orientations of odd-period orbits in isosceles triangles):
    `exists_two_orientations_odd_period_isosceles`,
    `exists_two_orientations_odd_period_boundaryProjMap_isosceles`.

## Formalization Notes

* In `\label{prop3}` (lines 251--253), the text states that on each open parameter interval
  $(\alpha_j, \alpha_{j-1})$ iteration of $T$ maps to periodic orbits "with period unique to the
  interval." While each individual $k$-bounce periodic-orbit branch persists with constant minimal
  period on an open interval (`exists_open_interval_same_kBounce_period`), adjacent open stability
  intervals overlap near period-adding transitions: at
  $\alpha = 2 \arcsin(37 / 100) \in (0, \pi / 2)$ (and on an open neighborhood thereof),
  `isoscelesArrangement` simultaneously admits both a minimal-period-$3$ orbit and a
  minimal-period-$8$ orbit in $\partial Q \setminus \Omega$
  (`counterexample_prop3_coexisting_periods_three_and_eight`).
* Across the right and obtuse regime $\alpha \in [\pi / 2, \pi)$ (and down to
  `alphaPeriodFourThreshold`), the minimal-period-$4$ orbit persists uniformly
  (`minimalPeriod_four_of_gt_alphaPeriodFourThreshold`); period changes in `\label{lem6}` occur
  once $\alpha - \mu$ enters the acute regime $(0, \pi / 2)$.
* In `\label{lem10}` (lines 257--262), the statement writes that at a bifurcation parameter
  $\alpha = \alpha_j$, $T^k(x)$ converges to a bisector point as $k \to \infty$. In fact,
  `TriangleArrangement.tendsto_iterate_projMap_iff_eventually_eq` shows that $T^k(x)$ converges to
  a fixed point if and only if $x \in \Omega$ reaches that fixed point in finitely many steps; at
  the period-$3$ bifurcation parameter `alphaBifurcationOne`, the critical preimage reaches
  `bisectorPoint 1` in two steps (`kBounce_one_eq_bisector_at_alphaBifurcationOne`), whereas
  non-preimage boundary orbits such as `bifurcationOnePeriodEightPt` have minimal period $8$ and do
  not converge to any bisector point (`counterexample_lem10_bifurcation_not_tendsto_bisectorPoint`).
-/

public section
noncomputable section

open Affine EuclideanGeometry Module Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2408_16019

/-! ### Period variation, open stability intervals, multistability, and bifurcations -/

/-- Exact lower bound on $k$ for admissible $k$-bounce orbits at small apex angles: if
$0 < \alpha < \pi / 2$ and $\sin(\alpha / 2) < (4 (K + 2))^{-1}$, then every `k ≤ K` fails
the upper-leg exit inequality `kBounceLegCoord α k * cos α ^ k < isoscelesLegBisectorCoord α`. -/
private theorem isoscelesLegBisectorCoord_lt_kBounce_of_small_sin {θ : ℝ} (hθ0 : 0 < θ)
    (hθlt : θ < π / 2) (K : ℕ) (hs : Real.sin (θ / 2) < 1 / (4 * (K + 2 : ℝ))) :
    ∀ k : ℕ, k ≤ K → isoscelesLegBisectorCoord θ < kBounceLegCoord θ k * Real.cos θ ^ k := by
  have hθpi : θ < π := lt_trans hθlt (by linarith [Real.pi_pos])
  set s := Real.sin (θ / 2)
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
  have hcos_lt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
  have hcos_eq : Real.cos θ = 1 - 2 * s ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hs_small : s < 1 / 8 := lt_of_lt_of_le hs (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith)
  have hbern : ∀ k : ℕ, k ≤ K → 1 - 2 * (K : ℝ) * s ^ 2 ≤ Real.cos θ ^ k := by
    intro k hk
    have hpow_ge : Real.cos θ ^ K ≤ Real.cos θ ^ k :=
      pow_le_pow_of_le_one hcos_pos.le hcos_lt1.le hk
    have h2s2_le : -2 ≤ -2 * s ^ 2 := by nlinarith
    have h1 := one_add_mul_le_pow h2s2_le K
    rw [show 1 + (-2 * s ^ 2) = Real.cos θ by linarith] at h1
    linarith
  intro k hk
  have hsin_b : Real.sin (isoscelesBaseAngle θ) ^ 2 = 1 - s ^ 2 := by
    rw [sin_isoscelesBaseAngle]; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hcos_b : Real.cos (isoscelesBaseAngle θ) ^ 2 = s ^ 2 := by
    rw [cos_isoscelesBaseAngle]
  rw [isoscelesLegBisectorCoord_def, kBounceLegCoord_def, hsin_b, hcos_b]
  have hden1 : 0 < 1 + 2 * s := by positivity
  have hden2 : 0 < 1 + Real.cos θ ^ k * s ^ 2 := by positivity
  change 1 / (1 + 2 * s) < (1 - s ^ 2) / (1 + Real.cos θ ^ k * s ^ 2) * Real.cos θ ^ k
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden1 hden2]
  have hpow_le : Real.cos θ ^ k ≤ 1 := pow_le_one₀ hcos_pos.le hcos_lt1.le
  have hpow_ge := hbern k hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKs : 2 * ((K : ℝ) + 2) * s < 1 / 2 := by
    have : s * (4 * ((K : ℝ) + 2)) < 1 := (lt_div_iff₀ (by positivity)).mp hs
    linarith
  have hmain : 1 + Real.cos θ ^ k * s ^ 2 <
      (1 - s ^ 2) * (1 - 2 * (K : ℝ) * s ^ 2) * (1 + 2 * s) := by
    have hdiff : (1 - s ^ 2) * (1 - 2 * (K : ℝ) * s ^ 2) * (1 + 2 * s) - (1 + s ^ 2) =
        2 * s - (2 + 2 * (K : ℝ)) * s ^ 2 - (2 + 4 * (K : ℝ)) * s ^ 3 +
          2 * (K : ℝ) * s ^ 4 + 4 * (K : ℝ) * s ^ 5 := by ring
    have hrem : 0 ≤ 4 * (K : ℝ) * s ^ 5 + 2 * (K : ℝ) * s ^ 4 := by positivity
    have h4K : (2 + 4 * (K : ℝ)) * s ^ 3 < s ^ 2 := by
      have : (2 + 4 * (K : ℝ)) * s < 1 := by nlinarith
      nlinarith [pow_pos hs0 2]
    have hcomb : (2 + 2 * (K : ℝ)) * s ^ 2 + (2 + 4 * (K : ℝ)) * s ^ 3 < 2 * s := by
      have h2K : (2 + 2 * (K : ℝ) + 1) * s < 2 := by nlinarith
      nlinarith [pow_pos hs0 2]
    have h1s : 1 + Real.cos θ ^ k * s ^ 2 ≤ 1 + s ^ 2 := by nlinarith [pow_pos hs0 2]
    linarith
  have hpos_f : 0 ≤ (1 - s ^ 2) * (1 + 2 * s) := by nlinarith
  calc
    1 * (1 + Real.cos θ ^ k * s ^ 2) = 1 + Real.cos θ ^ k * s ^ 2 := one_mul _
    _ < (1 - s ^ 2) * (1 - 2 * (K : ℝ) * s ^ 2) * (1 + 2 * s) := hmain
    _ ≤ (1 - s ^ 2) * Real.cos θ ^ k * (1 + 2 * s) := by nlinarith

/-- Decreasing the apex angle always yields distinct minimal periods: for EVERY `α ∈ (0, π)` and
EVERY period `n : ℕ`, there exists `μ ∈ Ioo 0 α` such that `isoscelesArrangement (α - μ)` admits a
periodic point `p ∈ boundary \ preimageClosure` (and outside `boundaryPreimageClosure`) whose
minimal period under BOTH `projMap` and `boundaryProjMap` strictly exceeds `max n 2` (and hence is
different from `n`). -/
theorem exists_smaller_angle_distinct_period (α : ℝ) (hα0 : 0 < α) (hαpi : α < π) (n : ℕ) :
    ∃ μ ∈ Ioo (0 : ℝ) α, ∃ θ₀ θpi,
      ∃ p ∈ (isoscelesArrangement (α - μ) θ₀ θpi).boundary,
        p ∉ (isoscelesArrangement (α - μ) θ₀ θpi).preimageClosure ∧
        p ∉ (isoscelesArrangement (α - μ) θ₀ θpi).boundaryPreimageClosure ∧
        max n 2 < Function.minimalPeriod (isoscelesArrangement (α - μ) θ₀ θpi).projMap p ∧
        Function.minimalPeriod (isoscelesArrangement (α - μ) θ₀ θpi).projMap p ≠ n ∧
        max n 2 < Function.minimalPeriod (isoscelesArrangement (α - μ) θ₀ θpi).boundaryProjMap p ∧
        Function.minimalPeriod (isoscelesArrangement (α - μ) θ₀ θpi).boundaryProjMap p ≠ n := by
  set K := max n 2
  set θ := min (α / 2) (1 / (4 * (K + 2 : ℝ)))
  have hKpos : 0 < (4 * (K + 2 : ℝ)) := by positivity
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_lt_α : θ < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ_le_inv : θ ≤ 1 / (4 * (K + 2 : ℝ)) := min_le_right _ _
  have hθlt : θ < π / 2 := by
    refine lt_of_le_of_lt hθ_le_inv ?_
    have : (1 / (4 * (K + 2 : ℝ))) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hKpos (by norm_num)]
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    linarith [Real.two_le_pi]
  have hθpi : θ < π := lt_trans hθlt (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (θ / 2) < 1 / (4 * (K + 2 : ℝ)) := by
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    linarith
  obtain ⟨k, hadm, hmemB, hnOmega, hnBOmega, _, hmp_p, hmp_b⟩ :=
    exists_periodicPt_isoscelesArrangement θ hθ0 hθpi
  have hk_gt : K < k := by
    by_contra hle
    have hfail := isoscelesLegBisectorCoord_lt_kBounce_of_small_sin hθ0 hθlt K hsin_lt k
      (not_lt.mp hle)
    by_cases hk0 : k = 0
    · rw [hk0, isKBounceAdmissible_zero_iff] at hadm
      rw [hk0, pow_zero, mul_one] at hfail
      linarith
    · obtain ⟨_, hup, _⟩ := (isKBounceAdmissible_succ_iff θ k (Nat.pos_of_ne_zero hk0)).mp hadm
      linarith
  have hper_gt : K < kBouncePeriod k := by
    rw [kBouncePeriod_def]
    split_ifs with h0 ho
    · omega
    · omega
    · omega
  refine ⟨α - θ, ⟨by linarith, by linarith⟩, ?_⟩
  have hθ_eq : α - (α - θ) = θ := by ring
  refine ⟨by rw [hθ_eq]; exact hθ0, by rw [hθ_eq]; exact hθpi, ?_⟩
  have hB_eq : isoscelesArrangement (α - (α - θ))
      (by rw [hθ_eq]; exact hθ0) (by rw [hθ_eq]; exact hθpi) =
      isoscelesArrangement θ hθ0 hθpi := by
    simp only [hθ_eq]
  refine ⟨kBouncePt θ k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hB_eq] using hmemB
  · simpa [hB_eq] using hnOmega
  · simpa [hB_eq] using hnBOmega
  · simpa [hB_eq, hmp_p] using hper_gt
  · have hne : Function.minimalPeriod (isoscelesArrangement θ hθ0 hθpi).projMap
        (kBouncePt θ k) ≠ n := by rw [hmp_p]; omega
    simpa [hB_eq] using hne
  · simpa [hB_eq, hmp_b] using hper_gt
  · have hne : Function.minimalPeriod (isoscelesArrangement θ hθ0 hθpi).boundaryProjMap
        (kBouncePt θ k) ≠ n := by rw [hmp_b]; omega
    simpa [hB_eq] using hne

/-- Infinitely many distinct minimal periods occur across isosceles triangles `α ∈ (0, π)`. -/
theorem infinite_minimalPeriods_isoscelesArrangement :
    Set.Infinite {n : ℕ | ∃ α : ℝ, ∃ (hα0 : 0 < α) (hαpi : α < π),
      ∃ p ∈ (isoscelesArrangement α hα0 hαpi).boundary,
        p ∉ (isoscelesArrangement α hα0 hαpi).preimageClosure ∧
        Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap p = n} := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have h0 : (0 : ℝ) < 1 := by norm_num
  have hpi : (1 : ℝ) < π := by linarith [Real.two_le_pi]
  obtain ⟨μ, _, θ0, θpi, p, hpB, hpOm, _, hgt, _, _, _⟩ :=
    exists_smaller_angle_distinct_period 1 h0 hpi N
  exact ⟨Function.minimalPeriod (isoscelesArrangement (1 - μ) θ0 θpi).projMap p,
    ⟨1 - μ, θ0, θpi, p, hpB, hpOm, rfl⟩, lt_of_le_of_lt (le_max_left N 2) hgt⟩

/-- Open-interval persistence for the $k$-bounce periodic-orbit branch: whenever `α₀ ∈ (0, π)`
satisfies `IsKBounceAdmissible α₀ k`, there exists an open interval `(α_L, α_R) ⊆ (0, π)` containing
`α₀` on which `IsKBounceAdmissible α k` holds for every `α ∈ Ioo α_L α_R`, so every parameter in
the open interval admits a periodic orbit in $\partial Q \setminus \Omega$ of the same minimal
period `kBouncePeriod k` under both `projMap` and `boundaryProjMap`. -/
theorem exists_open_interval_same_kBounce_period {α₀ : ℝ} (hα0 : 0 < α₀) (hαpi : α₀ < π)
    {k : ℕ} (hadm : IsKBounceAdmissible α₀ k) :
    ∃ αL αR : ℝ, 0 < αL ∧ αR < π ∧ α₀ ∈ Ioo αL αR ∧
      ∀ α ∈ Ioo αL αR, ∃ h0 hpi,
        IsKBounceAdmissible α k ∧
        kBouncePt α k ∈ (isoscelesArrangement α h0 hpi).boundary ∧
        kBouncePt α k ∉ (isoscelesArrangement α h0 hpi).preimageClosure ∧
        kBouncePt α k ∉ (isoscelesArrangement α h0 hpi).boundaryPreimageClosure ∧
        Function.minimalPeriod (isoscelesArrangement α h0 hpi).projMap (kBouncePt α k) =
          kBouncePeriod k ∧
        Function.minimalPeriod (isoscelesArrangement α h0 hpi).boundaryProjMap (kBouncePt α k) =
          kBouncePeriod k := by
  have hcont_leg : ContinuousOn (fun α ↦ kBounceLegCoord α k) (Ioo 0 π) := by
    simp only [kBounceLegCoord_def, isoscelesBaseAngle_def]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Real.continuous_sin.comp
        ((continuous_const.sub continuous_id).div_const 2)).continuousOn.pow 2
    · refine continuousOn_const.add ((Real.continuous_cos.continuousOn.pow k).mul ?_)
      exact (Real.continuous_cos.comp
        ((continuous_const.sub continuous_id).div_const 2)).continuousOn.pow 2
    · intro α hα
      simpa [isoscelesBaseAngle_def] using (denom_pos_of_mem_Ioo hα.1 hα.2 k).ne'
  have hcont_bis : ContinuousOn isoscelesLegBisectorCoord (Ioo 0 π) := by
    have heq : isoscelesLegBisectorCoord = fun α ↦ 1 / (1 + 2 * Real.sin (α / 2)) :=
      funext isoscelesLegBisectorCoord_def
    rw [heq]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.add
        (continuousOn_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn)
    · intro α hα
      have hs := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hα.1] : 0 < α / 2) (by linarith [hα.2, Real.pi_pos] : α / 2 < π)
      positivity
  by_cases hk0 : k = 0
  · subst hk0
    have hlt0 : kBounceLegCoord α₀ 0 < isoscelesLegBisectorCoord α₀ :=
      (isKBounceAdmissible_zero_iff α₀).mp hadm
    have hcont_diff : ContinuousOn (fun α ↦ isoscelesLegBisectorCoord α - kBounceLegCoord α 0)
        (Ioo 0 π) := hcont_bis.sub hcont_leg
    have hnhds : Ioi (0 : ℝ) ∈ nhds (isoscelesLegBisectorCoord α₀ - kBounceLegCoord α₀ 0) :=
      isOpen_Ioi.mem_nhds (sub_pos.mpr hlt0)
    have hpre := (hcont_diff.continuousAt (isOpen_Ioo.mem_nhds ⟨hα0, hαpi⟩)).preimage_mem_nhds
      hnhds
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hεpos, hε⟩
    set δ := min ε (min (α₀ / 2) ((π - α₀) / 2))
    have hδpos : 0 < δ := lt_min hεpos (lt_min (by linarith) (by linarith))
    refine ⟨α₀ - δ, α₀ + δ, ?_, ?_, ⟨by linarith, by linarith⟩, ?_⟩
    · linarith [min_le_right ε (min (α₀ / 2) ((π - α₀) / 2)),
        min_le_left (α₀ / 2) ((π - α₀) / 2)]
    · linarith [min_le_right ε (min (α₀ / 2) ((π - α₀) / 2)),
        min_le_right (α₀ / 2) ((π - α₀) / 2)]
    · intro α hα
      have h0 : 0 < α := by
        linarith [hα.1, min_le_right ε (min (α₀ / 2) ((π - α₀) / 2)),
          min_le_left (α₀ / 2) ((π - α₀) / 2)]
      have hpi : α < π := by
        linarith [hα.2, min_le_right ε (min (α₀ / 2) ((π - α₀) / 2)),
          min_le_right (α₀ / 2) ((π - α₀) / 2)]
      have hdist : dist α α₀ < ε := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hα.2, min_le_left ε (min (α₀ / 2) ((π - α₀) / 2))],
          by linarith [hα.1, min_le_left ε (min (α₀ / 2) ((π - α₀) / 2))]⟩
      have hadm' : IsKBounceAdmissible α 0 := by
        rw [isKBounceAdmissible_zero_iff]
        have hd : 0 < isoscelesLegBisectorCoord α - kBounceLegCoord α 0 := hε hdist
        linarith
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := minimalPeriod_kBouncePt h0 hpi hadm'
      exact ⟨h0, hpi, hadm', hb1, hb2, hb3, hb4, hb5⟩
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    obtain ⟨hαlt, hup, hlow⟩ := (isKBounceAdmissible_succ_iff α₀ k hk).mp hadm
    have hcont_up : ContinuousOn
        (fun α ↦ isoscelesLegBisectorCoord α - kBounceLegCoord α k * Real.cos α ^ k)
        (Ioo 0 π) :=
      hcont_bis.sub (hcont_leg.mul (Real.continuous_cos.continuousOn.pow k))
    have hcont_low : ContinuousOn
        (fun α ↦ kBounceLegCoord α k * Real.cos α ^ (k - 1) - isoscelesLegBisectorCoord α)
        (Ioo 0 π) :=
      (hcont_leg.mul (Real.continuous_cos.continuousOn.pow (k - 1))).sub hcont_bis
    have hpre_up := (hcont_up.continuousAt (isOpen_Ioo.mem_nhds ⟨hα0, hαpi⟩)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (sub_pos.mpr hup))
    have hpre_low := (hcont_low.continuousAt (isOpen_Ioo.mem_nhds ⟨hα0, hαpi⟩)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (sub_pos.mpr hlow))
    rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hpre_up hpre_low) with ⟨ε, hεpos, hε⟩
    set δ := min ε (min (α₀ / 2) ((π / 2 - α₀) / 2))
    have hδpos : 0 < δ := lt_min hεpos (lt_min (by linarith) (by linarith))
    refine ⟨α₀ - δ, α₀ + δ, ?_, ?_, ⟨by linarith, by linarith⟩, ?_⟩
    · linarith [min_le_right ε (min (α₀ / 2) ((π / 2 - α₀) / 2)),
        min_le_left (α₀ / 2) ((π / 2 - α₀) / 2)]
    · linarith [min_le_right ε (min (α₀ / 2) ((π / 2 - α₀) / 2)),
        min_le_right (α₀ / 2) ((π / 2 - α₀) / 2), Real.pi_pos]
    · intro α hα
      have h0 : 0 < α := by
        linarith [hα.1, min_le_right ε (min (α₀ / 2) ((π / 2 - α₀) / 2)),
          min_le_left (α₀ / 2) ((π / 2 - α₀) / 2)]
      have hlt2 : α < π / 2 := by
        linarith [hα.2, min_le_right ε (min (α₀ / 2) ((π / 2 - α₀) / 2)),
          min_le_right (α₀ / 2) ((π / 2 - α₀) / 2)]
      have hpi : α < π := lt_trans hlt2 (by linarith [Real.pi_pos])
      have hdist : dist α α₀ < ε := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hα.2, min_le_left ε (min (α₀ / 2) ((π / 2 - α₀) / 2))],
          by linarith [hα.1, min_le_left ε (min (α₀ / 2) ((π / 2 - α₀) / 2))]⟩
      obtain ⟨hdu, hdl⟩ := hε hdist
      have hadm' : IsKBounceAdmissible α k :=
        (isKBounceAdmissible_succ_iff α k hk).mpr ⟨hlt2, sub_pos.mp hdu, sub_pos.mp hdl⟩
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := minimalPeriod_kBouncePt h0 hpi hadm'
      exact ⟨h0, hpi, hadm', hb1, hb2, hb3, hb4, hb5⟩

/-- Exact golden-ratio threshold $\alpha_{4} = 2 \arcsin((\sqrt{5} - 1) / 2)$ above which the
minimal-period-$4$ orbit persists uniformly on `(alphaPeriodFourThreshold, π)`. -/
def alphaPeriodFourThreshold : ℝ := 2 * Real.arcsin ((√5 - 1) / 2)

theorem alphaPeriodFourThreshold_def :
    alphaPeriodFourThreshold = 2 * Real.arcsin ((√5 - 1) / 2) := by rfl

theorem alphaPeriodFourThreshold_mem_Ioo : alphaPeriodFourThreshold ∈ Ioo (0 : ℝ) (π / 2) := by
  have h5 : √5 < 2.3 :=
    by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h5_lo : 2.2 < √5 :=
    by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h2 : 1.4 < √2 :=
    by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2_hi : √2 < 1.5 :=
    by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs0 : 0 < (√5 - 1) / 2 := by linarith
  have hs_lt : (√5 - 1) / 2 < √2 / 2 := by linarith
  have ha0 : 0 < Real.arcsin ((√5 - 1) / 2) := Real.arcsin_pos.mpr hs0
  have ha_lt : Real.arcsin ((√5 - 1) / 2) < π / 4 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 4)
      (by linarith [Real.pi_pos] : π / 4 ≤ π / 2), Real.sin_pi_div_four]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hs_lt
  rw [alphaPeriodFourThreshold_def]
  exact ⟨by linarith, by linarith⟩

theorem minimalPeriod_four_of_gt_alphaPeriodFourThreshold {α : ℝ}
    (hgt : alphaPeriodFourThreshold < α) (hαpi : α < π) :
    ∃ (h0 : 0 < α),
      IsKBounceAdmissible α 0 ∧
      kBouncePt α 0 ∈ (isoscelesArrangement α h0 hαpi).boundary ∧
      kBouncePt α 0 ∉ (isoscelesArrangement α h0 hαpi).preimageClosure ∧
      kBouncePt α 0 ∉ (isoscelesArrangement α h0 hαpi).boundaryPreimageClosure ∧
      Function.minimalPeriod (isoscelesArrangement α h0 hαpi).projMap (kBouncePt α 0) = 4 ∧
      Function.minimalPeriod
        (isoscelesArrangement α h0 hαpi).boundaryProjMap (kBouncePt α 0) = 4 := by
  have hth := alphaPeriodFourThreshold_mem_Ioo
  have h0 : 0 < α := hth.1.trans hgt
  have hs_gt : (√5 - 1) / 2 < Real.sin (α / 2) := by
    have hlt_pi2 : alphaPeriodFourThreshold / 2 < α / 2 := by linarith
    have h1 : Real.arcsin ((√5 - 1) / 2) < α / 2 := by
      simpa [alphaPeriodFourThreshold_def] using hlt_pi2
    by_cases hle : α / 2 ≤ π / 2
    · have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hge1 : -1 ≤ (√5 - 1) / 2 := by nlinarith [Real.sqrt_nonneg 5]
      have hle1 : (√5 - 1) / 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg 5]
      have hlo : -(π / 2) ≤ Real.arcsin ((√5 - 1) / 2) := Real.neg_pi_div_two_le_arcsin _
      have hhi : Real.arcsin ((√5 - 1) / 2) ≤ π / 2 := Real.arcsin_le_pi_div_two _
      calc
        (√5 - 1) / 2 = Real.sin (Real.arcsin ((√5 - 1) / 2)) := (Real.sin_arcsin hge1 hle1).symm
        _ < Real.sin (α / 2) :=
          Real.strictMonoOn_sin ⟨hlo, hhi⟩ ⟨by linarith [Real.pi_pos, h0], hle⟩ h1
    · have hpi2 : π / 2 ≤ α / 2 := le_of_not_ge hle
      have hadd := isKBounceAdmissible_zero_of_pi_div_two_le h0 hαpi (by linarith)
      exact (isKBounceAdmissible_zero_iff_sin_gt h0 hαpi).mp hadd
  have hadm : IsKBounceAdmissible α 0 := (isKBounceAdmissible_zero_iff_sin_gt h0 hαpi).mpr hs_gt
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := minimalPeriod_kBouncePt_zero_of_sin_gt h0 hαpi hadm
  exact ⟨h0, hadm, hb1, hb2, hb3, hb4, hb5⟩

/-- Explicit rational half-sine multistability parameter `α_coex = 2 * arcsin (37 / 100)`
witnessing simultaneous coexistence of period-$3$ (`k = 1`) and period-$8$ (`k = 2`) orbits. -/
def alphaCoexistence : ℝ := 2 * Real.arcsin (37 / 100)

theorem alphaCoexistence_def : alphaCoexistence = 2 * Real.arcsin (37 / 100) := by rfl

theorem alphaCoexistence_mem_Ioo : alphaCoexistence ∈ Ioo (0 : ℝ) (π / 2) := by
  have ha0 : 0 < Real.arcsin (37 / 100) := Real.arcsin_pos.mpr (by norm_num)
  have ha_lt : Real.arcsin (37 / 100) < π / 4 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 4)
      (by linarith [Real.pi_pos] : π / 4 ≤ π / 2), Real.sin_pi_div_four]
    have h2 : 1.4 < √2 :=
      by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2_hi : √2 < 1.5 :=
      by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  rw [alphaCoexistence_def]
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to the period-uniqueness claim in the source paper's stability proposition:
at `α = alphaCoexistence`, `isoscelesArrangement α` simultaneously admits BOTH a periodic point in
$\partial Q \setminus \Omega$ of minimal period `3` (`k = 1`) and a periodic point in
$\partial Q \setminus \Omega$ of minimal period `8` (`k = 2`) under both `projMap` and
`boundaryProjMap`. -/
theorem counterexample_prop3_coexisting_periods_three_and_eight :
    ∃ (h0 : 0 < alphaCoexistence) (hpi : alphaCoexistence < π),
      kBouncePt alphaCoexistence 1 ∈ (isoscelesArrangement alphaCoexistence h0 hpi).boundary ∧
      kBouncePt alphaCoexistence 1 ∉
        (isoscelesArrangement alphaCoexistence h0 hpi).preimageClosure ∧
      Function.minimalPeriod (isoscelesArrangement alphaCoexistence h0 hpi).projMap
        (kBouncePt alphaCoexistence 1) = 3 ∧
      kBouncePt alphaCoexistence 2 ∈ (isoscelesArrangement alphaCoexistence h0 hpi).boundary ∧
      kBouncePt alphaCoexistence 2 ∉
        (isoscelesArrangement alphaCoexistence h0 hpi).preimageClosure ∧
      Function.minimalPeriod (isoscelesArrangement alphaCoexistence h0 hpi).projMap
        (kBouncePt alphaCoexistence 2) = 8 ∧
      Function.minimalPeriod (isoscelesArrangement alphaCoexistence h0 hpi).boundaryProjMap
        (kBouncePt alphaCoexistence 1) = 3 ∧
      Function.minimalPeriod (isoscelesArrangement alphaCoexistence h0 hpi).boundaryProjMap
        (kBouncePt alphaCoexistence 2) = 8 := by
  have hm := alphaCoexistence_mem_Ioo
  have h0 : 0 < alphaCoexistence := hm.1
  have hlt2 : alphaCoexistence < π / 2 := hm.2
  have hpi : alphaCoexistence < π := lt_trans hlt2 (by linarith [Real.pi_pos])
  have hs : Real.sin (alphaCoexistence / 2) = 37 / 100 := by
    rw [alphaCoexistence_def, show 2 * Real.arcsin (37 / 100) / 2 = Real.arcsin (37 / 100) by ring,
      Real.sin_arcsin (by norm_num) (by norm_num)]
  have hsc : Real.cos (alphaCoexistence / 2) ^ 2 = 1 - (37 / 100 : ℝ) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (alphaCoexistence / 2)
    rw [hs] at h1
    linarith
  have hcos_a : Real.cos alphaCoexistence = 1 - 2 * (37 / 100 : ℝ) ^ 2 := by
    conv_lhs => rw [show alphaCoexistence = 2 * (alphaCoexistence / 2) by ring, Real.cos_two_mul]
    rw [hsc]; ring
  have hsin_b : Real.sin (isoscelesBaseAngle alphaCoexistence) ^ 2 = 1 - (37 / 100 : ℝ) ^ 2 := by
    rw [sin_isoscelesBaseAngle]; exact hsc
  have hcos_b : Real.cos (isoscelesBaseAngle alphaCoexistence) ^ 2 = (37 / 100 : ℝ) ^ 2 := by
    rw [cos_isoscelesBaseAngle, hs]
  have hbis : isoscelesLegBisectorCoord alphaCoexistence = 1 / (1 + 2 * (37 / 100 : ℝ)) := by
    rw [isoscelesLegBisectorCoord_def, hs]
  have hu1 : kBounceLegCoord alphaCoexistence 1 =
      (1 - (37 / 100 : ℝ) ^ 2) /
        (1 + (1 - 2 * (37 / 100 : ℝ) ^ 2) ^ 1 * (37 / 100 : ℝ) ^ 2) := by
    rw [kBounceLegCoord_def, hsin_b, hcos_b, hcos_a]
  have hu2 : kBounceLegCoord alphaCoexistence 2 =
      (1 - (37 / 100 : ℝ) ^ 2) /
        (1 + (1 - 2 * (37 / 100 : ℝ) ^ 2) ^ 2 * (37 / 100 : ℝ) ^ 2) := by
    rw [kBounceLegCoord_def, hsin_b, hcos_b, hcos_a]
  have hadm1 : IsKBounceAdmissible alphaCoexistence 1 := by
    rw [isKBounceAdmissible_succ_iff _ 1 (by omega), hu1, hcos_a, hbis]
    refine ⟨hlt2, ?_, ?_⟩ <;> norm_num
  have hadm2 : IsKBounceAdmissible alphaCoexistence 2 := by
    rw [isKBounceAdmissible_succ_iff _ 2 (by omega), hu2, hcos_a, hbis]
    refine ⟨hlt2, ?_, ?_⟩ <;> norm_num
  obtain ⟨h1a, h1b, _, h1d, h1e⟩ := minimalPeriod_kBouncePt h0 hpi hadm1
  obtain ⟨h2a, h2b, _, h2d, h2e⟩ := minimalPeriod_kBouncePt h0 hpi hadm2
  rw [kBouncePeriod_one] at h1d h1e
  rw [kBouncePeriod_two] at h2d h2e
  exact ⟨h0, hpi, h1a, h1b, h1d, h2a, h2b, h2d, h1e, h2e⟩

/-- Exact period-$3$ saddle-node bifurcation parameter
$\alpha_1 = 2 \arcsin((\sqrt{3} - 1) / 2)$ where the $k = 1$ leg-hit threshold meets the leg
bisector point (`kBounceLegCoord α₁ 1 * cos α₁ = isoscelesLegBisectorCoord α₁`). -/
def alphaBifurcationOne : ℝ := 2 * Real.arcsin ((√3 - 1) / 2)

theorem alphaBifurcationOne_def :
    alphaBifurcationOne = 2 * Real.arcsin ((√3 - 1) / 2) := by rfl

theorem alphaBifurcationOne_mem_Ioo : alphaBifurcationOne ∈ Ioo (0 : ℝ) (π / 2) := by
  have h3_lo : 1.7 < √3 :=
    by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3_hi : √3 < 1.8 :=
    by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h2_lo : 1.4 < √2 :=
    by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2_hi : √2 < 1.5 :=
    by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs0 : 0 < (√3 - 1) / 2 := by linarith
  have hs_lt : (√3 - 1) / 2 < √2 / 2 := by linarith
  have ha0 : 0 < Real.arcsin ((√3 - 1) / 2) := Real.arcsin_pos.mpr hs0
  have ha_lt : Real.arcsin ((√3 - 1) / 2) < π / 4 := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 4)
      (by linarith [Real.pi_pos] : π / 4 ≤ π / 2), Real.sin_pi_div_four]
    exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hs_lt
  rw [alphaBifurcationOne_def]
  exact ⟨by linarith, by linarith⟩

theorem alphaBifurcationOne_pos : 0 < alphaBifurcationOne := alphaBifurcationOne_mem_Ioo.1

theorem alphaBifurcationOne_lt_pi_div_two : alphaBifurcationOne < π / 2 :=
  alphaBifurcationOne_mem_Ioo.2

theorem alphaBifurcationOne_lt_pi : alphaBifurcationOne < π :=
  lt_trans alphaBifurcationOne_lt_pi_div_two (by linarith [Real.pi_pos])

@[simp] theorem sin_half_alphaBifurcationOne :
    Real.sin (alphaBifurcationOne / 2) = (√3 - 1) / 2 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hge : -1 ≤ (√3 - 1) / 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hle : (√3 - 1) / 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg 3]
  rw [alphaBifurcationOne_def,
    show 2 * Real.arcsin ((√3 - 1) / 2) / 2 = Real.arcsin ((√3 - 1) / 2) by ring,
    Real.sin_arcsin hge hle]

@[simp] theorem cos_alphaBifurcationOne : Real.cos alphaBifurcationOne = √3 - 1 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  conv_lhs =>
    rw [show alphaBifurcationOne = 2 * (alphaBifurcationOne / 2) by ring, Real.cos_two_mul]
  have hs := sin_half_alphaBifurcationOne
  have hsc := Real.sin_sq_add_cos_sq (alphaBifurcationOne / 2)
  rw [hs] at hsc
  linarith [show 1 - 2 * ((√3 - 1) / 2) ^ 2 = √3 - 1 by linear_combination -1 / 2 * h3]

/-- At `alphaBifurcationOne`, the $k = 1$ second leg hit lands exactly on the leg bisector point
`bisectorPoint 1`, and the base point `basePt (isoscelesLegBisectorCoord α₁ * cos β₁)` reaches
`bisectorPoint 1 ∈ fixedSet` in two steps. -/
theorem kBounce_one_eq_bisector_at_alphaBifurcationOne :
    kBounceLegCoord alphaBifurcationOne 1 * Real.cos alphaBifurcationOne =
      isoscelesLegBisectorCoord alphaBifurcationOne ∧
    (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).projMap^[2]
      (basePt (isoscelesLegBisectorCoord alphaBifurcationOne *
        Real.cos (isoscelesBaseAngle alphaBifurcationOne))) =
      (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).bisectorPoint 1 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set α := alphaBifurcationOne
  have hs : Real.sin (α / 2) = (√3 - 1) / 2 := sin_half_alphaBifurcationOne
  have hca : Real.cos α = √3 - 1 := cos_alphaBifurcationOne
  have hsc : Real.cos (α / 2) ^ 2 = 1 - ((√3 - 1) / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (α / 2)
    rw [hs] at h1
    linarith
  have hsin_b : Real.sin (isoscelesBaseAngle α) ^ 2 = 1 - ((√3 - 1) / 2) ^ 2 := by
    rw [sin_isoscelesBaseAngle]; exact hsc
  have hcos_b : Real.cos (isoscelesBaseAngle α) ^ 2 = ((√3 - 1) / 2) ^ 2 := by
    rw [cos_isoscelesBaseAngle, hs]
  have h3_nn : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hs_pos : 0 < (√3 - 1) / 2 := by nlinarith
  have hca_pos : 0 < √3 - 1 := by nlinarith
  have hden1 : 1 + Real.cos α * Real.cos (isoscelesBaseAngle α) ^ 2 ≠ 0 := by
    rw [hca, hcos_b]; positivity
  have hden2 : 1 + 2 * Real.sin (α / 2) ≠ 0 := by rw [hs]; positivity
  have hsq_s : ((√3 - 1) / 2) ^ 2 = (2 - √3) / 2 := by
    linear_combination 1 / 4 * h3
  have hsin_val : Real.sin (isoscelesBaseAngle α) ^ 2 = √3 / 2 := by
    rw [hsin_b, hsq_s]; ring
  have hden1_val : 1 + Real.cos α * Real.cos (isoscelesBaseAngle α) ^ 2 =
      (3 * √3 - 3) / 2 := by
    rw [hca, hcos_b, hsq_s]
    linear_combination -1 / 2 * h3
  have hden2_val : 1 + 2 * Real.sin (α / 2) = √3 := by rw [hs]; ring
  have heq1 : kBounceLegCoord α 1 * Real.cos α = isoscelesLegBisectorCoord α := by
    rw [kBounceLegCoord_def, pow_one, isoscelesLegBisectorCoord_def, hsin_val, hden1_val, hden2_val,
      hca]
    have h3_ne : √3 ≠ 0 := by positivity
    have h31_ne : 3 * √3 - 3 ≠ 0 := by nlinarith
    field_simp [h3_ne, h31_ne]
    nlinarith [h3]
  have hw_pos : 0 < isoscelesLegBisectorCoord α * Real.cos (isoscelesBaseAngle α) := by
    rw [isoscelesLegBisectorCoord_def, cos_isoscelesBaseAngle, hs]; positivity
  have hstep1_eq : Real.sin (isoscelesBaseAngle α) ^ 2 -
      (isoscelesLegBisectorCoord α * Real.cos (isoscelesBaseAngle α)) *
        Real.cos (isoscelesBaseAngle α) = kBounceLegCoord α 1 := by
    have hmul_eq : (isoscelesLegBisectorCoord α * Real.cos (isoscelesBaseAngle α)) *
        Real.cos (isoscelesBaseAngle α) =
        isoscelesLegBisectorCoord α * Real.cos (isoscelesBaseAngle α) ^ 2 := by ring
    rw [hmul_eq, kBounceLegCoord_def, pow_one, isoscelesLegBisectorCoord_def, hsin_val,
      hden1_val, hden2_val, hcos_b, hsq_s]
    have h3_ne : √3 ≠ 0 := by positivity
    have h31_ne : 3 * √3 - 3 ≠ 0 := by nlinarith
    field_simp [h3_ne, h31_ne]
    nlinarith [h3]
  have hu1_mem : kBounceLegCoord α 1 ∈ Ioo (isoscelesLegBisectorCoord α) 1 := by
    have hca_lt1 : Real.cos α < 1 := by rw [hca]; nlinarith
    have h1 := kBounceLegCoord_pos_and_lt_one alphaBifurcationOne_pos alphaBifurcationOne_lt_pi 1
      (by rw [hca]; exact hca_pos.le)
    refine ⟨?_, h1.2⟩
    rw [← heq1]; exact mul_lt_of_lt_one_right h1.1 hca_lt1
  refine ⟨heq1, ?_⟩
  change (isoscelesArrangement α _ _).projMap ((isoscelesArrangement α _ _).projMap _) = _
  rw [projMap_basePt_of_pos alphaBifurcationOne_pos alphaBifurcationOne_lt_pi hw_pos, hstep1_eq,
    projMap_leftLegPt_of_mem_Ioo_lower alphaBifurcationOne_pos alphaBifurcationOne_lt_pi hu1_mem,
    heq1, isoscelesArrangement_bisectorPoint_one]

/-- Canonical period-$8$ periodic point `kBouncePt alphaBifurcationOne 2` at the period-$3$
bifurcation threshold `alphaBifurcationOne`. -/
def bifurcationOnePeriodEightPt : Plane2D :=
  kBouncePt alphaBifurcationOne 2

theorem bifurcationOnePeriodEightPt_def :
    bifurcationOnePeriodEightPt = kBouncePt alphaBifurcationOne 2 := by rfl

theorem isKBounceAdmissible_alphaBifurcationOne_two :
    IsKBounceAdmissible alphaBifurcationOne 2 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_bounds : 1.73 < √3 ∧ √3 < 1.74 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  set α := alphaBifurcationOne
  have hs : Real.sin (α / 2) = (√3 - 1) / 2 := sin_half_alphaBifurcationOne
  have hca : Real.cos α = √3 - 1 := cos_alphaBifurcationOne
  have hsc : Real.cos (α / 2) ^ 2 = 1 - ((√3 - 1) / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (α / 2)
    rw [hs] at h1
    linarith
  have hsin_b : Real.sin (isoscelesBaseAngle α) ^ 2 = 1 - ((√3 - 1) / 2) ^ 2 := by
    rw [sin_isoscelesBaseAngle]; exact hsc
  have hcos_b : Real.cos (isoscelesBaseAngle α) ^ 2 = ((√3 - 1) / 2) ^ 2 := by
    rw [cos_isoscelesBaseAngle, hs]
  rw [isKBounceAdmissible_succ_iff α 2 (by omega), kBounceLegCoord_def,
    isoscelesLegBisectorCoord_def, hsin_b, hcos_b, hca, hs]
  have h3_nn : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hs_pos : 0 < (√3 - 1) / 2 := by nlinarith
  have hca_pos : 0 < √3 - 1 := by nlinarith
  have hden1 : 0 < 1 + (√3 - 1) ^ 2 * ((√3 - 1) / 2) ^ 2 := by positivity
  have hden2 : 0 < 1 + 2 * ((√3 - 1) / 2) := by positivity
  refine ⟨alphaBifurcationOne_lt_pi_div_two, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden1 hden2]
    nlinarith [h3_bounds.1, h3_bounds.2, pow_pos hca_pos 2]
  · rw [pow_one, div_mul_eq_mul_div, div_lt_div_iff₀ hden2 hden1]
    nlinarith [h3_bounds.1, h3_bounds.2]

/-- At `alphaBifurcationOne`, `bifurcationOnePeriodEightPt` lies in $\partial Q \setminus \Omega$
and has exact minimal period `8` under both `projMap` and `boundaryProjMap`. -/
theorem minimalPeriod_bifurcationOnePeriodEightPt :
    bifurcationOnePeriodEightPt ∈
      (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).boundary ∧
    bifurcationOnePeriodEightPt ∉
      (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).preimageClosure ∧
    bifurcationOnePeriodEightPt ∉
      (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).boundaryPreimageClosure ∧
    Function.minimalPeriod
      (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).projMap bifurcationOnePeriodEightPt = 8 ∧
    Function.minimalPeriod
      (isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
        alphaBifurcationOne_lt_pi).boundaryProjMap bifurcationOnePeriodEightPt = 8 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := minimalPeriod_kBouncePt alphaBifurcationOne_pos
    alphaBifurcationOne_lt_pi isKBounceAdmissible_alphaBifurcationOne_two
  rw [kBouncePeriod_two] at h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Every acute isosceles angle `α ∈ Ioo alphaBifurcationOne (π / 2)` admits an explicit
period-$3$ orbit (`k = 1`) in $\partial Q \setminus \Omega$ under both `projMap` and
`boundaryProjMap`. -/
theorem minimalPeriod_three_of_mem_Ioo_alphaBifurcationOne {α : ℝ}
    (hα : α ∈ Ioo alphaBifurcationOne (π / 2)) :
    ∃ (h0 : 0 < α) (hpi : α < π),
      IsKBounceAdmissible α 1 ∧
      kBouncePt α 1 ∈ (isoscelesArrangement α h0 hpi).boundary ∧
      kBouncePt α 1 ∉ (isoscelesArrangement α h0 hpi).preimageClosure ∧
      kBouncePt α 1 ∉ (isoscelesArrangement α h0 hpi).boundaryPreimageClosure ∧
      Function.minimalPeriod (isoscelesArrangement α h0 hpi).projMap (kBouncePt α 1) = 3 ∧
      Function.minimalPeriod
        (isoscelesArrangement α h0 hpi).boundaryProjMap (kBouncePt α 1) = 3 := by
  have h0 : 0 < α := alphaBifurcationOne_pos.trans hα.1
  have hpi : α < π := lt_trans hα.2 (by linarith [Real.pi_pos])
  set s := Real.sin (α / 2)
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs_gt : (√3 - 1) / 2 < s := by
    have hlt : alphaBifurcationOne / 2 < α / 2 := by linarith [hα.1]
    rw [← sin_half_alphaBifurcationOne]
    exact Real.strictMonoOn_sin
      ⟨by linarith [alphaBifurcationOne_pos, Real.pi_pos], by linarith [alphaBifurcationOne_lt_pi]⟩
      ⟨by linarith [h0, Real.pi_pos], by linarith [hα.2]⟩ hlt
  have hs_lt : s < √2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.strictMonoOn_sin
      ⟨by linarith [h0, Real.pi_pos], by linarith [hα.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hα.2])
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_a : Real.cos α = 1 - 2 * s ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hsin_b : Real.sin (isoscelesBaseAngle α) ^ 2 = 1 - s ^ 2 := by
    rw [sin_isoscelesBaseAngle]; linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hcos_b : Real.cos (isoscelesBaseAngle α) ^ 2 = s ^ 2 := by
    rw [cos_isoscelesBaseAngle]
  have hcos_pos : 0 < 1 - 2 * s ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hadm : IsKBounceAdmissible α 1 := by
    rw [isKBounceAdmissible_succ_iff α 1 (by omega), kBounceLegCoord_def, pow_one, pow_zero,
      mul_one, isoscelesLegBisectorCoord_def, hsin_b, hcos_b, hcos_a]
    have hden1 : 0 < 1 + (1 - 2 * s ^ 2) * s ^ 2 := by positivity
    have hden2 : 0 < 1 + 2 * s := by positivity
    refine ⟨hα.2, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden1 hden2]
      have hfactor : 1 - 2 * s - 2 * s ^ 2 =
          -2 * ((s - (√3 - 1) / 2) * (s + (√3 + 1) / 2)) := by
        linear_combination -1 / 2 * h3
      have hfactor_neg : 1 - 2 * s - 2 * s ^ 2 < 0 := by
        rw [hfactor]
        have hp1 : 0 < s - (√3 - 1) / 2 := sub_pos.mpr hs_gt
        have hp2 : 0 < s + (√3 + 1) / 2 := by nlinarith [Real.sqrt_nonneg 3]
        nlinarith
      have hdiff_eq : (1 - s ^ 2) * (1 - 2 * s ^ 2) * (1 + 2 * s) -
          (1 + (1 - 2 * s ^ 2) * s ^ 2) =
          s * (2 - 4 * s - 6 * s ^ 2 + 4 * s ^ 3 + 4 * s ^ 4) := by ring
      have hs_lt1 : s < 1 := by nlinarith [Real.sqrt_nonneg 2]
      have hpoly_fac : 2 - 4 * s - 6 * s ^ 2 + 4 * s ^ 3 + 4 * s ^ 4 =
          (2 - 2 * s ^ 2) * (1 - 2 * s - 2 * s ^ 2) := by ring
      have hpoly_neg : 2 - 4 * s - 6 * s ^ 2 + 4 * s ^ 3 + 4 * s ^ 4 < 0 := by
        rw [hpoly_fac]
        have h1s2 : 0 < 2 - 2 * s ^ 2 := by nlinarith
        exact mul_neg_of_pos_of_neg h1s2 hfactor_neg
      linarith [mul_neg_of_pos_of_neg hs0 hpoly_neg]
    · rw [div_lt_div_iff₀ hden2 hden1]
      have hdiff : (1 - s ^ 2) * (1 + 2 * s) - (1 + (1 - 2 * s ^ 2) * s ^ 2) =
          2 * s * (1 - s + s ^ 3 - s ^ 2) := by ring
      have hfac2 : 1 - s + s ^ 3 - s ^ 2 = (1 - s) * (1 - s ^ 2) := by ring
      have hs_lt1 : s < 1 := by nlinarith [Real.sqrt_nonneg 2]
      have hpos_p : 0 < 2 * s * ((1 - s) * (1 - s ^ 2)) := by
        have : 0 < 1 - s ^ 2 := by nlinarith
        exact mul_pos (by positivity) (mul_pos (sub_pos.mpr hs_lt1) this)
      linarith
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := minimalPeriod_kBouncePt h0 hpi hadm
  rw [kBouncePeriod_one] at hb4 hb5
  exact ⟨h0, hpi, hadm, hb1, hb2, hb3, hb4, hb5⟩


/-! ### Structural characterization of pointwise orbit convergence and bifurcation behavior -/

private theorem lineDist_le_dist_of_mem_line {A : TriangleArrangement} {j : Fin 3}
    (p : Plane2D) {y : Plane2D} (hy : y ∈ A.line j) :
    A.lineDist j p ≤ dist p y := by
  have hpj : A.lineProj j p ∈ A.line j := A.lineProj_mem_line j p
  have hv : A.lineProj j p -ᵥ y ∈ (A.line j).direction :=
    AffineSubspace.vsub_mem_direction hpj hy
  have horth : ⟪p -ᵥ A.lineProj j p, A.lineProj j p -ᵥ y⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (A.vsub_lineProj_mem_orthogonal j p) _ hv
  have hdecomp : p - y = (p - A.lineProj j p) + (A.lineProj j p - y) := by abel
  have hnorm : ‖p - y‖ ^ 2 = ‖p - A.lineProj j p‖ ^ 2 + ‖A.lineProj j p - y‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, ← vsub_eq_sub, ← vsub_eq_sub, horth]; ring
  have hsq : A.lineDist j p ^ 2 ≤ dist p y ^ 2 := by
    rw [A.lineDist_def, dist_eq_norm, dist_eq_norm]
    nlinarith [sq_nonneg ‖A.lineProj j p - y‖]
  by_contra hlt
  push Not at hlt
  have h1 : 0 ≤ dist p y := dist_nonneg
  nlinarith [A.lineDist_nonneg j p]

private theorem isClosed_arrangement_space (A : TriangleArrangement) : IsClosed A.space := by
  have heq : A.space =
      {z | A.lineDist 0 z = 0} ∪ {z | A.lineDist 1 z = 0} ∪ {z | A.lineDist 2 z = 0} := by
    ext z
    simp only [A.mem_space_iff, mem_union, Set.mem_ofPred_eq, A.lineDist_eq_zero_iff]
    constructor
    · rintro ⟨i, hi⟩
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h0 | h1) | h2)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  rw [heq]
  exact ((isClosed_eq (A.continuous_lineDist 0) continuous_const).union
    (isClosed_eq (A.continuous_lineDist 1) continuous_const)).union
    (isClosed_eq (A.continuous_lineDist 2) continuous_const)

/-- Exact characterization of pointwise orbit convergence on any `TriangleArrangement`: for
`x ∈ A.space` and `p : Plane2D`, `A.projMap^[k] x` converges to `p` as `k → ∞` if and only if
`p ∈ A.fixedSet` and `A.projMap^[k] x = p` for all sufficiently large `k` (i.e. `x` hits `p` in
finitely many iterations). In particular, no point outside `A.preimageClosure` ever converges to a
bisector point or fixed point. -/
theorem TriangleArrangement.tendsto_iterate_projMap_iff_eventually_eq {A : TriangleArrangement}
    {x : Plane2D} (hx : x ∈ A.space) {p : Plane2D} :
    Filter.Tendsto (fun k ↦ A.projMap^[k] x) Filter.atTop (nhds p) ↔
      p ∈ A.fixedSet ∧ ∃ N : ℕ, ∀ k ≥ N, A.projMap^[k] x = p := by
  constructor
  · intro ht
    have ht1 : Filter.Tendsto (fun k ↦ A.projMap^[k + 1] x) Filter.atTop (nhds p) :=
      ht.comp (Filter.tendsto_atTop_atTop_of_monotone
        (fun a b hab ↦ Nat.add_le_add_right hab 1) (fun b ↦ ⟨b, by omega⟩))
    have hp_space : p ∈ A.space :=
      (isClosed_arrangement_space A).mem_of_tendsto ht
        (Filter.Eventually.of_forall (A.iterate_projMap_mem_space hx))
    have hp_fix : p ∈ A.fixedSet := by
      by_contra hnf
      have hp_ne : A.projMap p ≠ p :=
        fun heq ↦ hnf (A.mem_fixedSet_iff.mpr (A.isFixedPt_iff.mpr ⟨hp_space, heq⟩))
      have hsm : ∃ m : Fin 3, ∀ r : Fin 3, r ≠ m → A.lineDist r p < A.lineDist m p := by
        by_contra hnsm; exact hp_ne (A.projMap_eq_self_of_not_strictMax hnsm)
      rcases hsm with ⟨m, hm⟩
      set U : Set Plane2D :=
        ⋂ r : Fin 3, if r = m then Set.univ else {y | A.lineDist r y < A.lineDist m y}
      have hU_open : IsOpen U := isOpen_iInter_of_finite fun r ↦ by
        split_ifs
        · exact isOpen_univ
        · exact isOpen_lt (A.continuous_lineDist r) (A.continuous_lineDist m)
      have hpU : p ∈ U := mem_iInter.mpr fun r ↦ by
        split_ifs with hrm
        · exact mem_univ p
        · exact hm r hrm
      have hevU : ∀ᶠ k in Filter.atTop, A.projMap^[k] x ∈ U :=
        ht.eventually (hU_open.mem_nhds hpU)
      have hev_eq : (fun k ↦ A.projMap^[k + 1] x) =ᶠ[Filter.atTop]
          (fun k ↦ A.lineProj m (A.projMap^[k] x)) := by
        filter_upwards [hevU] with k hk
        rw [Function.iterate_succ_apply']
        refine A.projMap_eq_lineProj_of_strictMax fun r hrm ↦ ?_
        have hkr := mem_iInter.mp hk r
        simp only [hrm, ↓reduceIte, Set.mem_ofPred_eq] at hkr
        exact hkr
      have ht_proj : Filter.Tendsto (fun k ↦ A.lineProj m (A.projMap^[k] x)) Filter.atTop
          (nhds (A.lineProj m p)) := ((A.continuous_lineProj m).tendsto p).comp ht
      have hlim_eq : A.lineProj m p = p :=
        tendsto_nhds_unique (ht_proj.congr' hev_eq.symm) ht1
      exact hp_ne ((A.projMap_eq_lineProj_of_strictMax hm).trans hlim_eq)
    refine ⟨hp_fix, ?_⟩
    rcases A.mem_space_iff.mp hp_space with ⟨i, hpi⟩
    have hd_eq : A.lineDist (i + 1) p = A.lineDist (i + 2) p :=
      (A.isFixedPt_of_mem_line_iff hpi).mp (A.mem_fixedSet_iff.mp hp_fix)
    set d := A.lineDist (i + 1) p
    have hd_pos : 0 < d := by
      by_contra hle
      have hd0 : A.lineDist (i + 1) p = 0 :=
        le_antisymm (not_lt.mp hle) (A.lineDist_nonneg _ p)
      have hp1 : p ∈ A.line (i + 1) := A.lineDist_eq_zero_iff.mp hd0
      have hp2 : p ∈ A.line (i + 2) := A.lineDist_eq_zero_iff.mp (hd_eq.symm.trans hd0)
      have hall : p ∈ (A.line 0 : Set Plane2D) ∩ (A.line 1 : Set Plane2D) ∩
          (A.line 2 : Set Plane2D) := by
        rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
        · exact ⟨⟨hpi, hp1⟩, hp2⟩
        · exact ⟨⟨hp2, hpi⟩, hp1⟩
        · exact ⟨⟨hp1, hp2⟩, hpi⟩
      rw [A.nonconcurrent] at hall; exact hall
    have hfin_cl : IsClosed (A.fixedSet \ {p}) := A.fixedSet_finite.sdiff.isClosed
    have hp_notMem : p ∉ A.fixedSet \ {p} := fun h ↦ h.2 rfl
    rcases Metric.mem_nhds_iff.mp (hfin_cl.isOpen_compl.mem_nhds hp_notMem) with ⟨δ, hδ_pos, hδ⟩
    set ε := min d δ
    have hε_pos : 0 < ε := lt_min hd_pos hδ_pos
    have hev_ball : ∀ᶠ k in Filter.atTop, A.projMap^[k] x ∈ Metric.ball p ε :=
      ht.eventually (Metric.ball_mem_nhds p hε_pos)
    rcases Filter.eventually_atTop.mp hev_ball with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    set y := A.projMap^[k] x
    have hy_space : y ∈ A.space := A.iterate_projMap_mem_space hx k
    have hy_dist : dist y p < ε := Metric.mem_ball.mp (hN k hk)
    have hy_not_other : ∀ j : Fin 3, j ≠ i → y ∉ A.line j := by
      intro j hji hyj
      have hdj : A.lineDist j p = d := by
        rcases (by decide : ∀ a b : Fin 3, b ≠ a → b = a + 1 ∨ b = a + 2) i j hji with rfl | rfl
        · rfl
        · exact hd_eq.symm
      have hle_d : d ≤ dist p y := hdj ▸ lineDist_le_dist_of_mem_line p hyj
      rw [dist_comm] at hle_d
      linarith [min_le_left d δ]
    have hyi : y ∈ A.line i := by
      rcases A.mem_space_iff.mp hy_space with ⟨j, hyj⟩
      by_cases hji : j = i
      · exact hji ▸ hyj
      · exact (hy_not_other j hji hyj).elim
    by_contra hyp_ne
    have hy_nfix : y ∉ A.fixedSet := by
      intro hyf
      have hmem_compl : y ∈ (A.fixedSet \ {p})ᶜ :=
        hδ (Metric.mem_ball.mpr (lt_of_lt_of_le hy_dist (min_le_right d δ)))
      exact hmem_compl ⟨hyf, hyp_ne⟩
    have hy_proj_ne : A.projMap y ≠ y :=
      fun heq ↦ hy_nfix (A.mem_fixedSet_iff.mpr (A.isFixedPt_iff.mpr ⟨hy_space, heq⟩))
    have htr := A.projMap_mem_triple
      ((by decide : ∀ a : Fin 3, a ≠ a + 1) i)
      ((by decide : ∀ a : Fin 3, a ≠ a + 2) i)
      ((by decide : ∀ a : Fin 3, a + 1 ≠ a + 2) i) hyi
    simp only [mem_insert_iff, mem_singleton_iff] at htr
    have hnext_dist : dist (A.projMap y) p < ε := by
      have hk1 : A.projMap y = A.projMap^[k + 1] x :=
        (Function.iterate_succ_apply' A.projMap k x).symm
      rw [hk1]; exact Metric.mem_ball.mp (hN (k + 1) (by omega))
    rcases htr with heq | h1 | h2
    · exact hy_proj_ne heq
    · have hmem1 : A.projMap y ∈ A.line (i + 1) := h1 ▸ A.lineProj_mem_line (i + 1) y
      have hle1 : d ≤ dist p (A.projMap y) := lineDist_le_dist_of_mem_line p hmem1
      rw [dist_comm] at hle1; linarith [min_le_left d δ]
    · have hmem2 : A.projMap y ∈ A.line (i + 2) := h2 ▸ A.lineProj_mem_line (i + 2) y
      have hle2 : d ≤ dist p (A.projMap y) := hd_eq.trans_le (lineDist_le_dist_of_mem_line p hmem2)
      rw [dist_comm] at hle2; linarith [min_le_left d δ]
  · rintro ⟨_, N, hN⟩
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk).symm⟩)

/-- No point `x ∈ A.space \ A.preimageClosure` can have `A.projMap^[k] x` converge to any single
point `p : Plane2D` (in particular, never to any bisector point `A.bisectorPoint i`). -/
theorem TriangleArrangement.not_tendsto_iterate_projMap_of_notMem_preimageClosure
    {A : TriangleArrangement} {x : Plane2D} (hx : x ∈ A.space) (hn : x ∉ A.preimageClosure)
    (p : Plane2D) :
    ¬Filter.Tendsto (fun k ↦ A.projMap^[k] x) Filter.atTop (nhds p) := by
  intro ht
  obtain ⟨hp, N, hN⟩ := (A.tendsto_iterate_projMap_iff_eventually_eq hx).mp ht
  exact hn (A.mem_preimageClosure_iff.mpr ⟨hx, N, (hN N le_rfl).symm ▸ hp⟩)

/-- Boundary-restricted counterpart on acute-or-right arrangements: for `x ∈ A.boundary`,
`A.boundaryProjMap^[k] x` converges to `p` iff `p ∈ A.fixedSet` and `A.boundaryProjMap^[k] x = p`
eventually. -/
theorem TriangleArrangement.tendsto_iterate_boundaryProjMap_iff_eventually_eq_of_isAcuteOrRight
    {A : TriangleArrangement} (hA : A.IsAcuteOrRight) {x : Plane2D} (hx : x ∈ A.boundary)
    {p : Plane2D} :
    Filter.Tendsto (fun k ↦ A.boundaryProjMap^[k] x) Filter.atTop (nhds p) ↔
      p ∈ A.fixedSet ∧ ∃ N : ℕ, ∀ k ≥ N, A.boundaryProjMap^[k] x = p := by
  simp only [A.iterate_boundaryProjMap_eq_projMap_of_isAcuteOrRight hA hx]
  exact A.tendsto_iterate_projMap_iff_eventually_eq (A.boundary_subset_space hx)

/-- No periodic point of minimal period at least `2` under any self-map `f : Plane2D → Plane2D`
converges to any limit point in `Plane2D`. -/
theorem not_tendsto_iterate_of_minimalPeriod_ge_two {f : Plane2D → Plane2D} {p : Plane2D}
    (hge : 2 ≤ Function.minimalPeriod f p) (q : Plane2D) :
    ¬Filter.Tendsto (fun k ↦ f^[k] p) Filter.atTop (nhds q) := by
  intro ht
  set m := Function.minimalPeriod f p
  have hm_pos : 0 < m := by omega
  have hper : Function.IsPeriodicPt f m p := Function.isPeriodicPt_minimalPeriod f p
  have hg0 : Filter.Tendsto (fun r : ℕ ↦ r * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right m hab)
      (fun b ↦ ⟨b, by nlinarith⟩)
  have hg1 : Filter.Tendsto (fun r : ℕ ↦ r * m + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by nlinarith)
      (fun b ↦ ⟨b, by nlinarith⟩)
  have heq0 : (fun r : ℕ ↦ f^[r * m] p) = fun _ ↦ p :=
    funext fun r ↦ by rw [mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate hper r
  have heq1 : (fun r : ℕ ↦ f^[r * m + 1] p) = fun _ ↦ f p :=
    funext fun r ↦ by
      rw [Function.iterate_succ_apply', mul_comm, Function.iterate_mul,
        Function.IsFixedPt.iterate hper r]
  have ht0 : Filter.Tendsto (fun r : ℕ ↦ f^[r * m] p) Filter.atTop (nhds q) := ht.comp hg0
  have ht1 : Filter.Tendsto (fun r : ℕ ↦ f^[r * m + 1] p) Filter.atTop (nhds q) := ht.comp hg1
  rw [heq0] at ht0
  rw [heq1] at ht1
  have hpq : p = q := tendsto_nhds_unique tendsto_const_nhds ht0
  have hfpq : f p = q := tendsto_nhds_unique tendsto_const_nhds ht1
  exact TriangleArrangement.not_eventually_fixedPt_of_minimalPeriod_ge_two hge 0
    (by rw [Function.iterate_zero_apply]; exact hfpq.trans hpq.symm)

/-- At `alphaBifurcationOne`, the period-$3$ (`k = 1`) admissibility condition fails because the
leg hit lands directly on the leg bisector point. -/
theorem not_isKBounceAdmissible_alphaBifurcationOne_one :
    ¬IsKBounceAdmissible alphaBifurcationOne 1 := by
  intro hadm
  obtain ⟨_, hlt, _⟩ := (isKBounceAdmissible_succ_iff _ 1 (by omega)).mp hadm
  rw [pow_one, kBounce_one_eq_bisector_at_alphaBifurcationOne.1] at hlt
  exact lt_irrefl _ hlt

/-- Bifurcation counterexample and repaired boundary-preimage statement at `alphaBifurcationOne`:
`alphaBifurcationOne` is the lower endpoint of the period-$3$ parameter interval
`(alphaBifurcationOne, π / 2)`, yet `bifurcationOnePeriodEightPt ∈ boundary \ preimageClosure` has
minimal period `8` under both `projMap` and `boundaryProjMap` and does not converge to any bisector
point `bisectorPoint i`; conversely, at `α₁ = alphaBifurcationOne` the critical base preimage
`basePt (isoscelesLegBisectorCoord α₁ * cos (isoscelesBaseAngle α₁))` maps onto `bisectorPoint 1`
in `2` steps and therefore converges to `bisectorPoint 1`. -/
theorem counterexample_lem10_bifurcation_not_tendsto_bisectorPoint :
    let B := isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
      alphaBifurcationOne_lt_pi
    ¬IsKBounceAdmissible alphaBifurcationOne 1 ∧
      bifurcationOnePeriodEightPt ∈ B.boundary ∧
      bifurcationOnePeriodEightPt ∉ B.preimageClosure ∧
      bifurcationOnePeriodEightPt ∉ B.boundaryPreimageClosure ∧
      Function.minimalPeriod B.projMap bifurcationOnePeriodEightPt = 8 ∧
      Function.minimalPeriod B.boundaryProjMap bifurcationOnePeriodEightPt = 8 ∧
      (∀ i : Fin 3, ¬Filter.Tendsto (fun k ↦ B.projMap^[k] bifurcationOnePeriodEightPt)
        Filter.atTop (nhds (B.bisectorPoint i))) ∧
      (∀ i : Fin 3, ¬Filter.Tendsto (fun k ↦ B.boundaryProjMap^[k] bifurcationOnePeriodEightPt)
        Filter.atTop (nhds (B.bisectorPoint i))) ∧
      Filter.Tendsto
        (fun k ↦ B.projMap^[k]
          (basePt (isoscelesLegBisectorCoord alphaBifurcationOne *
            Real.cos (isoscelesBaseAngle alphaBifurcationOne))))
        Filter.atTop (nhds (B.bisectorPoint 1)) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := minimalPeriod_bifurcationOnePeriodEightPt
  set B := isoscelesArrangement alphaBifurcationOne alphaBifurcationOne_pos
    alphaBifurcationOne_lt_pi
  have hge_p : 2 ≤ Function.minimalPeriod B.projMap bifurcationOnePeriodEightPt := by
    rw [h4]; omega
  have hge_b : 2 ≤ Function.minimalPeriod B.boundaryProjMap bifurcationOnePeriodEightPt := by
    rw [h5]; omega
  have hw_space : basePt (isoscelesLegBisectorCoord alphaBifurcationOne *
      Real.cos (isoscelesBaseAngle alphaBifurcationOne)) ∈ B.space :=
    B.line_subset_space 0 (basePt_mem_line_zero _ _ _ _)
  have hhit := kBounce_one_eq_bisector_at_alphaBifurcationOne.2
  have hev_bis : ∀ k ≥ 2, B.projMap^[k]
      (basePt (isoscelesLegBisectorCoord alphaBifurcationOne *
        Real.cos (isoscelesBaseAngle alphaBifurcationOne))) = B.bisectorPoint 1 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, hhit]
    exact Function.IsFixedPt.iterate (B.projMap_bisectorPoint 1) d
  exact ⟨not_isKBounceAdmissible_alphaBifurcationOne_one, h1, h2, h3, h4, h5,
    fun i ↦ not_tendsto_iterate_of_minimalPeriod_ge_two hge_p (B.bisectorPoint i),
    fun i ↦ not_tendsto_iterate_of_minimalPeriod_ge_two hge_b (B.bisectorPoint i),
    (B.tendsto_iterate_projMap_iff_eventually_eq hw_space).mpr
      ⟨B.mem_fixedSet_iff.mpr (B.isFixedPt_bisectorPoint 1), 2, hev_bis⟩⟩

/-! ### Two reflected orientations of odd-period orbits -/

/-- Any point of `Plane2D` fixed by `reflectX` lies on the vertical axis `x = 0`, whose
intersection with `B.space` is contained in `{B.vertex 0, B.bisectorPoint 0}`; in particular
neither `B.vertex 0` nor `B.bisectorPoint 0` has odd minimal period $\ge 3$ under `projMap`. -/
private theorem reflectX_ne_of_odd_minimalPeriod_ge_three {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    {p : Plane2D} (hp : p ∈ (isoscelesArrangement α hα0 hαpi).space)
    (hodd : Odd (Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap p))
    (h3 : 3 ≤ Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap p) :
    ∀ n : ℕ, reflectX p ≠ (isoscelesArrangement α hα0 hαpi).projMap^[n] p := by
  set B := isoscelesArrangement α hα0 hαpi
  set m := Function.minimalPeriod B.projMap p
  intro n heq
  have hsem := isoscelesArrangement_iterate_projMap_reflectX α hα0 hαpi n p
  have h2n : B.projMap^[2 * n] p = p := by
    rw [show 2 * n = n + n by omega, Function.iterate_add_apply, ← heq, hsem, ← heq,
      reflectX_reflectX]
  have hper_2n : Function.IsPeriodicPt B.projMap (2 * n) p := h2n
  have hm_dvd : m ∣ 2 * n := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper_2n
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
  have hm_dvd_n : m ∣ n := hcop.symm.dvd_of_dvd_mul_left hm_dvd
  have hn_fix : B.projMap^[n] p = p :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hm_dvd_n
  have hfixX : reflectX p = p := by rw [heq, hn_fix]
  have hp0 : p 0 = 0 := by
    have h0 := congrArg (· 0) hfixX
    rw [reflectX_apply_zero] at h0; linarith
  have hp_cases : p = B.vertex 0 ∨ p = B.bisectorPoint 0 := by
    rcases B.mem_space_iff.mp hp with ⟨i, hi⟩
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · rcases B.exists_lineAt_of_mem_line hi with ⟨t, rfl⟩
      have hbis : B.lineAt 0 t = basePt ((2 * t - 1) * Real.sin (α / 2)) := by
        rw [basePt_eq_lineAt α hα0 hαpi]
        congr 1
        have hs : Real.sin (α / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
        field_simp [hs]; ring
      rw [hbis, basePt_def, pt2_apply_zero] at hp0
      have hs : Real.sin (α / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      have ht : t = 1 / 2 := by
        rcases mul_eq_zero.mp hp0 with h2t | hs0
        · linarith
        · exact (hs hs0).elim
      right
      rw [hbis, ht]
      norm_num
      exact (isoscelesArrangement_bisectorPoint_zero α hα0 hαpi).symm
    · rcases B.exists_lineAt_of_mem_line hi with ⟨t, rfl⟩
      have heq_r : B.lineAt 1 t = rightLegPt α hα0 hαpi (1 - t) := by
        rw [rightLegPt_def, sub_sub_cancel]
      rw [heq_r, rightLegPt_eq_pt2, pt2_apply_zero] at hp0
      have hs : Real.sin (α / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      have h1t : 1 - t = 0 := (mul_eq_zero.mp hp0).resolve_right hs
      left
      rw [heq_r, h1t, rightLegPt_eq_pt2, zero_mul, sub_zero, one_mul,
        isoscelesArrangement_vertex_zero]
    · rcases B.exists_lineAt_of_mem_line hi with ⟨t, rfl⟩
      rw [← leftLegPt_def, leftLegPt_eq_pt2, pt2_apply_zero] at hp0
      have hs : Real.sin (α / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      have ht : t = 0 := by
        rcases mul_eq_zero.mp hp0 with ht0 | hs0
        · linarith
        · exact (hs hs0).elim
      left
      rw [← leftLegPt_def, ht, leftLegPt_eq_pt2, neg_zero, zero_mul, sub_zero, one_mul,
        isoscelesArrangement_vertex_zero]
  rcases hp_cases with rfl | rfl
  · have hv0 : B.projMap (B.vertex 0) = B.bisectorPoint 0 := by
      rw [B.projMap_vertex 0, isoscelesArrangement_vertex_zero,
        isoscelesArrangement_bisectorPoint_zero, B.lineProj_eq_iff]
      refine ⟨basePt_mem_line_zero α hα0 hαpi 0, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
      intro z hz
      rw [B.direction_line_eq_span 0, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨r, rfl⟩
      change ⟪pt2 0 (Real.cos (α / 2)) -ᵥ basePt 0, r • (B.vertex 2 -ᵥ B.vertex 1)⟫ = 0
      rw [real_inner_smul_right, basePt_def, isoscelesArrangement_vertex_one,
        isoscelesArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]; ring
    have hge2 : 2 ≤ m := by omega
    exact TriangleArrangement.not_eventually_fixedPt_of_minimalPeriod_ge_two hge2 1
      (by rw [Function.iterate_one, hv0, B.projMap_bisectorPoint])
  · have hge2 : 2 ≤ m := by omega
    exact TriangleArrangement.not_eventually_fixedPt_of_minimalPeriod_ge_two hge2 0
      (by rw [Function.iterate_zero_apply, B.projMap_bisectorPoint])

/-- Twin orientations of odd-period orbits under `projMap` on isosceles triangles: for every
`α ∈ (0, π)` and every periodic point `p ∈ B.space` with odd minimal period `n ≥ 3`, its
horizontal reflection `q := reflectX p` also lies in `B.space`, has the exact same minimal
period `n`, and has a disjoint forward orbit (`Disjoint (B.orbit p) (B.orbit q)`, hence
`B.orbit p ≠ B.orbit q`). -/
theorem exists_two_orientations_odd_period_isosceles {α : ℝ} (hα0 : 0 < α) (hαpi : α < π)
    {p : Plane2D} (hp : p ∈ (isoscelesArrangement α hα0 hαpi).space)
    (hodd : Odd (Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap p))
    (h3 : 3 ≤ Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap p) :
    let q := reflectX p
    q ∈ (isoscelesArrangement α hα0 hαpi).space ∧
      Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap q =
        Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).projMap p ∧
      Disjoint ((isoscelesArrangement α hα0 hαpi).orbit p)
        ((isoscelesArrangement α hα0 hαpi).orbit q) ∧
      (isoscelesArrangement α hα0 hαpi).orbit p ≠
        (isoscelesArrangement α hα0 hαpi).orbit q := by
  set B := isoscelesArrangement α hα0 hαpi
  set q := reflectX p
  have hq : q ∈ B.space := reflectX_mem_isoscelesArrangement_space_iff.mpr hp
  have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt B.projMap k q ↔
      Function.IsPeriodicPt B.projMap k p := fun k ↦ by
    change B.projMap^[k] (reflectX p) = reflectX p ↔ B.projMap^[k] p = p
    rw [isoscelesArrangement_iterate_projMap_reflectX, reflectX_eq_reflectX_iff]
  have hmp_eq : Function.minimalPeriod B.projMap q = Function.minimalPeriod B.projMap p := by
    have hpos_p : 0 < Function.minimalPeriod B.projMap p := by omega
    have hspec_p : Function.IsPeriodicPt B.projMap (Function.minimalPeriod B.projMap p) q :=
      (hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod B.projMap p)
    have hpos_q : 0 < Function.minimalPeriod B.projMap q :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨_, hpos_p, hspec_p⟩
    have hspec_q : Function.IsPeriodicPt B.projMap (Function.minimalPeriod B.projMap q) p :=
      (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod B.projMap q)
    exact le_antisymm (hspec_p.minimalPeriod_le hpos_p) (hspec_q.minimalPeriod_le hpos_q)
  have hdisj : Disjoint (B.orbit p) (B.orbit q) := by
    rw [Set.disjoint_left]
    intro x hxp hxq
    rw [B.mem_orbit_iff] at hxp hxq
    rcases hxp with ⟨a, rfl⟩
    rcases hxq with ⟨b, hb⟩
    have hsem_b := isoscelesArrangement_iterate_projMap_reflectX α hα0 hαpi b p
    change B.projMap^[b] (reflectX p) = B.projMap^[a] p at hb
    rw [hsem_b] at hb
    set m := Function.minimalPeriod B.projMap p
    have hm_pos : 0 < m := by omega
    have hper_m : Function.IsPeriodicPt B.projMap m p :=
      Function.isPeriodicPt_minimalPeriod B.projMap p
    obtain ⟨k, hk⟩ := exists_gt b
    have hkm : b ≤ k * m := by nlinarith
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkm
    have hiter_km : B.projMap^[k * m] p = p := by
      rw [mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate hper_m k
    have hstep_r : B.projMap^[r + a] p = reflectX (B.projMap^[r + b] p) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← hb,
        isoscelesArrangement_iterate_projMap_reflectX]
    rw [add_comm r b, ← hr, hiter_km] at hstep_r
    exact reflectX_ne_of_odd_minimalPeriod_ge_three hα0 hαpi hp hodd h3 (r + a) hstep_r.symm
  have hne : B.orbit p ≠ B.orbit q := by
    intro heq
    have hmem : p ∈ B.orbit p := B.mem_orbit_iff.mpr ⟨0, rfl⟩
    have hmem' : p ∈ B.orbit q := heq ▸ hmem
    exact hdisj.le_bot ⟨hmem, hmem'⟩
  exact ⟨hq, hmp_eq, hdisj, hne⟩

/-- Analogous reflected twin-orientation theorem for the boundary-restricted map `boundaryProjMap`
on `isoscelesArrangement α`: any point `p ∈ B.boundary` of odd minimal period `≥ 3` has a disjoint
reflected twin orbit of the same period. -/
theorem exists_two_orientations_odd_period_boundaryProjMap_isosceles {α : ℝ} (hα0 : 0 < α)
    (hαpi : α < π) {p : Plane2D} (hp : p ∈ (isoscelesArrangement α hα0 hαpi).boundary)
    (hodd : Odd (Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).boundaryProjMap p))
    (h3 : 3 ≤ Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).boundaryProjMap p) :
    let q := reflectX p
    q ∈ (isoscelesArrangement α hα0 hαpi).boundary ∧
      Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).boundaryProjMap q =
        Function.minimalPeriod (isoscelesArrangement α hα0 hαpi).boundaryProjMap p ∧
      Disjoint ((isoscelesArrangement α hα0 hαpi).boundaryOrbit p)
        ((isoscelesArrangement α hα0 hαpi).boundaryOrbit q) ∧
      (isoscelesArrangement α hα0 hαpi).boundaryOrbit p ≠
        (isoscelesArrangement α hα0 hαpi).boundaryOrbit q := by
  set B := isoscelesArrangement α hα0 hαpi
  set q := reflectX p
  have hq : q ∈ B.boundary := reflectX_mem_isoscelesArrangement_boundary_iff.mpr hp
  have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt B.boundaryProjMap k q ↔
      Function.IsPeriodicPt B.boundaryProjMap k p := fun k ↦ by
    change B.boundaryProjMap^[k] (reflectX p) = reflectX p ↔ B.boundaryProjMap^[k] p = p
    rw [isoscelesArrangement_iterate_boundaryProjMap_reflectX, reflectX_eq_reflectX_iff]
  have hmp_eq : Function.minimalPeriod B.boundaryProjMap q =
      Function.minimalPeriod B.boundaryProjMap p := by
    have hpos_p : 0 < Function.minimalPeriod B.boundaryProjMap p := by omega
    have hspec_p : Function.IsPeriodicPt B.boundaryProjMap
        (Function.minimalPeriod B.boundaryProjMap p) q :=
      (hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod B.boundaryProjMap p)
    have hpos_q : 0 < Function.minimalPeriod B.boundaryProjMap q :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨_, hpos_p, hspec_p⟩
    have hspec_q : Function.IsPeriodicPt B.boundaryProjMap
        (Function.minimalPeriod B.boundaryProjMap q) p :=
      (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod B.boundaryProjMap q)
    exact le_antisymm (hspec_p.minimalPeriod_le hpos_p) (hspec_q.minimalPeriod_le hpos_q)
  have hdisj : Disjoint (B.boundaryOrbit p) (B.boundaryOrbit q) := by
    rw [Set.disjoint_left]
    intro x hxp hxq
    rw [B.mem_boundaryOrbit_iff] at hxp hxq
    rcases hxp with ⟨a, rfl⟩
    rcases hxq with ⟨b, hb⟩
    have hsem_b := isoscelesArrangement_iterate_boundaryProjMap_reflectX α hα0 hαpi b p
    change B.boundaryProjMap^[b] (reflectX p) = B.boundaryProjMap^[a] p at hb
    rw [hsem_b] at hb
    set m := Function.minimalPeriod B.boundaryProjMap p
    have hm_pos : 0 < m := by omega
    have hper_m : Function.IsPeriodicPt B.boundaryProjMap m p :=
      Function.isPeriodicPt_minimalPeriod B.boundaryProjMap p
    obtain ⟨k, hk⟩ := exists_gt b
    have hkm : b ≤ k * m := by nlinarith
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkm
    have hiter_km : B.boundaryProjMap^[k * m] p = p := by
      rw [mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate hper_m k
    have hstep_r : B.boundaryProjMap^[r + a] p = reflectX (B.boundaryProjMap^[r + b] p) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← hb,
        isoscelesArrangement_iterate_boundaryProjMap_reflectX]
    rw [add_comm r b, ← hr, hiter_km] at hstep_r
    have h2n : B.boundaryProjMap^[2 * (r + a)] p = p := by
      rw [show 2 * (r + a) = (r + a) + (r + a) by omega, Function.iterate_add_apply, hstep_r]
      have hsr := isoscelesArrangement_iterate_boundaryProjMap_reflectX α hα0 hαpi (r + a) p
      change B.boundaryProjMap^[r + a] (reflectX p) =
        reflectX (B.boundaryProjMap^[r + a] p) at hsr
      rw [hsr, hstep_r, reflectX_reflectX]
    have hm_dvd : m ∣ 2 * (r + a) :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
        (h2n : Function.IsPeriodicPt B.boundaryProjMap _ p)
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
    have hm_dvd_ra : m ∣ r + a := hcop.symm.dvd_of_dvd_mul_left hm_dvd
    have hra_fix : B.boundaryProjMap^[r + a] p = p :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hm_dvd_ra
    have hfixX : reflectX p = p := by rw [← hstep_r, hra_fix]
    have hp0 : p 0 = 0 := by
      have h0 := congrArg (· 0) hfixX
      rw [reflectX_apply_zero] at h0; linarith
    have hp_cases : p = B.vertex 0 ∨ p = B.bisectorPoint 0 := by
      rcases B.mem_boundary_iff.mp hp with ⟨i, hi⟩
      have hl : p ∈ B.line i := B.edge_subset_line i hi
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · rcases B.exists_lineAt_of_mem_line hl with ⟨t, rfl⟩
        have hbis : B.lineAt 0 t = basePt ((2 * t - 1) * Real.sin (α / 2)) := by
          rw [basePt_eq_lineAt α hα0 hαpi]
          congr 1
          have hs : Real.sin (α / 2) ≠ 0 :=
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
          field_simp [hs]; ring
        rw [hbis, basePt_def, pt2_apply_zero] at hp0
        have hs : Real.sin (α / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
        have ht : t = 1 / 2 := by
          rcases mul_eq_zero.mp hp0 with h2t | hs0
          · linarith
          · exact (hs hs0).elim
        right
        rw [hbis, ht]
        norm_num
        exact (isoscelesArrangement_bisectorPoint_zero α hα0 hαpi).symm
      · rcases B.exists_lineAt_of_mem_line hl with ⟨t, rfl⟩
        have heq_r : B.lineAt 1 t = rightLegPt α hα0 hαpi (1 - t) := by
          rw [rightLegPt_def, sub_sub_cancel]
        rw [heq_r, rightLegPt_eq_pt2, pt2_apply_zero] at hp0
        have hs : Real.sin (α / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
        have h1t : 1 - t = 0 := (mul_eq_zero.mp hp0).resolve_right hs
        left
        rw [heq_r, h1t, rightLegPt_eq_pt2, zero_mul, sub_zero, one_mul,
          isoscelesArrangement_vertex_zero]
      · rcases B.exists_lineAt_of_mem_line hl with ⟨t, rfl⟩
        rw [← leftLegPt_def, leftLegPt_eq_pt2, pt2_apply_zero] at hp0
        have hs : Real.sin (α / 2) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
        have ht : t = 0 := by
          rcases mul_eq_zero.mp hp0 with ht0 | hs0
          · linarith
          · exact (hs hs0).elim
        left
        rw [← leftLegPt_def, ht, leftLegPt_eq_pt2, neg_zero, zero_mul, sub_zero, one_mul,
          isoscelesArrangement_vertex_zero]
    have hbis_fix : B.boundaryProjMap (B.bisectorPoint 0) = B.bisectorPoint 0 := by
      have hbis_eq : B.bisectorPoint 0 = basePt 0 :=
        isoscelesArrangement_bisectorPoint_zero α hα0 hαpi
      have h0_mem : basePt 0 ∈ B.line 0 := basePt_mem_line_zero α hα0 hαpi 0
      have hd12 : B.edgeProjDist 1 (basePt 0) = B.edgeProjDist 2 (basePt 0) := by
        have hr := isoscelesArrangement_edgeProjDist_reflectX α hα0 hαpi 1 (basePt 0)
        simpa [reflectX_basePt, show -(1 : Fin 3) = 2 by decide] using hr
      rw [hbis_eq, B.boundaryProjMap_def]
      have hd0 : B.edgeProjDist 0 (basePt 0) = 0 := B.edgeProjDist_of_mem_line h0_mem
      have hnn1 : 0 ≤ B.edgeProjDist 1 (basePt 0) := B.edgeProjDist_nonneg 1 (basePt 0)
      have hnn2 : 0 ≤ B.edgeProjDist 2 (basePt 0) := B.edgeProjDist_nonneg 2 (basePt 0)
      split_ifs with c0 c1 c2
      · linarith
      · linarith
      · linarith
      · rfl
    have hv0_img : B.boundaryProjMap (B.vertex 0) = B.bisectorPoint 0 := by
      have hmem_e : B.lineProj 0 (B.vertex 0) ∈ B.edge 0 := by
        have hproj : B.lineProj 0 (B.vertex 0) = B.bisectorPoint 0 := by
          rw [isoscelesArrangement_vertex_zero, isoscelesArrangement_bisectorPoint_zero,
            B.lineProj_eq_iff]
          refine ⟨basePt_mem_line_zero α hα0 hαpi 0, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
          intro z hz
          rw [B.direction_line_eq_span 0, Submodule.mem_span_singleton] at hz
          rcases hz with ⟨r, rfl⟩
          change ⟪pt2 0 (Real.cos (α / 2)) -ᵥ basePt 0, r • (B.vertex 2 -ᵥ B.vertex 1)⟫ = 0
          rw [real_inner_smul_right, basePt_def, isoscelesArrangement_vertex_one,
            isoscelesArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]; ring
        rw [hproj]
        exact B.bisectorPoint_mem_edge 0
      have hst : ∀ r : Fin 3, r ≠ 0 → B.lineDist r (B.vertex 0) < B.lineDist 0 (B.vertex 0) := by
        intro r hr
        rw [B.lineDist_eq_zero_iff.mpr (B.vertex_mem_line.mpr hr), B.lineDist_pos_iff]
        intro h0mem; exact (B.vertex_mem_line.mp h0mem) rfl
      rw [B.boundaryProjMap_eq_lineProj_of_lineDist_strictMax hst hmem_e,
        isoscelesArrangement_vertex_zero, isoscelesArrangement_bisectorPoint_zero,
        B.lineProj_eq_iff]
      refine ⟨basePt_mem_line_zero α hα0 hαpi 0, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
      intro z hz
      rw [B.direction_line_eq_span 0, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨r, rfl⟩
      change ⟪pt2 0 (Real.cos (α / 2)) -ᵥ basePt 0, r • (B.vertex 2 -ᵥ B.vertex 1)⟫ = 0
      rw [real_inner_smul_right, basePt_def, isoscelesArrangement_vertex_one,
        isoscelesArrangement_vertex_two, pt2_vsub, pt2_vsub, inner_pt2]; ring
    have hge2 : 2 ≤ m := by omega
    rcases hp_cases with rfl | rfl
    · exact TriangleArrangement.not_eventually_fixedPt_of_minimalPeriod_ge_two hge2 1
        (by rw [Function.iterate_one, hv0_img, hbis_fix])
    · exact TriangleArrangement.not_eventually_fixedPt_of_minimalPeriod_ge_two hge2 0
        (by rw [Function.iterate_zero_apply, hbis_fix])
  have hne : B.boundaryOrbit p ≠ B.boundaryOrbit q := by
    intro heq
    have hmem : p ∈ B.boundaryOrbit p := B.mem_boundaryOrbit_iff.mpr ⟨0, rfl⟩
    have hmem' : p ∈ B.boundaryOrbit q := heq ▸ hmem
    exact hdisj.le_bot ⟨hmem, hmem'⟩
  exact ⟨hq, hmp_eq, hdisj, hne⟩

end Papers.arxiv_2408_16019

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zih-Syuan Huang, Ching-pei Lee,
   "Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for
   Training Structured Neural Network", arXiv:2403.14398 (v1), https://arxiv.org/abs/2403.14398.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Papers.arxiv_2403_14398.Defs

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Rate of Inexact ProxGen (`arXiv:2403.14398v1`)

This module formalizes the nonconvex convergence analysis for the inexact ProxGen framework of
Huang and Lee (`arXiv:2403.14398v1`, Appendix D.2), establishing the `O(1 / T + ∑ (1 / b_t) / T)`
expected squared subdifferential stationarity rate with explicit constants depending on the
cumulative squared subproblem error energy `errorEnergy εSeq`.

All declarations reside in `namespace Papers.arxiv_2403_14398` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Momentum bound**: `norm_proxGenMomentum_le`, `ae_forall_norm_proxGenMomentum_le`.
* **Inexact subproblem optimality and distance bound**: `proxGenSmoothPart_hasLipschitzGrad`,
  `ne_top_of_proxGenSubproblemObj_le`,
  `exists_mem_innerLimitingSubdiff_of_satisfiesInexactSubproblem`,
  `sq_infDist_innerLimitingSubdiff_le_of_inexact`.
* **Core descent and telescoping step-sum bound**: `proxGen_core_descent`,
  `proxGen_step_sq_le_of_inexact`, `ae_sum_norm_step_sq_le`.
* **Single-step bound, constants, and measurability**: `proxGen_T1_bound`,
  `proxGen_single_step_bound`, `proxGenConstQ1`, `proxGenConstQ2`, `proxGenConstQ3`,
  `isOuterSemicontinuousOn_innerLimitingSubdiff_coe_of_continuous`,
  `isOuterSemicontinuousOn_innerLimitingSubdiff_compositeObjective`,
  `measurable_infDist_zero_of_isOuterSemicontinuousOn`,
  `lowerSemicontinuous_infDist_zero_of_isOuterSemicontinuousOn`,
  `integrable_sq_infDist_of_aestronglyMeasurable`,
  `integrable_sq_infDist_of_isOuterSemicontinuousOn`.
* **Main convergence theorem**: `proxGen_convergence_rate_lintegral`,
  `proxGen_convergence_rate`, `proxGen_convergence_rate_of_isOuterSemicontinuousOn`,
  `proxGen_convergence_rate_uniform_index`.
* **Case-1 source erratum counterexample and joint witness**:
  `proxGen_young_threeHalves_boundary_counterexample`, `proxGen_joint_witness`.

## Source correspondence

* `\label{eq:m}` (`ramda.tex`:1584–1588): `norm_proxGenMomentum_le`,
  `ae_forall_norm_proxGenMomentum_le`.
* `\label{eq:opt}` (`ramda.tex`:1589–1600):
  `exists_mem_innerLimitingSubdiff_of_satisfiesInexactSubproblem`.
* `\label{eq:goal}` (`ramda.tex`:1601–1619): `sq_infDist_innerLimitingSubdiff_le_of_inexact`.
* `\label{eq:reg}` (`ramda.tex`:1626–1630), `\label{eq:Lip}` (`ramda.tex`:1634–1636),
  `\label{eqn:core}` (`ramda.tex`:1640–1645): `proxGen_core_descent`.
* `\label{eqn:distance_bound}` (`ramda.tex`:1650–1677): `proxGen_step_sq_le_of_inexact`,
  `ae_sum_norm_step_sq_le`.
* `\label{eq:T1}` (`ramda.tex`:1686–1704): `proxGen_T1_bound`.
* `\label{eq:single}` (`ramda.tex`:1708–1714): `proxGen_single_step_bound`.
* `\label{thm:proxgen}` (`ramda.tex`:777–784, 1571–1736): `proxGenConstQ1`, `proxGenConstQ2`,
  `proxGenConstQ3`, `proxGen_convergence_rate_lintegral`, `proxGen_convergence_rate`,
  `proxGen_convergence_rate_of_isOuterSemicontinuousOn`,
  `proxGen_convergence_rate_uniform_index`.
* Appendix D.2 erratum (`ramda.tex`:1655–1667):
  `proxGen_young_threeHalves_boundary_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`. In `ramda.tex`:1655–1667, applying Young's inequality with
parameter `L / 2` to `⟪ρ_t g_t, W^t - W^{t-1}⟫` yields coefficient `δ / (2 η_t) - (3 / 2) L`, and
lines 1662–1665 invoke an unstated non-increasing assumption on `{η_t}` to divide by
`δ / (2 η_0) - (3 / 2) L`, which vanishes at the `(C-5)` boundary `η_0 = δ / (3 L)` (refuted in
`proxGen_young_threeHalves_boundary_counterexample`). Bounding `⟪ρ_t g_t, W^t - W^{t-1}⟫ ≤ ρ_t D G`
directly yields coefficient `δ / (2 η_t) - L ≥ L / 2 > 0` for every `(C-5)` schedule without
requiring monotonicity.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix NNReal Pointwise
  ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2403_14398

/-! ### Algebraic helpers and momentum norm bound -/

section HelpersAndMomentum

private lemma sq_sum_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma rho_mem_Icc_of_cond {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {ρ₀ μRate D GMax : ℝ} {ρ : ℕ → ℝ} {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W) (t : ℕ) :
    ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hC3.rho_eq t]
  have hpow0 : 0 ≤ μRate ^ t := pow_nonneg hC3.mu_nonneg t
  have hpow1 : μRate ^ t ≤ 1 := pow_le_one₀ hC3.mu_nonneg hC3.mu_lt_one.le
  exact ⟨mul_nonneg hC3.rho0_nonneg hpow0,
    (mul_le_of_le_one_right hC3.rho0_nonneg hpow1).trans hC3.rho0_lt_one.le⟩

/-- Inductive bound on the Euclidean norm of the exponential moving-average momentum sequence
`proxGenMomentum ρ G k` when `ρ t ∈ [0, 1]` and `‖G t‖ ≤ GMax` for all `t`. -/
theorem norm_proxGenMomentum_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℕ → ℝ} {G : ℕ → E} {GMax : ℝ} (hGMax : 0 ≤ GMax)
    (hρ : ∀ t, ρ t ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ t, ‖G t‖ ≤ GMax) :
    ∀ k, ‖proxGenMomentum ρ G k‖ ≤ GMax
  | 0 => by simpa [proxGenMomentum_zero] using hGMax
  | k + 1 => by
      have ih := norm_proxGenMomentum_le hGMax hρ hG k
      obtain ⟨hρ0, hρ1⟩ := hρ k
      rw [proxGenMomentum_succ]
      calc ‖ρ k • proxGenMomentum ρ G k + (1 - ρ k) • G k‖
          ≤ ‖ρ k • proxGenMomentum ρ G k‖ + ‖(1 - ρ k) • G k‖ := norm_add_le _ _
        _ = ρ k * ‖proxGenMomentum ρ G k‖ + (1 - ρ k) * ‖G k‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0,
              Real.norm_of_nonneg (sub_nonneg.2 hρ1)]
        _ ≤ ρ k * GMax + (1 - ρ k) * GMax :=
            add_le_add (mul_le_mul_of_nonneg_left ih hρ0)
              (mul_le_mul_of_nonneg_left (hG k) (sub_nonneg.2 hρ1))
        _ = GMax := by ring

/-- Almost-everywhere uniform norm bound `‖proxGenMomentum ρ (G · s) k‖ ≤ GMax` for all `k` under
the bounded stochastic gradient condition. -/
theorem ae_forall_norm_proxGenMomentum_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {ρ₀ μRate D GMax : ℝ} {ρ : ℕ → ℝ} {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W) :
    ∀ᵐ s ∂μ, ∀ k, ‖proxGenMomentum ρ (fun j ↦ G j s) k‖ ≤ GMax := by
  filter_upwards [ae_all_iff.2 hC3.grad_le] with s hs k
  exact norm_proxGenMomentum_le hC3.G_pos.le (rho_mem_Icc_of_cond hC3) hs k

end HelpersAndMomentum

/-! ### Inexact subproblem first-order inclusion and squared distance bound -/

section SubproblemOptimality

variable {ι : Type*} [Fintype ι]

/-- The quadratic smooth part `proxGenSmoothPart wPrev mNext η p` has `‖diagLin (η⁻¹ • p)‖`-
Lipschitz Fréchet gradient `proxGenSmoothGrad wPrev mNext η p`. -/
theorem proxGenSmoothPart_hasLipschitzGrad (wPrev mNext : EuclideanSpace ℝ ι)
    (η : ℝ) (p : ι → ℝ) :
    TauCeti.HasLipschitzGrad ‖diagLin (η⁻¹ • p)‖ (proxGenSmoothPart wPrev mNext η p)
      (proxGenSmoothGrad wPrev mNext η p) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨norm_nonneg _, fun w ↦ ?_, fun x y ↦ ?_⟩
  · rw [proxGenSmoothPart_eq_pgSmoothPart, pgSmoothPart_def, ramdaSmoothPart_def]
    simpa [proxGenSmoothGrad_apply] using hasFDerivAt_quad_diagLin (η⁻¹ • p) wPrev mNext w
  · have hdiff : proxGenSmoothGrad wPrev mNext η p x - proxGenSmoothGrad wPrev mNext η p y =
        diagLin (η⁻¹ • p) (x - y) := by
      simp only [proxGenSmoothGrad_apply, map_sub]; abel
    rw [hdiff]
    exact (diagLin (η⁻¹ • p)).le_opNorm (x - y)

/-- Objective non-increase for `proxGenSubproblemObj` preserves finiteness (`ψ ≠ ⊤`). -/
theorem ne_top_of_proxGenSubproblemObj_le {ψ : EuclideanSpace ℝ ι → EReal}
    {wPrev wNext mNext : EuclideanSpace ℝ ι} {η : ℝ} {p : ι → ℝ}
    (hdec : proxGenSubproblemObj ψ wPrev mNext η p wNext ≤
      proxGenSubproblemObj ψ wPrev mNext η p wPrev)
    (hwPrev : ψ wPrev ≠ ⊤) : ψ wNext ≠ ⊤ := by
  intro htop
  have hq : proxGenSubproblemObj ψ wPrev mNext η p wNext = ⊤ := by
    rw [proxGenSubproblemObj_def, TauCeti.erealCompositeObj_eq_top_iff]; exact htop
  rw [hq, top_le_iff, proxGenSubproblemObj_def, TauCeti.erealCompositeObj_eq_top_iff] at hdec
  exact hwPrev hdec

/-- First-order limiting subdifferential inclusion at an inexact ProxGen subproblem solution:
there exists `z` with `‖z‖ ≤ εTol` such that
`gradF wNext - z - mNext - diagLin (η⁻¹ • p) (wNext - wPrev) ∈ ∂(f + ψ)(wNext)`. -/
theorem exists_mem_innerLimitingSubdiff_of_satisfiesInexactSubproblem {L : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {wPrev wNext mNext : EuclideanSpace ℝ ι}
    {η εTol : ℝ} {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hinex : SatisfiesInexactSubproblem (proxGenSubproblemObj ψ wPrev mNext η p)
      wPrev wNext εTol) :
    ∃ z : EuclideanSpace ℝ ι, ‖z‖ ≤ εTol ∧
      gradF wNext - z - mNext - diagLin (η⁻¹ • p) (wNext - wPrev) ∈
        VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) wNext := by
  obtain ⟨⟨s, hs_mem, hs_norm⟩, _⟩ := satisfiesInexactSubproblem_iff.1 hinex
  refine ⟨-s, by simpa [norm_neg] using hs_norm, ?_⟩
  rw [compositeObjective_def,
    VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad hf]
  rw [proxGenSubproblemObj_def] at hs_mem
  have hs_shift :=
    (VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad
      (proxGenSmoothPart_hasLipschitzGrad wPrev mNext η p)).1 hs_mem
  have heq : gradF wNext - -s - mNext - diagLin (η⁻¹ • p) (wNext - wPrev) - gradF wNext =
      s - proxGenSmoothGrad wPrev mNext η p wNext := by
    rw [proxGenSmoothGrad_apply]; abel
  rwa [heq]

/-- Four-term squared distance bound for the composite limiting subdifferential at an inexact
ProxGen subproblem iterate. -/
theorem sq_infDist_innerLimitingSubdiff_le_of_inexact {L γ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {wPrev wNext mNext : EuclideanSpace ℝ ι}
    {η εTol : ℝ} {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hinex : SatisfiesInexactSubproblem (proxGenSubproblemObj ψ wPrev mNext η p)
      wPrev wNext εTol)
    (hγ : 0 < γ) (hp : ∀ i, |η⁻¹ * p i| ≤ 1 / γ) :
    Metric.infDist (0 : EuclideanSpace ℝ ι)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) wNext) ^ 2 ≤
      4 * ‖mNext - gradF wNext + (wNext - wPrev)‖ ^ 2 +
        4 * (1 / γ ^ 2 + 1) * ‖wNext - wPrev‖ ^ 2 + 4 * εTol ^ 2 := by
  obtain ⟨z, hz_norm, hu_mem⟩ :=
    exists_mem_innerLimitingSubdiff_of_satisfiesInexactSubproblem hf hinex
  set uVec := gradF wNext - z - mNext - diagLin (η⁻¹ • p) (wNext - wPrev)
  have hdist : Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) wNext) ≤ ‖uVec‖ := by
    calc Metric.infDist (0 : EuclideanSpace ℝ ι) _
        ≤ dist (0 : EuclideanSpace ℝ ι) uVec := Metric.infDist_le_dist_of_mem hu_mem
      _ = ‖uVec‖ := by simp [dist_zero_left]
  have hdist_sq : Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) wNext) ^ 2 ≤
      ‖uVec‖ ^ 2 := pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
  have hdecomp : -uVec =
      (mNext - gradF wNext + (wNext - wPrev)) + -(wNext - wPrev) +
        diagLin (η⁻¹ • p) (wNext - wPrev) + z := by simp only [uVec]; abel
  have hnorm_u : ‖uVec‖ ≤ ‖mNext - gradF wNext + (wNext - wPrev)‖ + ‖wNext - wPrev‖ +
      ‖diagLin (η⁻¹ • p) (wNext - wPrev)‖ + ‖z‖ := by
    calc ‖uVec‖ = ‖-uVec‖ := (norm_neg uVec).symm
      _ ≤ ‖(mNext - gradF wNext + (wNext - wPrev)) + -(wNext - wPrev) +
            diagLin (η⁻¹ • p) (wNext - wPrev)‖ + ‖z‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ ‖(mNext - gradF wNext + (wNext - wPrev)) + -(wNext - wPrev)‖ +
            ‖diagLin (η⁻¹ • p) (wNext - wPrev)‖ + ‖z‖ := by
          linarith [norm_add_le ((mNext - gradF wNext + (wNext - wPrev)) + -(wNext - wPrev))
            (diagLin (η⁻¹ • p) (wNext - wPrev))]
      _ ≤ _ := by
          linarith [norm_add_le (mNext - gradF wNext + (wNext - wPrev)) (-(wNext - wPrev)),
            norm_neg (wNext - wPrev)]
  have hsq_u : ‖uVec‖ ^ 2 ≤
      4 * (‖mNext - gradF wNext + (wNext - wPrev)‖ ^ 2 + ‖wNext - wPrev‖ ^ 2 +
        ‖diagLin (η⁻¹ • p) (wNext - wPrev)‖ ^ 2 + ‖z‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2).trans (sq_sum_four_le _ _ _ _)
  have hdiag : ‖diagLin (η⁻¹ • p) (wNext - wPrev)‖ ^ 2 ≤ (1 / γ ^ 2) * ‖wNext - wPrev‖ ^ 2 := by
    have hdiag1 := norm_diagLin_apply_le (show 0 ≤ 1 / γ by positivity) hp (wNext - wPrev)
    calc ‖diagLin (η⁻¹ • p) (wNext - wPrev)‖ ^ 2
        ≤ ((1 / γ) * ‖wNext - wPrev‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiag1 2
      _ = (1 / γ ^ 2) * ‖wNext - wPrev‖ ^ 2 := by ring
  have hz_sq : ‖z‖ ^ 2 ≤ εTol ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
  nlinarith

end SubproblemOptimality

/-! ### Core descent inequality and telescoping step-sum bound -/

section CoreDescentAndSteps

variable {ι : Type*} [Fintype ι]

/-- Core descent inequality relating the momentum inner product, preconditioned quadratic step
energy, and composite objective drop across one inexact ProxGen step. -/
theorem proxGen_core_descent {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {wPrev wNext mNext : EuclideanSpace ℝ ι} {η : ℝ} {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hbot : ∀ x, ψ x ≠ ⊥) (hwPrev : ψ wPrev ≠ ⊤)
    (hdec : proxGenSubproblemObj ψ wPrev mNext η p wNext ≤
      proxGenSubproblemObj ψ wPrev mNext η p wPrev) :
    ⟪mNext - gradF wPrev, wNext - wPrev⟫ +
        (1 / (2 * η)) * ⟪wNext - wPrev, diagLin p (wNext - wPrev)⟫ -
        (L / 2) * ‖wNext - wPrev‖ ^ 2 ≤
      realCompositeObjective f ψ wPrev - realCompositeObjective f ψ wNext := by
  have hwNext : ψ wNext ≠ ⊤ := ne_top_of_proxGenSubproblemObj_le hdec hwPrev
  rw [proxGenSubproblemObj_def,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot wNext) hwNext,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hbot wPrev) hwPrev,
    EReal.coe_le_coe_iff, TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    proxGenSmoothPart_apply, proxGenSmoothPart_apply, sub_self, map_zero, inner_zero_right,
    mul_zero, add_zero] at hdec
  have hLip := hf.apply_le_add_inner_add_div_norm_sq wPrev wNext
  have hinner : ⟪mNext - gradF wPrev, wNext - wPrev⟫ =
      ⟪mNext, wNext⟫ - ⟪mNext, wPrev⟫ - ⟪gradF wPrev, wNext - wPrev⟫ := by
    rw [inner_sub_left, inner_sub_right]
  rw [realCompositeObjective_apply, realCompositeObjective_apply, hinner]
  linarith

private lemma precond_quad_sub_nonneg {δ L η : ℝ} {p : ι → ℝ} (hL : 0 < L) (hη : 0 < η)
    (hη_le : η ≤ δ / (3 * L)) (hp : ∀ i, δ ≤ p i) (w : EuclideanSpace ℝ ι) :
    0 ≤ (1 / (2 * η)) * ⟪w, diagLin p w⟫ - (L / 2) * ‖w‖ ^ 2 := by
  have hδL : 3 * L * η ≤ δ := by linarith [(le_div_iff₀ (by positivity : 0 < 3 * L)).1 hη_le]
  have h1 : (1 / (2 * η)) * (δ * ‖w‖ ^ 2) ≤ (1 / (2 * η)) * ⟪w, diagLin p w⟫ :=
    mul_le_mul_of_nonneg_left (lower_quad_diagLin hp w) (by positivity)
  have h2 : (L / 2) * ‖w‖ ^ 2 ≤ (1 / (2 * η)) * (δ * ‖w‖ ^ 2) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * η)]
    nlinarith [hL.le, hη.le]
  linarith

private lemma inner_momentum_sub_grad_le {L δ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {wPrev wNext mNext : EuclideanSpace ℝ ι} {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hbot : ∀ x, ψ x ≠ ⊥) (hwPrev : ψ wPrev ≠ ⊤)
    (hdec : proxGenSubproblemObj ψ wPrev mNext η p wNext ≤
      proxGenSubproblemObj ψ wPrev mNext η p wPrev)
    (hL : 0 < L) (hη : 0 < η) (hη_le : η ≤ δ / (3 * L)) (hp : ∀ i, δ ≤ p i) :
    ⟪mNext - gradF wPrev, wNext - wPrev⟫ ≤
      realCompositeObjective f ψ wPrev - realCompositeObjective f ψ wNext := by
  linarith [proxGen_core_descent hf hbot hwPrev hdec,
    precond_quad_sub_nonneg hL hη hη_le hp (wNext - wPrev)]

/-- Deterministic single-step displacement squared bound derived from the core descent inequality,
Young's inequality, and uniform gradient/step bounds. -/
theorem proxGen_step_sq_le_of_inexact {L δ η ρStep D GMax : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {wPrev wNext mPrev mNext gCurr : EuclideanSpace ℝ ι}
    {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hbot : ∀ x, ψ x ≠ ⊥) (hwPrev : ψ wPrev ≠ ⊤)
    (hdec : proxGenSubproblemObj ψ wPrev mNext η p wNext ≤
      proxGenSubproblemObj ψ wPrev mNext η p wPrev)
    (hL : 0 < L) (hη : 0 < η) (hη_le : η ≤ δ / (3 * L)) (hp : ∀ i, δ ≤ p i)
    (hm_eq : mNext = ρStep • mPrev + (1 - ρStep) • gCurr) (hρ0 : 0 ≤ ρStep)
    (hmPrev : ‖mPrev‖ ≤ GMax) (hgCurr : ‖gCurr‖ ≤ GMax) (hstep : ‖wNext - wPrev‖ ≤ D) :
    (L / 2) * ‖wNext - wPrev‖ ^ 2 ≤
      (realCompositeObjective f ψ wPrev - realCompositeObjective f ψ wNext) +
        (1 / (2 * L)) * ‖gCurr - gradF wPrev‖ ^ 2 + 2 * ρStep * D * GMax := by
  have hcore := proxGen_core_descent hf hbot hwPrev hdec
  have hsplit : ⟪mNext - gradF wPrev, wNext - wPrev⟫ =
      ⟪gCurr - gradF wPrev, wNext - wPrev⟫ - ρStep * ⟪gCurr, wNext - wPrev⟫ +
        ρStep * ⟪mPrev, wNext - wPrev⟫ := by
    have hm' : mNext - gradF wPrev = (gCurr - gradF wPrev) - ρStep • gCurr + ρStep • mPrev := by
      rw [hm_eq, sub_smul, one_smul]; abel
    rw [hm', inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hnoise_cs : -⟪gCurr - gradF wPrev, wNext - wPrev⟫ ≤
      ‖gCurr - gradF wPrev‖ * ‖wNext - wPrev‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hnoise_young : ‖gCurr - gradF wPrev‖ * ‖wNext - wPrev‖ ≤
      (1 / (2 * L)) * ‖gCurr - gradF wPrev‖ ^ 2 + (L / 2) * ‖wNext - wPrev‖ ^ 2 := by
    have hsq : 0 ≤ (1 / (2 * L)) * (‖gCurr - gradF wPrev‖ - L * ‖wNext - wPrev‖) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hexp : (1 / (2 * L)) * (‖gCurr - gradF wPrev‖ - L * ‖wNext - wPrev‖) ^ 2 =
        (1 / (2 * L)) * ‖gCurr - gradF wPrev‖ ^ 2 - ‖gCurr - gradF wPrev‖ * ‖wNext - wPrev‖ +
          (L / 2) * ‖wNext - wPrev‖ ^ 2 := by field_simp; ring
    linarith
  have hG_nn : 0 ≤ GMax := (norm_nonneg gCurr).trans hgCurr
  have hg_cs : ρStep * ⟪gCurr, wNext - wPrev⟫ ≤ ρStep * (GMax * D) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hgCurr hstep (norm_nonneg _) hG_nn))) hρ0
  have hm_cs : -(ρStep * ⟪mPrev, wNext - wPrev⟫) ≤ ρStep * (GMax * D) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hmPrev hstep (norm_nonneg _) hG_nn))) hρ0
  have hδL : 3 * L * η ≤ δ := by linarith [(le_div_iff₀ (by positivity : 0 < 3 * L)).1 hη_le]
  have hdiag : (3 * L / 2) * ‖wNext - wPrev‖ ^ 2 ≤
      (1 / (2 * η)) * ⟪wNext - wPrev, diagLin p (wNext - wPrev)⟫ := by
    calc (3 * L / 2) * ‖wNext - wPrev‖ ^ 2
        ≤ (1 / (2 * η)) * (δ * ‖wNext - wPrev‖ ^ 2) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * η)]
          linarith
      _ ≤ (1 / (2 * η)) * ⟪wNext - wPrev, diagLin p (wNext - wPrev)⟫ :=
          mul_le_mul_of_nonneg_left (lower_quad_diagLin hp (wNext - wPrev)) (by positivity)
  linarith

/-- Along an inexact ProxGen trajectory with `ψ w₀ ≠ ⊤`, every iterate `W t s` stays inside
`dom ψ` almost surely. -/
theorem ae_forall_ne_top_psi_of_proxGen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : EuclideanSpace ℝ ι → EReal} {w₀ : EuclideanSpace ℝ ι} {η ρ εSeq : ℕ → ℝ}
    {P : ℕ → Ω → ι → ℝ} {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W) (hw₀ : ψ w₀ ≠ ⊤) :
    ∀ᵐ s ∂μ, ∀ t, ψ (W t s) ≠ ⊤ := by
  filter_upwards [ae_all_iff.2 hTraj.inexact] with s hs t
  induction t with
  | zero => rwa [hTraj.init_eq s]
  | succ k ih =>
      exact ne_top_of_proxGenSubproblemObj_le (satisfiesInexactSubproblem_iff.1 (hs k)).2 ih

/-- Pathwise telescoping bound on the cumulative squared displacement `∑_{t<T} ‖W^{t+1} - W^t‖^2`
almost surely under `(C-1)`, `(C-3)`, and `(C-5)`. -/
theorem ae_sum_norm_step_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L FStar ρ₀ μRate D GMax δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC5 : ProxGenLowerPrecondStep μ δ L η P) :
    ∀ᵐ s ∂μ, ∀ T : ℕ,
      ∑ t ∈ Finset.range T, ‖W (t + 1) s - W t s‖ ^ 2 ≤
        (2 / L) * ((realCompositeObjective f ψ w₀ - FStar) +
          2 * ρ₀ * D * GMax / (1 - μRate)) +
          (1 / L ^ 2) * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2 := by
  have hne_top := ae_forall_ne_top_psi_of_proxGen hTraj hC1.dom_init
  have hm_bd := ae_forall_norm_proxGenMomentum_le hC3
  filter_upwards [ae_all_iff.2 hTraj.inexact, ae_all_iff.2 hC3.step_le,
    ae_all_iff.2 hC3.grad_le, ae_all_iff.2 hC5.precond_lower, hne_top, hm_bd]
    with s hinex hstep hgrad hP hne hmom T
  have hsingle : ∀ t, (L / 2) * ‖W (t + 1) s - W t s‖ ^ 2 ≤
      (realCompositeObjective f ψ (W t s) - realCompositeObjective f ψ (W (t + 1) s)) +
        (1 / (2 * L)) * ‖G t s - gradF (W t s)‖ ^ 2 + 2 * ρ t * D * GMax := fun t ↦
    proxGen_step_sq_le_of_inexact hC1.smooth_f hC1.proper_psi.ne_bot (hne t)
      (satisfiesInexactSubproblem_iff.1 (hinex t)).2 hC1.L_pos (hC5.eta_pos t) (hC5.eta_le t)
      (hP t) (proxGenMomentum_succ ρ (fun k ↦ G k s) t) (rho_mem_Icc_of_cond hC3 t).1 (hmom t)
      (hgrad t) (hstep t)
  have hsum_step : (L / 2) * ∑ t ∈ Finset.range T, ‖W (t + 1) s - W t s‖ ^ 2 ≤
      (realCompositeObjective f ψ w₀ - FStar) +
        (1 / (2 * L)) * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2 +
        2 * ρ₀ * D * GMax / (1 - μRate) := by
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hsingle t
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have htel_le : ∑ t ∈ Finset.range T,
        (realCompositeObjective f ψ (W t s) - realCompositeObjective f ψ (W (t + 1) s)) ≤
        realCompositeObjective f ψ w₀ - FStar := by
      rw [Finset.sum_range_sub' (fun t ↦ realCompositeObjective f ψ (W t s)) T, hTraj.init_eq s]
      linarith [hC1.lower_bound (W T s) (hne T)]
    have hgeom : ∑ t ∈ Finset.range T, 2 * ρ t * D * GMax ≤
        2 * ρ₀ * D * GMax / (1 - μRate) := by
      have hrew : ∑ t ∈ Finset.range T, 2 * ρ t * D * GMax =
          (2 * ρ₀ * D * GMax) * ∑ t ∈ Finset.range T, μRate ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hC3.rho_eq t]; ring
      rw [hrew, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity [hC3.rho0_nonneg, hC3.D_pos, hC3.G_pos])
      calc ∑ t ∈ Finset.range T, μRate ^ t
          ≤ ∑' t : ℕ, μRate ^ t :=
            (summable_geometric_of_lt_one hC3.mu_nonneg hC3.mu_lt_one).sum_le_tsum _
              fun _ _ ↦ pow_nonneg hC3.mu_nonneg _
        _ = (1 - μRate)⁻¹ := tsum_geometric_of_lt_one hC3.mu_nonneg hC3.mu_lt_one
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_step (show 0 ≤ 2 / L by positivity [hC1.L_pos])
  have hLne : L ≠ 0 := hC1.L_pos.ne'
  have hlhs : (2 / L) * ((L / 2) * ∑ t ∈ Finset.range T, ‖W (t + 1) s - W t s‖ ^ 2) =
      ∑ t ∈ Finset.range T, ‖W (t + 1) s - W t s‖ ^ 2 := by field_simp
  have hrhs : (2 / L) * ((realCompositeObjective f ψ w₀ - FStar) +
      (1 / (2 * L)) * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2 +
      2 * ρ₀ * D * GMax / (1 - μRate)) =
      (2 / L) * ((realCompositeObjective f ψ w₀ - FStar) +
        2 * ρ₀ * D * GMax / (1 - μRate)) +
        (1 / L ^ 2) * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2 := by field_simp; ring
  linarith

end CoreDescentAndSteps

/-! ### `T₁` bound, single-step bound, and explicit constants -/

section SingleStepAndConstants

variable {ι : Type*} [Fintype ι]

/-- Deterministic bound on the mixed residual `‖mNext - gradF wNext + (wNext - wPrev)‖^2` along
an inexact ProxGen step. -/
theorem proxGen_T1_bound {L δ η ρStep GMax : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {wPrev wNext mPrev mNext gCurr : EuclideanSpace ℝ ι}
    {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hbot : ∀ x, ψ x ≠ ⊥) (hwPrev : ψ wPrev ≠ ⊤)
    (hdec : proxGenSubproblemObj ψ wPrev mNext η p wNext ≤
      proxGenSubproblemObj ψ wPrev mNext η p wPrev)
    (hL : 0 < L) (hη : 0 < η) (hη_le : η ≤ δ / (3 * L)) (hp : ∀ i, δ ≤ p i)
    (hm_eq : mNext = ρStep • mPrev + (1 - ρStep) • gCurr)
    (hmPrev : ‖mPrev‖ ≤ GMax) (hgCurr : ‖gCurr‖ ≤ GMax) :
    ‖mNext - gradF wNext + (wNext - wPrev)‖ ^ 2 ≤
      2 * (realCompositeObjective f ψ wPrev - realCompositeObjective f ψ wNext) +
        8 * ρStep ^ 2 * GMax ^ 2 + (1 + 2 * L + 4 * L ^ 2) * ‖wNext - wPrev‖ ^ 2 +
        4 * ‖gCurr - gradF wPrev‖ ^ 2 := by
  have hexp := norm_add_sq_real (mNext - gradF wNext) (wNext - wPrev)
  have hinner_m := inner_momentum_sub_grad_le hf hbot hwPrev hdec hL hη hη_le hp
  have hgrad_cs : -⟪gradF wNext - gradF wPrev, wNext - wPrev⟫ ≤ L * ‖wNext - wPrev‖ ^ 2 := by
    calc -⟪gradF wNext - gradF wPrev, wNext - wPrev⟫
        ≤ ‖gradF wNext - gradF wPrev‖ * ‖wNext - wPrev‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (L * ‖wNext - wPrev‖) * ‖wNext - wPrev‖ :=
          mul_le_mul_of_nonneg_right (hf.lipschitz wNext wPrev) (norm_nonneg _)
      _ = L * ‖wNext - wPrev‖ ^ 2 := by ring
  have hinner_split : ⟪mNext - gradF wNext, wNext - wPrev⟫ =
      ⟪mNext - gradF wPrev, wNext - wPrev⟫ - ⟪gradF wNext - gradF wPrev, wNext - wPrev⟫ := by
    have h1 : mNext - gradF wNext = (mNext - gradF wPrev) - (gradF wNext - gradF wPrev) := by abel
    rw [h1, inner_sub_left]
  have hfour_vec : mNext - gradF wNext =
      (gCurr - gradF wPrev) + (gradF wPrev - gradF wNext) + ρStep • mPrev + -(ρStep • gCurr) := by
    rw [hm_eq, sub_smul, one_smul]; abel
  have hnorm_m : ‖mNext - gradF wNext‖ ≤
      ‖gCurr - gradF wPrev‖ + ‖gradF wPrev - gradF wNext‖ +
        ‖ρStep • mPrev‖ + ‖-(ρStep • gCurr)‖ := by
    rw [hfour_vec]
    linarith [norm_add_le ((gCurr - gradF wPrev) + (gradF wPrev - gradF wNext) + ρStep • mPrev)
        (-(ρStep • gCurr)),
      norm_add_le ((gCurr - gradF wPrev) + (gradF wPrev - gradF wNext)) (ρStep • mPrev),
      norm_add_le (gCurr - gradF wPrev) (gradF wPrev - gradF wNext)]
  have hsq_m : ‖mNext - gradF wNext‖ ^ 2 ≤
      4 * (‖gCurr - gradF wPrev‖ ^ 2 + ‖gradF wPrev - gradF wNext‖ ^ 2 +
        ‖ρStep • mPrev‖ ^ 2 + ‖-(ρStep • gCurr)‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_m 2).trans (sq_sum_four_le _ _ _ _)
  have hlip_sq : ‖gradF wPrev - gradF wNext‖ ^ 2 ≤ L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by
    have h1 : ‖gradF wPrev - gradF wNext‖ ≤ L * ‖wNext - wPrev‖ := by
      simpa [norm_sub_rev] using hf.lipschitz wPrev wNext
    calc ‖gradF wPrev - gradF wNext‖ ^ 2
        ≤ (L * ‖wNext - wPrev‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = L ^ 2 * ‖wNext - wPrev‖ ^ 2 := by ring
  have hm_sq : ‖ρStep • mPrev‖ ^ 2 ≤ ρStep ^ 2 * GMax ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmPrev 2) (sq_nonneg _)
  have hg_sq : ‖-(ρStep • gCurr)‖ ^ 2 ≤ ρStep ^ 2 * GMax ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgCurr 2) (sq_nonneg _)
  linarith

/-- Deterministic single-step bound on `Metric.infDist 0 (∂F(wNext))^2` for an inexact ProxGen
update. -/
theorem proxGen_single_step_bound {L γ δ η εTol ρStep GMax : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {wPrev wNext mPrev mNext gCurr : EuclideanSpace ℝ ι}
    {p : ι → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hbot : ∀ x, ψ x ≠ ⊥) (hwPrev : ψ wPrev ≠ ⊤)
    (hinex : SatisfiesInexactSubproblem (proxGenSubproblemObj ψ wPrev mNext η p)
      wPrev wNext εTol)
    (hγ : 0 < γ) (hp_upper : ∀ i, |η⁻¹ * p i| ≤ 1 / γ)
    (hL : 0 < L) (hη : 0 < η) (hη_le : η ≤ δ / (3 * L)) (hp_lower : ∀ i, δ ≤ p i)
    (hm_eq : mNext = ρStep • mPrev + (1 - ρStep) • gCurr)
    (hmPrev : ‖mPrev‖ ≤ GMax) (hgCurr : ‖gCurr‖ ≤ GMax) :
    Metric.infDist (0 : EuclideanSpace ℝ ι)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) wNext) ^ 2 ≤
      4 * (2 * (realCompositeObjective f ψ wPrev - realCompositeObjective f ψ wNext) +
        8 * ρStep ^ 2 * GMax ^ 2 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) * ‖wNext - wPrev‖ ^ 2 +
        4 * ‖gCurr - gradF wPrev‖ ^ 2 + εTol ^ 2) := by
  have hgoal := sq_infDist_innerLimitingSubdiff_le_of_inexact hf hinex hγ hp_upper
  have hT1 := proxGen_T1_bound hf hbot hwPrev (satisfiesInexactSubproblem_iff.1 hinex).2
    hL hη hη_le hp_lower hm_eq hmPrev hgCurr
  linarith

/-- Explicit constant `Q₁` multiplying `(1 / T) ∑_{t=0}^{T-1} (1 / b_t)` in the inexact ProxGen
convergence bound. -/
noncomputable def proxGenConstQ1 (L σ γ : ℝ) : ℝ :=
  4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2) * σ ^ 2

theorem proxGenConstQ1_def (L σ γ : ℝ) :
    proxGenConstQ1 L σ γ = 4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2) * σ ^ 2 := by
  rfl

/-- Explicit constant `Q₂` multiplying `(F(W⁰) - F*) / T` in the inexact ProxGen convergence
bound. -/
noncomputable def proxGenConstQ2 (L γ : ℝ) : ℝ :=
  4 * (2 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) * (2 / L))

theorem proxGenConstQ2_def (L γ : ℝ) :
    proxGenConstQ2 L γ = 4 * (2 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) * (2 / L)) := by
  rfl

/-- Explicit constant `Q₃` capturing momentum and cumulative squared error energy `ε̄` in the
`O(1 / T)` term of the inexact ProxGen convergence bound. -/
noncomputable def proxGenConstQ3 (L ρ₀ μRate D GMax γ epsBar : ℝ) : ℝ :=
  4 * (8 * ρ₀ ^ 2 * GMax ^ 2 / (1 - μRate ^ 2) +
    (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) * (4 * ρ₀ * D * GMax / (L * (1 - μRate))) + epsBar)

theorem proxGenConstQ3_def (L ρ₀ μRate D GMax γ epsBar : ℝ) :
    proxGenConstQ3 L ρ₀ μRate D GMax γ epsBar =
      4 * (8 * ρ₀ ^ 2 * GMax ^ 2 / (1 - μRate ^ 2) +
        (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) * (4 * ρ₀ * D * GMax / (L * (1 - μRate))) +
        epsBar) := by
  rfl

private lemma proxGenConstC2_nonneg {L γ : ℝ} (hL : 0 < L) :
    0 ≤ 2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2 := by positivity

private lemma proxGenConstQ2_nonneg {L γ : ℝ} (hL : 0 < L) : 0 ≤ proxGenConstQ2 L γ := by
  rw [proxGenConstQ2_def]; positivity

private lemma proxGenConstQ3_nonneg {L ρ₀ μRate D GMax γ epsBar : ℝ} (hL : 0 < L)
    (hρ₀ : 0 ≤ ρ₀) (hμ0 : 0 ≤ μRate) (hμ1 : μRate < 1) (hD : 0 ≤ D) (hG : 0 ≤ GMax)
    (heps : 0 ≤ epsBar) :
    0 ≤ proxGenConstQ3 L ρ₀ μRate D GMax γ epsBar := by
  rw [proxGenConstQ3_def]
  have h1m : 0 < 1 - μRate := sub_pos.2 hμ1
  have h1m2 : 0 < 1 - μRate ^ 2 := sub_pos.2 (by nlinarith)
  positivity

private lemma ae_sum_sq_infDist_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L FStar ρ₀ μRate D GMax γ δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2) :
    ∀ᵐ s ∂μ, ∀ T : ℕ,
      ∑ t ∈ Finset.range T, Metric.infDist (0 : EuclideanSpace ℝ ι)
          (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2 ≤
        4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2) *
            (∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) +
          proxGenConstQ2 L γ * (realCompositeObjective f ψ w₀ - FStar) +
          proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) := by
  have hne_top := ae_forall_ne_top_psi_of_proxGen hTraj hC1.dom_init
  have hm_bd := ae_forall_norm_proxGenMomentum_le hC3
  have hstep_sum := ae_sum_norm_step_sq_le hTraj hC1 hC3 hC5
  filter_upwards [ae_all_iff.2 hTraj.inexact, ae_all_iff.2 hC3.grad_le,
    ae_all_iff.2 hC4.precond_upper, ae_all_iff.2 hC5.precond_lower, hne_top, hm_bd, hstep_sum]
    with s hinex hgrad hPu hPl hne hmom hsteps T
  set C₂ : ℝ := 2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2
  have hC₂_nn : 0 ≤ C₂ := proxGenConstC2_nonneg hC1.L_pos
  have hsingle : ∀ t, Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2 ≤
      4 * (2 * (realCompositeObjective f ψ (W t s) - realCompositeObjective f ψ (W (t + 1) s)) +
        8 * ρ t ^ 2 * GMax ^ 2 + C₂ * ‖W (t + 1) s - W t s‖ ^ 2 +
        4 * ‖G t s - gradF (W t s)‖ ^ 2 + εSeq t ^ 2) := fun t ↦
    proxGen_single_step_bound hC1.smooth_f hC1.proper_psi.ne_bot (hne t) (hinex t) hC4.gamma_pos
      (hPu t) hC1.L_pos (hC5.eta_pos t) (hC5.eta_le t) (hPl t)
      (proxGenMomentum_succ ρ (fun k ↦ G k s) t) (hmom t) (hgrad t)
  have hsum1 : ∑ t ∈ Finset.range T, Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2 ≤
      4 * (2 * (realCompositeObjective f ψ w₀ - FStar) +
        8 * ρ₀ ^ 2 * GMax ^ 2 / (1 - μRate ^ 2) +
        C₂ * ∑ t ∈ Finset.range T, ‖W (t + 1) s - W t s‖ ^ 2 +
        4 * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2 + errorEnergy εSeq) := by
    have h0 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hsingle t
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h0
    have htel : ∑ t ∈ Finset.range T,
        (realCompositeObjective f ψ (W t s) - realCompositeObjective f ψ (W (t + 1) s)) ≤
        realCompositeObjective f ψ w₀ - FStar := by
      rw [Finset.sum_range_sub' (fun t ↦ realCompositeObjective f ψ (W t s)) T, hTraj.init_eq s]
      linarith [hC1.lower_bound (W T s) (hne T)]
    have hgeom : ∑ t ∈ Finset.range T, 8 * ρ t ^ 2 * GMax ^ 2 ≤
        8 * ρ₀ ^ 2 * GMax ^ 2 / (1 - μRate ^ 2) := by
      have hrew : ∑ t ∈ Finset.range T, 8 * ρ t ^ 2 * GMax ^ 2 =
          (8 * ρ₀ ^ 2 * GMax ^ 2) * ∑ t ∈ Finset.range T, (μRate ^ 2) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hC3.rho_eq t]; ring
      rw [hrew, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmu2_nn : 0 ≤ μRate ^ 2 := sq_nonneg _
      have hmu2_lt : μRate ^ 2 < 1 := by nlinarith [hC3.mu_nonneg, hC3.mu_lt_one]
      calc ∑ t ∈ Finset.range T, (μRate ^ 2) ^ t
          ≤ ∑' t : ℕ, (μRate ^ 2) ^ t :=
            (summable_geometric_of_lt_one hmu2_nn hmu2_lt).sum_le_tsum _
              fun _ _ ↦ pow_nonneg hmu2_nn _
        _ = (1 - μRate ^ 2)⁻¹ := tsum_geometric_of_lt_one hmu2_nn hmu2_lt
    have herr := sum_sq_le_errorEnergy hε T
    linarith
  have hC₂_mul := mul_le_mul_of_nonneg_left (hsteps T) hC₂_nn
  have hcomb : ∑ t ∈ Finset.range T, Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2 ≤
      4 * (2 * (realCompositeObjective f ψ w₀ - FStar) +
        8 * ρ₀ ^ 2 * GMax ^ 2 / (1 - μRate ^ 2) +
        C₂ * ((2 / L) * ((realCompositeObjective f ψ w₀ - FStar) +
          2 * ρ₀ * D * GMax / (1 - μRate)) +
          (1 / L ^ 2) * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) +
        4 * ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2 + errorEnergy εSeq) := by
    linarith
  rw [proxGenConstQ2_def, proxGenConstQ3_def]
  refine hcomb.trans_eq ?_
  have hLne : L ≠ 0 := hC1.L_pos.ne'
  field_simp
  ring

end SingleStepAndConstants

/-! ### Outer semicontinuity, measurability, and integrability of subdifferential distance -/

section MeasurabilityAndIntegrability

/-- For any continuous function `g : H → ℝ`, the limiting subdifferential of `z ↦ (g z : EReal)`
is outer semicontinuous everywhere on `H`. -/
theorem isOuterSemicontinuousOn_innerLimitingSubdiff_coe_of_continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → ℝ} (hg : Continuous g) :
    Dynamics.IsOuterSemicontinuousOn
      (VariationalAnalysis.innerLimitingSubdiff fun z ↦ (g z : EReal)) Set.univ := by
  rw [Dynamics.isOuterSemicontinuousOn_iff]
  intro x _
  rw [Dynamics.isOuterSemicontinuousWithinAt_iff]
  intro xs ys y _ hxs hys_mem hys
  simp_rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hys_mem ⊢
  refine VariationalAnalysis.mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) hys_mem hxs ?_ (((innerSL ℝ).continuous.tendsto y).comp hys)
  simpa only [EReal.toReal_coe, Function.comp_def] using hg.continuousAt.tendsto.comp hxs

/-- Adding an `L`-Lipschitz-gradient real function preserves global outer semicontinuity of the
limiting subdifferential. -/
theorem isOuterSemicontinuousOn_innerLimitingSubdiff_compositeObjective {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {gradF : H → H}
    {ψ : H → EReal} (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : Dynamics.IsOuterSemicontinuousOn (VariationalAnalysis.innerLimitingSubdiff ψ)
      Set.univ) :
    Dynamics.IsOuterSemicontinuousOn
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)) Set.univ := by
  rw [Dynamics.isOuterSemicontinuousOn_iff] at hψ ⊢
  intro x _
  have hx := hψ x trivial
  rw [Dynamics.isOuterSemicontinuousWithinAt_iff] at hx ⊢
  intro xs ys y hxs_univ hxs hys_mem hys
  simp_rw [compositeObjective_def,
    VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad hf]
    at hys_mem ⊢
  refine hx hxs_univ hxs hys_mem (hys.sub ?_)
  simpa only [Function.comp_def] using hf.continuous_grad.continuousAt.tendsto.comp hxs

private lemma isClosed_nonempty_and_infDist_le {H : Type*} [NormedAddCommGroup H]
    [ProperSpace H] {M : H → Set H}
    (hM : Dynamics.IsOuterSemicontinuousOn M Set.univ) (r : ℝ) :
    IsClosed {x : H | (M x).Nonempty ∧ Metric.infDist (0 : H) (M x) ≤ r} := by
  let K := Metric.closedBall (0 : H) r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : H) r)
  have hgr : IsClosed {p : H × H | p.2 ∈ M p.1} := by
    simpa using Dynamics.IsOuterSemicontinuousOn.isClosed_graph hM isClosed_univ
  let S : Set (H × K) := {q : H × K | (q.2 : H) ∈ M q.1}
  have hS : IsClosed S :=
    hgr.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have himg : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S hS
  convert himg using 1
  ext x
  constructor
  · rintro ⟨hne, hle⟩
    have hcl : IsClosed (M x) := (hM x trivial).isClosed_apply trivial
    obtain ⟨y, hy_mem, hy_dist⟩ := hcl.exists_infDist_eq_dist hne (0 : H)
    have hy_ball : y ∈ K := by
      simpa [K, Metric.mem_closedBall, dist_comm] using hy_dist.symm.trans_le hle
    exact ⟨(x, ⟨y, hy_ball⟩), hy_mem, rfl⟩
  · rintro ⟨⟨x', ⟨y, hy⟩⟩, hy_mem, rfl⟩
    refine ⟨⟨y, hy_mem⟩, (Metric.infDist_le_dist_of_mem (x := (0 : H)) hy_mem).trans ?_⟩
    simpa [K, Metric.mem_closedBall, dist_comm] using hy

/-- On a proper normed group (such as finite-dimensional `EuclideanSpace ℝ ι`), if a set-valued
map `M` is globally outer semicontinuous, then `x ↦ Metric.infDist 0 (M x)` is Borel
measurable. -/
theorem measurable_infDist_zero_of_isOuterSemicontinuousOn {H : Type*} [NormedAddCommGroup H]
    [ProperSpace H] [MeasurableSpace H] [BorelSpace H]
    {M : H → Set H} (hM : Dynamics.IsOuterSemicontinuousOn M Set.univ) :
    Measurable fun x : H ↦ Metric.infDist (0 : H) (M x) := by
  refine measurable_of_Iic fun r ↦ ?_
  rcases lt_or_ge r 0 with hr | hr
  · have hemp : (fun x : H ↦ Metric.infDist (0 : H) (M x)) ⁻¹' Set.Iic r = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le Metric.infDist_nonneg
    rw [hemp]; exact MeasurableSet.empty
  · have hne_meas : MeasurableSet {x : H | (M x).Nonempty} := by
      have heq : {x : H | (M x).Nonempty} =
          ⋃ n : ℕ, {x : H | (M x).Nonempty ∧ Metric.infDist (0 : H) (M x) ≤ (n : ℝ)} := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨n, hn⟩ := exists_nat_ge (dist (0 : H) y)
          exact Set.mem_iUnion.2 ⟨n, ⟨y, hy⟩, (Metric.infDist_le_dist_of_mem hy).trans hn⟩
        · rintro hx
          obtain ⟨n, hn, _⟩ := Set.mem_iUnion.1 hx
          exact hn
      rw [heq]
      exact MeasurableSet.iUnion fun n ↦
        (isClosed_nonempty_and_infDist_le hM (n : ℝ)).measurableSet
    have hset : (fun x : H ↦ Metric.infDist (0 : H) (M x)) ⁻¹' Set.Iic r =
        {x : H | (M x).Nonempty}ᶜ ∪
          {x : H | (M x).Nonempty ∧ Metric.infDist (0 : H) (M x) ≤ r} := by
      ext x
      by_cases hne : (M x).Nonempty
      · simp [hne]
      · have hemp : M x = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
        simp [hemp, Metric.infDist_empty, hr]
    rw [hset]
    exact hne_meas.compl.union (isClosed_nonempty_and_infDist_le hM r).measurableSet

/-- When `M : H → Set H` is globally outer semicontinuous with nonempty values on a proper normed
group, `x ↦ Metric.infDist 0 (M x)` is lower semicontinuous. -/
theorem lowerSemicontinuous_infDist_zero_of_isOuterSemicontinuousOn {H : Type*}
    [NormedAddCommGroup H] [ProperSpace H] {M : H → Set H}
    (hM : Dynamics.IsOuterSemicontinuousOn M Set.univ) (hne : ∀ x, (M x).Nonempty) :
    LowerSemicontinuous fun x : H ↦ Metric.infDist (0 : H) (M x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  rcases lt_or_ge r 0 with hr | hr
  · have hemp : (fun x : H ↦ Metric.infDist (0 : H) (M x)) ⁻¹' Set.Iic r = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le Metric.infDist_nonneg
    rw [hemp]; exact isClosed_empty
  · have heq : (fun x : H ↦ Metric.infDist (0 : H) (M x)) ⁻¹' Set.Iic r =
        {x : H | (M x).Nonempty ∧ Metric.infDist (0 : H) (M x) ≤ r} := by
      ext x; simp [hne x]
    rw [heq]; exact isClosed_nonempty_and_infDist_le hM r

private lemma integrable_noise_energy {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {σ : ℝ} {b : ℕ → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W) (T : ℕ) :
    Integrable (fun s ↦ ∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) μ := by
  refine integrable_finsetSum _ fun t _ ↦ ?_
  have hmem := hC2.memLp_noise t
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem

private lemma integral_noise_energy_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {σ : ℝ} {b : ℕ → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W) (T : ℕ) :
    ∫ s, (∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) ∂μ ≤
      σ ^ 2 * ∑ t ∈ Finset.range T, (1 / b t) := by
  rw [integral_finsetSum _ fun t _ ↦
    (memLp_two_iff_integrable_sq_norm (hC2.memLp_noise t).aestronglyMeasurable).1
      (hC2.memLp_noise t)]
  calc ∑ t ∈ Finset.range T, ∫ s, ‖G t s - gradF (W t s)‖ ^ 2 ∂μ
      ≤ ∑ t ∈ Finset.range T, σ ^ 2 / b t := Finset.sum_le_sum fun t _ ↦ hC2.var_le t
    _ = σ ^ 2 * ∑ t ∈ Finset.range T, (1 / b t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ div_eq_mul_one_div _ _

private lemma integral_surrogate_bound_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L σ γ c₀ : ℝ} {b : ℕ → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hL : 0 < L) (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W) (T : ℕ) :
    let c₁ := 4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2)
    Integrable (fun s ↦ c₁ * (∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) + c₀) μ ∧
      ∫ s, (c₁ * (∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) + c₀) ∂μ ≤
        proxGenConstQ1 L σ γ * ∑ t ∈ Finset.range T, (1 / b t) + c₀ := by
  intro c₁
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hint := ((integrable_noise_energy hC2 T).const_mul c₁).add (integrable_const c₀)
  refine ⟨hint, ?_⟩
  rw [integral_add ((integrable_noise_energy hC2 T).const_mul c₁) (integrable_const c₀),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, proxGenConstQ1_def]
  have hnoise := mul_le_mul_of_nonneg_left (integral_noise_energy_le hC2 T) hc₁_nn
  linarith [show c₁ * (σ ^ 2 * ∑ t ∈ Finset.range T, (1 / b t)) =
    4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2) * σ ^ 2 *
      ∑ t ∈ Finset.range T, (1 / b t) by ring]

/-- Integrability of the squared subdifferential distance `Metric.infDist 0 (∂F(W^{t+1}))^2`
under a.e. strong measurability (since `(C-1)`–`(C-5)` yield an integrable majorant). -/
theorem integrable_sq_infDist_of_aestronglyMeasurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L FStar σ ρ₀ μRate D GMax γ δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {b η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2) {t : ℕ}
    (hmeas : AEStronglyMeasurable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
        (W (t + 1) s)) ^ 2) μ) :
    Integrable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2)
      μ := by
  set c₀ : ℝ := proxGenConstQ2 L γ * (realCompositeObjective f ψ w₀ - FStar) +
    proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq)
  have hB_int := (integral_surrogate_bound_le (γ := γ) (c₀ := c₀) hC1.L_pos hC2 (t + 1)).1
  refine hB_int.mono' hmeas ?_
  filter_upwards [ae_sum_sq_infDist_le hTraj hC1 hC3 hC4 hC5 hε] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsingle : Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2 ≤
      ∑ k ∈ Finset.range (t + 1), Metric.infDist (0 : EuclideanSpace ℝ ι)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (k + 1) s)) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (k + 1) s))))
      (Finset.mem_range.2 (Nat.lt_succ_self t))
  dsimp only [c₀]
  exact hsingle.trans ((hs (t + 1)).trans_eq (add_assoc _ _ _))

/-- Integrability of the squared subdifferential distance `Metric.infDist 0 (∂F(W^{t+1}))^2` when
`∂ψ` is globally outer semicontinuous. -/
theorem integrable_sq_infDist_of_isOuterSemicontinuousOn {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L FStar σ ρ₀ μRate D GMax γ δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {b η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2)
    (hψ_osc : Dynamics.IsOuterSemicontinuousOn (VariationalAnalysis.innerLimitingSubdiff ψ)
      Set.univ)
    (t : ℕ) :
    Integrable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2)
      μ := by
  have hmeas_d := measurable_infDist_zero_of_isOuterSemicontinuousOn
    (isOuterSemicontinuousOn_innerLimitingSubdiff_compositeObjective hC1.smooth_f hψ_osc)
  have hmeas : AEStronglyMeasurable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2) μ :=
    (((measurable_id.pow_const 2).comp hmeas_d).comp_aemeasurable
      (hTraj.measurable_W (t + 1)).aemeasurable).aestronglyMeasurable
  exact integrable_sq_infDist_of_aestronglyMeasurable hTraj hC1 hC2 hC3 hC4 hC5 hε hmeas

end MeasurabilityAndIntegrability

/-! ### Main convergence theorem for inexact ProxGen -/

section MainTheorem

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Nonconvex convergence rate of inexact ProxGen in extended Lebesgue expectation (`∫⁻`), valid
for arbitrary proper regularizers `ψ` without measurability assumptions on `∂ψ`. -/
theorem proxGen_convergence_rate_lintegral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L FStar σ ρ₀ μRate D GMax γ δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {b η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2) {T : ℕ} (hT : 1 ≤ T) :
    ∫⁻ s, (ENNReal.ofReal (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ENNReal.ofReal
      (Metric.infDist (0 : EuclideanSpace ℝ ι)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
          (W (t + 1) s)) ^ 2)) ∂μ ≤
      ENNReal.ofReal
        ((proxGenConstQ1 L σ γ / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / b t) +
          (proxGenConstQ2 L γ * (realCompositeObjective f ψ w₀ - FStar)) / (T : ℝ) +
          proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) / (T : ℝ)) := by
  set c₁ : ℝ := 4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2)
  set Δ : ℝ := realCompositeObjective f ψ w₀ - FStar
  set c₀ : ℝ := proxGenConstQ2 L γ * Δ + proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq)
  set B : Ω → ℝ := fun s ↦ c₁ * (∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) + c₀
  have hc₁_nn : 0 ≤ c₁ := by positivity [hC1.L_pos]
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.2 (hC1.lower_bound w₀ hC1.dom_init)
  have heps_nn : 0 ≤ errorEnergy εSeq := by
    rw [errorEnergy_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hc₀_nn : 0 ≤ c₀ := add_nonneg (mul_nonneg (proxGenConstQ2_nonneg hC1.L_pos) hΔ_nn)
    (proxGenConstQ3_nonneg hC1.L_pos hC3.rho0_nonneg hC3.mu_nonneg hC3.mu_lt_one
      hC3.D_pos.le hC3.G_pos.le heps_nn)
  have hB_nn : ∀ s, 0 ≤ B s := fun s ↦
    add_nonneg (mul_nonneg hc₁_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hc₀_nn
  obtain ⟨hB_int, hB_exp⟩ := integral_surrogate_bound_le (γ := γ) (c₀ := c₀) hC1.L_pos hC2 T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hmono : ∫⁻ s, (ENNReal.ofReal (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ENNReal.ofReal
      (Metric.infDist (0 : EuclideanSpace ℝ ι)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
          (W (t + 1) s)) ^ 2)) ∂μ ≤
      ∫⁻ s, ENNReal.ofReal ((T : ℝ)⁻¹ * B s) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_sum_sq_infDist_le hTraj hC1 hC3 hC4 hC5 hε] with s hs
    have hsum_ofReal : ∑ t ∈ Finset.range T, ENNReal.ofReal
        (Metric.infDist (0 : EuclideanSpace ℝ ι)
          (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
            (W (t + 1) s)) ^ 2) =
        ENNReal.ofReal (∑ t ∈ Finset.range T, Metric.infDist (0 : EuclideanSpace ℝ ι)
          (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
            (W (t + 1) s)) ^ 2) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
    rw [hsum_ofReal, ← ENNReal.ofReal_mul (inv_nonneg.2 hT_pos.le)]
    dsimp only [B, c₀, Δ]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ((hs T).trans_eq (add_assoc _ _ _)) (inv_nonneg.2 hT_pos.le))
  have hint_B : ∫⁻ s, ENNReal.ofReal ((T : ℝ)⁻¹ * B s) ∂μ =
      ENNReal.ofReal ((T : ℝ)⁻¹ * ∫ s, B s ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hB_int.const_mul _)
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (inv_nonneg.2 hT_pos.le) (hB_nn s)),
      integral_const_mul]
  refine hmono.trans (hint_B ▸ ENNReal.ofReal_le_ofReal ?_)
  calc (T : ℝ)⁻¹ * ∫ s, B s ∂μ
      ≤ (T : ℝ)⁻¹ * (proxGenConstQ1 L σ γ * ∑ t ∈ Finset.range T, (1 / b t) + c₀) :=
        mul_le_mul_of_nonneg_left hB_exp (inv_nonneg.2 hT_pos.le)
    _ = (proxGenConstQ1 L σ γ / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / b t) +
          (proxGenConstQ2 L γ * Δ) / (T : ℝ) +
          proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) / (T : ℝ) := by
        simp only [c₀]; ring

/-- Nonconvex convergence rate of inexact ProxGen in Bochner expectation form
`(1 / T) ∑_{t=0}^{T-1} 𝔼[dist(0, ∂F(W^{t+1}))^2]` under `(C-1)`–`(C-5)`, summable squared
tolerances `ε_t^2`, and a.e. strong measurability `hmeas` (which ensures every step distance
is genuinely `Integrable` without Bochner totalization to zero). -/
theorem proxGen_convergence_rate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L FStar σ ρ₀ μRate D GMax γ δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {b η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2)
    (hmeas : ∀ t, AEStronglyMeasurable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
        (W (t + 1) s)) ^ 2) μ)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ s, Metric.infDist (0 : EuclideanSpace ℝ ι)
          (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
            (W (t + 1) s)) ^ 2 ∂μ ≤
      (proxGenConstQ1 L σ γ / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / b t) +
        (proxGenConstQ2 L γ * (realCompositeObjective f ψ w₀ - FStar)) / (T : ℝ) +
        proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) / (T : ℝ) := by
  let φ : ℕ → Ω → ℝ := fun t s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
    (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2
  set c₁ : ℝ := 4 * (4 + (2 + 2 * L + 4 * L ^ 2 + 1 / γ ^ 2) / L ^ 2)
  set Δ : ℝ := realCompositeObjective f ψ w₀ - FStar
  set c₀ : ℝ := proxGenConstQ2 L γ * Δ + proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq)
  set B : Ω → ℝ := fun s ↦ c₁ * (∑ t ∈ Finset.range T, ‖G t s - gradF (W t s)‖ ^ 2) + c₀
  obtain ⟨hB_int, hB_exp⟩ := integral_surrogate_bound_le (γ := γ) (c₀ := c₀) hC1.L_pos hC2 T
  have hI_int : ∀ t ∈ Finset.range T, Integrable (φ t) μ := fun t _ ↦
    integrable_sq_infDist_of_aestronglyMeasurable hTraj hC1 hC2 hC3 hC4 hC5 hε (hmeas t)
  have hsum_int : ∑ t ∈ Finset.range T, ∫ s, φ t s ∂μ =
      ∫ s, (∑ t ∈ Finset.range T, φ t s) ∂μ :=
    (integral_finsetSum (Finset.range T) hI_int).symm
  have hmono : ∫ s, (∑ t ∈ Finset.range T, φ t s) ∂μ ≤ ∫ s, B s ∂μ := by
    refine integral_mono_ae (integrable_finsetSum (Finset.range T) hI_int) hB_int ?_
    filter_upwards [ae_sum_sq_infDist_le hTraj hC1 hC3 hC4 hC5 hε] with s hs
    dsimp only [φ, B, c₀, Δ]
    exact (hs T).trans_eq (add_assoc _ _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ s, φ t s ∂μ
      ≤ (1 / (T : ℝ)) * (proxGenConstQ1 L σ γ * ∑ t ∈ Finset.range T, (1 / b t) + c₀) :=
        mul_le_mul_of_nonneg_left (hsum_int ▸ hmono.trans hB_exp) (by positivity)
    _ = (proxGenConstQ1 L σ γ / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / b t) +
          (proxGenConstQ2 L γ * Δ) / (T : ℝ) +
          proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) / (T : ℝ) := by
        simp only [c₀]; ring

/-- Nonconvex convergence rate of inexact ProxGen when `∂ψ` is globally outer semicontinuous:
every step's squared subdifferential distance is genuinely `Integrable` (no Bochner totalization
to zero), matches its `lintegral`, and satisfies the rate bound. -/
theorem proxGen_convergence_rate_of_isOuterSemicontinuousOn {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L FStar σ ρ₀ μRate D GMax γ δ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {w₀ : EuclideanSpace ℝ ι} {b η ρ εSeq : ℕ → ℝ}
    {P : ℕ → Ω → ι → ℝ} {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2)
    (hψ_osc : Dynamics.IsOuterSemicontinuousOn (VariationalAnalysis.innerLimitingSubdiff ψ)
      Set.univ)
    {T : ℕ} (hT : 1 ≤ T) :
    (∀ t, Integrable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
        (W (t + 1) s)) ^ 2) μ) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ s, Metric.infDist (0 : EuclideanSpace ℝ ι)
            (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
              (W (t + 1) s)) ^ 2 ∂μ ≤
        (proxGenConstQ1 L σ γ / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / b t) +
          (proxGenConstQ2 L γ * (realCompositeObjective f ψ w₀ - FStar)) / (T : ℝ) +
          proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) / (T : ℝ) :=
  have hint : ∀ t, Integrable (fun s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
      (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
        (W (t + 1) s)) ^ 2) μ :=
    fun t ↦ integrable_sq_infDist_of_isOuterSemicontinuousOn hTraj hC1 hC2 hC3 hC4 hC5 hε hψ_osc t
  ⟨hint, proxGen_convergence_rate hTraj hC1 hC2 hC3 hC4 hC5 hε
    (fun t ↦ (hint t).aestronglyMeasurable) hT⟩

/-- Uniform random-index expectation form of the inexact ProxGen convergence rate over the product
space `(Fin T) × Ω` with uniform distribution on `Fin T`. -/
theorem proxGen_convergence_rate_uniform_index {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L FStar σ ρ₀ μRate D GMax γ δ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {b η ρ εSeq : ℕ → ℝ} {P : ℕ → Ω → ι → ℝ}
    {G W : ℕ → Ω → EuclideanSpace ℝ ι}
    (hTraj : IsProxGenTrajectory μ ψ w₀ η ρ εSeq P G W)
    (hC1 : ProxGenSmoothLowerBounded L FStar f gradF ψ w₀)
    (hC2 : ProxGenUnbiasedBoundedVar μ σ b gradF G W)
    (hC3 : ProxGenBoundedIteratesAndGrads μ ρ₀ μRate D GMax ρ G W)
    (hC4 : ProxGenUpperPrecond μ γ η P) (hC5 : ProxGenLowerPrecondStep μ δ L η P)
    (hε : Summable fun t ↦ εSeq t ^ 2)
    (hψ_osc : Dynamics.IsOuterSemicontinuousOn (VariationalAnalysis.innerLimitingSubdiff ψ)
      Set.univ)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ p : Fin T × Ω,
        Metric.infDist (0 : EuclideanSpace ℝ ι)
          (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ)
            (W (p.1 + 1) p.2)) ^ 2
        ∂(((T : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin T))).prod μ) ≤
      (proxGenConstQ1 L σ γ / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / b t) +
        (proxGenConstQ2 L γ * (realCompositeObjective f ψ w₀ - FStar)) / (T : ℝ) +
        proxGenConstQ3 L ρ₀ μRate D GMax γ (errorEnergy εSeq) / (T : ℝ) := by
  classical
  let ν : Measure (Fin T) := (T : ℝ≥0∞)⁻¹ • Measure.count
  have hT_ne : T ≠ 0 := Nat.ne_of_gt hT
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    norm_cast
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hT_ne) (ENNReal.natCast_ne_top T)
  let φ : ℕ → Ω → ℝ := fun t s ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
    (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (W (t + 1) s)) ^ 2
  have hφ_int : ∀ t, Integrable (φ t) μ := fun t ↦
    integrable_sq_infDist_of_isOuterSemicontinuousOn hTraj hC1 hC2 hC3 hC4 hC5 hε hψ_osc t
  have hprod_int : Integrable (fun p : Fin T × Ω ↦ φ p.1 p.2) (ν.prod μ) := by
    have hsum_eq : (fun p : Fin T × Ω ↦ φ p.1 p.2) =
        fun p ↦ ∑ t : Fin T, (if p.1 = t then (1 : ℝ) else 0) * φ t p.2 := by
      ext p; simp
    rw [hsum_eq]
    exact integrable_finsetSum Finset.univ fun t _ ↦
      (Integrable.of_finite (f := fun x : Fin T ↦ if x = t then (1 : ℝ) else 0)
        (μ := ν)).mul_prod (hφ_int t)
  rw [integral_prod _ hprod_int]
  have hfin_int : ∫ x : Fin T, ∫ s : Ω, φ x s ∂μ ∂ν =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ s, φ t s ∂μ := by
    rw [integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fin.sum_univ_eq_sum_range (fun t ↦ ∫ s, φ t s ∂μ), one_div]
  rw [hfin_int]
  exact proxGen_convergence_rate hTraj hC1 hC2 hC3 hC4 hC5 hε
    (fun t ↦ (hφ_int t).aestronglyMeasurable) hT

/-- **Case-1 erratum counterexample (`ramda.tex`:1655–1667)**:
(1) At the `(C-5)` boundary `η₀ = δ / (3 L)`, the paper's `ramda.tex`:1665 coefficient
`δ / (2 η₀) - (3 / 2) L` equals `0` identically, preventing division to obtain
`\label{eqn:distance_bound}`; (2) `(C-5)` permits increasing schedules `{η_t}` where
`δ / (2 η_1) - (3 / 2) L < δ / (2 η_0) - (3 / 2) L`, refuting the unstated monotonicity
used at `ramda.tex`:1662–1665. -/
theorem proxGen_young_threeHalves_boundary_counterexample :
    (∀ {δ L : ℝ}, 0 < δ → 0 < L → δ / (2 * (δ / (3 * L))) - (3 / 2) * L = 0) ∧
    (∀ {δ L : ℝ}, 0 < δ → 0 < L →
      ∃ η : ℕ → ℝ, (∀ t, 0 < η t ∧ η t ≤ δ / (3 * L)) ∧
        δ / (2 * η 1) - (3 / 2) * L < δ / (2 * η 0) - (3 / 2) * L) := by
  refine ⟨fun {δ L} hδ hL ↦ ?_, fun {δ L} hδ hL ↦ ?_⟩
  · field_simp [hδ.ne', hL.ne']
    ring
  · refine ⟨fun t ↦ if t = 0 then δ / (6 * L) else δ / (3 * L), fun t ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hδ, hL]
      · exact ⟨by positivity, le_rfl⟩
    · simp only [one_ne_zero, ↓reduceIte]
      have h0 : δ / (2 * (δ / (6 * L))) - (3 / 2) * L = (3 / 2) * L := by
        field_simp [hδ.ne', hL.ne']; ring
      have h1 : δ / (2 * (δ / (3 * L))) - (3 / 2) * L = 0 := by
        field_simp [hδ.ne', hL.ne']; ring
      linarith

end MainTheorem

/-! ### Genuine multidimensional joint non-vacuity witness -/

section JointWitness

private noncomputable def witnessMeasure : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
private noncomputable def witnessSmooth (w : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖w‖ ^ 2 / 2
private noncomputable def witnessReg (w : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (Optimization.weightedL1 1 w : EReal)
private noncomputable def witnessW₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 2)]
private noncomputable def witnessNoise (s : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if s then WithLp.toLp 2 ![1 / 2, -(1 / 2)] else WithLp.toLp 2 ![-(1 / 2), 1 / 2]

private noncomputable def witnessState :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (witnessW₀, 0)
  | t + 1, s =>
      let w := (witnessState t s).1
      let mNext := ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) • (witnessState t s).2 +
        (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) • (w + witnessNoise s)
      (EuclideanSpace.softThreshold (1 / 3) (w - (1 / 3 : ℝ) • mNext), mNext)

private noncomputable def witnessW (t : ℕ) (s : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (witnessState t s).1

private noncomputable def witnessG (t : ℕ) (s : Bool) : EuclideanSpace ℝ (Fin 2) :=
  witnessW t s + witnessNoise s

private lemma witnessW_zero (s : Bool) : witnessW 0 s = witnessW₀ := rfl

private lemma witnessM_zero (s : Bool) : (witnessState 0 s).2 = 0 := rfl

private lemma witnessM_succ (t : ℕ) (s : Bool) :
    (witnessState (t + 1) s).2 = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) • (witnessState t s).2 +
      (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) • witnessG t s := rfl

private lemma witnessW_succ (t : ℕ) (s : Bool) :
    witnessW (t + 1) s = EuclideanSpace.softThreshold (1 / 3)
      (witnessW t s - (1 / 3 : ℝ) • (witnessState (t + 1) s).2) := rfl

private lemma witnessState_snd_eq_momentum (t : ℕ) (s : Bool) :
    (witnessState t s).2 =
      proxGenMomentum (fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) (fun k ↦ witnessG k s) t := by
  induction t with
  | zero => rw [proxGenMomentum_zero]; rfl
  | succ k ih => rw [witnessM_succ, proxGenMomentum_succ, ih]

private lemma witnessNoise_norm_sq (s : Bool) : ‖witnessNoise s‖ ^ 2 = 1 / 2 := by
  cases s <;> { rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [witnessNoise]; norm_num }

private lemma witnessNoise_norm_le (s : Bool) : ‖witnessNoise s‖ ≤ 1 := by
  have hsq : ‖witnessNoise s‖ ^ 2 ≤ 1 ^ 2 := by rw [witnessNoise_norm_sq]; norm_num
  nlinarith [norm_nonneg (witnessNoise s)]

private lemma witness_coord_bounds (t : ℕ) (s : Bool) (i : Fin 2) :
    |witnessW t s i| ≤ 1 / 2 ∧ |(witnessState t s).2 i| ≤ 1 := by
  induction t with
  | zero =>
      fin_cases i
      · simp [witnessW_zero, witnessW₀, witnessM_zero]
      · simp [witnessW_zero, witnessW₀, witnessM_zero]
  | succ k ih =>
      have hξ : |witnessNoise s i| ≤ 1 / 2 := by
        cases s <;> fin_cases i <;> simp [witnessNoise]
      have hg_k : |witnessG k s i| ≤ 1 := by
        rw [witnessG, PiLp.add_apply]
        linarith [abs_add_le (witnessW k s i) (witnessNoise s i), ih.1]
      have hρ0 : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
      have hρ1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
        have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hm_next : |(witnessState (k + 1) s).2 i| ≤ 1 := by
        rw [witnessM_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul]
        have habs1 : |(1 / 2 * (1 / 2) ^ k) * (witnessState k s).2 i| =
            (1 / 2 * (1 / 2) ^ k) * |(witnessState k s).2 i| := by
          rw [abs_mul, abs_of_nonneg hρ0]
        have habs2 : |(1 - 1 / 2 * (1 / 2) ^ k) * witnessG k s i| =
            (1 - 1 / 2 * (1 / 2) ^ k) * |witnessG k s i| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hρ1)]
        calc |(1 / 2 * (1 / 2) ^ k) * (witnessState k s).2 i +
              (1 - 1 / 2 * (1 / 2) ^ k) * witnessG k s i|
            ≤ |(1 / 2 * (1 / 2) ^ k) * (witnessState k s).2 i| +
              |(1 - 1 / 2 * (1 / 2) ^ k) * witnessG k s i| := abs_add_le _ _
          _ = (1 / 2 * (1 / 2) ^ k) * |(witnessState k s).2 i| +
              (1 - 1 / 2 * (1 / 2) ^ k) * |witnessG k s i| := by rw [habs1, habs2]
          _ ≤ (1 / 2 * (1 / 2) ^ k) * 1 + (1 - 1 / 2 * (1 / 2) ^ k) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left ih.2 hρ0)
                (mul_le_mul_of_nonneg_left hg_k (sub_nonneg.2 hρ1))
          _ = 1 := by ring
      have hy : |witnessW k s i - (1 / 3 : ℝ) * (witnessState (k + 1) s).2 i| ≤ 5 / 6 := by
        have h1 : |(1 / 3 : ℝ) * (witnessState (k + 1) s).2 i| =
            (1 / 3 : ℝ) * |(witnessState (k + 1) s).2 i| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        linarith [abs_sub (witnessW k s i) ((1 / 3 : ℝ) * (witnessState (k + 1) s).2 i), ih.1]
      have hw_next : |witnessW (k + 1) s i| ≤ 1 / 2 := by
        rw [witnessW_succ, EuclideanSpace.softThreshold_apply,
          Real.abs_softThreshold (by norm_num), PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        exact max_le (by linarith) (by norm_num)
      exact ⟨hw_next, hm_next⟩

private lemma witnessW_norm_le (t : ℕ) (s : Bool) : ‖witnessW t s‖ ≤ 1 := by
  have hsq : ‖witnessW t s‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 2, ‖witnessW t s i‖ ^ 2
        ≤ ∑ _i : Fin 2, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (witness_coord_bounds t s i).1 2
      _ ≤ 1 ^ 2 := by norm_num
  nlinarith [norm_nonneg (witnessW t s)]

private lemma witnessG_norm_le (t : ℕ) (s : Bool) : ‖witnessG t s‖ ≤ 2 := by
  calc ‖witnessG t s‖ = ‖witnessW t s + witnessNoise s‖ := rfl
    _ ≤ ‖witnessW t s‖ + ‖witnessNoise s‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (witnessW_norm_le t s) (witnessNoise_norm_le s)
    _ = 2 := by norm_num

private lemma witness_inexact_subproblem_gen (wPrev mNext : EuclideanSpace ℝ (Fin 2))
    {εTol : ℝ} (hε : 0 ≤ εTol) :
    SatisfiesInexactSubproblem
      (proxGenSubproblemObj witnessReg wPrev mNext 1 (fun _ ↦ 3))
      wPrev (EuclideanSpace.softThreshold (1 / 3) (wPrev - (1 / 3 : ℝ) • mNext)) εTol := by
  set wNext := EuclideanSpace.softThreshold (1 / 3) (wPrev - (1 / 3 : ℝ) • mNext)
  rw [satisfiesInexactSubproblem_iff]
  refine ⟨⟨0, ?_, by simpa using hε⟩, ?_⟩
  · rw [proxGenSubproblemObj_def,
      VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad
        (proxGenSmoothPart_hasLipschitzGrad wPrev mNext 1 (fun _ ↦ 3))]
    rw [show witnessReg = fun z ↦ (Optimization.weightedL1 (1 : ℝ) z : EReal) from rfl,
      VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
        (Optimization.convexOn_weightedL1 zero_le_one),
      Optimization.mem_subdifferential_weightedL1_iff zero_le_one]
    let x := wPrev - (1 / 3 : ℝ) • mNext
    have hwNext : wNext = EuclideanSpace.softThreshold (1 / 3) x := rfl
    have hcoord : ∀ k : Fin 2,
        (0 - proxGenSmoothGrad wPrev mNext 1 (fun _ ↦ 3) wNext) k =
          3 * (x k - Real.softThreshold (1 / 3) (x k)) := fun k ↦ by
      rw [hwNext]
      simp only [PiLp.sub_apply, PiLp.zero_apply, proxGenSmoothGrad_apply, PiLp.add_apply,
        PiLp.smul_apply, diagLin_apply, Pi.smul_apply, smul_eq_mul, inv_one, one_mul,
        EuclideanSpace.softThreshold_apply, x]
      ring
    refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hcoord k, abs_mul, abs_of_nonneg (by norm_num)]
      have hshrink : |x k - Real.softThreshold (1 / 3) (x k)| ≤ 1 / 3 := by
        rw [abs_sub_comm]
        exact Real.abs_softThreshold_sub_self_le (by norm_num) (x k)
      linarith
    · rw [hwNext, EuclideanSpace.softThreshold_apply] at hk
      have hgt : (1 / 3 : ℝ) < x k := (Real.softThreshold_pos_iff (by norm_num)).mp hk
      rw [hcoord k, Real.softThreshold_of_ge (by norm_num) hgt.le]
      ring
    · rw [hwNext, EuclideanSpace.softThreshold_apply] at hk
      have hlt : x k < -(1 / 3 : ℝ) := (Real.softThreshold_neg_iff (by norm_num)).mp hk
      rw [hcoord k, Real.softThreshold_of_le_neg (by norm_num) hlt.le]
      ring
  · simp only [proxGenSubproblemObj_apply, witnessReg, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hgap := EuclideanSpace.proximal_gap_softThreshold (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (wPrev - (1 / 3 : ℝ) • mNext) wPrev
    have hsq_exp : ‖wPrev - (1 / 3 : ℝ) • mNext - wNext‖ ^ 2 =
        ‖wNext - wPrev‖ ^ 2 + (2 / 3 : ℝ) * ⟪mNext, wNext - wPrev⟫ +
          (1 / 9 : ℝ) * ‖mNext‖ ^ 2 := by
      have hsub1 : wPrev - (1 / 3 : ℝ) • mNext - wNext =
          -(wNext - wPrev) + -((1 / 3 : ℝ) • mNext) := by abel
      rw [hsub1, norm_add_sq_real, norm_neg, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num), inner_neg_left, inner_neg_right, inner_smul_right,
        real_inner_comm]
      ring
    have hsq_rhs : ‖wPrev - (1 / 3 : ℝ) • mNext - wPrev‖ ^ 2 = (1 / 9 : ℝ) * ‖mNext‖ ^ 2 := by
      have hsub2 : wPrev - (1 / 3 : ℝ) • mNext - wPrev = -((1 / 3 : ℝ) • mNext) := by abel
      rw [hsub2, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    have hdiag_eq : ⟪wNext - wPrev, diagLin (fun _ ↦ (3 : ℝ)) (wNext - wPrev)⟫ =
        3 * ‖wNext - wPrev‖ ^ 2 := by
      rw [diagLin_const, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [proxGenSmoothPart_apply, proxGenSmoothPart_apply, sub_self, map_zero, inner_zero_right,
      mul_zero, add_zero, hdiag_eq, Optimization.weightedL1_def, Optimization.weightedL1_def,
      one_mul, one_mul, mul_one]
    change (1 / 2 : ℝ) * ‖wPrev - (1 / 3 : ℝ) • mNext - wNext‖ ^ 2 +
        (1 / 3 : ℝ) * ∑ j : Fin 2, |wNext j| + (1 / 2 : ℝ) * ‖wPrev - wNext‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖wPrev - (1 / 3 : ℝ) • mNext - wPrev‖ ^ 2 +
        (1 / 3 : ℝ) * ∑ j : Fin 2, |wPrev j| at hgap
    rw [hsq_exp, hsq_rhs, inner_sub_right] at hgap
    linarith [sq_nonneg ‖wPrev - wNext‖]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` over the fair-coin probability space
`Bool` with nonsmooth `ℓ₁` regularization, `1`-Lipschitz-smooth quadratic loss, and nonzero
bounded Rademacher gradient noise, satisfying all hypotheses of `proxGen_convergence_rate`,
`proxGen_convergence_rate_lintegral`, and `proxGen_convergence_rate_of_isOuterSemicontinuousOn`,
lower semicontinuity of `infDist 0 (∂F ·)`, and non-degenerate stochastic trajectories. -/
theorem proxGen_joint_witness :
    ∃ (μ : Measure Bool) (G W : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
      let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun w ↦ (Optimization.weightedL1 1 w : EReal)
      let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 2)]
      let ρ : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t
      let εSeq : ℕ → ℝ := fun t ↦ 1 / 2 ^ (t + 1)
      let P : ℕ → Bool → Fin 2 → ℝ := fun _ _ _ ↦ 3
      IsProbabilityMeasure μ ∧
      IsProxGenTrajectory μ ψ w₀ (fun _ ↦ 1) ρ εSeq P G W ∧
      ProxGenSmoothLowerBounded 1 0 f id ψ w₀ ∧
      ProxGenUnbiasedBoundedVar μ 1 (fun _ ↦ 1) id G W ∧
      ProxGenBoundedIteratesAndGrads μ (1 / 2) (1 / 2) 2 2 ρ G W ∧
      ProxGenUpperPrecond μ (1 / 3) (fun _ ↦ 1) P ∧
      ProxGenLowerPrecondStep μ 3 1 (fun _ ↦ 1) P ∧
      Summable (fun t ↦ εSeq t ^ 2) ∧
      LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ Metric.infDist 0
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) x)) ∧
      W 0 true ≠ 0 ∧ W 1 true ≠ W 0 true ∧ W 1 true ≠ W 1 false := by
  refine ⟨witnessMeasure, witnessG, witnessW, ?_⟩
  have hprob : IsProbabilityMeasure witnessMeasure := by
    refine ⟨?_⟩
    rw [witnessMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have htraj : IsProxGenTrajectory witnessMeasure witnessReg witnessW₀ (fun _ ↦ 1)
      (fun t ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) (fun t ↦ 1 / 2 ^ (t + 1)) (fun _ _ _ ↦ 3)
      witnessG witnessW :=
    { init_eq := fun _ ↦ rfl
      measurable_W := fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable
      eps_nonneg := fun _ ↦ by positivity
      inexact := fun t ↦ Filter.Eventually.of_forall fun s ↦ by
        rw [witnessW_succ, witnessState_snd_eq_momentum (t + 1) s]
        exact witness_inexact_subproblem_gen _ _ (by positivity) }
  have hC1 : ProxGenSmoothLowerBounded 1 0 witnessSmooth id witnessReg witnessW₀ :=
    { L_pos := by norm_num
      smooth_f := TauCeti.hasLipschitzGrad_half_norm_sq
      proper_psi := Optimization.isProper_weightedL1_ereal 1
      dom_init := EReal.coe_ne_top _
      lower_bound := fun w _ ↦ by
        rw [realCompositeObjective_apply, witnessSmooth, witnessReg, EReal.toReal_coe]
        exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
          (Optimization.weightedL1_nonneg zero_le_one w) }
  have hC2 : ProxGenUnbiasedBoundedVar witnessMeasure 1 (fun _ ↦ 1) id witnessG witnessW :=
    { sigma_nonneg := by norm_num
      batch_pos := fun _ ↦ by norm_num
      integrable_G := fun _ ↦ Integrable.of_finite
      integrable_grad := fun _ ↦ Integrable.of_finite
      unbiased := fun t ↦ by
        have hsum : ∫ s, witnessNoise s ∂witnessMeasure = 0 := by
          simp only [witnessMeasure, integral_smul_measure, integral_count, Fintype.sum_bool]
          ext i; fin_cases i <;> simp [witnessNoise]
        have heq : (fun s ↦ witnessG t s) = fun s ↦ witnessW t s + witnessNoise s := rfl
        rw [heq, integral_add Integrable.of_finite Integrable.of_finite, hsum, add_zero]; rfl
      memLp_noise := fun _ ↦ MemLp.of_bound (Integrable.of_finite).aestronglyMeasurable 1
        (ae_of_all _ fun s ↦ by
          rw [id_eq, witnessG, add_sub_cancel_left]; exact witnessNoise_norm_le s)
      var_le := fun _ ↦ by
        simp only [witnessMeasure, integral_smul_measure, integral_count, Fintype.sum_bool,
          id_eq, witnessG, add_sub_cancel_left, one_pow, div_one, witnessNoise_norm_sq]
        norm_num }
  have hC3 : ProxGenBoundedIteratesAndGrads witnessMeasure (1 / 2) (1 / 2) 2 2
      (fun t ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) witnessG witnessW :=
    { rho0_nonneg := by norm_num
      rho0_lt_one := by norm_num
      mu_nonneg := by norm_num
      mu_lt_one := by norm_num
      D_pos := by norm_num
      G_pos := by norm_num
      rho_eq := fun _ ↦ rfl
      step_le := fun t ↦ Filter.Eventually.of_forall fun s ↦
        (norm_sub_le _ _).trans (by linarith [witnessW_norm_le (t + 1) s, witnessW_norm_le t s])
      grad_le := fun t ↦ Filter.Eventually.of_forall fun s ↦ witnessG_norm_le t s }
  have hC4 :
      ProxGenUpperPrecond witnessMeasure (1 / 3) (fun _ ↦ 1) (fun _ _ (_ : Fin 2) ↦ 3) :=
    { gamma_pos := by norm_num
      precond_upper := fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ by norm_num }
  have hC5 :
      ProxGenLowerPrecondStep witnessMeasure 3 1 (fun _ ↦ 1) (fun _ _ (_ : Fin 2) ↦ 3) :=
    { delta_pos := by norm_num
      eta_pos := fun _ ↦ by norm_num
      eta_le := fun _ ↦ by norm_num
      precond_lower := fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ by norm_num }
  have hε : Summable fun t ↦ (1 / 2 ^ (t + 1) : ℝ) ^ 2 := by
    have heq : (fun t : ℕ ↦ (1 / 2 ^ (t + 1) : ℝ) ^ 2) =
        fun t ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t := by
      ext t
      induction t with
      | zero => norm_num
      | succ k ih =>
          have hstep : (1 / 2 ^ (k + 1 + 1) : ℝ) ^ 2 =
              (1 / 4 : ℝ) * (1 / 2 ^ (k + 1) : ℝ) ^ 2 := by
            rw [pow_succ (2 : ℝ) (k + 1), one_div, one_div, mul_inv, mul_pow]
            ring
          rw [hstep, ih, pow_succ]
          ring
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hlsc : LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Metric.infDist 0
        (VariationalAnalysis.innerLimitingSubdiff
          (compositeObjective witnessSmooth witnessReg) x)) := by
    refine lowerSemicontinuous_infDist_zero_of_isOuterSemicontinuousOn ?_ ?_
    · exact isOuterSemicontinuousOn_innerLimitingSubdiff_compositeObjective
        TauCeti.hasLipschitzGrad_half_norm_sq
        (isOuterSemicontinuousOn_innerLimitingSubdiff_coe_of_continuous
          (Optimization.continuous_weightedL1 1))
    · intro x
      obtain ⟨ξ, hξ⟩ := Optimization.exists_mem_subdifferential_weightedL1 zero_le_one x
      refine ⟨x + ξ, ?_⟩
      rw [compositeObjective_def, show witnessSmooth = fun w ↦ ‖w‖ ^ 2 / 2 from rfl,
        VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad
          TauCeti.hasLipschitzGrad_half_norm_sq, id_eq, add_sub_cancel_left]
      rwa [show witnessReg = fun z ↦ (Optimization.weightedL1 (1 : ℝ) z : EReal) from rfl,
        VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
          (Optimization.convexOn_weightedL1 zero_le_one)]
  have hW1_t : witnessW 1 true 0 = 0 := by
    rw [witnessW_succ, witnessState_snd_eq_momentum, proxGenMomentum_succ, proxGenMomentum_zero,
      witnessW_zero, witnessG, witnessW_zero]
    simp [witnessW₀, witnessNoise, EuclideanSpace.softThreshold_apply, Real.softThreshold_def]
    norm_num
  have hW1_f : witnessW 1 false 0 = 1 / 6 := by
    rw [witnessW_succ, witnessState_snd_eq_momentum, proxGenMomentum_succ, proxGenMomentum_zero,
      witnessW_zero, witnessG, witnessW_zero]
    simp [witnessW₀, witnessNoise, EuclideanSpace.softThreshold_apply, Real.softThreshold_def]
    norm_num
  have hW0_t : witnessW 0 true 0 = 1 / 2 := by simp [witnessW_zero, witnessW₀]
  have hne0 : witnessW 0 true ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hW0_t] at h0; norm_num at h0
  have hne1 : witnessW 1 true ≠ witnessW 0 true := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hW1_t, hW0_t] at h0; norm_num at h0
  have hne2 : witnessW 1 true ≠ witnessW 1 false := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hW1_t, hW1_f] at h0; norm_num at h0
  exact ⟨hprob, htraj, hC1, hC2, hC3, hC4, hC5, hε, hlsc, hne0, hne1, hne2⟩

end JointWitness

end Papers.arxiv_2403_14398

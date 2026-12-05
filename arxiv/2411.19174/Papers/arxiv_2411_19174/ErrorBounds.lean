module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerstin Schneider, Helene Krieg,
   Dimitri Nowak, and Karl-Heinz Küfer, "An Adaptive Three-Stage Algorithm For Solving
   Adjustable Min-Max-Regret Problems", arXiv:2411.19174 (v1),
   https://arxiv.org/abs/2411.19174.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19174.Convergence
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Order-`p` Error Estimates, Interior Regret, and Intended-Domain Instantiations

Formalization of the order-`p` solution error bounds and asymptotic convergence rates (Definition
3.8 and Theorem 3.9), the Section 3.2 interior worst-case regret witness, the Theorem 3.9 equation
(61) proof-step counterexample on a constrained instance (`m = 2`), and a non-degenerate 2D
adjustable intended-domain instantiation for Kerstin Schneider, Helene Krieg, Dimitri Nowak, and
Karl-Heinz Küfer, *An Adaptive Three-Stage Algorithm For Solving Adjustable Min-Max-Regret
Problems* (`arXiv:2411.19174v1`).

## Mathematical content

- **Order-`p` error estimates and convex uniqueness
  (Definition 3.8 / `\label{eq:solution_of_order_p}`, line 550 of `main.tex`, and Theorem 3.9,
  lines 560–650 of `main.tex`)**:
  Local error estimate `dist πk πStar ≤ ((R(πk) - R_dot(πk)) / c) ^ (1 / p)` for Stage-1 optimal
  rules `πk ∈ V` fulfilling the Stage-2 feasibility criterion (`dist_le_of_isSolutionOfOrder`,
  `dist_le_of_isSolutionOfOrder_of_convex`), the `(1 / c)` bound for `c ≤ 1`
  (`dist_le_inv_mul_rpow_of_le_one`), extension to a global growth constant on compact `F^*` under
  uniqueness (`exists_global_order_bound_of_unique`), convexity of `toVec '' P.canonicalXPi N`,
  `toVec '' P.feasibleSet`, and `v ↦ P.maxRegret (ofVec v)`, automatic global optimality
  (`isGlobalOptimal_of_isSolutionOfOrder_of_convex`) and uniqueness
  (`eq_of_isSolutionOfOrder_of_convex`) of order-`p` solutions, and Theorem 3.9 Parts 1 & 2 under
  Section 2 convexity (`exists_const_dist_le_inv_mul_rpow_of_convex`,
  `eventually_dist_le_rpow_of_isSolutionOfOrder_of_convex`).
- **Interior worst-case regret witness (Section 3.2, `main.tex` lines 667–668)**:
  1D convex problem `interiorMaxRegretProblem` (`m = 2`) whose worst-case regret is uniquely
  maximized at the interior scenario `0 ∉ P.UExtr` (`interior_maxRegret_not_in_UExtr`).
- **Theorem 3.9 equation (61) proof-step counterexample (`main.tex` line 600)**:
  Constrained convex quadratic problem `orderTwoErratumProblem` (`n_x = 1, n_u = 1, m = 2`) with
  `c = 4 > 1, p = 2` refuting the `(1 / c) (δ^k)^{1/p}` intermediate step for the unmodified
  Definition 3.8 constant `c` (`orderTwo_proof_step_inv_c_counterexample`).
- **Non-degenerate 2D adjustable intended-domain instantiation**:
  Constrained 2D quadratic problem `twoDimOrderTwoProblem` (`n_x = 2, n_u = 2, m = 2`) with
  genuinely adjustable optimal policy `twoDimOptimalRule` (`x(u) = u`) of order `2`, jointly
  instantiating `exists_isThreeStageTrace_of_finite`, `convergence_threeStage_of_convex`, and
  Theorem 3.9 Parts 1 & 2 (`twoDimOrderTwo_instantiation`).

## Main declarations

- `AdjustableMinMaxRegretProblem.dist_le_of_isSolutionOfOrder`,
  `AdjustableMinMaxRegretProblem.dist_le_of_isSolutionOfOrder_of_convex`,
  `AdjustableMinMaxRegretProblem.dist_le_inv_mul_rpow_of_le_one`
- `AdjustableMinMaxRegretProblem.exists_global_order_bound_of_unique`,
  `AdjustableMinMaxRegretProblem.eventually_dist_le_rpow_of_unique_isSolutionOfOrder`
- `AdjustableMinMaxRegretProblem.convex_toVec_canonicalXPi`,
  `AdjustableMinMaxRegretProblem.convex_toVec_feasibleSet`,
  `AdjustableMinMaxRegretProblem.convexOn_maxRegret_ofVec`
- `AdjustableMinMaxRegretProblem.isGlobalOptimal_of_isSolutionOfOrder_of_convex`,
  `AdjustableMinMaxRegretProblem.eq_of_isSolutionOfOrder_of_convex`
- `AdjustableMinMaxRegretProblem.exists_const_dist_le_inv_mul_rpow_of_convex`,
  `AdjustableMinMaxRegretProblem.eventually_dist_le_rpow_of_isSolutionOfOrder_of_convex`
- `Papers.arxiv_2411_19174.interiorMaxRegretProblem`,
  `Papers.arxiv_2411_19174.interior_maxRegret_not_in_UExtr`
- `Papers.arxiv_2411_19174.orderTwoErratumProblem`,
  `Papers.arxiv_2411_19174.orderTwo_proof_step_inv_c_counterexample`
- `Papers.arxiv_2411_19174.twoDimOrderTwoProblem`,
  `Papers.arxiv_2411_19174.twoDimOptimalRule`,
  `Papers.arxiv_2411_19174.twoDimOrderTwo_instantiation`

## Source correspondence

- `main.tex` (`arXiv:2411.19174v1`):
  - Definition 3.8 (`\label{eq:solution_of_order_p}`, line 550) & Theorem 3.9 (lines 560–650):
    `dist_le_of_isSolutionOfOrder`, `dist_le_of_isSolutionOfOrder_of_convex`,
    `dist_le_inv_mul_rpow_of_le_one`, `exists_global_order_bound_of_unique`,
    `eventually_dist_le_rpow_of_unique_isSolutionOfOrder`, `convex_toVec_canonicalXPi`,
    `convex_toVec_feasibleSet`, `convexOn_maxRegret_ofVec`,
    `isGlobalOptimal_of_isSolutionOfOrder_of_convex`, `eq_of_isSolutionOfOrder_of_convex`,
    `exists_const_dist_le_inv_mul_rpow_of_convex`,
    `eventually_dist_le_rpow_of_isSolutionOfOrder_of_convex`, `twoDimOrderTwoProblem`,
    `twoDimOptimalRule`, `twoDimOrderTwo_instantiation`.
  - Section 3.2 (lines 667–668): `interiorMaxRegretProblem`, `interior_maxRegret_not_in_UExtr`.

## Formalization Notes

In the proof of Theorem 3.9, equation (61) (`main.tex` line 600 of `arXiv:2411.19174v1`; see also
line 605), dividing `c ‖π^k - π*‖^p ≤ δ^k` by the Definition 3.8 constant `c > 0` and taking `p`-th
roots yields `c^{-1/p} (δ^k)^{1/p}` rather than `(1 / c) (δ^k)^{1/p}` when `p = 2` and `c > 1`
(`orderTwo_proof_step_inv_c_counterexample`), while the existential statement of Theorem 3.9(1)
(`∃ c₀ > 0, ... ≤ (1 / c₀) (δ^k)^{1/p}`) holds under the Section 2 convexity assumptions by taking
`c₀ = min 1 c'` on compact convex `F^*` (`exists_const_dist_le_inv_mul_rpow_of_convex`; see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19174

open Set Metric Filter
open scoped Matrix Topology BigOperators

/-! ### 1. Order-`p` Error Estimates and Convex Uniqueness -/

namespace AdjustableMinMaxRegretProblem

variable {n_x n_u m : ℕ} (P : AdjustableMinMaxRegretProblem n_x n_u m)

/-- Local error estimate for an order-`p` global minimizer (`p ≥ 1`): if `c * dist π πStar ^ p ≤
P.maxRegret π - P.maxRegret πStar` for all `π ∈ V ∩ P.feasibleSet` with `c > 0`, and `πk ∈ V` is a
discretized optimal rule on `Udot ⊆ P.U` satisfying the feasibility criterion at a max-infeasibility
maximizer `uFeas`, then
`dist πk πStar ≤ ((P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c) ^ ((1 : ℝ) / p)`. -/
theorem dist_le_of_isSolutionOfOrder
    {p : ℕ} (hp : 1 ≤ p) {πStar : AffineDecisionRule n_x n_u} {c : ℝ} (hc : 0 < c)
    {V : Set (AffineDecisionRule n_x n_u)}
    (hgrowth : ∀ π ∈ V ∩ P.feasibleSet, c * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar)
    (hopt_star : P.IsGlobalOptimal πStar)
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_sub : Udot ⊆ P.U)
    {πk : AffineDecisionRule n_x n_u} (hπk_V : πk ∈ V) (hopt_k : P.IsDiscretizedOptimal Udot πk)
    {uFeas : EuclideanSpace ℝ (Fin n_u)} (hmaxFeas : P.IsMaxInfeasibilitySol πk uFeas)
    (hcrit : P.SatisfiesFeasibilityCriterion πk uFeas) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hphi_cont : ContinuousOn P.optimalValue P.U) :
    dist πk πStar ≤
      ((P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hπk_feas : πk ∈ P.feasibleSet := P.mem_feasibleSet_iff.mpr
    ⟨(P.mem_discretizedFeasibleSet_iff.mp hopt_k.1).1,
      P.forall_isFeasibleAt_of_feasibilityCriterion hmaxFeas hcrit⟩
  have hlow := P.discretizedMaxRegret_le_maxRegret_global hU_ne hU_sub hf_cont hmap hphi_cont
    hopt_k hopt_star
  have h1 : c * dist πk πStar ^ p ≤ P.maxRegret πk - P.maxRegret πStar :=
    hgrowth πk ⟨hπk_V, hπk_feas⟩
  have h3 : dist πk πStar ^ p ≤ (P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c :=
    (le_div_iff₀' hc).mpr (by linarith)
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)).ne'
  calc dist πk πStar
      = (dist πk πStar ^ (p : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) := by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp_ne, Real.rpow_one]
    _ = (dist πk πStar ^ p) ^ ((1 : ℝ) / (p : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ ((P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg dist_nonneg p) h3 (by positivity)

/-- Local order-`p` error estimate on compact convex `P.X` with nonempty lower-level feasible sets
on `P.U`: discharges continuity of `P.optimalValue` automatically and bounds
`dist πk πStar ≤ ((P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c) ^ ((1 : ℝ) / p)`. -/
theorem dist_le_of_isSolutionOfOrder_of_convex
    (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {p : ℕ} (hp : 1 ≤ p) {πStar : AffineDecisionRule n_x n_u} {c : ℝ} (hc : 0 < c)
    {V : Set (AffineDecisionRule n_x n_u)}
    (hgrowth : ∀ π ∈ V ∩ P.feasibleSet, c * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar)
    (hopt_star : P.IsGlobalOptimal πStar)
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_sub : Udot ⊆ P.U)
    {πk : AffineDecisionRule n_x n_u} (hπk_V : πk ∈ V) (hopt_k : P.IsDiscretizedOptimal Udot πk)
    {uFeas : EuclideanSpace ℝ (Fin n_u)} (hmaxFeas : P.IsMaxInfeasibilitySol πk uFeas)
    (hcrit : P.SatisfiesFeasibilityCriterion πk uFeas) :
    dist πk πStar ≤
      ((P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c) ^ ((1 : ℝ) / (p : ℝ)) :=
  P.dist_le_of_isSolutionOfOrder hp hc hgrowth hopt_star hU_ne hU_sub hπk_V hopt_k hmaxFeas hcrit
    hf_cont hmap (P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne)

/-- Local order-`p` error estimate with prefactor `1 / c` when `0 < c ≤ 1`: for `p ≥ 1`,
`dist πk πStar ≤ (1 / c) * (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / p)`. -/
theorem dist_le_inv_mul_rpow_of_le_one
    {p : ℕ} (hp : 1 ≤ p) {πStar : AffineDecisionRule n_x n_u} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {V : Set (AffineDecisionRule n_x n_u)}
    (hgrowth : ∀ π ∈ V ∩ P.feasibleSet, c * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar)
    (hopt_star : P.IsGlobalOptimal πStar)
    {Udot : Set (EuclideanSpace ℝ (Fin n_u))} (hU_ne : Udot.Nonempty) (hU_sub : Udot ⊆ P.U)
    {πk : AffineDecisionRule n_x n_u} (hπk_V : πk ∈ V) (hopt_k : P.IsDiscretizedOptimal Udot πk)
    {uFeas : EuclideanSpace ℝ (Fin n_u)} (hmaxFeas : P.IsMaxInfeasibilitySol πk uFeas)
    (hcrit : P.SatisfiesFeasibilityCriterion πk uFeas) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U) :
    dist πk πStar ≤
      (1 / c) * (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hbase := P.dist_le_of_isSolutionOfOrder hp hc hgrowth hopt_star hU_ne hU_sub hπk_V
    hopt_k hmaxFeas hcrit hf_cont hmap hphi_cont
  have hπk_feas : πk ∈ P.feasibleSet := P.mem_feasibleSet_iff.mpr
    ⟨(P.mem_discretizedFeasibleSet_iff.mp hopt_k.1).1,
      P.forall_isFeasibleAt_of_feasibilityCriterion hmaxFeas hcrit⟩
  have hgap_nonneg : 0 ≤ P.maxRegret πk - P.discretizedMaxRegret Udot πk := by
    have h1 := hgrowth πk ⟨hπk_V, hπk_feas⟩
    have h2 : 0 ≤ c * dist πk πStar ^ p := mul_nonneg hc.le (pow_nonneg dist_nonneg p)
    have h3 := P.discretizedMaxRegret_le_maxRegret_global hU_ne hU_sub hf_cont hmap hphi_cont
      hopt_k hopt_star
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hdiv_eq : ((P.maxRegret πk - P.discretizedMaxRegret Udot πk) / c) ^ ((1 : ℝ) / (p : ℝ)) =
      (1 / c) ^ ((1 : ℝ) / (p : ℝ)) *
        (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / (p : ℝ)) := by
    rw [div_eq_mul_one_div, mul_comm, Real.mul_rpow (by positivity) hgap_nonneg]
  have hrpow_le : (1 / c) ^ ((1 : ℝ) / (p : ℝ)) ≤ 1 / c := by
    calc (1 / c) ^ ((1 : ℝ) / (p : ℝ))
        ≤ (1 / c) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ((one_le_div hc).mpr hc1)
          ((div_le_one hp_pos).mpr (by exact_mod_cast hp))
      _ = 1 / c := Real.rpow_one _
  exact hbase.trans (hdiv_eq.trans_le
    (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hgap_nonneg _)))

/-- Global order-`p` growth on compact `P.feasibleSet` under unique global optimality: if `πStar`
satisfies `P.IsSolutionOfOrder p πStar` and every `π ∈ P.feasibleSet` with
`P.maxRegret π ≤ P.maxRegret πStar` equals `πStar`, then there exists a global constant `c' > 0`
such that `c' * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar` on `P.feasibleSet`. -/
theorem exists_global_order_bound_of_unique
    (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U)
    {p : ℕ} {πStar : AffineDecisionRule n_x n_u} (horder : P.IsSolutionOfOrder p πStar)
    (huniq : ∀ π ∈ P.feasibleSet, P.maxRegret π ≤ P.maxRegret πStar → π = πStar) :
    ∃ c' > 0, ∀ π ∈ P.feasibleSet, c' * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar := by
  rcases horder with ⟨hπStar_feas, c, hc_pos, V, hV_nhds, hV_bound⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let K : Set (AffineDecisionRule n_x n_u) := P.feasibleSet \ Metric.ball πStar r
  have hF_comp : IsCompact P.feasibleSet := P.isCompact_feasibleSet hXPi_comp
  by_cases hK_ne : K.Nonempty
  · have hmaxReg_cont := P.continuousOn_maxRegret hle hXPi_comp
      (P.continuousOn_regret hf_cont hmap hphi_cont)
    have hdiff_cont : ContinuousOn (fun π ↦ P.maxRegret π - P.maxRegret πStar) K :=
      (hmaxReg_cont.mono fun π (hπ : π ∈ K) ↦ (P.mem_feasibleSet_iff.mp hπ.1).1).sub
        continuousOn_const
    obtain ⟨π₀, hπ₀_K, hπ₀_min⟩ := (hF_comp.diff Metric.isOpen_ball).exists_isMinOn hK_ne hdiff_cont
    have hgap_pos : 0 < P.maxRegret π₀ - P.maxRegret πStar := by
      have hne : π₀ ≠ πStar := fun heq ↦ hπ₀_K.2 (heq ▸ Metric.mem_ball_self hr_pos)
      by_contra hle0; exact hne (huniq π₀ hπ₀_K.1 (by linarith))
    obtain ⟨π₁, _, hπ₁_max⟩ :=
      hF_comp.exists_isMaxOn ⟨πStar, hπStar_feas⟩ (continuous_id.dist continuous_const).continuousOn
    let D : ℝ := max 1 (dist π₁ πStar)
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    let c' : ℝ := min c ((P.maxRegret π₀ - P.maxRegret πStar) / D ^ p)
    refine ⟨c', lt_min hc_pos (div_pos hgap_pos (pow_pos hD_pos p)), fun π hπ ↦ ?_⟩
    by_cases hball : π ∈ Metric.ball πStar r
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg dist_nonneg p)).trans
        (hV_bound π ⟨hr_ball hball, hπ⟩)
    · have hpow_le : dist π πStar ^ p ≤ D ^ p :=
        pow_le_pow_left₀ dist_nonneg ((hπ₁_max hπ).trans (le_max_right 1 _)) p
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg dist_nonneg p)).trans
        ((mul_le_mul_of_nonneg_left hpow_le
          (div_nonneg hgap_pos.le (pow_nonneg hD_pos.le p))).trans
          ((div_mul_cancel₀ _ (pow_pos hD_pos p).ne').trans_le (hπ₀_min ⟨hπ, hball⟩)))
  · refine ⟨c, hc_pos, fun π hπ ↦ hV_bound π ⟨hr_ball ?_, hπ⟩⟩
    by_contra hnb; exact hK_ne ⟨π, hπ, hnb⟩

/-- Asymptotic iterate convergence rate for a unique order-`p` solution (`p ≥ 1`): along any
three-stage execution trace in compact `P.XPi`, for every `δ > 0` there exists `k' ∈ ℕ` such that
`dist (πSeq k) πStar ≤ δ ^ ((1 : ℝ) / p)` for all `k ≥ k'`. -/
theorem eventually_dist_le_rpow_of_unique_isSolutionOfOrder
    (hle : P.uMin ≤ P.uMax) (hXPi_comp : IsCompact P.XPi) (hf_cont : ContinuousOn P.f P.X)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))} {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)} (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {p : ℕ} (hp : 1 ≤ p) {πStar : AffineDecisionRule n_x n_u} (horder : P.IsSolutionOfOrder p πStar)
    (huniq : ∀ π ∈ P.feasibleSet, P.maxRegret π ≤ P.maxRegret πStar → π = πStar)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k' : ℕ, ∀ k ≥ k', dist (πSeq k) πStar ≤ δ ^ ((1 : ℝ) / (p : ℝ)) := by
  have hopt_star : P.IsGlobalOptimal πStar := by
    refine ⟨horder.1, fun π hπ ↦ ?_⟩
    have hmaxReg_cont :=
      P.continuousOn_maxRegret hle hXPi_comp (P.continuousOn_regret hf_cont hmap hphi_cont)
    obtain ⟨πmin, hπmin_F, hπmin⟩ := (P.isCompact_feasibleSet hXPi_comp).exists_isMinOn
      ⟨πStar, horder.1⟩ (hmaxReg_cont.mono fun π' hq ↦ (P.mem_feasibleSet_iff.mp hq).1)
    exact (huniq πmin hπmin_F (hπmin horder.1)) ▸ hπmin hπ
  obtain ⟨c', hc'_pos, hglobal⟩ :=
    P.exists_global_order_bound_of_unique hle hXPi_comp hf_cont hmap hphi_cont horder huniq
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (P.eventually_satisfiesFeasibilityCriterion h)
  obtain ⟨K₂, hK₂⟩ := P.tendsto_regret_gap_zero_stage3 hXPi_comp hf_cont hmap hphi_cont h (c' * δ)
    (mul_pos hc'_pos hδ)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hcrit := hK₁ k ((le_max_left K₁ K₂).trans hk)
  have hgap := hK₂ k ((le_max_right K₁ K₂).trans hk) hcrit
  have hmaxReg := h.stage3_feasible_branch k hcrit
  have hπk_XPi : πSeq k ∈ P.XPi := (P.mem_discretizedFeasibleSet_iff.mp (h.stage1_opt k).1).1
  have hbdd_U : BddAbove (P.regret (πSeq k) '' P.U) :=
    ((isCompact_intervalUncertaintySet P.uMin P.uMax).image_of_continuousOn
      (P.continuousOn_regret_right hπk_XPi hf_cont hmap hphi_cont)).bddAbove
  have hsup_eq : P.maxRegret (πSeq k) = P.regret (πSeq k) (uSeq k) := by
    rw [P.maxRegret_def]
    refine le_antisymm (csSup_le ⟨_, uSeq k, hmaxReg.1, rfl⟩ ?_)
      (le_csSup hbdd_U ⟨uSeq k, hmaxReg.1, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact hmaxReg.2 hu
  have hbound := P.dist_le_of_isSolutionOfOrder hp hc'_pos (fun π hπ ↦ hglobal π hπ.2) hopt_star
    (h.Udot_nonempty k) (h.Udot_subset_U k) (Set.mem_univ (πSeq k)) (h.stage1_opt k)
    (h.stage2_maxInfeas k) hcrit hf_cont hmap hphi_cont
  have hdiv_le : (P.maxRegret (πSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k)) / c' ≤ δ := by
    rw [div_le_iff₀ hc'_pos, hsup_eq]; linarith [hgap.2]
  have hgap_nn : 0 ≤ (P.maxRegret (πSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k)) / c' :=
    div_nonneg (by rw [hsup_eq]; exact hgap.1) hc'_pos.le
  exact hbound.trans (Real.rpow_le_rpow hgap_nn hdiv_le (by positivity))

private lemma eval_ofVec_combo (v₁ v₂ : EuclideanSpace ℝ (Fin n_x ⊕ (Fin n_x × Fin n_u)))
    (a b : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    (AffineDecisionRule.ofVec (a • v₁ + b • v₂)).eval u =
      a • (AffineDecisionRule.ofVec v₁).eval u + b • (AffineDecisionRule.ofVec v₂).eval u := by
  ext i
  simp only [AffineDecisionRule.eval_apply, AffineDecisionRule.ofVec_constPart_apply,
    AffineDecisionRule.ofVec_linearPart_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin n_u, (a * v₁ (Sum.inr (i, j)) + b * v₂ (Sum.inr (i, j))) * u j =
      a * (∑ j : Fin n_u, v₁ (Sum.inr (i, j)) * u j) +
        b * (∑ j : Fin n_u, v₂ (Sum.inr (i, j)) * u j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- When `P.X` is convex, the flattened vector image `AffineDecisionRule.toVec '' P.canonicalXPi N`
of the bounded-adjustment parameter set is convex. -/
theorem convex_toVec_canonicalXPi {N : ℝ} (hX_conv : Convex ℝ P.X) :
    Convex ℝ (AffineDecisionRule.toVec '' P.canonicalXPi N) := by
  rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b ha hb hab
  rcases P.mem_canonicalXPi_iff.mp hπ₁ with ⟨hπ₁_lin, hπ₁_map⟩
  rcases P.mem_canonicalXPi_iff.mp hπ₂ with ⟨hπ₂_lin, hπ₂_map⟩
  refine ⟨AffineDecisionRule.ofVec (a • π₁.toVec + b • π₂.toVec),
    P.mem_canonicalXPi_iff.mpr ⟨fun i j ↦ ?_, fun u hu ↦ ?_⟩, AffineDecisionRule.toVec_ofVec _⟩
  · simp only [AffineDecisionRule.ofVec_linearPart_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, AffineDecisionRule.toVec_apply_inr]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      linarith [mul_le_mul_of_nonneg_left (hπ₁_lin i j) ha,
        mul_le_mul_of_nonneg_left (hπ₂_lin i j) hb, show a * N + b * N = N by
          rw [← add_mul, hab, one_mul]])
  · rw [eval_ofVec_combo, AffineDecisionRule.ofVec_toVec, AffineDecisionRule.ofVec_toVec]
    exact hX_conv (hπ₁_map u hu) (hπ₂_map u hu) ha hb hab

/-- Convexity of the flattened feasible set `AffineDecisionRule.toVec '' P.feasibleSet` whenever
`AffineDecisionRule.toVec '' P.XPi` is convex. -/
theorem convex_toVec_feasibleSet
    (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi)) :
    Convex ℝ (AffineDecisionRule.toVec '' P.feasibleSet) := by
  rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b ha hb hab
  rcases P.mem_feasibleSet_iff.mp hπ₁ with ⟨hπ₁_XPi, hπ₁_feas⟩
  rcases P.mem_feasibleSet_iff.mp hπ₂ with ⟨hπ₂_XPi, hπ₂_feas⟩
  obtain ⟨π, hπ_XPi, hπ_vec⟩ := hXPi_conv ⟨π₁, hπ₁_XPi, rfl⟩ ⟨π₂, hπ₂_XPi, rfl⟩ ha hb hab
  refine ⟨π, P.mem_feasibleSet_iff.mpr ⟨hπ_XPi, fun u hu ↦ P.isFeasibleAt_iff.mpr fun j ↦ ?_⟩,
    hπ_vec⟩
  have hπ_eq : π = AffineDecisionRule.ofVec (a • π₁.toVec + b • π₂.toVec) := by
    rw [← hπ_vec, AffineDecisionRule.ofVec_toVec]
  have heval : π.eval u = a • π₁.eval u + b • π₂.eval u := by
    rw [hπ_eq, eval_ofVec_combo, AffineDecisionRule.ofVec_toVec, AffineDecisionRule.ofVec_toVec]
  have hmul : (P.A *ᵥ (π.eval u).ofLp) j =
      a * (P.A *ᵥ (π₁.eval u).ofLp) j + b * (P.A *ᵥ (π₂.eval u).ofLp) j := by
    rw [heval]; simp only [Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hmul]
  linarith [mul_le_mul_of_nonneg_left ((P.isFeasibleAt_iff.mp (hπ₁_feas u hu)) j) ha,
    mul_le_mul_of_nonneg_left ((P.isFeasibleAt_iff.mp (hπ₂_feas u hu)) j) hb,
    show a * P.rhs u j + b * P.rhs u j = P.rhs u j by rw [← add_mul, hab, one_mul]]

/-- Convexity of `v ↦ P.maxRegret (AffineDecisionRule.ofVec v)` on
`AffineDecisionRule.toVec '' P.XPi` when `P.f` is convex and continuous on `P.X` and
`P.optimalValue` is continuous on `P.U`. -/
theorem convexOn_maxRegret_ofVec
    (hle : P.uMin ≤ P.uMax) (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi))
    (hf_cont : ContinuousOn P.f P.X) (hf_conv : ConvexOn ℝ P.X P.f)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U) :
    ConvexOn ℝ (AffineDecisionRule.toVec '' P.XPi)
      (fun v ↦ P.maxRegret (AffineDecisionRule.ofVec v)) := by
  refine ⟨hXPi_conv, ?_⟩
  rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b ha hb hab
  obtain ⟨π, _, hπ_vec⟩ := hXPi_conv ⟨π₁, hπ₁, rfl⟩ ⟨π₂, hπ₂, rfl⟩ ha hb hab
  have hπ_eq : AffineDecisionRule.ofVec (a • π₁.toVec + b • π₂.toVec) = π := by
    rw [← hπ_vec, AffineDecisionRule.ofVec_toVec]
  dsimp only [smul_eq_mul]
  rw [hπ_eq, AffineDecisionRule.ofVec_toVec, AffineDecisionRule.ofVec_toVec, P.maxRegret_def]
  have hU_comp : IsCompact P.U := isCompact_intervalUncertaintySet P.uMin P.uMax
  have hbdd₁ : BddAbove (P.regret π₁ '' P.U) := (hU_comp.image_of_continuousOn
    (P.continuousOn_regret_right hπ₁ hf_cont hmap hphi_cont)).bddAbove
  have hbdd₂ : BddAbove (P.regret π₂ '' P.U) := (hU_comp.image_of_continuousOn
    (P.continuousOn_regret_right hπ₂ hf_cont hmap hphi_cont)).bddAbove
  refine csSup_le ((intervalUncertaintySet_nonempty hle).image _) fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_
  have heval : π.eval u = a • π₁.eval u + b • π₂.eval u := by
    rw [← hπ_eq, eval_ofVec_combo, AffineDecisionRule.ofVec_toVec, AffineDecisionRule.ofVec_toVec]
  have hf_ineq : P.f (π.eval u) ≤ a * P.f (π₁.eval u) + b * P.f (π₂.eval u) := by
    rw [heval]; exact hf_conv.2 (hmap π₁ hπ₁ u hu) (hmap π₂ hπ₂ u hu) ha hb hab
  have hreg_ineq : P.regret π u ≤ a * P.regret π₁ u + b * P.regret π₂ u := by
    simp only [P.regret_def, P.objectiveInPi_def]
    linarith [show P.optimalValue u = a * P.optimalValue u + b * P.optimalValue u by
      rw [← add_mul, hab, one_mul]]
  have hsup₁ : P.regret π₁ u ≤ P.maxRegret π₁ := P.maxRegret_def π₁ ▸ le_csSup hbdd₁ ⟨u, hu, rfl⟩
  have hsup₂ : P.regret π₂ u ≤ P.maxRegret π₂ := P.maxRegret_def π₂ ▸ le_csSup hbdd₂ ⟨u, hu, rfl⟩
  exact hreg_ineq.trans
    (add_le_add (mul_le_mul_of_nonneg_left hsup₁ ha) (mul_le_mul_of_nonneg_left hsup₂ hb))

private lemma maxRegret_lt_of_isSolutionOfOrder_of_convex
    (hle : P.uMin ≤ P.uMax) (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi))
    (hf_cont : ContinuousOn P.f P.X) (hf_conv : ConvexOn ℝ P.X P.f)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U)
    {p : ℕ} {πStar : AffineDecisionRule n_x n_u} (horder : P.IsSolutionOfOrder p πStar)
    {π : AffineDecisionRule n_x n_u} (hπ : π ∈ P.feasibleSet) (hne : π ≠ πStar) :
    P.maxRegret πStar < P.maxRegret π := by
  rcases horder with ⟨hπStar_feas, c, hc_pos, V, hV_nhds, hV_bound⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  have hd_pos : 0 < dist π πStar := dist_pos.mpr hne
  let t : ℝ := min (1 / 2) (r / (2 * dist π πStar))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have h1t_nn : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2) (r / (2 * dist π πStar))]
  obtain ⟨π_t, hπ_t_feas, hπ_t_vec⟩ := (P.convex_toVec_feasibleSet hXPi_conv)
    ⟨π, hπ, rfl⟩ ⟨πStar, hπStar_feas, rfl⟩ ht_pos.le h1t_nn (by ring)
  have hdist_t : dist π_t πStar = t * dist π πStar := by
    rw [AffineDecisionRule.dist_eq_norm_toVec, hπ_t_vec, AffineDecisionRule.dist_eq_norm_toVec]
    have hvec : t • π.toVec + (1 - t) • πStar.toVec - πStar.toVec =
        t • (π.toVec - πStar.toVec) := by rw [sub_smul, one_smul, smul_sub]; abel
    rw [hvec, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hπ_t_ball : π_t ∈ Metric.ball πStar r := Metric.mem_ball.mpr (hdist_t.trans_lt
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le).trans_lt (by
      have hd_ne : dist π πStar ≠ 0 := hd_pos.ne'
      have heq : (r / (2 * dist π πStar)) * dist π πStar = r / 2 := by field_simp
      linarith)))
  have hgrowth_t := hV_bound π_t ⟨hr_ball hπ_t_ball, hπ_t_feas⟩
  have hπ_t_eq : π_t = AffineDecisionRule.ofVec (t • π.toVec + (1 - t) • πStar.toVec) := by
    rw [← hπ_t_vec, AffineDecisionRule.ofVec_toVec]
  have hineq := (P.convexOn_maxRegret_ofVec hle hXPi_conv hf_cont hf_conv hmap hphi_cont).2
    ⟨π, (P.mem_feasibleSet_iff.mp hπ).1, rfl⟩
    ⟨πStar, (P.mem_feasibleSet_iff.mp hπStar_feas).1, rfl⟩ ht_pos.le h1t_nn (by ring)
  simp only [AffineDecisionRule.ofVec_toVec, smul_eq_mul] at hineq; rw [← hπ_t_eq] at hineq
  have hpos_lhs : 0 < c * dist π_t πStar ^ p :=
    mul_pos hc_pos (pow_pos (by rw [hdist_t]; exact mul_pos ht_pos hd_pos) p)
  by_contra hnot_lt
  linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (show P.maxRegret π - P.maxRegret πStar ≤ 0 by
    linarith)]

/-- Global optimality of any local order-`p` solution under convexity: when `P.f` is convex on
`P.X` and `AffineDecisionRule.toVec '' P.XPi` is convex, every `πStar` satisfying
`P.IsSolutionOfOrder p πStar` is a global optimal solution `P.IsGlobalOptimal πStar`. -/
theorem isGlobalOptimal_of_isSolutionOfOrder_of_convex
    (hle : P.uMin ≤ P.uMax) (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi))
    (hf_cont : ContinuousOn P.f P.X) (hf_conv : ConvexOn ℝ P.X P.f)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U)
    {p : ℕ} {πStar : AffineDecisionRule n_x n_u} (horder : P.IsSolutionOfOrder p πStar) :
    P.IsGlobalOptimal πStar := ⟨horder.1, fun π hπ ↦ by
  by_cases hne : π = πStar
  · subst hne; exact le_rfl
  · exact (P.maxRegret_lt_of_isSolutionOfOrder_of_convex hle hXPi_conv hf_cont hf_conv hmap
      hphi_cont horder hπ hne).le⟩

/-- Uniqueness of order-`p` minimizers under convexity: when `P.f` is convex on `P.X` and
`AffineDecisionRule.toVec '' P.XPi` is convex, any `πStar` satisfying `P.IsSolutionOfOrder p πStar`
is the unique global minimizer on `P.feasibleSet`. -/
theorem eq_of_isSolutionOfOrder_of_convex
    (hle : P.uMin ≤ P.uMax) (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi))
    (hf_cont : ContinuousOn P.f P.X) (hf_conv : ConvexOn ℝ P.X P.f)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X) (hphi_cont : ContinuousOn P.optimalValue P.U)
    {p : ℕ} {πStar : AffineDecisionRule n_x n_u} (horder : P.IsSolutionOfOrder p πStar)
    {π : AffineDecisionRule n_x n_u} (hπ : π ∈ P.feasibleSet)
    (hle_reg : P.maxRegret π ≤ P.maxRegret πStar) : π = πStar := by
  by_contra hne
  exact (P.maxRegret_lt_of_isSolutionOfOrder_of_convex hle hXPi_conv hf_cont hf_conv hmap
    hphi_cont horder hπ hne).not_ge hle_reg

/-- Global `(1 / c)` error bound under compactness and convexity: if `πStar` satisfies
`P.IsSolutionOfOrder p πStar` with `p ≥ 1`, then there exists a global constant `c > 0` such that
for every nonempty discretization `Udot ⊆ P.U` and every discretized optimal rule `πk` fulfilling
the feasibility criterion at a max-infeasibility maximizer `uFeas`,
`dist πk πStar ≤ (1 / c) * (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / p)`. -/
theorem exists_const_dist_le_inv_mul_rpow_of_convex
    (hle : P.uMin ≤ P.uMax) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi) (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi))
    (hf_cont : ContinuousOn P.f P.X) (hf_conv : ConvexOn ℝ P.X P.f)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {p : ℕ} (hp : 1 ≤ p) {πStar : AffineDecisionRule n_x n_u}
    (horder : P.IsSolutionOfOrder p πStar) :
    ∃ c > 0, ∀ (Udot : Set (EuclideanSpace ℝ (Fin n_u))),
      Udot.Nonempty → Udot ⊆ P.U →
      ∀ (πk : AffineDecisionRule n_x n_u) (uFeas : EuclideanSpace ℝ (Fin n_u)),
        P.IsDiscretizedOptimal Udot πk → P.IsMaxInfeasibilitySol πk uFeas →
        P.SatisfiesFeasibilityCriterion πk uFeas →
        dist πk πStar ≤
          (1 / c) * (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hphi_cont := P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne
  have hopt_star := P.isGlobalOptimal_of_isSolutionOfOrder_of_convex hle hXPi_conv hf_cont hf_conv
    hmap hphi_cont horder
  have huniq : ∀ π ∈ P.feasibleSet, P.maxRegret π ≤ P.maxRegret πStar → π = πStar :=
    fun _ hπ hle_r ↦ P.eq_of_isSolutionOfOrder_of_convex hle hXPi_conv hf_cont hf_conv hmap
      hphi_cont horder hπ hle_r
  obtain ⟨c', hc'_pos, hglobal⟩ :=
    P.exists_global_order_bound_of_unique hle hXPi_comp hf_cont hmap hphi_cont horder huniq
  let c₀ : ℝ := min 1 c'
  have hc₀_global : ∀ π ∈ Set.univ ∩ P.feasibleSet,
      c₀ * dist π πStar ^ p ≤ P.maxRegret π - P.maxRegret πStar := fun π hπ ↦
    (mul_le_mul_of_nonneg_right (min_le_right 1 c') (pow_nonneg dist_nonneg p)).trans
      (hglobal π hπ.2)
  refine ⟨c₀, lt_min zero_lt_one hc'_pos,
    fun Udot hU_ne hU_sub πk uFeas hopt_k hmaxFeas hcrit ↦ ?_⟩
  exact P.dist_le_inv_mul_rpow_of_le_one hp (lt_min zero_lt_one hc'_pos) (min_le_left 1 c')
    hc₀_global hopt_star hU_ne hU_sub (Set.mem_univ πk) hopt_k hmaxFeas hcrit hf_cont hmap hphi_cont

/-- Asymptotic order-`p` iterate convergence under compactness and convexity: if `πStar` satisfies
`P.IsSolutionOfOrder p πStar` with `p ≥ 1`, then along any adaptive three-stage execution trace,
for every `δ > 0` there exists `k' ∈ ℕ` such that `dist (πSeq k) πStar ≤ δ ^ ((1 : ℝ) / p)` for
all `k ≥ k'`. -/
theorem eventually_dist_le_rpow_of_isSolutionOfOrder_of_convex
    (hle : P.uMin ≤ P.uMax) (hX_comp : IsCompact P.X) (hX_conv : Convex ℝ P.X)
    (hXPi_comp : IsCompact P.XPi) (hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi))
    (hf_cont : ContinuousOn P.f P.X) (hf_conv : ConvexOn ℝ P.X P.f)
    (hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X)
    (hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty)
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin n_u))} {πSeq : ℕ → AffineDecisionRule n_x n_u}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin n_u)} (h : P.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {p : ℕ} (hp : 1 ≤ p) {πStar : AffineDecisionRule n_x n_u}
    (horder : P.IsSolutionOfOrder p πStar) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k' : ℕ, ∀ k ≥ k', dist (πSeq k) πStar ≤ δ ^ ((1 : ℝ) / (p : ℝ)) := by
  have hphi_cont := P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont hF_ne
  have huniq : ∀ π ∈ P.feasibleSet, P.maxRegret π ≤ P.maxRegret πStar → π = πStar :=
    fun _ hπ hle_r ↦ P.eq_of_isSolutionOfOrder_of_convex hle hXPi_conv hf_cont hf_conv hmap
      hphi_cont horder hπ hle_r
  exact P.eventually_dist_le_rpow_of_unique_isSolutionOfOrder hle hXPi_comp hf_cont hmap hphi_cont
    h hp horder huniq hδ

end AdjustableMinMaxRegretProblem

/-! ### 2. Interior Worst-Case Regret Witness -/

/-- One-dimensional convex adjustable min-max-regret problem (`X = [0, 1]`, `U = [-1, 1]`,
`f(x) = x`, constraints `-x ≤ u` and `-x ≤ -u`, i.e., `x ≥ |u|`) whose lower-level optimal value
is `φ(u) = |u|` and for which the feasible rule `π ≡ 1` attains its strict worst-case regret
uniquely at the interior point `u = 0 ∉ UExtr`. -/
noncomputable def interiorMaxRegretProblem : AdjustableMinMaxRegretProblem 1 1 2 where
  X := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  f x := x 0
  A := Matrix.of fun _ _ ↦ -1
  bConst := ![0, 0]
  bLinear := Matrix.of fun j _ ↦ if j = 0 then 1 else -1
  uMin := ![-1]
  uMax := ![1]
  XPi := {π | (∀ i j, |π.linearPart i j| ≤ 1) ∧
    ∀ u ∈ intervalUncertaintySet ![-1] ![1], 0 ≤ π.eval u 0 ∧ π.eval u 0 ≤ 1}

/-- On `interiorMaxRegretProblem`, `X` is compact and convex, `f` is continuous and convex, every
scenario `u ∈ U = [-1, 1]` has a nonempty lower-level feasible set, and for the globally feasible
decision rule `π ≡ 1` the worst-case regret maximizer is the interior scenario `0 ∉ UExtr`, with
strictly smaller regret at every extremal scenario `v ∈ UExtr`. -/
theorem interior_maxRegret_not_in_UExtr :
    let P := interiorMaxRegretProblem
    let π : AffineDecisionRule 1 1 :=
      { constPart := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1], linearPart := 0 }
    let u₀ : EuclideanSpace ℝ (Fin 1) := 0
    IsCompact P.X ∧ Convex ℝ P.X ∧ ConvexOn ℝ P.X P.f ∧ ContinuousOn P.f P.X ∧
      (∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) ∧
      π ∈ P.feasibleSet ∧ P.IsMaxRegretSol π u₀ ∧ u₀ ∉ P.UExtr ∧
      (∀ v ∈ P.UExtr, P.regret π v < P.regret π u₀) := by
  intro P π u₀
  have hX_eq : P.X = intervalUncertaintySet ![0] ![1] := by
    ext x; simp only [P, interiorMaxRegretProblem, mem_intervalUncertaintySet_iff,
      Fin.forall_fin_one, Matrix.cons_val_zero, Set.mem_ofPred_eq]
  have hX_comp : IsCompact P.X := hX_eq ▸ isCompact_intervalUncertaintySet ![0] ![1]
  have hX_conv : Convex ℝ P.X := hX_eq ▸ convex_intervalUncertaintySet ![0] ![1]
  have hf_cont : Continuous P.f := PiLp.continuous_apply 2 _ 0
  have hf_conv : ConvexOn ℝ P.X P.f :=
    ⟨hX_conv, fun _ _ _ _ _ _ _ _ _ ↦ by simp [P, interiorMaxRegretProblem, smul_eq_mul]⟩
  have hF_iff : ∀ u x : EuclideanSpace ℝ (Fin 1),
      x ∈ P.lowerLevelFeasible u ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ |u 0| ≤ x 0 := fun u x ↦ by
    simp only [AdjustableMinMaxRegretProblem.mem_lowerLevelFeasible_iff, P,
      interiorMaxRegretProblem, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
      AdjustableMinMaxRegretProblem.rhs_apply, Fin.forall_fin_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, _, _⟩ ↦ ⟨hx, abs_le'.mpr ⟨by linarith, by linarith⟩⟩,
      fun ⟨hx, habs⟩ ↦ by have h' := abs_le'.mp habs; exact ⟨hx, by linarith, by linarith⟩⟩
  have hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty := fun u hu ↦ by
    have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
      simpa only [P, interiorMaxRegretProblem, Matrix.cons_val_zero] using (P.mem_U_iff.mp hu) 0
    exact ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![|u 0|], (hF_iff _ _).mpr (by simp [abs_le.mpr hu0])⟩
  have hphi_eq : ∀ u ∈ P.U, P.optimalValue u = |u 0| := fun u hu ↦ by
    have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
      simpa only [P, interiorMaxRegretProblem, Matrix.cons_val_zero] using (P.mem_U_iff.mp hu) 0
    rw [AdjustableMinMaxRegretProblem.optimalValue_def]
    exact le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact ((hF_iff u x).mp hx).1.1⟩
        ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![|u 0|],
          (hF_iff _ _).mpr (by simp [abs_le.mpr hu0]), by simp [P, interiorMaxRegretProblem]⟩)
      (le_csInf ((hF_ne u hu).image P.f) (by rintro _ ⟨x, hx, rfl⟩; exact ((hF_iff u x).mp hx).2))
  have hπ_eval : ∀ u, π.eval u 0 = 1 := fun u ↦ by simp [π, AffineDecisionRule.eval_apply]
  have hπ_feas : π ∈ P.feasibleSet := P.mem_feasibleSet_iff.mpr
    ⟨⟨fun _ _ ↦ by simp [π], fun u _ ↦ by rw [hπ_eval]; norm_num⟩, fun u hu ↦ by
      rw [P.isFeasibleAt_iff]
      have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 := by
        simpa only [P, interiorMaxRegretProblem, Matrix.cons_val_zero] using (P.mem_U_iff.mp hu) 0
      have hx : π.eval u ∈ P.lowerLevelFeasible u := (hF_iff u (π.eval u)).mpr
        ⟨by rw [hπ_eval]; norm_num, by rw [hπ_eval]; exact abs_le.mpr hu0⟩
      exact (P.mem_lowerLevelFeasible_iff.mp hx).2⟩
  have hreg_eq : ∀ u ∈ P.U, P.regret π u = 1 - |u 0| := fun u hu ↦ by
    rw [P.regret_def, P.objectiveInPi_def, hphi_eq u hu]
    change (π.eval u) 0 - |u 0| = 1 - |u 0|; rw [hπ_eval u]
  have hu₀_U : u₀ ∈ P.U := by
    rw [P.mem_U_iff]; intro i; fin_cases i; simp [u₀, P, interiorMaxRegretProblem]
  have hmax : P.IsMaxRegretSol π u₀ := ⟨hu₀_U, fun u hu ↦ by
    change P.regret π u ≤ P.regret π u₀; rw [hreg_eq u hu, hreg_eq u₀ hu₀_U]
    have h0 : u₀ 0 = 0 := rfl; rw [h0, abs_zero, sub_zero]; linarith [abs_nonneg (u 0)]⟩
  have hu₀_not_ext : u₀ ∉ P.UExtr := by
    rw [P.UExtr_def, mem_extremalScenarios_iff]
    rintro ⟨_, hext⟩; have h := hext 0; simp [u₀, P, interiorMaxRegretProblem] at h
  have hstrict : ∀ v ∈ P.UExtr, P.regret π v < P.regret π u₀ := fun v hv ↦ by
    rw [P.UExtr_def, mem_extremalScenarios_iff] at hv
    have hv_U : v ∈ P.U := by rw [P.U_def]; exact hv.1
    rw [hreg_eq v hv_U, hreg_eq u₀ hu₀_U]
    have h0 : u₀ 0 = 0 := rfl; rw [h0, abs_zero, sub_zero]
    have hv_ext := hv.2 0
    simp only [P, interiorMaxRegretProblem, Matrix.cons_val_zero] at hv_ext
    rcases hv_ext with hv1 | hv1 <;> rw [hv1] <;> norm_num
  exact ⟨hX_comp, hX_conv, hf_conv, hf_cont.continuousOn, hF_ne, hπ_feas, hmax, hu₀_not_ext,
    hstrict⟩

/-! ### 3. Constrained Order-2 Counterexample and 2D Intended-Domain Instantiation -/

/-- Constrained 1D convex quadratic problem (`X = [-1, 1]`, `U = [-1, 1]`, `f(x) = 4 x²`, `m = 2`
with linear constraints `x ≤ 1` and `-x ≤ 1`), on which `π* = 0` satisfies the global order-`2`
growth inequality `4 * dist π π* ^ 2 ≤ R(π) - R(π*)` with `c = 4 > 1`. -/
noncomputable def orderTwoErratumProblem : AdjustableMinMaxRegretProblem 1 1 2 where
  X := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
  f x := 4 * (x 0) ^ 2
  A := Matrix.of fun j _ ↦ if j = 0 then 1 else -1
  bConst := ![1, 1]
  bLinear := 0
  uMin := ![-1]
  uMax := ![1]
  XPi := {π | (∀ i j, |π.linearPart i j| ≤ 1) ∧
    ∀ u ∈ intervalUncertaintySet ![-1] ![1], -1 ≤ π.eval u 0 ∧ π.eval u 0 ≤ 1}

private lemma orderTwoErratum_optimalValue_eq (u : EuclideanSpace ℝ (Fin 1)) :
    orderTwoErratumProblem.optimalValue u = 0 := by
  have h0_F : ∀ w, (0 : EuclideanSpace ℝ (Fin 1)) ∈ orderTwoErratumProblem.lowerLevelFeasible w :=
    fun w ↦ by
      rw [orderTwoErratumProblem.mem_lowerLevelFeasible_iff]
      refine ⟨by change -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num, ?_⟩
      rw [Fin.forall_fin_two]; simp [orderTwoErratumProblem, Matrix.mulVec, dotProduct]
  rw [orderTwoErratumProblem.optimalValue_def]
  exact le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact mul_nonneg (by norm_num) (sq_nonneg _)⟩
      ⟨0, h0_F u, by simp [orderTwoErratumProblem]⟩)
    (le_csInf ⟨orderTwoErratumProblem.f 0, 0, h0_F u, rfl⟩
      (by rintro _ ⟨_, _, rfl⟩; exact mul_nonneg (by norm_num) (sq_nonneg _)))

private lemma orderTwoErratum_regret_eq (π : AffineDecisionRule 1 1)
    (u : EuclideanSpace ℝ (Fin 1)) :
    orderTwoErratumProblem.regret π u = 4 * (π.constPart 0 + π.linearPart 0 0 * u 0) ^ 2 := by
  rw [orderTwoErratumProblem.regret_def, orderTwoErratumProblem.objectiveInPi_def,
    orderTwoErratum_optimalValue_eq u, sub_zero]
  simp [orderTwoErratumProblem, AffineDecisionRule.eval_apply]

private lemma orderTwoErratum_bddAbove (π : AffineDecisionRule 1 1) :
    BddAbove (orderTwoErratumProblem.regret π '' orderTwoErratumProblem.U) := by
  refine ⟨4 * (|π.constPart 0| + |π.linearPart 0 0|) ^ 2, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_⟩
  rw [orderTwoErratum_regret_eq]
  have hu_abs : |u 0| ≤ 1 := abs_le.mpr (by
    simpa only [orderTwoErratumProblem, Matrix.cons_val_zero] using
      (orderTwoErratumProblem.mem_U_iff.mp hu) 0)
  have hle : |π.constPart 0 + π.linearPart 0 0 * u 0| ≤ |π.constPart 0| + |π.linearPart 0 0| :=
    (abs_add_le _ _).trans (by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hu_abs (abs_nonneg (π.linearPart 0 0))])
  nlinarith [sq_abs (π.constPart 0 + π.linearPart 0 0 * u 0),
    abs_nonneg (π.constPart 0 + π.linearPart 0 0 * u 0)]

/-- On `orderTwoErratumProblem` (`m = 2`), all compactness, convexity, continuity, and lower-level
feasibility hypotheses hold, `π* = 0` is globally optimal and satisfies `P.IsSolutionOfOrder 2 π*`
with global constant `c = 4 > 1`, and `π^k(u) = u` is an exact discretized optimal rule on
`Udot = {0}` fulfilling the feasibility criterion at `u₁ = 1` with `R(π^k) - R_{Udot}(π^k) = 4`
and `dist π^k π* = 1 > 1 / 2 = (1 / c) * (R(π^k) - R_{Udot}(π^k)) ^ (1 / 2)`. -/
theorem orderTwo_proof_step_inv_c_counterexample :
    let P := orderTwoErratumProblem
    let πStar : AffineDecisionRule 1 1 := { constPart := 0, linearPart := 0 }
    let πk : AffineDecisionRule 1 1 := { constPart := 0, linearPart := Matrix.of fun _ _ ↦ 1 }
    let u₀ : EuclideanSpace ℝ (Fin 1) := 0
    let u₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
    let Udot : Set (EuclideanSpace ℝ (Fin 1)) := {u₀}
    let c : ℝ := 4
    IsCompact P.X ∧ Convex ℝ P.X ∧ IsCompact P.XPi ∧
      Convex ℝ (AffineDecisionRule.toVec '' P.XPi) ∧
      ConvexOn ℝ P.X P.f ∧ ContinuousOn P.f P.X ∧
      (∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty) ∧
      P.IsGlobalOptimal πStar ∧ P.IsSolutionOfOrder 2 πStar ∧
      (∀ π ∈ P.feasibleSet, c * dist π πStar ^ 2 ≤ P.maxRegret π - P.maxRegret πStar) ∧
      Udot.Nonempty ∧ Udot ⊆ P.U ∧ P.IsDiscretizedOptimal Udot πk ∧
      P.IsMaxInfeasibilitySol πk u₁ ∧ P.SatisfiesFeasibilityCriterion πk u₁ ∧
      P.IsMaxRegretSol πk u₁ ∧
      ¬ (dist πk πStar ≤
          (1 / c) * (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / (2 : ℝ))) := by
  intro P πStar πk u₀ u₁ Udot c
  have hX_eq : P.X = intervalUncertaintySet ![-1] ![1] := by
    ext x; simp only [P, orderTwoErratumProblem, mem_intervalUncertaintySet_iff, Fin.forall_fin_one,
      Matrix.cons_val_zero, Set.mem_ofPred_eq]
  have hX_comp : IsCompact P.X := hX_eq ▸ isCompact_intervalUncertaintySet ![-1] ![1]
  have hX_conv : Convex ℝ P.X := hX_eq ▸ convex_intervalUncertaintySet ![-1] ![1]
  have hXPi_eq : P.XPi = P.canonicalXPi 1 := by
    ext π; simp only [P, orderTwoErratumProblem, AdjustableMinMaxRegretProblem.mem_canonicalXPi_iff,
      AdjustableMinMaxRegretProblem.U_def, mem_intervalUncertaintySet_iff, Fin.forall_fin_one,
      Matrix.cons_val_zero, Set.mem_ofPred_eq]
  have hle_u : P.uMin ≤ P.uMax := by intro i; fin_cases i; norm_num [P, orderTwoErratumProblem]
  have hXPi_comp : IsCompact P.XPi := hXPi_eq ▸ P.isCompact_canonicalXPi hX_comp hle_u
  have hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi) :=
    hXPi_eq ▸ P.convex_toVec_canonicalXPi hX_conv
  have hf_cont : Continuous P.f := continuous_const.mul ((PiLp.continuous_apply 2 _ 0).pow 2)
  have hf_conv : ConvexOn ℝ P.X P.f := ⟨hX_conv, fun x _ y _ a b ha hb hab ↦ by
    simp only [P, orderTwoErratumProblem, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 = a * b * (x 0 - y 0) ^ 2 := by
      calc a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2
          = (a + b) * (a * x 0 ^ 2 + b * y 0 ^ 2) - (a * x 0 + b * y 0) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x 0 - y 0) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]⟩
  have hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty := fun u _ ↦ ⟨0, by
    rw [P.mem_lowerLevelFeasible_iff]
    refine ⟨by change -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num, ?_⟩
    rw [Fin.forall_fin_two]; simp [P, orderTwoErratumProblem, Matrix.mulVec, dotProduct]⟩
  let uNeg : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1]
  have hu₀_U : u₀ ∈ P.U := fun i ↦ by fin_cases i; simp [u₀, P, orderTwoErratumProblem]
  have hu₁_U : u₁ ∈ P.U := fun i ↦ by fin_cases i; simp [u₁, P, orderTwoErratumProblem]
  have huNeg_U : uNeg ∈ P.U := fun i ↦ by fin_cases i; simp [uNeg, P, orderTwoErratumProblem]
  have hXPi_feas : ∀ π ∈ P.XPi, π ∈ P.feasibleSet := fun π hπ ↦ by
    refine ⟨hπ, fun u hu ↦ P.isFeasibleAt_iff.mpr ?_⟩
    have hb := hπ.2 u (P.U_def ▸ hu)
    rw [Fin.forall_fin_two]
    simp only [P, orderTwoErratumProblem, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, Fin.sum_univ_one, one_mul, neg_mul,
      AdjustableMinMaxRegretProblem.rhs_apply, Matrix.zero_apply, zero_mul, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hb.2, by linarith [hb.1]⟩
  have hπStar_feas : πStar ∈ P.feasibleSet := hXPi_feas πStar
    ⟨fun _ _ ↦ by simp [πStar], fun u _ ↦ by simp [πStar, AffineDecisionRule.eval_apply]⟩
  have hπk_feas : πk ∈ P.feasibleSet := hXPi_feas πk ⟨fun _ _ ↦ by simp [πk], fun u hu ↦ by
    have hu_b := hu 0; simp only [Matrix.cons_val_zero] at hu_b
    simpa only [πk, AffineDecisionRule.eval_apply, PiLp.zero_apply, Matrix.of_apply,
      Fin.sum_univ_one, one_mul, zero_add] using hu_b⟩
  have hmaxReg_πStar : P.maxRegret πStar = 0 := by
    rw [P.maxRegret_def]
    have himg : P.regret πStar '' P.U = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨u, _, rfl⟩; rw [orderTwoErratum_regret_eq]; simp [πStar],
        by rintro rfl; exact ⟨u₀, hu₀_U, by rw [orderTwoErratum_regret_eq]; simp [πStar]⟩⟩
    rw [himg, csSup_singleton]
  have hopt_star : P.IsGlobalOptimal πStar := ⟨hπStar_feas, fun π _ ↦ by
    change P.maxRegret πStar ≤ P.maxRegret π; rw [hmaxReg_πStar, P.maxRegret_def]
    exact (by rw [orderTwoErratum_regret_eq]; positivity : 0 ≤ P.regret π u₀).trans
      (le_csSup (orderTwoErratum_bddAbove π) ⟨u₀, hu₀_U, rfl⟩)⟩
  have hgrowth : ∀ π ∈ P.feasibleSet, c * dist π πStar ^ 2 ≤ P.maxRegret π - P.maxRegret πStar :=
    fun π _ ↦ by
      rw [hmaxReg_πStar, sub_zero]
      have hdist_sq : dist π πStar ^ 2 = (π.constPart 0) ^ 2 + (π.linearPart 0 0) ^ 2 := by
        rw [AffineDecisionRule.dist_eq_norm_toVec, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Fintype.sum_sum_type, Fintype.sum_prod_type, πStar]
      have hp_le := P.maxRegret_def π ▸ le_csSup (orderTwoErratum_bddAbove π) ⟨u₁, hu₁_U, rfl⟩
      have hm_le := P.maxRegret_def π ▸ le_csSup (orderTwoErratum_bddAbove π) ⟨uNeg, huNeg_U, rfl⟩
      rw [orderTwoErratum_regret_eq] at hp_le hm_le
      simp only [u₁, uNeg, WithLp.equiv_symm_apply, Matrix.cons_val_zero, mul_one, mul_neg]
        at hp_le hm_le
      rw [hdist_sq]; dsimp only [c]
      linarith [show 4 * ((π.constPart 0) ^ 2 + (π.linearPart 0 0) ^ 2) =
        (4 * (π.constPart 0 + π.linearPart 0 0) ^ 2 +
          4 * (π.constPart 0 + -π.linearPart 0 0) ^ 2) / 2 by ring]
  have horder : P.IsSolutionOfOrder 2 πStar :=
    ⟨hπStar_feas, c, by norm_num [c], Set.univ, Filter.univ_mem, fun π hπ ↦ hgrowth π hπ.2⟩
  have hdisc_πk : P.discretizedMaxRegret Udot πk = 0 := by
    rw [P.discretizedMaxRegret_def, show P.regret πk '' Udot = {0} by
      ext r; dsimp only [P]; simp [Udot, orderTwoErratum_regret_eq, πk, u₀], csSup_singleton]
  have hopt_k : P.IsDiscretizedOptimal Udot πk :=
    ⟨P.discretizedFeasibleSet_anti (Set.singleton_subset_iff.mpr hu₀_U) hπk_feas, fun π _ ↦ by
      change P.discretizedMaxRegret Udot πk ≤ P.discretizedMaxRegret Udot π
      rw [hdisc_πk, P.discretizedMaxRegret_def]; dsimp only [P]
      simp only [Udot, Set.image_singleton, csSup_singleton, orderTwoErratum_regret_eq]; positivity⟩
  have hviol_nonpos : ∀ v ∈ P.U, P.maxConstraintViolation πk v ≤ 0 := fun v hv ↦
    (P.maxConstraintViolation_le_iff (by decide)).mpr fun j ↦
      (P.isFeasibleAt_iff_residual.mp ((P.mem_feasibleSet_iff.mp hπk_feas).2 v hv)) j
  have hmaxInfeas : P.IsMaxInfeasibilitySol πk u₁ := ⟨hu₁_U, fun v hv ↦
    (hviol_nonpos v hv).trans ((by simp [P, orderTwoErratumProblem, πk, u₁, Matrix.mulVec,
      dotProduct] : P.constraintResidual πk u₁ 0 = 0) ▸
      P.constraintResidual_le_maxConstraintViolation πk u₁ 0)⟩
  have hmaxReg_sol : P.IsMaxRegretSol πk u₁ := ⟨hu₁_U, fun u hu ↦ by
    change P.regret πk u ≤ P.regret πk u₁; rw [orderTwoErratum_regret_eq, orderTwoErratum_regret_eq]
    have hu_b := (P.mem_U_iff.mp hu) 0
    simp only [P, orderTwoErratumProblem, Matrix.cons_val_zero, πk, PiLp.zero_apply,
      Matrix.of_apply, one_mul, zero_add, u₁, WithLp.equiv_symm_apply] at hu_b ⊢
    nlinarith [hu_b.1, hu_b.2]⟩
  have hmaxReg_πk : P.maxRegret πk = 4 := by
    rw [P.maxRegret_def]
    have hu1_val : P.regret πk u₁ = 4 := by rw [orderTwoErratum_regret_eq]; simp [πk, u₁]
    refine le_antisymm (csSup_le ⟨_, u₁, hu₁_U, rfl⟩ fun _ ⟨u, hu, hEq⟩ ↦
        hEq ▸ (hmaxReg_sol.2 hu).trans_eq hu1_val)
      (hu1_val ▸ le_csSup (orderTwoErratum_bddAbove πk) ⟨u₁, hu₁_U, rfl⟩)
  have hdist_πk : dist πk πStar = 1 := by
    rw [AffineDecisionRule.dist_eq_norm_toVec, EuclideanSpace.norm_eq]
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, πk, πStar]
  have hrefute : ¬ (dist πk πStar ≤
      (1 / c) * (P.maxRegret πk - P.discretizedMaxRegret Udot πk) ^ ((1 : ℝ) / (2 : ℝ))) := by
    rw [hdist_πk, hmaxReg_πk, hdisc_πk]; dsimp only [c]
    have hpow : ((4 : ℝ) - 0) ^ ((1 : ℝ) / (2 : ℝ)) = 2 := by
      rw [sub_zero, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hpow]; norm_num
  exact ⟨hX_comp, hX_conv, hXPi_comp, hXPi_conv, hf_conv, hf_cont.continuousOn, hF_ne, hopt_star,
    horder, hgrowth, Set.singleton_nonempty u₀, Set.singleton_subset_iff.mpr hu₀_U, hopt_k,
    hmaxInfeas, P.satisfiesFeasibilityCriterion_iff.mpr (hviol_nonpos u₁ hu₁_U), hmaxReg_sol,
    hrefute⟩

/-- Two-dimensional constrained quadratic adjustable min-max-regret problem (`n_x = 2, n_u = 2,
m = 2`) with `X = [-2, 2]²`, `U = [0, 1]²`, `f(x) = x₀² + x₁²`, and componentwise demand-covering
constraints `x₀ ≥ u₀ ∧ x₁ ≥ u₁` (`-x_j ≤ -u_j`). -/
noncomputable def twoDimOrderTwoProblem : AdjustableMinMaxRegretProblem 2 2 2 where
  X := intervalUncertaintySet ![-2, -2] ![2, 2]
  f x := (x 0) ^ 2 + (x 1) ^ 2
  A := Matrix.of fun j i ↦ if j = i then -1 else 0
  bConst := ![0, 0]
  bLinear := Matrix.of fun j i ↦ if j = i then -1 else 0
  uMin := ![0, 0]
  uMax := ![1, 1]
  XPi := {π | (∀ i j, |π.linearPart i j| ≤ 2) ∧
    ∀ u ∈ intervalUncertaintySet ![0, 0] ![1, 1],
      π.eval u ∈ intervalUncertaintySet ![-2, -2] ![2, 2]}

/-- Genuinely adjustable optimal affine decision rule `x(u) = u` (`constPart = 0`, `linearPart = 1`)
for `twoDimOrderTwoProblem`. -/
def twoDimOptimalRule : AffineDecisionRule 2 2 where
  constPart := 0
  linearPart := 1

private lemma twoDimOrderTwo_feasible_iff {u x : EuclideanSpace ℝ (Fin 2)} :
    (∀ j : Fin 2, (twoDimOrderTwoProblem.A *ᵥ x.ofLp) j ≤ twoDimOrderTwoProblem.rhs u j) ↔
      u 0 ≤ x 0 ∧ u 1 ≤ x 1 := by
  simp only [twoDimOrderTwoProblem, Fin.forall_fin_two, Fin.isValue, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, neg_mul, one_mul,
    zero_mul, add_zero, zero_add, AdjustableMinMaxRegretProblem.rhs_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_le_neg_iff]

private lemma twoDimOrderTwo_mem_X_of_mem_U {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ intervalUncertaintySet ![0, 0] ![1, 1]) :
    u ∈ intervalUncertaintySet ![-2, -2] ![2, 2] := by
  rw [mem_intervalUncertaintySet_iff, Fin.forall_fin_two] at hu ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hu ⊢
  exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩

private lemma twoDimOrderTwo_optimalValue {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ twoDimOrderTwoProblem.U) :
    twoDimOrderTwoProblem.optimalValue u = (u 0) ^ 2 + (u 1) ^ 2 := by
  let P := twoDimOrderTwoProblem
  have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 := by
    simpa only [P, twoDimOrderTwoProblem, Matrix.cons_val_zero] using (P.mem_U_iff.mp hu) 0
  have hu1 : 0 ≤ u 1 ∧ u 1 ≤ 1 := by
    simpa only [P, twoDimOrderTwoProblem, Matrix.cons_val_one, Matrix.cons_val_zero] using
      (P.mem_U_iff.mp hu) 1
  have hu_F : u ∈ P.lowerLevelFeasible u := P.mem_lowerLevelFeasible_iff.mpr
    ⟨twoDimOrderTwo_mem_X_of_mem_U (P.U_def ▸ hu), twoDimOrderTwo_feasible_iff.mpr ⟨le_rfl, le_rfl⟩⟩
  rw [AdjustableMinMaxRegretProblem.optimalValue_def]
  refine le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; dsimp [twoDimOrderTwoProblem]; positivity⟩
      ⟨u, hu_F, rfl⟩) (le_csInf ⟨P.f u, u, hu_F, rfl⟩ fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_)
  have hx_le := twoDimOrderTwo_feasible_iff.mp (P.mem_lowerLevelFeasible_iff.mp hx).2
  dsimp only [P, twoDimOrderTwoProblem]; nlinarith [hu0.1, hu1.1, hx_le.1, hx_le.2]

private lemma twoDimOrderTwo_regret_eq (π : AffineDecisionRule 2 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ twoDimOrderTwoProblem.U) :
    twoDimOrderTwoProblem.regret π u =
      ((π.eval u) 0) ^ 2 + ((π.eval u) 1) ^ 2 - ((u 0) ^ 2 + (u 1) ^ 2) := by
  rw [twoDimOrderTwoProblem.regret_def, twoDimOrderTwoProblem.objectiveInPi_def,
    twoDimOrderTwo_optimalValue hu]; rfl

private lemma twoDimOrderTwo_growth {π : AffineDecisionRule 2 2}
    (hπ : π ∈ twoDimOrderTwoProblem.feasibleSet)
    (hbdd : BddAbove (twoDimOrderTwoProblem.regret π '' twoDimOrderTwoProblem.U)) :
    (1 / 12 : ℝ) * dist π twoDimOptimalRule ^ 2 ≤ twoDimOrderTwoProblem.maxRegret π := by
  let P := twoDimOrderTwoProblem
  let u00 : EuclideanSpace ℝ (Fin 2) := 0
  let u10 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let u01 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hu00 : u00 ∈ P.U := by
    rw [P.mem_U_iff, Fin.forall_fin_two]; simp [u00, P, twoDimOrderTwoProblem]
  have hu10 : u10 ∈ P.U := by
    rw [P.mem_U_iff, Fin.forall_fin_two]; simp [u10, P, twoDimOrderTwoProblem]
  have hu01 : u01 ∈ P.U := by
    rw [P.mem_U_iff, Fin.forall_fin_two]; simp [u01, P, twoDimOrderTwoProblem]
  have hfeas := (P.mem_feasibleSet_iff.mp hπ).2
  have hf10 := twoDimOrderTwo_feasible_iff.mp (P.isFeasibleAt_iff.mp (hfeas u10 hu10))
  have hf01 := twoDimOrderTwo_feasible_iff.mp (P.isFeasibleAt_iff.mp (hfeas u01 hu01))
  simp only [u10, u01, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    AffineDecisionRule.eval_apply, Fin.sum_univ_two, mul_one, mul_zero, add_zero, zero_add]
    at hf10 hf01
  have hr00 : P.regret π u00 ≤ P.maxRegret π := P.maxRegret_def π ▸ le_csSup hbdd ⟨u00, hu00, rfl⟩
  have hr10 : P.regret π u10 ≤ P.maxRegret π := P.maxRegret_def π ▸ le_csSup hbdd ⟨u10, hu10, rfl⟩
  have hr01 : P.regret π u01 ≤ P.maxRegret π := P.maxRegret_def π ▸ le_csSup hbdd ⟨u01, hu01, rfl⟩
  rw [twoDimOrderTwo_regret_eq π hu00] at hr00
  rw [twoDimOrderTwo_regret_eq π hu10] at hr10
  rw [twoDimOrderTwo_regret_eq π hu01] at hr01
  simp only [u00, u10, u01, PiLp.zero_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, AffineDecisionRule.eval_apply, Fin.sum_univ_two, mul_zero, mul_one,
    add_zero, zero_add] at hr00 hr10 hr01
  have hdist_sq : dist π twoDimOptimalRule ^ 2 =
      (π.constPart 0) ^ 2 + (π.constPart 1) ^ 2 + (π.linearPart 0 0 - 1) ^ 2 +
        (π.linearPart 0 1) ^ 2 + (π.linearPart 1 0) ^ 2 + (π.linearPart 1 1 - 1) ^ 2 := by
    rw [AffineDecisionRule.dist_eq_norm_toVec, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      PiLp.sub_apply, AffineDecisionRule.toVec_apply_inl, AffineDecisionRule.toVec_apply_inr,
      twoDimOptimalRule, PiLp.zero_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      sub_zero, Real.norm_eq_abs, sq_abs]
    ring
  rw [hdist_sq]
  set c0 := π.constPart 0; set c1 := π.constPart 1
  set d00 := π.linearPart 0 0 - 1; set d01 := π.linearPart 0 1
  set d10 := π.linearPart 1 0; set d11 := π.linearPart 1 1 - 1
  have hr00' : c0 ^ 2 + c1 ^ 2 ≤ P.maxRegret π := by linarith
  have hr10' : (c0 + π.linearPart 0 0) ^ 2 + (c1 + d10) ^ 2 - 1 ≤ P.maxRegret π := by linarith
  have hr01' : (c0 + d01) ^ 2 + (c1 + π.linearPart 1 1) ^ 2 - 1 ≤ P.maxRegret π := by linarith
  have hsq10 : (c0 + d00) ^ 2 ≤ (c0 + π.linearPart 0 0) ^ 2 - 1 := by
    have hid : ((c0 + π.linearPart 0 0) ^ 2 - 1) - (c0 + d00) ^ 2 = 2 * (c0 + d00) := by
      dsimp only [d00]; ring
    linarith [show 0 ≤ c0 + d00 by dsimp only [d00]; linarith [hf10.1]]
  have hsq01 : (c1 + d11) ^ 2 ≤ (c1 + π.linearPart 1 1) ^ 2 - 1 := by
    have hid : ((c1 + π.linearPart 1 1) ^ 2 - 1) - (c1 + d11) ^ 2 = 2 * (c1 + d11) := by
      dsimp only [d11]; ring
    linarith [show 0 ≤ c1 + d11 by dsimp only [d11]; linarith [hf01.2]]
  have hcomb : (1 / 2 : ℝ) * (c0 ^ 2 + c1 ^ 2 + d00 ^ 2 + d01 ^ 2 + d10 ^ 2 + d11 ^ 2) ≤
      3 * (c0 ^ 2 + c1 ^ 2) + ((c0 + d00) ^ 2 + (c1 + d10) ^ 2) +
        ((c0 + d01) ^ 2 + (c1 + d11) ^ 2) := by
    have hid : 3 * (c0 ^ 2 + c1 ^ 2) + ((c0 + d00) ^ 2 + (c1 + d10) ^ 2) +
          ((c0 + d01) ^ 2 + (c1 + d11) ^ 2) -
          (1 / 2 : ℝ) * (c0 ^ 2 + c1 ^ 2 + d00 ^ 2 + d01 ^ 2 + d10 ^ 2 + d11 ^ 2) =
        (1 / 2) * (c0 ^ 2 + c1 ^ 2) + 2 * (c0 + d00 / 2) ^ 2 + 2 * (c1 + d10 / 2) ^ 2 +
          2 * (c0 + d01 / 2) ^ 2 + 2 * (c1 + d11 / 2) ^ 2 := by ring
    linarith [show 0 ≤ (1 / 2) * (c0 ^ 2 + c1 ^ 2) + 2 * (c0 + d00 / 2) ^ 2 +
      2 * (c1 + d10 / 2) ^ 2 + 2 * (c0 + d01 / 2) ^ 2 + 2 * (c1 + d11 / 2) ^ 2 by positivity]
  have hR_nn : 0 ≤ P.maxRegret π := by linarith [sq_nonneg c0, sq_nonneg c1]
  change (1 / 12 : ℝ) * (c0 ^ 2 + c1 ^ 2 + d00 ^ 2 + d01 ^ 2 + d10 ^ 2 + d11 ^ 2) ≤ P.maxRegret π
  linarith

/-- Non-degenerate 2D adjustable intended-domain instantiation on `twoDimOrderTwoProblem`:
1. the genuinely adjustable policy `twoDimOptimalRule` (`x(u) = u`) is globally feasible with
   `P.maxRegret twoDimOptimalRule = 0`, whereas every static rule (`linearPart = 0`) in
   `P.feasibleSet` incurs strictly positive worst-case regret;
2. `twoDimOptimalRule` is globally optimal and satisfies `P.IsSolutionOfOrder 2 twoDimOptimalRule`;
3. starting from the singleton discretization `{0} ⊆ P.U`, an infinite finite-discretization
   adaptive three-stage trace `(Udot, πSeq, uFeas, uSeq)` exists and simultaneously satisfies
   topological cluster-point global optimality, the global `(1 / c) * (δ^k) ^ (1 / 2)` Stage-3
   iterate error bound, and the asymptotic `δ ^ (1 / 2)` iterate convergence rate. -/
theorem twoDimOrderTwo_instantiation :
    let P := twoDimOrderTwoProblem
    twoDimOptimalRule ∈ P.feasibleSet ∧ P.maxRegret twoDimOptimalRule = 0 ∧
      (∀ π ∈ P.feasibleSet, π.linearPart = 0 → 0 < P.maxRegret π) ∧
      P.IsGlobalOptimal twoDimOptimalRule ∧ P.IsSolutionOfOrder 2 twoDimOptimalRule ∧
      ∃ Udot πSeq uFeas uSeq,
        Udot 0 = {0} ∧ (∀ k, (Udot k).Finite) ∧ P.IsThreeStageTrace Udot πSeq uFeas uSeq ∧
        (∃ πHat ∈ P.XPi, MapClusterPt πHat atTop πSeq) ∧
        (∀ πHat, MapClusterPt πHat atTop πSeq → P.IsGlobalOptimal πHat) ∧
        (∃ c > 0, ∀ k, P.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) →
          dist (πSeq k) twoDimOptimalRule ≤
            (1 / c) * (P.maxRegret (πSeq k) - P.discretizedMaxRegret (Udot k) (πSeq k)) ^
              ((1 : ℝ) / (2 : ℝ))) ∧
        (∀ δ > 0, ∃ k' : ℕ, ∀ k ≥ k',
          dist (πSeq k) twoDimOptimalRule ≤ δ ^ ((1 : ℝ) / (2 : ℝ))) := by
  intro P
  have hle : P.uMin ≤ P.uMax := by
    rw [Pi.le_def, Fin.forall_fin_two]; norm_num [P, twoDimOrderTwoProblem]
  have hX_comp : IsCompact P.X := isCompact_intervalUncertaintySet ![-2, -2] ![2, 2]
  have hX_conv : Convex ℝ P.X := convex_intervalUncertaintySet ![-2, -2] ![2, 2]
  have hXPi_eq : P.XPi = P.canonicalXPi 2 := by
    ext π; simp only [P, twoDimOrderTwoProblem, AdjustableMinMaxRegretProblem.mem_canonicalXPi_iff,
      AdjustableMinMaxRegretProblem.U_def, Set.mem_ofPred_eq]
  have hXPi_comp : IsCompact P.XPi := hXPi_eq ▸ P.isCompact_canonicalXPi hX_comp hle
  have hXPi_conv : Convex ℝ (AffineDecisionRule.toVec '' P.XPi) :=
    hXPi_eq ▸ P.convex_toVec_canonicalXPi hX_conv
  have hmap : ∀ π ∈ P.XPi, ∀ u ∈ P.U, π.eval u ∈ P.X := fun π hπ u hu ↦
    (P.mem_canonicalXPi_iff.mp (hXPi_eq ▸ hπ)).2 u hu
  have hf_cont : Continuous P.f :=
    ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)
  have hf_conv : ConvexOn ℝ P.X P.f := ⟨hX_conv, fun x _ y _ a b ha hb hab ↦ by
    simp only [P, twoDimOrderTwoProblem, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) -
          ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) =
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      calc a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) -
            ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)
          = (a + b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) -
              ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) := by rw [hab, one_mul]
        _ = a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    linarith [show 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) by positivity]⟩
  have heval_opt : ∀ u, twoDimOptimalRule.eval u = u := fun u ↦ by
    ext i; fin_cases i <;> simp [twoDimOptimalRule, AffineDecisionRule.eval_apply, Fin.sum_univ_two]
  have hπStar_feas : twoDimOptimalRule ∈ P.feasibleSet := P.mem_feasibleSet_iff.mpr
    ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoDimOptimalRule],
      fun u hu ↦ by rw [heval_opt]; exact twoDimOrderTwo_mem_X_of_mem_U hu⟩, fun u _ ↦ by
        rw [P.isFeasibleAt_iff, heval_opt]; exact twoDimOrderTwo_feasible_iff.mpr ⟨le_rfl, le_rfl⟩⟩
  have hF_ne : ∀ u ∈ P.U, (P.lowerLevelFeasible u).Nonempty := fun u hu ↦
    ⟨twoDimOptimalRule.eval u, P.eval_mem_lowerLevelFeasible
      (hmap _ (P.mem_feasibleSet_iff.mp hπStar_feas).1 u hu)
      ((P.mem_feasibleSet_iff.mp hπStar_feas).2 u hu)⟩
  have hphi_cont := P.continuousOn_optimalValue_of_convex hX_comp hX_conv hf_cont.continuousOn hF_ne
  have hbdd : ∀ π ∈ P.XPi, BddAbove (P.regret π '' P.U) := fun π hπ ↦
    ((isCompact_intervalUncertaintySet P.uMin P.uMax).image_of_continuousOn
      (P.continuousOn_regret_right hπ hf_cont.continuousOn hmap hphi_cont)).bddAbove
  have hu00_U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P.U := by
    rw [P.mem_U_iff, Fin.forall_fin_two]; simp [P, twoDimOrderTwoProblem]
  have hmaxReg_zero : P.maxRegret twoDimOptimalRule = 0 := by
    rw [P.maxRegret_def]
    have himg : P.regret twoDimOptimalRule '' P.U = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_, fun hr ↦ hr ▸ ⟨0, hu00_U, ?_⟩⟩
      · rw [twoDimOrderTwo_regret_eq _ hu, heval_opt]; ring
      · rw [twoDimOrderTwo_regret_eq _ hu00_U, heval_opt]; ring
    rw [himg, csSup_singleton]
  have hstatic_pos : ∀ π ∈ P.feasibleSet, π.linearPart = 0 → 0 < P.maxRegret π := fun π hπ hlin ↦ by
    let u11 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    have hu11_U : u11 ∈ P.U := by
      rw [P.mem_U_iff, Fin.forall_fin_two]; simp [u11, P, twoDimOrderTwoProblem]
    have hf11 := twoDimOrderTwo_feasible_iff.mp
      (P.isFeasibleAt_iff.mp ((P.mem_feasibleSet_iff.mp hπ).2 u11 hu11_U))
    simp only [u11, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      AffineDecisionRule.eval_apply, hlin, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] at hf11
    have hr00 : P.regret π 0 ≤ P.maxRegret π :=
      P.maxRegret_def π ▸ le_csSup (hbdd π (P.mem_feasibleSet_iff.mp hπ).1) ⟨0, hu00_U, rfl⟩
    rw [twoDimOrderTwo_regret_eq π hu00_U] at hr00
    simp only [PiLp.zero_apply, AffineDecisionRule.eval_apply, hlin, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero] at hr00
    nlinarith [hf11.1, hf11.2]
  have horder : P.IsSolutionOfOrder 2 twoDimOptimalRule := by
    rw [P.isSolutionOfOrder_def]
    refine ⟨hπStar_feas, 1 / 12, by norm_num, Set.univ, Filter.univ_mem, fun π hπ ↦ ?_⟩
    rw [hmaxReg_zero, sub_zero]
    exact twoDimOrderTwo_growth hπ.2 (hbdd π (P.mem_feasibleSet_iff.mp hπ.2).1)
  have hopt_star := P.isGlobalOptimal_of_isSolutionOfOrder_of_convex hle hXPi_conv
    hf_cont.continuousOn hf_conv hmap hphi_cont horder
  obtain ⟨Udot, πSeq, uFeas, uSeq, hU0, hUfin, _, htrace⟩ :=
    P.exists_isThreeStageTrace_of_finite hle hX_comp hX_conv hXPi_comp hf_cont.continuousOn hmap
      ⟨twoDimOptimalRule, hπStar_feas⟩ (Set.singleton_nonempty 0) (Set.finite_singleton 0)
      (Set.singleton_subset_iff.mpr hu00_U)
  obtain ⟨hcl_ex, hcl_opt⟩ := P.convergence_threeStage_of_convex hle hX_comp hX_conv hXPi_comp
    hf_cont.continuousOn hmap hF_ne htrace
  obtain ⟨c, hc_pos, hc_bound⟩ := P.exists_const_dist_le_inv_mul_rpow_of_convex hle hX_comp
    hX_conv hXPi_comp hXPi_conv hf_cont.continuousOn hf_conv hmap hF_ne (by decide) horder
  refine ⟨hπStar_feas, hmaxReg_zero, hstatic_pos, hopt_star, horder, Udot, πSeq, uFeas, uSeq, hU0,
    hUfin, htrace, hcl_ex, hcl_opt, ⟨c, hc_pos, fun k hcrit ↦
      hc_bound (Udot k) (htrace.Udot_nonempty k) (htrace.Udot_subset_U k) (πSeq k) (uFeas k)
        (htrace.stage1_opt k) (htrace.stage2_maxInfeas k) hcrit⟩, fun δ hδ ↦
      P.eventually_dist_le_rpow_of_isSolutionOfOrder_of_convex hle hX_comp hX_conv hXPi_comp
        hXPi_conv hf_cont.continuousOn hf_conv hmap hF_ne htrace (by decide) horder hδ⟩

end Papers.arxiv_2411_19174

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Aravind, Debasish Chatterjee, Ashish
   Cherukuri, "Distributed alternating gradient descent for convex semi-infinite programs over a
   network", arXiv:2408.11937, https://arxiv.org/abs/2408.11937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2408_11937.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Convex
/-!
# Local Descent Bounds, Ball Intersection, Inner-Loop Termination, and Execution Existence

Formalization of the single-node local analysis and inner Polyak loop termination for Algorithm 1
of `arXiv:2408.11937` (`S3_Algorithm.tex` and `S3_Lemmas.tex`):

- **First-order convex gradient inequality**: `convex_gradient_inner_le`.
- **Level-set constraint gradient lower bound** (`\label{lem:strict}`):
  `lemma_strict_feasibility_grad_lower_bound`.
- **Local consensus-to-outer-step bound** (`\label{lem:loc_consensus}`):
  `lemma_loc_consensus_step_bound`.
- **Closed-ball metric projection formula** (`\label{rem:projection}`):
  `metricProj_closedBall_of_lt_norm` and `remark_projection_closed_ball`.
- **Inner-ball intersection with the feasible set** (`\label{lem:ball}`):
  `lemma_ball_inter_feasible_nonempty` and the boundary-regularity counterexample
  `counterexample_lemma_ball_boundary` on the 2-simplex.
- **Inner Polyak loop iteration complexity** (`\label{prop:maxstep}`):
  `prop_maxstep_inner_iter_bound`.
- **Constructive existence of Algorithm 1 executions**: `exists_dagdExecution`.

## Main declarations

- `Papers.«arxiv-2408.11937».convex_gradient_inner_le`.
- `Papers.«arxiv-2408.11937».lemma_strict_feasibility_grad_lower_bound`.
- `Papers.«arxiv-2408.11937».lemma_loc_consensus_step_bound`.
- `Papers.«arxiv-2408.11937».metricProj_closedBall_of_lt_norm`,
  `Papers.«arxiv-2408.11937».remark_projection_closed_ball`.
- `Papers.«arxiv-2408.11937».lemma_ball_inter_feasible_nonempty`,
  `Papers.«arxiv-2408.11937».counterexample_lemma_ball_boundary`.
- `Papers.«arxiv-2408.11937».prop_maxstep_inner_iter_bound`.
- `Papers.«arxiv-2408.11937».exists_dagdExecution`.

## Source correspondence

Read against `arXiv:2408.11937`:
- `S3_Algorithm.tex`: `\label{algo:dis_com}` (Algorithm 1), `\label{rem:projection}`.
- `S3_Lemmas.tex`: `\label{lem:strict}`, `\label{lem:loc_consensus}`, `\label{lem:ball}`,
  `\label{prop:maxstep}`.

## Boundary regularity note

- `counterexample_lemma_ball_boundary` exhibits a 2-simplex instance satisfying all assumptions of
  Problem `(1)` and Assumption `(A1)`–`(A3)` with `x^1_1 = (0, 1) ∈ 𝕏` and `f̄(x^1_1) = 1 = η_1`
  where `metricProj 𝔽 (y^1_1) = (0, 1/2) ∈ ∂𝕏` lies outside `interior 𝕏` and `𝔹^1_1 ∩ 𝔽 = ∅`.
  Adding the boundary regularity hypothesis (`y^k_i ∈ 𝔽 ∨ metricProj 𝔽 (y^k_i) ∈ interior 𝕏`)
  repairs `lem:ball` unconditionally.
-/

@[expose] public section

open Filter Set BigOperators Matrix Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2408_11937

/-! ### 1. Convex first-order gradient inequality and SIP structural helpers -/

/-- First-order convexity inequality for a globally convex function differentiable at `x`:
`g x + ⟪gradient g x, y - x⟫_ℝ ≤ g y`. -/
theorem convex_gradient_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) {x : H}
    (hg_diff : DifferentiableAt ℝ g x) (y : H) :
    g x + ⟪gradient g x, y - x⟫_ℝ ≤ g y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfg : HasFDerivAt g (InnerProductSpace.toDual ℝ H (gradient g x))
      (x + (0 : ℝ) • (y - x)) := by
    simpa using hg_diff.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) ⟪gradient g x, y - x⟫_ℝ 0 := by
    have h1 := hfg.comp_hasDerivAt (0 : ℝ) hline
    rw [InnerProductSpace.toDual_apply_apply] at h1
    exact h1
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • (y - x)) - g x)) (𝓝[>] 0)
      (𝓝 ⟪gradient g x, y - x⟫_ℝ) := by
    simpa only [zero_add, zero_smul, add_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (x + t • (y - x)) - g x) ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hcv := hg_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (show 0 ≤ 1 - t by linarith [ht.2]) ht_pos.le (by ring)
    simp only [smul_eq_mul] at hcv ⊢
    rw [hcomb]
    have hmul : t * (t⁻¹ * (g ((1 - t) • x + t • y) - g x)) ≤ t * (g y - g x) := by
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]; linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  linarith [le_of_tendsto htend hev]

section SIPHelpers

private lemma continuousOn_f_snd {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) :
    ContinuousOn (fun u ↦ P.f x u) P.Uset :=
  hsip.2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hu ↦ ⟨hx, hu⟩

private lemma maxConstraint_le_iff {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) {b : ℝ} :
    P.maxConstraint x ≤ b ↔ ∀ u ∈ P.Uset, P.f x u ≤ b := by
  rw [DistConvexSIP.maxConstraint_def]
  exact Optimization.supEnvelope_le_iff hsip.2.2.1.1 hsip.2.2.1.2 (continuousOn_f_snd hsip hx)

private lemma le_maxConstraint {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.Uset) : P.f x u ≤ P.maxConstraint x := by
  rw [DistConvexSIP.maxConstraint_def]
  exact Optimization.le_supEnvelope (Φ := fun u y ↦ P.f y u)
    hsip.2.2.1.2 (continuousOn_f_snd hsip hx) hu

private lemma nonempty_activeConstraintSet {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) :
    (P.activeConstraintSet x).Nonempty := by
  rw [DistConvexSIP.activeConstraintSet_def]
  exact Optimization.nonempty_activeSupSet hsip.2.2.1.1 hsip.2.2.1.2 (continuousOn_f_snd hsip hx)

private lemma isCompact_activeConstraintSet {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) :
    IsCompact (P.activeConstraintSet x) := by
  rw [DistConvexSIP.activeConstraintSet_def]
  exact Optimization.isCompact_activeSupSet hsip.2.2.1.2 (continuousOn_f_snd hsip hx)

private lemma convexOn_maxConstraint {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) : ConvexOn ℝ P.X P.maxConstraint := by
  have heq : P.maxConstraint = fun x ↦ Optimization.supEnvelope P.Uset (fun u y ↦ P.f y u) x :=
    funext fun x ↦ DistConvexSIP.maxConstraint_def P x
  rw [heq]
  exact Optimization.convexOn_supEnvelope hsip.1.2.2 hsip.2.2.1.1 hsip.2.2.1.2
    (fun u hu ↦ (hsip.2.2.2.2 u hu).1.subset (Set.subset_univ _) hsip.1.2.2)
    (fun _ hx ↦ continuousOn_f_snd hsip hx)

private lemma feasibleSet_nonempty {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X : ℝ} (hreg : RegularityAssumptions P F_X G_X) : P.feasibleSet.Nonempty :=
  let ⟨xBar, hxBar, _⟩ := hreg.1; ⟨xBar, hxBar⟩

private lemma feasibleSet_eq_iInter {V n m : ℕ} (P : DistConvexSIP V n m) :
    P.feasibleSet = P.X ∩ ⋂ u ∈ P.Uset, {x | P.f x u ≤ 0} := by
  ext x; simp [DistConvexSIP.mem_feasibleSet_iff]

private lemma feasibleSet_isClosed {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) : IsClosed P.feasibleSet :=
  feasibleSet_eq_iInter P ▸ hsip.1.2.1.isClosed.inter
    (isClosed_biInter fun u hu ↦ isClosed_le (hsip.2.2.2.2 u hu).2.1.continuous continuous_const)

private lemma feasibleSet_convex {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) : Convex ℝ P.feasibleSet :=
  feasibleSet_eq_iInter P ▸ hsip.1.2.2.inter
    (convex_iInter fun u ↦ convex_iInter fun hu ↦ by
      simpa using (hsip.2.2.2.2 u hu).1.convex_le 0)

private lemma convexComb_mem_X {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {A : Matrix (Fin V) (Fin V) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin V)) {x : Fin V → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j : Fin V, x j ∈ P.X) (i : Fin V) : ∑ j : Fin V, A i j • x j ∈ P.X :=
  hsip.1.2.2.sum_mem (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
    (sum_row_of_mem_doublyStochastic hA i) (fun j _ ↦ hx j)

private lemma diameter_nonneg {V n m : ℕ} (P : DistConvexSIP V n m) : 0 ≤ P.diameter :=
  DistConvexSIP.diameter_def P ▸ Metric.diam_nonneg

private lemma outerStepSize_nonneg {V n m : ℕ} (P : DistConvexSIP V n m) (k : ℕ) :
    0 ≤ outerStepSize P.diameter k := div_nonneg (diameter_nonneg P) (Real.sqrt_nonneg _)

private lemma feasTol_nonneg (k : ℕ) : 0 ≤ feasTol k := by rw [feasTol_def]; positivity

private lemma feasTol_pos {k : ℕ} (hk : 1 ≤ k) : 0 < feasTol k := by
  rw [feasTol_def]; exact div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

private lemma innerBall_nonempty_closed_convex {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {F_X G_0 : ℝ} (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ P.X) (k : ℕ) :
    let B := innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0
    B.Nonempty ∧ IsClosed B ∧ Convex ℝ B := by
  intro B; set r := outerStepSize P.diameter k * F_X + feasTol k / G_0
  have hr_nn : 0 ≤ r :=
    add_nonneg (mul_nonneg (outerStepSize_nonneg P k) hFX) (div_nonneg (feasTol_nonneg k) hG0.le)
  have hBeq : B = P.X ∩ Metric.closedBall z r := by
    ext x; simp [B, innerBall_def, Metric.mem_closedBall, dist_eq_norm, r]
  exact ⟨⟨z, hz, by simp [r, hr_nn]⟩,
    hBeq ▸ hsip.1.2.1.isClosed.inter Metric.isClosed_closedBall,
    hBeq ▸ hsip.1.2.2.inter (convex_closedBall z r)⟩

private lemma slater_maxConstraint_neg {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) :
    ∃ xBar ∈ P.feasibleSet, P.maxConstraint xBar < 0 := by
  obtain ⟨xBar, hxBar_feas, hxBar_lt⟩ := hreg.1
  obtain ⟨u₀, hu₀U, hu₀_eq⟩ := nonempty_activeConstraintSet hsip hxBar_feas.1
  refine ⟨xBar, hxBar_feas, ?_⟩
  rw [DistConvexSIP.maxConstraint_def, ← hu₀_eq]
  exact hxBar_lt u₀ hu₀U

end SIPHelpers

/-! ### 2. Level-set gradient lower bound (`lem:strict`) -/

/-- **Lemma `lem:strict`** (`S3_Lemmas.tex:12`): under problem conditions `(1)` and Slater's strict
feasibility `(A1)`, there exists an explicit `G_0 > 0` such that `‖c‖ ≥ G_0` for every
`x ∈ 𝕃_0(f)` and every subgradient `c ∈ conv{∇_x f(x, u*) : u* ∈ 𝕌*(x)}` (in particular,
`‖∇_x f(x, u*)‖ ≥ G_0` for every active index `u* ∈ 𝕌*(x)`). -/
theorem lemma_strict_feasibility_grad_lower_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) :
    ∃ G_0 > 0,
      (∀ x ∈ P.levelSet 0,
        ∀ c ∈ convexHull ℝ
          ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
          G_0 ≤ ‖c‖) ∧
      (∀ x ∈ P.levelSet 0, ∀ uStar ∈ P.activeConstraintSet x,
        G_0 ≤ ‖gradient (fun w ↦ P.f w uStar) x‖) := by
  classical
  obtain ⟨xBar, hxBar_feas, hxBar_neg⟩ := slater_maxConstraint_neg hsip hreg
  by_cases hne : (P.levelSet 0).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_ne : xBar ≠ y₀ := fun h ↦ by have h0 := hy₀.2; rw [← h] at h0; linarith
    have hdiam_pos : 0 < P.diameter := by
      rw [DistConvexSIP.diameter_def]
      exact (dist_pos.mpr hy₀_ne).trans_le
        (Metric.dist_le_diam_of_mem hsip.1.2.1.isBounded hxBar_feas.1 hy₀.1)
    set G_0 : ℝ := (-P.maxConstraint xBar) / P.diameter
    have hG0_pos : 0 < G_0 := div_pos (neg_pos.mpr hxBar_neg) hdiam_pos
    have hhull : ∀ x ∈ P.levelSet 0,
        ∀ c ∈ convexHull ℝ
          ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
          G_0 ≤ ‖c‖ := by
      intro x hx c hc
      have hinner_ge : ∀ g ∈ convexHull ℝ
          ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
          -P.maxConstraint xBar ≤ ⟪g, x - xBar⟫_ℝ := by
        change convexHull ℝ ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x) ⊆
          {g : EuclideanSpace ℝ (Fin n) | -P.maxConstraint xBar ≤ ⟪g, x - xBar⟫_ℝ}
        refine convexHull_min ?_ (fun g₁ hg₁ g₂ hg₂ a b ha hb _ ↦ ?_)
        · rintro _ ⟨u, hu, rfl⟩
          change -P.maxConstraint xBar ≤ ⟪gradient (fun w ↦ P.f w u) x, x - xBar⟫_ℝ
          have hgrad := convex_gradient_inner_le (hsip.2.2.2.2 u hu.1).1
            ((hsip.2.2.2.2 u hu.1).2.1 x) xBar
          have hfxu : P.f x u = 0 := hu.2.trans hx.2
          have hxBaru := le_maxConstraint hsip hxBar_feas.1 hu.1
          have hneg : ⟪gradient (fun w ↦ P.f w u) x, x - xBar⟫_ℝ =
              -⟪gradient (fun w ↦ P.f w u) x, xBar - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
          linarith
        · change -P.maxConstraint xBar ≤ ⟪g₁, x - xBar⟫_ℝ at hg₁
          change -P.maxConstraint xBar ≤ ⟪g₂, x - xBar⟫_ℝ at hg₂
          change -P.maxConstraint xBar ≤ ⟪a • g₁ + b • g₂, x - xBar⟫_ℝ
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; nlinarith
      have hcs : -P.maxConstraint xBar ≤ ‖c‖ * P.diameter := by
        calc -P.maxConstraint xBar ≤ ⟪c, x - xBar⟫_ℝ := hinner_ge c hc
          _ ≤ ‖c‖ * ‖x - xBar‖ := real_inner_le_norm c (x - xBar)
          _ ≤ ‖c‖ * P.diameter := mul_le_mul_of_nonneg_left
              (by rw [← dist_eq_norm, DistConvexSIP.diameter_def]
                  exact Metric.dist_le_diam_of_mem hsip.1.2.1.isBounded hx.1 hxBar_feas.1)
              (norm_nonneg c)
      exact (div_le_iff₀ hdiam_pos).mpr hcs
    exact ⟨G_0, hG0_pos, hhull, fun x hx uStar huStar ↦
      hhull x hx _ (subset_convexHull ℝ _ ⟨uStar, huStar, rfl⟩)⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩),
      fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

/-! ### 3. Local consensus-to-outer-step bound (`lem:loc_consensus`) and ball projection
(`rem:projection`) -/

private lemma outer_step_dist_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.X) (k : ℕ) (i : Fin V) :
    let z := Optimization.metricProj P.X (y - outerStepSize P.diameter k • P.ζ i y)
    ‖y - z‖ ≤ outerStepSize P.diameter k * ‖P.ζ i y‖ ∧
      ‖y - z‖ ≤ outerStepSize P.diameter k * F_X := by
  intro z
  set t_k := outerStepSize P.diameter k
  set g_i := P.ζ i y
  have ht_nn : 0 ≤ t_k := outerStepSize_nonneg P k
  have hvi : ⟪(y - t_k • g_i) - z, y - z⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero (hsip.1.1.mono interior_subset)
      hsip.1.2.1.isClosed hsip.1.2.2 (y - t_k • g_i) hy
  have hexp : ⟪(y - t_k • g_i) - z, y - z⟫_ℝ = ‖y - z‖ ^ 2 - t_k * ⟪g_i, y - z⟫_ℝ := by
    rw [show (y - t_k • g_i) - z = (y - z) - t_k • g_i by abel,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  have hcs : t_k * ⟪g_i, y - z⟫_ℝ ≤ t_k * (‖g_i‖ * ‖y - z‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm g_i (y - z)) ht_nn
  have hbound1 : ‖y - z‖ ≤ t_k * ‖g_i‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (y - z)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg ht_nn (norm_nonneg g_i)
    · exact le_of_mul_le_mul_right (by linarith) hpos
  exact ⟨hbound1, hbound1.trans (mul_le_mul_of_nonneg_left (hreg.2.1.2 i y hy) ht_nn)⟩

/-- **Lemma `lem:loc_consensus`** (`S3_Lemmas.tex:33`): at any outer iteration `k ∈ [1, K]` and
node `i`, when the node states `x^k_j` lie in `𝕏`, the consensus average `y^k_i` lies in `𝕏` and
the outer projected subgradient step `z^k_i = P_𝕏(y^k_i - t_k ζ_{i, y^k_i})` satisfies
`‖y^k_i - z^k_i‖ ≤ t_k ‖ζ_{i, y^k_i}‖ ≤ t_k F_𝕏`. -/
theorem lemma_loc_consensus_step_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hA : ∀ k ∈ Finset.Icc 1 K, net.A k ∈ doublyStochastic ℝ (Fin V))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V, exec.x k j ∈ P.X)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) (i : Fin V) :
    ‖exec.y k i - exec.z k i‖ ≤ outerStepSize P.diameter k * ‖P.ζ i (exec.y k i)‖ ∧
      ‖exec.y k i - exec.z k i‖ ≤ outerStepSize P.diameter k * F_X := by
  have hy_mem : exec.y k i ∈ P.X := by
    rw [exec.consensus_step k hk i]; exact convexComb_mem_X hsip (hA k hk) (hx_mem k hk) i
  simpa [exec.outer_step k hk i] using outer_step_dist_bound hsip hreg hy_mem k i

/-- Closed-form Euclidean projection onto a closed ball `Metric.closedBall c r` (`r > 0`) from an
exterior point `w` (`r < ‖w - c‖`). -/
theorem metricProj_closedBall_of_lt_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c w : H) {r : ℝ} (hr : 0 < r)
    (hrw : r < ‖w - c‖) :
    Optimization.metricProj (Metric.closedBall c r) w = c + (r / ‖w - c‖) • (w - c) := by
  symm
  refine (Optimization.eq_metricProj_iff ⟨c, Metric.mem_closedBall_self hr.le⟩
    Metric.isClosed_closedBall (convex_closedBall c r)).mpr ⟨?_, fun y hy ↦ ?_⟩
  · set d := ‖w - c‖; have hd_pos : 0 < d := hr.trans hrw
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
  · set d := ‖w - c‖; have hd_pos : 0 < d := hr.trans hrw
    have hy_norm : ‖y - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have h1 : 0 < 1 - r / d := sub_pos.mpr ((div_lt_one hd_pos).mpr hrw)
    rw [show w - (c + (r / d) • (w - c)) = (1 - r / d) • (w - c) by module,
      show y - (c + (r / d) • (w - c)) = (y - c) - (r / d) • (w - c) by abel,
      real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1' : ⟪w - c, y - c⟫_ℝ ≤ d * r :=
      (real_inner_le_norm (w - c) (y - c)).trans (mul_le_mul_of_nonneg_left hy_norm hd_pos.le)
    have h2' : (r / d) * d ^ 2 = d * r := by field_simp [hd_pos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)

/-- **Remark `rem:projection`** (`S3_Algorithm.tex:80`): when the closed ball of radius
`r = t_k F_𝕏 + η_k / G_0` around `z^k_i` is contained in `𝕏`, the inner constraint set `𝔹^k_i`
coincides with `Metric.closedBall (z^k_i) r` and its metric projection from an exterior point `w`
is `z^k_i + (r / ‖w - z^k_i‖) • (w - z^k_i)`. -/
theorem remark_projection_closed_ball {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} {i : Fin V}
    {w : EuclideanSpace ℝ (Fin n)}
    (hr_pos : 0 < outerStepSize P.diameter k * F_X + feasTol k / G_0)
    (hr_lt : outerStepSize P.diameter k * F_X + feasTol k / G_0 < ‖w - exec.z k i‖)
    (hsub : Metric.closedBall (exec.z k i)
      (outerStepSize P.diameter k * F_X + feasTol k / G_0) ⊆ P.X) :
    innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0 =
      Metric.closedBall (exec.z k i)
        (outerStepSize P.diameter k * F_X + feasTol k / G_0) ∧
    Optimization.metricProj
      (innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0) w =
      exec.z k i +
        ((outerStepSize P.diameter k * F_X + feasTol k / G_0) / ‖w - exec.z k i‖) •
          (w - exec.z k i) := by
  set r := outerStepSize P.diameter k * F_X + feasTol k / G_0
  have hBeq : innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0 =
      Metric.closedBall (exec.z k i) r := by
    ext x; simp only [mem_innerBall_iff, Metric.mem_closedBall, dist_eq_norm, r]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  exact ⟨hBeq, hBeq ▸ metricProj_closedBall_of_lt_norm (exec.z k i) w hr_pos hr_lt⟩

/-! ### 4. Nonemptiness of `𝔹^k_i ∩ 𝔽` (`lem:ball`) and boundary counterexample -/

section BallIntersectionHelpers

private lemma continuousOn_gradient_prod {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      gradient (fun w ↦ P.f w p.2) p.1) (interior P.X ×ˢ P.Uset) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨xStar, uStar⟩ ⟨hxStar, huStar⟩ ε hε
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior xStar hxStar
  have hdir : ∀ j : Fin n, ∃ δj > 0,
      ∀ p ∈ interior P.X ×ˢ P.Uset, dist p (xStar, uStar) < δj →
        |⟪gradient (fun w ↦ P.f w p.2) p.1, EuclideanSpace.single j 1⟫_ℝ -
          ⟪gradient (fun w ↦ P.f w uStar) xStar, EuclideanSpace.single j 1⟫_ℝ| <
          ε / ((n : ℝ) + 1) := by
    intro j
    set e := EuclideanSpace.single j (1 : ℝ)
    set η := ε / ((n : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add xStar
    have hfg : HasFDerivAt (fun w ↦ P.f w uStar)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient (fun w ↦ P.f w uStar) xStar)) (xStar + (0 : ℝ) • e) := by
      simpa using ((hsip.2.2.2.2 uStar huStar).2.1 xStar).hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ P.f (xStar + t • e) uStar)
        ⟪gradient (fun w ↦ P.f w uStar) xStar, e⟫_ℝ 0 := by
      have h1 := hfg.comp_hasDerivAt (0 : ℝ) hline
      rw [InnerProductSpace.toDual_apply_apply] at h1
      exact h1
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp) (η / 2) (half_pos hη_pos)
    set t := min (r₀ / 4) (r₁ / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (half_pos hr₁_pos)
    have ht_lt_r₀ : t < r₀ / 2 := (min_le_left _ _).trans_lt (by linarith)
    have ht_lt_r₁ : t < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
    have he_le : ‖e‖ ≤ 1 := by simp [e]
    have hx_ball : ∀ s : ℝ, |s| = t → xStar + s • e ∈ P.X := fun s hs ↦ interior_subset (hr₀_sub
      (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
          nlinarith))
    have hslope_plus := abs_lt.mp (by
      simpa [Real.dist_eq] using hr₁ (x := t) ht_pos.ne'
        (by rw [dist_zero_right, Real.norm_of_nonneg ht_pos.le]; exact ht_lt_r₁))
    have hslope_minus := abs_lt.mp (by
      simpa [Real.dist_eq] using hr₁ (x := -t) (neg_ne_zero.mpr ht_pos.ne')
        (by rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]; exact ht_lt_r₁))
    obtain ⟨δp, hδp_pos, hδp⟩ := Metric.continuousOn_iff.mp hsip.2.2.2.1
      (xStar + t • e, uStar) ⟨hx_ball t (abs_of_pos ht_pos), huStar⟩ (t * η / 4) (by positivity)
    obtain ⟨δm, hδm_pos, hδm⟩ := Metric.continuousOn_iff.mp hsip.2.2.2.1
      (xStar + (-t) • e, uStar) ⟨hx_ball (-t) (by rw [abs_neg, abs_of_pos ht_pos]), huStar⟩
      (t * η / 4) (by positivity)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hsip.2.2.2.1
      (xStar, uStar) ⟨interior_subset hxStar, huStar⟩ (t * η / 4) (by positivity)
    refine ⟨min (r₀ / 2) (min δp (min δm δ₀)),
      lt_min (half_pos hr₀_pos) (lt_min hδp_pos (lt_min hδm_pos hδ₀_pos)), fun p hp hdist ↦ ?_⟩
    have hx_dist : dist p.1 xStar < r₀ / 2 :=
      (le_max_left (dist p.1 xStar) (dist p.2 uStar)).trans_lt
        ((Prod.dist_eq (x := p) (y := (xStar, uStar))).trans_lt
          (hdist.trans_le (min_le_left _ _)))
    have hp_x_ball : ∀ s : ℝ, |s| = t → p.1 + s • e ∈ P.X := fun s hs ↦ by
      have hmem : p.1 + s • e ∈ Metric.ball xStar r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        rw [dist_eq_norm] at hx_dist
        have htri : ‖(p.1 + s • e) - xStar‖ ≤ ‖p.1 - xStar‖ + ‖s • e‖ := by
          simpa [sub_add_eq_add_sub] using norm_add_le (p.1 - xStar) (s • e)
        rw [norm_smul, Real.norm_eq_abs, hs] at htri
        nlinarith
      exact interior_subset (hr₀_sub hmem)
    have hd_shift (s : ℝ) : dist (p.1 + s • e, p.2) (xStar + s • e, uStar) =
        dist p (xStar, uStar) := by
      rw [Prod.dist_eq, Prod.dist_eq]; simp [dist_eq_norm]
    have hrest : dist p (xStar, uStar) < min δp (min δm δ₀) := hdist.trans_le (min_le_right _ _)
    have hp_close := abs_lt.mp (by
      rw [← Real.dist_eq]; exact hδp (p.1 + t • e, p.2) ⟨hp_x_ball t (abs_of_pos ht_pos), hp.2⟩
        ((hd_shift t).trans_lt (hrest.trans_le (min_le_left _ _))))
    have hm_close := abs_lt.mp (by
      rw [← Real.dist_eq]
      exact hδm (p.1 + (-t) • e, p.2) ⟨hp_x_ball (-t) (by rw [abs_neg, abs_of_pos ht_pos]), hp.2⟩
        ((hd_shift (-t)).trans_lt (hrest.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
    have h0_close := abs_lt.mp (by
      rw [← Real.dist_eq]; exact hδ₀ (p.1, p.2) ⟨interior_subset hp.1, hp.2⟩
        (hrest.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    dsimp only [Function.uncurry] at hp_close hm_close h0_close
    have hg_plus := convex_gradient_inner_le (hsip.2.2.2.2 p.2 hp.2).1
      ((hsip.2.2.2.2 p.2 hp.2).2.1 p.1) (p.1 + t • e)
    have hg_minus := convex_gradient_inner_le (hsip.2.2.2.2 p.2 hp.2).1
      ((hsip.2.2.2.2 p.2 hp.2).2.1 p.1) (p.1 + (-t) • e)
    rw [add_sub_cancel_left, real_inner_smul_right] at hg_plus hg_minus
    have hfg0 := hfg
    rw [zero_smul, add_zero] at hfg0
    rw [hfg0.fderiv, InnerProductSpace.toDual_apply_apply] at hslope_plus hslope_minus
    have hub : ⟪gradient (fun w ↦ P.f w p.2) p.1, e⟫_ℝ <
        ⟪gradient (fun w ↦ P.f w uStar) xStar, e⟫_ℝ + η := by
      have h2 := mul_lt_mul_of_pos_left hslope_plus.2 ht_pos
      have hid : t * (t⁻¹ * (P.f (xStar + t • e) uStar - P.f xStar uStar)) =
          P.f (xStar + t • e) uStar - P.f xStar uStar := by field_simp [ht_pos.ne']
      have hlt : t * ⟪gradient (fun w ↦ P.f w p.2) p.1, e⟫_ℝ <
          t * (⟪gradient (fun w ↦ P.f w uStar) xStar, e⟫_ℝ + η) := by linarith
      exact lt_of_mul_lt_mul_left hlt ht_pos.le
    have hlb : ⟪gradient (fun w ↦ P.f w uStar) xStar, e⟫_ℝ - η <
        ⟪gradient (fun w ↦ P.f w p.2) p.1, e⟫_ℝ := by
      have h2 := mul_lt_mul_of_pos_left hslope_minus.1 ht_pos
      rw [← neg_smul, mul_sub, mul_neg, ← mul_div_assoc] at h2
      rw [neg_mul] at hg_minus
      have hid : t * (-(t⁻¹ * (P.f (xStar + (-t) • e) uStar - P.f xStar uStar))) =
          -(P.f (xStar + (-t) • e) uStar - P.f xStar uStar) := by field_simp [ht_pos.ne']
      have hlt : t * (⟪gradient (fun w ↦ P.f w uStar) xStar, e⟫_ℝ - η) <
          t * ⟪gradient (fun w ↦ P.f w p.2) p.1, e⟫_ℝ := by rw [mul_sub]; linarith
      exact lt_of_mul_lt_mul_left hlt ht_pos.le
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun p _ _ ↦ ?_⟩
    rw [dist_eq_norm, Subsingleton.elim (gradient (fun w ↦ P.f w p.2) p.1)
      (gradient (fun w ↦ P.f w uStar) xStar), sub_self, norm_zero]
    exact hε
  · have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    choose δj hδj_pos hδj using hdir
    refine ⟨Finset.univ.inf' hn_ne δj, (Finset.lt_inf'_iff hn_ne).mpr fun j _ ↦ hδj_pos j,
      fun p hp hdist ↦ ?_⟩
    set v := gradient (fun w ↦ P.f w p.2) p.1 - gradient (fun w ↦ P.f w uStar) xStar
    set η := ε / ((n : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hcoord : ∀ j : Fin n, |v j| < η := fun j ↦ by
      have hj := hδj j p hp (hdist.trans_le (Finset.inf'_le δj (Finset.mem_univ j)))
      have hinner_v : ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v j := by
        simp [v, EuclideanSpace.inner_single_right]
      rwa [← inner_sub_left, hinner_v] at hj
    have hv_sq : ‖v‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (n : ℝ) * η ^ 2 := by
        calc ∑ j : Fin n, ‖v j‖ ^ 2 ≤ ∑ _j : Fin n, η ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]
              exact sq_le_sq' (abs_le.mp (hcoord j).le).1 (abs_le.mp (hcoord j).le).2
          _ = (n : ℝ) * η ^ 2 := by simp
      have hcancel : ((n : ℝ) + 1) ^ 2 * η ^ 2 = ε ^ 2 := by dsimp [η]; field_simp
      nlinarith [sq_pos_of_pos hη_pos, Nat.cast_nonneg (α := ℝ) n]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hv_sq

private lemma slater_lagrange_multiplier {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    {y : EuclideanSpace ℝ (Fin n)} :
    let yHat := Optimization.metricProj P.feasibleSet y
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x ∈ P.X, ⟪y - yHat, x - yHat⟫_ℝ ≤ μ * P.maxConstraint x := by
  intro yHat
  obtain ⟨xBar, hxBar_feas, hxBar_neg⟩ := slater_maxConstraint_neg hsip hreg
  set S : Set (ℝ × ℝ) :=
    {p | ∃ x ∈ P.X, P.maxConstraint x ≤ p.1 ∧ ⟪yHat - y, x - yHat⟫_ℝ ≤ p.2}
  have hS_conv : Convex ℝ S := by
    rintro ⟨a₁, b₁⟩ ⟨x₁, hx₁, ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨x₂, hx₂, ha₂, hb₂⟩ s t hs ht hst
    refine ⟨s • x₁ + t • x₂, hsip.1.2.2 hx₁ hx₂ hs ht hst, ?_, ?_⟩
    · have hcv := (convexOn_maxConstraint hsip).2 hx₁ hx₂ hs ht hst
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hcv ha₁ ha₂ ⊢; nlinarith
    · have hvec : (s • x₁ + t • x₂) - yHat = s • (x₁ - yHat) + t • (x₂ - yHat) := by
        calc (s • x₁ + t • x₂) - yHat = (s • x₁ + t • x₂) - (s + t) • yHat := by rw [hst, one_smul]
          _ = s • (x₁ - yHat) + t • (x₂ - yHat) := by module
      rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hb₁ hb₂ ⊢; nlinarith
  have hS_int_ne : (interior S).Nonempty := by
    set U := Set.Ioi (P.maxConstraint xBar) ×ˢ Set.Ioi ⟪yHat - y, xBar - yHat⟫_ℝ
    refine ⟨(P.maxConstraint xBar + 1, ⟪yHat - y, xBar - yHat⟫_ℝ + 1),
      mem_interior.mpr ⟨U, fun ⟨_, _⟩ ⟨ha, hb⟩ ↦ ⟨xBar, hxBar_feas.1, ha.le, hb.le⟩,
        isOpen_Ioi.prod isOpen_Ioi, ⟨by simp, by simp⟩⟩⟩
  have h0_not_int : ((0 : ℝ), (0 : ℝ)) ∉ interior S := by
    intro h0
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (0, 0) h0
    obtain ⟨x, hxX, hmax_le, hinner_le⟩ := interior_subset (hδ_ball (by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp [hδ_pos, abs_of_pos hδ_pos, half_lt_self hδ_pos] :
      ((0 : ℝ), -(δ / 2)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ))
    have hvi := Optimization.inner_sub_metricProj_le_zero (feasibleSet_nonempty hreg)
      (feasibleSet_isClosed hsip) (feasibleSet_convex hsip) y
      ⟨hxX, (maxConstraint_le_iff hsip hxX).mp hmax_le⟩
    have hneg : ⟪yHat - y, x - yHat⟫_ℝ = -⟪y - yHat, x - yHat⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  obtain ⟨f, hfu_pos⟩ :=
    geometric_hahn_banach_point_open hS_conv.interior isOpen_interior h0_not_int
  have hf0 : f (0, 0) = 0 := map_zero f
  have hf_nonneg : ∀ p ∈ S, 0 ≤ f p := by
    rintro p ⟨xp, hxpX, hp1, hp2⟩
    let p₀ : ℝ × ℝ := (P.maxConstraint xBar + 1, ⟪yHat - y, xBar - yHat⟫_ℝ + 1)
    let s : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    have hs_pos (m : ℕ) : 0 < s m := by dsimp [s]; positivity
    have hs_lt1 (m : ℕ) : s m < 1 := by
      dsimp [s]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hq_int (m : ℕ) : (1 - s m) • p + s m • p₀ ∈ interior S := by
      let xm := (1 - s m) • xp + s m • xBar
      have hs_p : 0 < s m := hs_pos m
      have h1m : 0 ≤ 1 - s m := by linarith [hs_lt1 m]
      have hxmX : xm ∈ P.X := hsip.1.2.2 hxpX hxBar_feas.1 h1m hs_p.le (by ring)
      refine mem_interior.mpr ⟨Set.Ioi (P.maxConstraint xm) ×ˢ Set.Ioi ⟪yHat - y, xm - yHat⟫_ℝ,
        fun ⟨_, _⟩ ⟨ha, hb⟩ ↦ ⟨xm, hxmX, ha.le, hb.le⟩, isOpen_Ioi.prod isOpen_Ioi, ⟨?_, ?_⟩⟩
      · have hcv := (convexOn_maxConstraint hsip).2 hxpX hxBar_feas.1 h1m hs_p.le (by ring)
        change P.maxConstraint xm ≤ (1 - s m) * P.maxConstraint xp + s m * P.maxConstraint xBar
          at hcv
        change P.maxConstraint xm < (1 - s m) * p.1 + s m * (P.maxConstraint xBar + 1); nlinarith
      · have hvec : xm - yHat = (1 - s m) • (xp - yHat) + s m • (xBar - yHat) := by
          calc xm - yHat = ((1 - s m) • xp + s m • xBar) - ((1 - s m) + s m) • yHat := by
                rw [sub_add_cancel, one_smul]
            _ = (1 - s m) • (xp - yHat) + s m • (xBar - yHat) := by module
        rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        simp only [Set.mem_Ioi, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
    have hs_tend : Tendsto s atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ (hs_pos m).le) (fun m ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hfq_tend : Tendsto (fun m ↦ f ((1 - s m) • p + s m • p₀)) atTop (𝓝 (f p)) := by
      have hpt : Tendsto (fun m ↦ (1 - s m) • p + s m • p₀) atTop
          (𝓝 ((1 - (0 : ℝ)) • p + (0 : ℝ) • p₀)) :=
        ((tendsto_const_nhds.sub hs_tend).smul_const p).add (hs_tend.smul_const p₀)
      rw [sub_zero, one_smul, zero_smul, add_zero] at hpt
      exact f.continuous.continuousAt.tendsto.comp hpt
    exact ge_of_tendsto' hfq_tend fun m ↦ (hf0 ▸ hfu_pos _ (hq_int m)).le
  set l₁ : ℝ := f (1, 0)
  set l₂ : ℝ := f (0, 1)
  have hf_eq : ∀ a b : ℝ, f (a, b) = a * l₁ + b * l₂ := fun a b ↦ by
    have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let num := P.maxConstraint xBar * l₁ + ⟪yHat - y, xBar - yHat⟫_ℝ * l₂ + 1
  have hl₁_nn : 0 ≤ l₁ := by
    by_contra hl₁; push Not at hl₁
    set t := max 0 (num / (-l₁))
    have h1 := hf_nonneg (P.maxConstraint xBar + t, ⟪yHat - y, xBar - yHat⟫_ℝ)
      ⟨xBar, hxBar_feas.1, le_add_of_nonneg_right (le_max_left _ _), le_rfl⟩
    rw [hf_eq] at h1
    have h2 : num ≤ (-l₁) * t := by
      have h := mul_le_mul_of_nonneg_left (le_max_right 0 (num / (-l₁))) (neg_pos.mpr hl₁).le
      rwa [mul_div_cancel₀ _ (neg_pos.mpr hl₁).ne'] at h
    have h1' : 0 ≤ num - 1 - (-l₁) * t := by convert h1 using 1; dsimp [num]; ring
    linarith
  have hl₂_nn : 0 ≤ l₂ := by
    by_contra hl₂; push Not at hl₂
    set t := max 0 (num / (-l₂))
    have h1 := hf_nonneg (P.maxConstraint xBar, ⟪yHat - y, xBar - yHat⟫_ℝ + t)
      ⟨xBar, hxBar_feas.1, le_rfl, le_add_of_nonneg_right (le_max_left _ _)⟩
    rw [hf_eq] at h1
    have h2 : num ≤ (-l₂) * t := by
      have h := mul_le_mul_of_nonneg_left (le_max_right 0 (num / (-l₂))) (neg_pos.mpr hl₂).le
      rwa [mul_div_cancel₀ _ (neg_pos.mpr hl₂).ne'] at h
    have h1' : 0 ≤ num - 1 - (-l₂) * t := by convert h1 using 1; dsimp [num]; ring
    linarith
  have hl₂_pos : 0 < l₂ := by
    rcases eq_or_lt_of_le hl₂_nn with hl₂0 | hl₂p
    · exfalso
      have hbar := hf_nonneg (P.maxConstraint xBar, ⟪yHat - y, xBar - yHat⟫_ℝ)
        ⟨xBar, hxBar_feas.1, le_rfl, le_rfl⟩
      rw [hf_eq, ← hl₂0, mul_zero, add_zero] at hbar
      have hl₁_eq : l₁ = 0 := by
        rcases eq_or_lt_of_le hl₁_nn with h0 | hp
        · exact h0.symm
        · nlinarith
      obtain ⟨p₀, hp₀⟩ := hS_int_ne
      have hp₀_pos := hf0 ▸ hfu_pos p₀ hp₀
      rw [hf_eq, hl₁_eq, ← hl₂0] at hp₀_pos; simp at hp₀_pos
    · exact hl₂p
  refine ⟨l₁ / l₂, div_nonneg hl₁_nn hl₂_pos.le, fun x hxX ↦ ?_⟩
  have hmem := hf_nonneg (P.maxConstraint x, ⟪yHat - y, x - yHat⟫_ℝ) ⟨x, hxX, le_rfl, le_rfl⟩
  rw [hf_eq, show ⟪yHat - y, x - yHat⟫_ℝ = -⟪y - yHat, x - yHat⟫_ℝ by
    rw [← inner_neg_left, neg_sub]] at hmem
  rw [div_mul_eq_mul_div, le_div_iff₀ hl₂_pos]; linarith

private lemma dist_metricProj_feasibleSet_le {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X G_0 : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hG0_strict : ∀ x ∈ P.levelSet 0,
      ∀ c ∈ convexHull ℝ
        ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
        G_0 ≤ ‖c‖)
    {y : EuclideanSpace ℝ (Fin n)} (hyX : y ∈ P.X) {η_k : ℝ} (hη_nn : 0 ≤ η_k)
    (hy_tol : P.maxConstraint y ≤ η_k)
    (hbdy : y ∈ P.feasibleSet ∨ Optimization.metricProj P.feasibleSet y ∈ interior P.X) :
    ‖y - Optimization.metricProj P.feasibleSet y‖ ≤ η_k / G_0 := by
  set yHat := Optimization.metricProj P.feasibleSet y
  have hyHat_feas : yHat ∈ P.feasibleSet :=
    Optimization.metricProj_mem (feasibleSet_nonempty hreg) (feasibleSet_isClosed hsip)
      (feasibleSet_convex hsip) y
  rcases hbdy with hy_feas | hyHat_int
  · have heq : yHat = y := Optimization.metricProj_eq_self hy_feas
    rw [heq, sub_self, norm_zero]
    exact div_nonneg hη_nn hG0_pos.le
  · by_cases hy_feas : y ∈ P.feasibleSet
    · have heq : yHat = y := Optimization.metricProj_eq_self hy_feas
      rw [heq, sub_self, norm_zero]
      exact div_nonneg hη_nn hG0_pos.le
    · set v := y - yHat
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ hy_feas (sub_eq_zero.mp h ▸ hyHat_feas)
      have hyHat_max_le : P.maxConstraint yHat ≤ 0 :=
        (maxConstraint_le_iff hsip hyHat_feas.1).mpr hyHat_feas.2
      have hyHat_max_eq : P.maxConstraint yHat = 0 := by
        rcases lt_or_eq_of_le hyHat_max_le with hlt | heq
        · exfalso
          have hcont : ContinuousAt P.maxConstraint yHat :=
            (convexOn_maxConstraint hsip).continuousOn_interior.continuousAt
              (isOpen_interior.mem_nhds hyHat_int)
          have hopen_lt : {x ∈ interior P.X | P.maxConstraint x < 0} ∈ 𝓝 yHat :=
            Filter.inter_mem (isOpen_interior.mem_nhds hyHat_int)
              (hcont.preimage_mem_nhds (Iio_mem_nhds hlt))
          have hline : Tendsto (fun t : ℝ ↦ yHat + t • v) (𝓝[>] 0) (𝓝 yHat) := by
            have h1 : Tendsto (fun t : ℝ ↦ yHat + t • v) (𝓝 0) (𝓝 (yHat + (0 : ℝ) • v)) :=
              tendsto_const_nhds.add (tendsto_id.smul_const v)
            rw [zero_smul, add_zero] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          obtain ⟨t, ht_pos, hw_int, hw_lt⟩ :=
            Filter.Eventually.exists (Filter.inter_mem self_mem_nhdsWithin (hline hopen_lt))
          dsimp only at hw_int hw_lt
          have hvi : ⟪y - yHat, (yHat + t • v) - yHat⟫_ℝ ≤ 0 :=
            Optimization.inner_sub_metricProj_le_zero (feasibleSet_nonempty hreg)
              (feasibleSet_isClosed hsip) (feasibleSet_convex hsip) y
              ⟨interior_subset hw_int,
                (maxConstraint_le_iff hsip (interior_subset hw_int)).mp hw_lt.le⟩
          rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvi
          have hv2 : 0 < ‖y - yHat‖ ^ 2 := sq_pos_of_pos hv_pos
          have ht_gt : 0 < t := Set.mem_Ioi.mp ht_pos
          nlinarith
        · exact heq
      have hyHat_level : yHat ∈ P.levelSet 0 := ⟨hyHat_feas.1, hyHat_max_eq⟩
      obtain ⟨μ, hμ_nn, hμ_ineq⟩ := slater_lagrange_multiplier hsip hreg (y := y)
      set A := P.activeConstraintSet yHat
      set G := (fun u ↦ μ • gradient (fun w ↦ P.f w u) yHat) '' A
      set K := convexHull ℝ G
      have hA_ne : A.Nonempty := nonempty_activeConstraintSet hsip hyHat_feas.1
      have hK_conv : Convex ℝ K := convex_convexHull ℝ G
      have hv_mem_K : v ∈ closure K := by
        by_contra hvK
        obtain ⟨δ, hδ_pos, hball_disj⟩ :=
          Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hvK)
        let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ c ∈ K, Metric.ball c δ
        have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
        have hU_conv : Convex ℝ U := by
          rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
          rcases Set.mem_iUnion₂.mp hz₁ with ⟨c₁, hc₁K, hz₁_b⟩
          rcases Set.mem_iUnion₂.mp hz₂ with ⟨c₂, hc₂K, hz₂_b⟩
          refine Set.mem_iUnion₂.mpr ⟨a • c₁ + b • c₂, hK_conv hc₁K hc₂K ha hb hab, ?_⟩
          rw [Metric.mem_ball, dist_eq_norm] at hz₁_b hz₂_b ⊢
          have hdiff : (a • z₁ + b • z₂) - (a • c₁ + b • c₂) =
              a • (z₁ - c₁) + b • (z₂ - c₂) := by module
          rw [hdiff]
          calc ‖a • (z₁ - c₁) + b • (z₂ - c₂)‖
              ≤ ‖a • (z₁ - c₁)‖ + ‖b • (z₂ - c₂)‖ := norm_add_le _ _
            _ = a * ‖z₁ - c₁‖ + b * ‖z₂ - c₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
            _ < a * δ + b * δ := by
                by_cases ha0 : a = 0
                · have hb1 : b = 1 := by linarith
                  rw [ha0, hb1]; simp only [zero_mul, one_mul, zero_add]; exact hz₂_b
                · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                  linarith [mul_lt_mul_of_pos_left hz₁_b ha_pos,
                    mul_le_mul_of_nonneg_left hz₂_b.le hb]
            _ = δ := by linear_combination δ * hab
        have hvU : v ∉ U := by
          intro hv_in
          rcases Set.mem_iUnion₂.mp hv_in with ⟨c, hcK, hvc⟩
          rw [Metric.mem_ball, dist_comm, ← Metric.mem_ball] at hvc
          exact hball_disj hvc (subset_closure hcK)
        obtain ⟨f, hfU⟩ := geometric_hahn_banach_point_open hU_conv hU_open hvU
        set w : EuclideanSpace ℝ (Fin n) := -((InnerProductSpace.toDual ℝ _).symm f)
        have hfw : ∀ z : EuclideanSpace ℝ (Fin n), ⟪w, z⟫_ℝ = -f z := fun z ↦ by
          dsimp [w]
          rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply,
            (InnerProductSpace.toDual ℝ _).apply_symm_apply]
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hv0 : ⟪w, v⟫_ℝ = 0 := by rw [hw0, inner_zero_left]
          obtain ⟨u₀, hu₀⟩ := hA_ne
          set c₀ := μ • gradient (fun z ↦ P.f z u₀) yHat
          have hc₀U : c₀ ∈ U := Set.mem_iUnion₂.mpr
            ⟨c₀, subset_convexHull ℝ G ⟨u₀, hu₀, rfl⟩, Metric.mem_ball_self hδ_pos⟩
          have hc0 : ⟪w, c₀⟫_ℝ = 0 := by rw [hw0, inner_zero_left]
          have hfc := hfU c₀ hc₀U
          rw [hfw] at hv0 hc0; linarith
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hsep : ∀ u ∈ A,
            ⟪w, μ • gradient (fun z ↦ P.f z u) yHat⟫_ℝ < ⟪w, v⟫_ℝ := by
          intro u hu
          have hcU : μ • gradient (fun z ↦ P.f z u) yHat ∈ U := Set.mem_iUnion₂.mpr
            ⟨μ • gradient (fun z ↦ P.f z u) yHat,
              subset_convexHull ℝ G ⟨u, hu, rfl⟩, Metric.mem_ball_self hδ_pos⟩
          have hfc := hfU _ hcU
          rw [hfw, hfw]; linarith
        obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior yHat hyHat_int
        let t : ℕ → ℝ := fun m ↦ r₀ / ((‖w‖ + 1) * ((m : ℝ) + 2))
        let x : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ yHat + t m • w
        have ht_pos (m : ℕ) : 0 < t m := by dsimp [t]; positivity
        have hx_int (m : ℕ) : x m ∈ interior P.X := by
          refine hr₀_sub ?_
          rw [Metric.mem_ball, dist_eq_norm, show x m - yHat = t m • w by simp [x], norm_smul,
            Real.norm_of_nonneg (ht_pos m).le]
          have hden : ‖w‖ < (‖w‖ + 1) * ((m : ℝ) + 2) := by
            nlinarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) m]
          calc t m * ‖w‖ = r₀ * (‖w‖ / ((‖w‖ + 1) * ((m : ℝ) + 2))) := by dsimp [t]; ring
            _ < r₀ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 hden) hr₀_pos
            _ = r₀ := mul_one r₀
        choose u hu_act using fun m ↦ nonempty_activeConstraintSet hsip (interior_subset (hx_int m))
        have hstep_ge (m : ℕ) : ⟪w, v⟫_ℝ ≤ ⟪w, μ • gradient (fun z ↦ P.f z (u m)) (x m)⟫_ℝ := by
          have hg := convex_gradient_inner_le (hsip.2.2.2.2 (u m) (hu_act m).1).1
            ((hsip.2.2.2.2 (u m) (hu_act m).1).2.1 (x m)) yHat
          have hyHat_sub : yHat - x m = -(t m • w) := by simp [x]
          rw [hyHat_sub, inner_neg_right, real_inner_smul_right] at hg
          have h0_le : P.f yHat (u m) ≤ 0 :=
            (le_maxConstraint hsip hyHat_feas.1 (hu_act m).1).trans hyHat_max_le
          have hsl := hμ_ineq (x m) (interior_subset (hx_int m))
          rw [show x m - yHat = t m • w by simp [x], real_inner_smul_right,
            DistConvexSIP.maxConstraint_def, ← (hu_act m).2] at hsl
          change t m * ⟪v, w⟫_ℝ ≤ μ * P.f (x m) (u m) at hsl
          have hμ_g := mul_le_mul_of_nonneg_left
            (by linarith : P.f (x m) (u m) ≤ t m * ⟪gradient (fun z ↦ P.f z (u m)) (x m), w⟫_ℝ)
            hμ_nn
          have hmul : t m * ⟪v, w⟫_ℝ ≤ t m * (μ * ⟪gradient (fun z ↦ P.f z (u m)) (x m), w⟫_ℝ) := by
            linarith
          have hdiv := le_of_mul_le_mul_left hmul (ht_pos m)
          rw [real_inner_smul_right, real_inner_comm v w,
            real_inner_comm (gradient (fun z ↦ P.f z (u m)) (x m)) w]
          exact hdiv
        obtain ⟨uStar, huStarU, φ, hφ_mono, hu_tend⟩ :=
          hsip.2.2.1.2.tendsto_subseq fun m ↦ (hu_act m).1
        have ht_tend : Tendsto (fun m ↦ t (φ m)) atTop (𝓝 0) := by
          have hlim0 : Tendsto (fun m : ℕ ↦ (r₀ / (‖w‖ + 1)) * (1 / ((m : ℝ) + 1)))
              atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul
              (tendsto_one_div_add_atTop_nhds_zero_nat :
                Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0))
          refine squeeze_zero (fun m ↦ (ht_pos (φ m)).le) (fun m ↦ ?_) hlim0
          dsimp [t]
          have hφ_le : m ≤ φ m := hφ_mono.id_le m
          have hle_den : ((m : ℝ) + 1) ≤ ((φ m : ℝ) + 2) := by
            exact_mod_cast (by omega : m + 1 ≤ φ m + 2)
          rw [div_mul_eq_div_div, mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [norm_nonneg w])
        have hx_tend : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 yHat) := by
          simpa [x] using tendsto_const_nhds.add (ht_tend.smul_const w)
        have hxu_tend : Tendsto (fun m ↦ (x (φ m), u (φ m))) atTop (𝓝 (yHat, uStar)) := by
          rw [nhds_prod_eq]; exact hx_tend.prodMk hu_tend
        have hf_tend : Tendsto (fun m ↦ P.f (x (φ m)) (u (φ m))) atTop (𝓝 (P.f yHat uStar)) :=
          (hsip.2.2.2.1 (yHat, uStar) ⟨hyHat_feas.1, huStarU⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxu_tend
              (Eventually.of_forall fun m ↦ ⟨interior_subset (hx_int (φ m)), (hu_act (φ m)).1⟩))
        have huStarA : uStar ∈ A := by
          refine ⟨huStarU, le_antisymm (le_maxConstraint hsip hyHat_feas.1 huStarU) ?_⟩
          obtain ⟨u₀, hu₀A⟩ := hA_ne
          rw [← hu₀A.2]
          exact le_of_tendsto_of_tendsto
            (((hsip.2.2.2.2 u₀ hu₀A.1).2.1.continuous.continuousAt.tendsto).comp hx_tend) hf_tend
            (Eventually.of_forall fun m ↦
              (le_maxConstraint hsip (interior_subset (hx_int (φ m))) hu₀A.1).trans_eq
                (hu_act (φ m)).2.symm)
        have hg_tend : Tendsto (fun m ↦ gradient (fun z ↦ P.f z (u (φ m))) (x (φ m)))
            atTop (𝓝 (gradient (fun z ↦ P.f z uStar) yHat)) :=
          (continuousOn_gradient_prod hsip (yHat, uStar) ⟨hyHat_int, huStarU⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxu_tend
              (Eventually.of_forall fun m ↦ ⟨hx_int (φ m), (hu_act (φ m)).1⟩))
        have hgrad_tend : Tendsto (fun m ↦ ⟪w, μ • gradient (fun z ↦ P.f z (u (φ m))) (x (φ m))⟫_ℝ)
            atTop (𝓝 ⟪w, μ • gradient (fun z ↦ P.f z uStar) yHat⟫_ℝ) :=
          tendsto_const_nhds.inner (hg_tend.const_smul μ)
        linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hgrad_tend
          (Eventually.of_forall fun m ↦ hstep_ge (φ m)), hsep uStar huStarA]
      have hinner_v_le : ⟪v, v⟫_ℝ ≤ μ * η_k := by
        have hsub : K ⊆ {c : EuclideanSpace ℝ (Fin n) | ⟪c, v⟫_ℝ ≤ μ * η_k} := by
          refine convexHull_min ?_ (fun g₁ hg₁ g₂ hg₂ a b ha hb hab ↦ ?_)
          · rintro _ ⟨u, hu, rfl⟩
            change ⟪μ • gradient (fun w ↦ P.f w u) yHat, v⟫_ℝ ≤ μ * η_k
            have hg := convex_gradient_inner_le (hsip.2.2.2.2 u hu.1).1
              ((hsip.2.2.2.2 u hu.1).2.1 yHat) y
            have hfxu : P.f yHat u = 0 := hu.2.trans hyHat_max_eq
            have hfyu : P.f y u ≤ η_k := (le_maxConstraint hsip hyX hu.1).trans hy_tol
            rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (by linarith) hμ_nn
          · change ⟪g₁, v⟫_ℝ ≤ μ * η_k at hg₁
            change ⟪g₂, v⟫_ℝ ≤ μ * η_k at hg₂
            change ⟪a • g₁ + b • g₂, v⟫_ℝ ≤ μ * η_k
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            calc a * ⟪g₁, v⟫_ℝ + b * ⟪g₂, v⟫_ℝ
                ≤ a * (μ * η_k) + b * (μ * η_k) :=
                  add_le_add (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
              _ = μ * η_k := by linear_combination (μ * η_k) * hab
        have hcl : IsClosed {c : EuclideanSpace ℝ (Fin n) | ⟪c, v⟫_ℝ ≤ μ * η_k} :=
          isClosed_le (continuous_id.inner continuous_const) continuous_const
        exact hcl.closure_subset_iff.mpr hsub hv_mem_K
      have hμ_pos : 0 < μ := by
        rcases eq_or_lt_of_le hμ_nn with h0 | hp
        · rw [← h0, zero_mul, real_inner_self_eq_norm_sq] at hinner_v_le
          linarith [sq_pos_of_pos hv_pos]
        · exact hp
      have hnorm_v_ge : μ * G_0 ≤ ‖v‖ := by
        have hmap : K = (fun g ↦ μ • g) ''
            convexHull ℝ ((fun u ↦ gradient (fun w ↦ P.f w u) yHat) '' A) := by
          have hlin : (HSMul.hSMul μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
              LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin n)) μ := rfl
          dsimp [K, G]
          rw [← Set.image_image, hlin,
            ← (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin n)) μ).image_convexHull _]
        have hsub : K ⊆ {c : EuclideanSpace ℝ (Fin n) | μ * G_0 ≤ ‖c‖} := by
          rw [hmap]
          rintro _ ⟨c₀, hc₀, rfl⟩
          change μ * G_0 ≤ ‖μ • c₀‖
          rw [norm_smul, Real.norm_of_nonneg hμ_nn]
          exact mul_le_mul_of_nonneg_left (hG0_strict yHat hyHat_level c₀ hc₀) hμ_nn
        have hcl : IsClosed {c : EuclideanSpace ℝ (Fin n) | μ * G_0 ≤ ‖c‖} :=
          isClosed_le continuous_const continuous_norm
        exact hcl.closure_subset_iff.mpr hsub hv_mem_K
      rw [real_inner_self_eq_norm_sq] at hinner_v_le
      have hprod : ‖v‖ * (μ * G_0) ≤ μ * η_k := by nlinarith [norm_nonneg v]
      exact (le_div_iff₀ hG0_pos).mpr (le_of_mul_le_mul_left (by linarith) hμ_pos)

private lemma ball_inter_feasible_nonempty_of_step {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X G_0 : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hG0_strict : ∀ x ∈ P.levelSet 0,
      ∀ c ∈ convexHull ℝ
        ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
        G_0 ≤ ‖c‖)
    {A : Matrix (Fin V) (Fin V) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin V)) (k : ℕ)
    {x : Fin V → EuclideanSpace ℝ (Fin n)}
    (hx_mem_feas : ∀ j : Fin V, x j ∈ P.X ∧ P.maxConstraint (x j) ≤ feasTol k)
    (i : Fin V)
    (hbdy : (∑ j : Fin V, A i j • x j) ∈ P.feasibleSet ∨
      Optimization.metricProj P.feasibleSet (∑ j : Fin V, A i j • x j) ∈ interior P.X) :
    let y := ∑ j : Fin V, A i j • x j
    let z := Optimization.metricProj P.X (y - outerStepSize P.diameter k • P.ζ i y)
    ‖y - Optimization.metricProj P.feasibleSet y‖ ≤ feasTol k / G_0 ∧
      Optimization.metricProj P.feasibleSet y ∈
        innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0 ∩ P.feasibleSet := by
  intro y z
  have hyX : y ∈ P.X := convexComb_mem_X hsip hA (fun j ↦ (hx_mem_feas j).1) i
  have hy_tol : P.maxConstraint y ≤ feasTol k := by
    rw [maxConstraint_le_iff hsip hyX]; intro u hu
    have hsum := (hsip.2.2.2.2 u hu).1.map_sum_le (p := x)
      (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
      (sum_row_of_mem_doublyStochastic hA i) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hsum
    calc P.f y u ≤ ∑ j : Fin V, A i j * P.f (x j) u := hsum
      _ ≤ ∑ j : Fin V, A i j * feasTol k := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            ((le_maxConstraint hsip (hx_mem_feas j).1 hu).trans (hx_mem_feas j).2)
            (nonneg_of_mem_doublyStochastic hA)
      _ = feasTol k := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hA i, one_mul]
  have hdist1 := dist_metricProj_feasibleSet_le hsip hreg hG0_pos hG0_strict hyX
    (feasTol_nonneg k) hy_tol hbdy
  have hdist2 := (outer_step_dist_bound hsip hreg hyX k i).2
  set yHat := Optimization.metricProj P.feasibleSet y
  have hyHat_feas := Optimization.metricProj_mem (feasibleSet_nonempty hreg)
    (feasibleSet_isClosed hsip) (feasibleSet_convex hsip) y
  have htri : ‖yHat - z‖ ≤ outerStepSize P.diameter k * F_X + feasTol k / G_0 := by
    calc ‖yHat - z‖ = ‖(y - z) - (y - yHat)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖y - yHat‖ := norm_sub_le _ _
      _ ≤ outerStepSize P.diameter k * F_X + feasTol k / G_0 := add_le_add hdist2 hdist1
  exact ⟨hdist1, ⟨hyHat_feas.1, htri⟩, hyHat_feas⟩

end BallIntersectionHelpers

/-- **Lemma `lem:ball`** (`S3_Lemmas.tex:82`): under `(1)`, `(A1)`–`(A3)`, and boundary regularity
(`y^k_i ∈ 𝔽 ∨ metricProj 𝔽 (y^k_i) ∈ interior 𝕏`), the Euclidean projection of `y^k_i` onto `𝔽`
lies within distance `η_k / G_0` of `y^k_i` and belongs to `𝔹^k_i ∩ 𝔽`. -/
theorem lemma_ball_inter_feasible_nonempty {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hG0_strict : ∀ x ∈ P.levelSet 0,
      ∀ c ∈ convexHull ℝ
        ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
        G_0 ≤ ‖c‖)
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    (hA : net.A k ∈ doublyStochastic ℝ (Fin V))
    (hx_mem_feas : ∀ j : Fin V, exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    (i : Fin V)
    (hbdy : exec.y k i ∈ P.feasibleSet ∨
      Optimization.metricProj P.feasibleSet (exec.y k i) ∈ interior P.X) :
    ‖exec.y k i - Optimization.metricProj P.feasibleSet (exec.y k i)‖ ≤ feasTol k / G_0 ∧
      Optimization.metricProj P.feasibleSet (exec.y k i) ∈
        innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0 ∩
          P.feasibleSet := by
  have hy_eq := exec.consensus_step k hk i
  have hz_eq := exec.outer_step k hk i
  have hbdy' : (∑ j : Fin V, net.A k i j • exec.x k j) ∈ P.feasibleSet ∨
      Optimization.metricProj P.feasibleSet (∑ j : Fin V, net.A k i j • exec.x k j) ∈
        interior P.X := by simpa [hy_eq] using hbdy
  simpa [hy_eq, hz_eq] using
    ball_inter_feasible_nonempty_of_step hsip hreg hG0_pos hG0_strict hA k hx_mem_feas i hbdy'

/-- **Counterexample for `lem:ball` without boundary regularity** (`README.md#formalization-notes`):
on the 2-simplex
`𝕏 = {x ∈ ℝ² | 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ x₁ + x₂ ≤ 1}` with `𝕌 = {0}`, `f(x, 0) = x₁ + 2 x₂ - 1`,
`F_1 = 0`, `ζ_{1, x} = 0`, and `x^1_1 = (0, 1) ∈ 𝕏` (which satisfies `f̄(x^1_1) = 1 = η_1`),
`metricProj 𝔽 (x^1_1) = (0, 1/2)` lies on `∂𝕏` outside `interior 𝕏` and `𝔹^1_1 ∩ 𝔽 = ∅`. -/
theorem counterexample_lemma_ball_boundary :
    ∃ (P : DistConvexSIP 1 2 1) (x0 : EuclideanSpace ℝ (Fin 2)),
      IsConvexSIPProblem P ∧
      RegularityAssumptions P 0 (Real.sqrt 5) ∧
      x0 ∈ P.X ∧
      P.maxConstraint x0 = 1 ∧
      feasTol 1 = 1 ∧
      innerBall P x0 (outerStepSize P.diameter 1) (feasTol 1) 0 (Real.sqrt 5) ∩
        P.feasibleSet = ∅ := by
  let X2 : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
  let P : DistConvexSIP 1 2 1 :=
    { X := X2, F := fun _ _ ↦ 0, Uset := {0}, f := fun x _ ↦ x 0 + 2 * x 1 - 1, ζ := fun _ _ ↦ 0 }
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hX_conv : Convex ℝ X2 := fun x hx y hy a b ha hb _ ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  have hX_closed : IsClosed X2 := by
    have heq : X2 = {x | 0 ≤ x 0} ∩ ({x | 0 ≤ x 1} ∩ {x | x 0 + x 1 ≤ 1}) := by
      ext x; simp [X2]
    rw [heq]; exact (isClosed_le continuous_const hc0).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le (hc0.add hc1) continuous_const))
  have hX_bdd : Bornology.IsBounded X2 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2.1, hx.2.2]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hX_int : (interior X2).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
    have heq : U = {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩ {x | x 0 + x 1 < 1}) := by
      ext x; simp [U]
    refine ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], mem_interior.mpr
      ⟨U, fun x hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩,
        heq ▸ (isOpen_lt continuous_const hc0).inter
          ((isOpen_lt continuous_const hc1).inter (isOpen_lt (hc0.add hc1) continuous_const)),
        by simp [U]; norm_num⟩⟩
  let gvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hlin : ∀ (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2)),
      P.f w u = ⟪gvec, w⟫_ℝ - 1 := fun u w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [P, gvec, dotProduct, Fin.sum_univ_two]; ring
  have hgrad_f : ∀ (u : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2)),
      gradient (fun w ↦ P.f w u) x = gvec := fun u x ↦ by
    have hfderiv : HasFDerivAt (fun w ↦ P.f w u) (InnerProductSpace.toDual ℝ _ gvec) x := by
      simpa [funext (hlin u), InnerProductSpace.toDual_apply_apply] using
        ((InnerProductSpace.toDual ℝ _ gvec).hasFDerivAt).sub_const (1 : ℝ)
    exact (hfderiv.hasGradientAt.gradient).trans
      ((InnerProductSpace.toDual ℝ _).symm_apply_apply gvec)
  have hgrad_norm : ‖gvec‖ = Real.sqrt 5 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg gvec),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [gvec]; norm_num
  have hsip : IsConvexSIPProblem P := by
    refine ⟨⟨hX_int, Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd, hX_conv⟩,
      fun _ ↦ ⟨convexOn_const 0 hX_conv,
        fun x hx ↦ (Optimization.mem_subdiffOn_iff hx).mpr fun y _ ↦ by simp [P]⟩,
      ⟨Set.singleton_nonempty 0, isCompact_singleton⟩,
      (((hc0.comp continuous_fst).add (continuous_const.mul (hc1.comp continuous_fst))).sub
        continuous_const).continuousOn,
      fun u _ ↦ ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
          simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
        fun x ↦ by
          rw [funext (hlin u)]
          exact ((InnerProductSpace.toDual ℝ _ gvec).differentiableAt).sub_const (1 : ℝ),
        by simp_rw [hgrad_f u]; exact continuous_const⟩⟩
  have hreg : RegularityAssumptions P 0 (Real.sqrt 5) :=
    ⟨⟨(0 : EuclideanSpace ℝ (Fin 2)),
        ⟨⟨by simp [P, X2], fun _ _ ↦ by simp [P]⟩, fun _ _ ↦ by simp [P]⟩⟩,
      ⟨le_rfl, fun _ _ _ ↦ by simp [P]⟩,
      ⟨Real.sqrt_nonneg _, fun x _ u _ ↦ by rw [hgrad_f u x, hgrad_norm]⟩⟩
  refine ⟨P, x0, hsip, hreg, by simp [P, X2, x0], ?_, by simp [feasTol_def], ?_⟩
  · rw [DistConvexSIP.maxConstraint_def]
    simp only [P, Optimization.supEnvelope_singleton, x0,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · ext x
    simp only [Set.mem_inter_iff, mem_innerBall_iff, DistConvexSIP.mem_feasibleSet_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx_ball hxX hfeas
    have hx_norm : ‖x - x0‖ ≤ 1 / Real.sqrt 5 := by
      have h1 := hx_ball.2
      simp only [mul_zero, zero_add, feasTol_def, Nat.cast_one, Real.sqrt_one, div_one] at h1
      exact h1
    have hsq : ‖x - x0‖ ^ 2 ≤ (1 / Real.sqrt 5) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - x0)]) hx_norm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [PiLp.sub_apply, x0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at hsq
    have h5 : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hx1_le : x 1 ≤ 1 / 2 := by
      have hf0 := hfeas 0 (Set.mem_singleton 0); simp only [P] at hf0; linarith [hxX.1]
    have hx1_gt : 1 / 2 < x 1 := by
      by_contra hle; push Not at hle; nlinarith [sq_nonneg (x 0 - 0)]
    linarith

/-! ### 5. Inner Polyak loop termination bound (`prop:maxstep`) -/

section InnerLoopHelpers

private lemma inner_iterate_mem {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {F_X G_0 : ℝ} (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    {z : EuclideanSpace ℝ (Fin n)} (hzX : z ∈ P.X) (k M : ℕ)
    {zbar : ℕ → EuclideanSpace ℝ (Fin n)} {ubar : ℕ → EuclideanSpace ℝ (Fin m)}
    (hz1 : zbar 1 = z)
    (hstep : ∀ ℓ ∈ Finset.Icc 1 M,
      zbar (ℓ + 1) = Optimization.metricProj
        (innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0)
        (zbar ℓ - polyakStepSize P (zbar ℓ) (ubar ℓ) •
          gradient (fun w ↦ P.f w (ubar ℓ)) (zbar ℓ)))
    {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 (M + 1)) :
    zbar ℓ ∈ innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0 := by
  obtain ⟨hB_ne, hB_cl, hB_conv⟩ := innerBall_nonempty_closed_convex hsip hFX hG0 hzX k
  obtain ⟨hℓ1, hℓM⟩ := Finset.mem_Icc.mp hℓ; clear hℓ
  induction ℓ, hℓ1 using Nat.le_induction with
  | base =>
    rw [hz1]
    have hr_nn : 0 ≤ outerStepSize P.diameter k * F_X + feasTol k / G_0 :=
      add_nonneg (mul_nonneg (outerStepSize_nonneg P k) hFX)
        (div_nonneg (feasTol_nonneg k) hG0.le)
    exact ⟨hzX, by simp [hr_nn]⟩
  | succ r hr _ =>
    rw [hstep r (Finset.mem_Icc.mpr ⟨hr, by omega⟩)]
    exact Optimization.metricProj_mem hB_ne hB_cl hB_conv _

private lemma grad_norm_pos_of_f_pos {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {z ν : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.Uset) (hν : ν ∈ P.feasibleSet)
    (hf_pos : 0 < P.f z u) :
    0 < ‖gradient (fun w ↦ P.f w u) z‖ := by
  set g := gradient (fun w ↦ P.f w u) z
  have hgrad := convex_gradient_inner_le (hsip.2.2.2.2 u hu).1 ((hsip.2.2.2.2 u hu).2.1 z) ν
  have hfν : P.f ν u ≤ 0 := hν.2 u hu
  have h1 : 0 < ⟪g, z - ν⟫_ℝ := by
    have : ⟪g, z - ν⟫_ℝ = -⟪g, ν - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    dsimp [g] at this ⊢; linarith
  have h2 : ⟪g, z - ν⟫_ℝ ≤ ‖g‖ * ‖z - ν‖ := real_inner_le_norm g (z - ν)
  by_contra h0; push Not at h0
  rw [le_antisymm h0 (norm_nonneg g), zero_mul] at h2; linarith

private lemma polyak_step_sq_sub_le {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X G_0 : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    {z : EuclideanSpace ℝ (Fin n)} (k : ℕ)
    {z_curr z_next : EuclideanSpace ℝ (Fin n)} {u_curr : EuclideanSpace ℝ (Fin m)}
    {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ν ∈ innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0 ∩ P.feasibleSet)
    (hz_curr : z_curr ∈ P.X) (hu_curr : u_curr ∈ P.Uset)
    (hf_pos : 0 < P.f z_curr u_curr)
    (hstep : z_next = Optimization.metricProj
      (innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0)
      (z_curr - polyakStepSize P z_curr u_curr •
        gradient (fun w ↦ P.f w u_curr) z_curr)) :
    (P.f z_curr u_curr) ^ 2 / G_X ^ 2 ≤ ‖ν - z_curr‖ ^ 2 - ‖ν - z_next‖ ^ 2 := by
  set g := gradient (fun w ↦ P.f w u_curr) z_curr
  set η := polyakStepSize P z_curr u_curr
  have hgrad_ineq := convex_gradient_inner_le (hsip.2.2.2.2 u_curr hu_curr).1
    ((hsip.2.2.2.2 u_curr hu_curr).2.1 z_curr) ν
  have hfν_le : P.f ν u_curr ≤ 0 := hν.2.2 u_curr hu_curr
  have hinner_le : ⟪g, ν - z_curr⟫_ℝ ≤ -P.f z_curr u_curr := by dsimp [g]; linarith
  have hg_pos : 0 < ‖g‖ := grad_norm_pos_of_f_pos hsip hu_curr hν.2 hf_pos
  have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hg_pos
  have hη_pos : 0 < η := div_pos hf_pos hg_sq_pos
  have hproj : ‖z_next - ν‖ ≤ ‖(z_curr - η • g) - ν‖ := by
    rw [hstep]; simpa [Optimization.projSubgradStep_def] using
      Optimization.norm_projSubgradStep_sub_le η g z_curr hν.1
  have hproj_sq : ‖ν - z_next‖ ^ 2 ≤ ‖(ν - z_curr) + η • g‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (ν - z_next), norm_nonneg ((ν - z_curr) + η • g)]) (by
      rw [norm_sub_rev ν z_next, show (ν - z_curr) + η • g = -((z_curr - η • g) - ν) by abel,
        norm_neg]; exact hproj)
  have hexp : ‖(ν - z_curr) + η • g‖ ^ 2 =
      ‖ν - z_curr‖ ^ 2 + 2 * η * ⟪g, ν - z_curr⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
      real_inner_smul_right, real_inner_comm (ν - z_curr) g]; ring
  have hpolyak_id : 2 * η * (-P.f z_curr u_curr) + η ^ 2 * ‖g‖ ^ 2 =
      -((P.f z_curr u_curr) ^ 2 / ‖g‖ ^ 2) := by
    dsimp [η]; rw [polyakStepSize_def]
    change 2 * (P.f z_curr u_curr / ‖g‖ ^ 2) * (-P.f z_curr u_curr) +
      (P.f z_curr u_curr / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 = -((P.f z_curr u_curr) ^ 2 / ‖g‖ ^ 2)
    field_simp [hg_sq_pos.ne']; ring
  have h2 := mul_le_mul_of_nonneg_left hinner_le (by positivity : 0 ≤ 2 * η)
  have hg_le_GX : ‖g‖ ≤ G_X := hreg.2.2.2 z_curr hz_curr u_curr hu_curr
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hg_sq_pos
    (sq_le_sq' (by linarith [norm_nonneg g]) hg_le_GX)).trans (by linarith)

private lemma sum_Icc_sub_succ (a : ℕ → ℝ) (M : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 M, (a ℓ - a (ℓ + 1)) = a 1 - a (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]; ring

end InnerLoopHelpers

/-- **Proposition `prop:maxstep`** (`S3_Lemmas.tex:94`): for any reference point `ν ∈ 𝔹^k_i ∩ 𝔽`,
each inner Polyak step `1 ≤ ℓ ≤ θ_{ik}` decreases `‖ν - z̄^{k, ℓ}_i‖²` by at least
`f(z̄^{k, ℓ}_i, ū^{k, ℓ}_i)² / G_𝕏²`, and the total inner iteration count satisfies
`θ_{ik} ≤ (G_𝕏² / η_{k+1}²) (t_k F_𝕏 + η_k / G_0)²`. -/
theorem prop_maxstep_inner_iter_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    (i : Fin V) {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ν ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0 ∩
      P.feasibleSet) :
    (∀ ℓ ∈ Finset.Icc 1 (exec.θ i k),
      (P.f (exec.zbar i k ℓ) (exec.ubar i k ℓ)) ^ 2 / G_X ^ 2 ≤
        ‖ν - exec.zbar i k ℓ‖ ^ 2 - ‖ν - exec.zbar i k (ℓ + 1)‖ ^ 2) ∧
    (exec.θ i k : ℝ) ≤
      (G_X ^ 2 / (feasTol (k + 1)) ^ 2) *
        (outerStepSize P.diameter k * F_X + feasTol k / G_0) ^ 2 := by
  have hzX : exec.z k i ∈ P.X := by
    rw [exec.outer_step k hk i]
    exact Optimization.metricProj_mem (hsip.1.1.mono interior_subset) hsip.1.2.1.isClosed
      hsip.1.2.2 _
  have hzbar_mem : ∀ ℓ ∈ Finset.Icc 1 (exec.θ i k + 1),
      exec.zbar i k ℓ ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0 :=
    fun ℓ hℓ ↦ inner_iterate_mem hsip hreg.2.1.1 hG0_pos hzX k (exec.θ i k)
      (exec.inner_init_z k hk i) (exec.inner_step k hk i) hℓ
  have hubar_mem : ∀ ℓ ∈ Finset.Icc 1 (exec.θ i k), exec.ubar i k ℓ ∈ P.Uset := by
    intro ℓ hℓ; obtain ⟨hℓ1, hℓθ⟩ := Finset.mem_Icc.mp hℓ
    rcases eq_or_lt_of_le hℓ1 with rfl | hgt
    · rw [exec.inner_init_u k hk i]; exact (exec.outer_active k hk i).1
    · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      exact (exec.inner_active k hk i m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
  have hstep_ineq : ∀ ℓ ∈ Finset.Icc 1 (exec.θ i k),
      (P.f (exec.zbar i k ℓ) (exec.ubar i k ℓ)) ^ 2 / G_X ^ 2 ≤
        ‖ν - exec.zbar i k ℓ‖ ^ 2 - ‖ν - exec.zbar i k (ℓ + 1)‖ ^ 2 := fun ℓ hℓ ↦ by
    obtain ⟨hℓ1, hℓθ⟩ := Finset.mem_Icc.mp hℓ
    exact polyak_step_sq_sub_le hsip hreg k hν
      (hzbar_mem ℓ (Finset.mem_Icc.mpr ⟨hℓ1, by omega⟩)).1 (hubar_mem ℓ hℓ)
      ((feasTol_pos (by omega)).trans (exec.inner_guard k hk i ℓ hℓ))
      (exec.inner_step k hk i ℓ hℓ)
  refine ⟨hstep_ineq, ?_⟩
  rcases Nat.eq_zero_or_pos (exec.θ i k) with hθ0 | hθ_pos
  · rw [hθ0, Nat.cast_zero]; positivity
  · have h1_mem : 1 ∈ Finset.Icc 1 (exec.θ i k) := Finset.mem_Icc.mpr ⟨le_rfl, hθ_pos⟩
    have hGX_pos : 0 < G_X :=
      (grad_norm_pos_of_f_pos hsip (hubar_mem 1 h1_mem) hν.2
        ((feasTol_pos (by omega)).trans (exec.inner_guard k hk i 1 h1_mem))).trans_le
        (hreg.2.2.2 _ (hzbar_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1 _
          (hubar_mem 1 h1_mem))
    have hη_next_pos : 0 < feasTol (k + 1) := feasTol_pos (by omega)
    have hsum_lhs : (exec.θ i k : ℝ) * ((feasTol (k + 1)) ^ 2 / G_X ^ 2) ≤
        ∑ ℓ ∈ Finset.Icc 1 (exec.θ i k),
          (P.f (exec.zbar i k ℓ) (exec.ubar i k ℓ)) ^ 2 / G_X ^ 2 := by
      have hcard : (Finset.Icc 1 (exec.θ i k)).card = exec.θ i k := by simp
      calc (exec.θ i k : ℝ) * ((feasTol (k + 1)) ^ 2 / G_X ^ 2) =
            ∑ _ℓ ∈ Finset.Icc 1 (exec.θ i k), (feasTol (k + 1)) ^ 2 / G_X ^ 2 := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 (exec.θ i k),
              (P.f (exec.zbar i k ℓ) (exec.ubar i k ℓ)) ^ 2 / G_X ^ 2 :=
            Finset.sum_le_sum fun ℓ hℓ ↦ div_le_div_of_nonneg_right
              (sq_le_sq' (by linarith [exec.inner_guard k hk i ℓ hℓ, hη_next_pos])
                (exec.inner_guard k hk i ℓ hℓ).le) (sq_nonneg G_X)
    have hsum_rhs : ∑ ℓ ∈ Finset.Icc 1 (exec.θ i k),
        (‖ν - exec.zbar i k ℓ‖ ^ 2 - ‖ν - exec.zbar i k (ℓ + 1)‖ ^ 2) ≤
        (outerStepSize P.diameter k * F_X + feasTol k / G_0) ^ 2 := by
      rw [sum_Icc_sub_succ (fun ℓ ↦ ‖ν - exec.zbar i k ℓ‖ ^ 2) (exec.θ i k),
        exec.inner_init_z k hk i]
      have hν_dist := sq_le_sq' (by linarith [norm_nonneg (ν - exec.z k i), hν.1.2]) hν.1.2
      linarith [sq_nonneg ‖ν - exec.zbar i k (exec.θ i k + 1)‖]
    have hcombined := hsum_lhs.trans ((Finset.sum_le_sum hstep_ineq).trans hsum_rhs)
    calc (exec.θ i k : ℝ) =
          ((exec.θ i k : ℝ) * ((feasTol (k + 1)) ^ 2 / G_X ^ 2)) *
            (G_X ^ 2 / (feasTol (k + 1)) ^ 2) := by field_simp [hη_next_pos.ne', hGX_pos.ne']
      _ ≤ (outerStepSize P.diameter k * F_X + feasTol k / G_0) ^ 2 *
            (G_X ^ 2 / (feasTol (k + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcombined (by positivity)
      _ = (G_X ^ 2 / (feasTol (k + 1)) ^ 2) *
            (outerStepSize P.diameter k * F_X + feasTol k / G_0) ^ 2 := mul_comm _ _

/-! ### 6. Constructive existence of Algorithm 1 executions -/

section ExecutionExistence

private noncomputable def innerTrace {V n m : ℕ} (P : DistConvexSIP V n m)
    {F_X G_0 : ℝ} (hsip : IsConvexSIPProblem P) (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    (z : EuclideanSpace ℝ (Fin n)) (hzX : z ∈ P.X) (k : ℕ) :
    ℕ → {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) //
      p.1 ∈ innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0 ∧
      p.2 ∈ P.activeConstraintSet p.1}
  | 0 | 1 =>
    let u₀ := (nonempty_activeConstraintSet hsip hzX).choose
    ⟨(z, u₀), ⟨⟨hzX, by
        have hr_nn : 0 ≤ outerStepSize P.diameter k * F_X + feasTol k / G_0 :=
          add_nonneg (mul_nonneg (outerStepSize_nonneg P k) hFX)
            (div_nonneg (feasTol_nonneg k) hG0.le)
        simp [hr_nn]⟩, (nonempty_activeConstraintSet hsip hzX).choose_spec⟩⟩
  | ℓ + 2 =>
    let prev := innerTrace P hsip hFX hG0 z hzX k (ℓ + 1)
    let z_next := Optimization.metricProj
      (innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0)
      (prev.1.1 - polyakStepSize P prev.1.1 prev.1.2 •
        gradient (fun w ↦ P.f w prev.1.2) prev.1.1)
    have hz_next_B : z_next ∈ innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0 := by
      obtain ⟨hB_ne, hB_cl, hB_conv⟩ := innerBall_nonempty_closed_convex hsip hFX hG0 hzX k
      exact Optimization.metricProj_mem hB_ne hB_cl hB_conv _
    ⟨(z_next, (nonempty_activeConstraintSet hsip hz_next_B.1).choose),
      ⟨hz_next_B, (nonempty_activeConstraintSet hsip hz_next_B.1).choose_spec⟩⟩

private lemma innerTrace_succ {V n m : ℕ} (P : DistConvexSIP V n m)
    {F_X G_0 : ℝ} (hsip : IsConvexSIPProblem P) (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    (z : EuclideanSpace ℝ (Fin n)) (hzX : z ∈ P.X) (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (innerTrace P hsip hFX hG0 z hzX k (ℓ + 1)).1.1 =
      Optimization.metricProj
        (innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0)
        ((innerTrace P hsip hFX hG0 z hzX k ℓ).1.1 -
          polyakStepSize P (innerTrace P hsip hFX hG0 z hzX k ℓ).1.1
            (innerTrace P hsip hFX hG0 z hzX k ℓ).1.2 •
            gradient (fun w ↦ P.f w (innerTrace P hsip hFX hG0 z hzX k ℓ).1.2)
              (innerTrace P hsip hFX hG0 z hzX k ℓ).1.1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ; simp [innerTrace]

private structure PartialExecution {V n m : ℕ} (P : DistConvexSIP V n m)
    (net : TimeVaryingNetwork V) (F_X G_0 : ℝ) (M : ℕ) where
  x : ℕ → Fin V → EuclideanSpace ℝ (Fin n)
  y : ℕ → Fin V → EuclideanSpace ℝ (Fin n)
  z : ℕ → Fin V → EuclideanSpace ℝ (Fin n)
  u : ℕ → Fin V → EuclideanSpace ℝ (Fin m)
  θ : Fin V → ℕ → ℕ
  zbar : Fin V → ℕ → ℕ → EuclideanSpace ℝ (Fin n)
  ubar : Fin V → ℕ → ℕ → EuclideanSpace ℝ (Fin m)
  x_inv : ∀ k ∈ Finset.Icc 1 (M + 1), ∀ i : Fin V,
    x k i ∈ P.X ∧ P.maxConstraint (x k i) ≤ feasTol k
  consensus_step : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, y k i = ∑ j : Fin V, net.A k i j • x k j
  outer_step : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V,
    z k i = Optimization.metricProj P.X (y k i - outerStepSize P.diameter k • P.ζ i (y k i))
  outer_active : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, u k i ∈ P.activeConstraintSet (z k i)
  inner_init_z : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, zbar i k 1 = z k i
  inner_init_u : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, ubar i k 1 = u k i
  inner_guard : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    feasTol (k + 1) < P.f (zbar i k ℓ) (ubar i k ℓ)
  inner_step : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    zbar i k (ℓ + 1) = Optimization.metricProj
      (innerBall P (z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
      (zbar i k ℓ - polyakStepSize P (zbar i k ℓ) (ubar i k ℓ) •
        gradient (fun w ↦ P.f w (ubar i k ℓ)) (zbar i k ℓ))
  inner_active : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    ubar i k (ℓ + 1) ∈ P.activeConstraintSet (zbar i k (ℓ + 1))
  inner_exit : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V,
    P.f (zbar i k (θ i k + 1)) (ubar i k (θ i k + 1)) ≤ feasTol (k + 1)
  next_iterate : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin V, x (k + 1) i = zbar i k (θ i k + 1)

private noncomputable def extendPartialExecution {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hG0_strict : ∀ x ∈ P.levelSet 0,
      ∀ c ∈ convexHull ℝ
        ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
        G_0 ≤ ‖c‖)
    (hbdy : ∀ y ∈ P.X,
      y ∈ P.feasibleSet ∨ Optimization.metricProj P.feasibleSet y ∈ interior P.X)
    {M : ℕ} (hA : net.A (M + 1) ∈ doublyStochastic ℝ (Fin V))
    (prev : PartialExecution P net F_X G_0 M) :
    PartialExecution P net F_X G_0 (M + 1) := by
  classical
  let k := M + 1
  have hx_inv : ∀ j : Fin V, prev.x k j ∈ P.X ∧ P.maxConstraint (prev.x k j) ≤ feasTol k :=
    prev.x_inv k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let y_k : Fin V → EuclideanSpace ℝ (Fin n) := fun i ↦ ∑ j : Fin V, net.A k i j • prev.x k j
  have hyX : ∀ i : Fin V, y_k i ∈ P.X := fun i ↦ convexComb_mem_X hsip hA (fun j ↦ (hx_inv j).1) i
  let z_k : Fin V → EuclideanSpace ℝ (Fin n) := fun i ↦
    Optimization.metricProj P.X (y_k i - outerStepSize P.diameter k • P.ζ i (y_k i))
  have hzX : ∀ i : Fin V, z_k i ∈ P.X := fun i ↦
    Optimization.metricProj_mem (hsip.1.1.mono interior_subset) hsip.1.2.1.isClosed hsip.1.2.2 _
  let tr := fun i : Fin V ↦ innerTrace P hsip hreg.2.1.1 hG0_pos (z_k i) (hzX i) k
  have hterm : ∀ i : Fin V, ∃ r : ℕ,
      P.f ((tr i (r + 1)).1.1) ((tr i (r + 1)).1.2) ≤ feasTol (k + 1) := by
    intro i
    obtain ⟨_, hν⟩ :=
      ball_inter_feasible_nonempty_of_step hsip hreg hG0_pos hG0_strict hA k hx_inv i
        (hbdy (y_k i) (hyX i))
    by_contra hnot; push Not at hnot
    have hη_next_pos : 0 < feasTol (k + 1) := feasTol_pos (by omega)
    have hGX_pos : 0 < G_X :=
      (grad_norm_pos_of_f_pos hsip (tr i 1).2.2.1 hν.2 (hη_next_pos.trans (hnot 0))).trans_le
        (hreg.2.2.2 (tr i 1).1.1 (tr i 1).2.1.1 (tr i 1).1.2 (tr i 1).2.2.1)
    set c := (feasTol (k + 1)) ^ 2 / G_X ^ 2
    have hc_pos : 0 < c := div_pos (sq_pos_of_pos hη_next_pos) (sq_pos_of_pos hGX_pos)
    obtain ⟨N, hN⟩ :=
      exists_nat_gt (‖Optimization.metricProj P.feasibleSet (y_k i) - z_k i‖ ^ 2 / c)
    have hsum :
        (N : ℝ) * c ≤ ‖Optimization.metricProj P.feasibleSet (y_k i) - z_k i‖ ^ 2 := by
      have h1 : ∑ ℓ ∈ Finset.Icc 1 N, c ≤
          ∑ ℓ ∈ Finset.Icc 1 N,
            (‖Optimization.metricProj P.feasibleSet (y_k i) - (tr i ℓ).1.1‖ ^ 2 -
              ‖Optimization.metricProj P.feasibleSet (y_k i) - (tr i (ℓ + 1)).1.1‖ ^ 2) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by have := (Finset.mem_Icc.mp hℓ).1; omega⟩
        exact (div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [hη_next_pos, hnot r]) (hnot r).le)
          (sq_nonneg G_X)).trans (polyak_step_sq_sub_le hsip hreg k hν
            (tr i (r + 1)).2.1.1 (tr i (r + 1)).2.2.1 (hη_next_pos.trans (hnot r))
            (innerTrace_succ P hsip hreg.2.1.1 hG0_pos (z_k i) (hzX i) k (by omega)))
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        sum_Icc_sub_succ
          (fun ℓ ↦ ‖Optimization.metricProj P.feasibleSet (y_k i) - (tr i ℓ).1.1‖ ^ 2) N] at h1
      have htr1 : (tr i 1).1.1 = z_k i := rfl
      rw [htr1] at h1
      linarith [sq_nonneg ‖Optimization.metricProj P.feasibleSet (y_k i) - (tr i (N + 1)).1.1‖]
    have hlt := (div_lt_iff₀ hc_pos).mp hN; linarith
  let θ_k : Fin V → ℕ := fun i ↦ Nat.find (hterm i)
  refine
    { x := fun j ↦ if j = M + 2 then fun i ↦ (tr i (θ_k i + 1)).1.1 else prev.x j,
      y := fun j ↦ if j = M + 1 then y_k else prev.y j,
      z := fun j ↦ if j = M + 1 then z_k else prev.z j,
      u := fun j ↦ if j = M + 1 then fun i ↦ (tr i 1).1.2 else prev.u j,
      θ := fun i j ↦ if j = M + 1 then θ_k i else prev.θ i j,
      zbar := fun i j ℓ ↦ if j = M + 1 then (tr i ℓ).1.1 else prev.zbar i j ℓ,
      ubar := fun i j ℓ ↦ if j = M + 1 then (tr i ℓ).1.2 else prev.ubar i j ℓ,
      x_inv := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        by_cases hjm : j = M + 2
        · subst hjm; simp only [↓reduceIte]
          refine ⟨(tr i (θ_k i + 1)).2.1.1, ?_⟩
          rw [DistConvexSIP.maxConstraint_def, ← (tr i (θ_k i + 1)).2.2.2]
          exact Nat.find_spec (hterm i)
        · simp only [hjm, ↓reduceIte]; exact prev.x_inv j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i,
      consensus_step := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        by_cases hjm : j = M + 1
        · subst hjm; simp [y_k, k]
        · have hne : j ≠ M + 2 := by omega
          simp [hjm, hne, prev.consensus_step j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      outer_step := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp [z_k, y_k, k]
        · simp [hjm, prev.outer_step j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      outer_active := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte]; exact (tr i 1).2.2
        · simp [hjm, prev.outer_active j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      inner_init_z := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp [tr, innerTrace]
        · simp [hjm, prev.inner_init_z j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      inner_init_u := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp
        · simp [hjm, prev.inner_init_u j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      inner_guard := fun j hj i ℓ hℓ ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte] at hℓ ⊢
          obtain ⟨hℓ1, hℓθ⟩ := Finset.mem_Icc.mp hℓ
          obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
          have hlt := Nat.find_min (hterm i) (by omega : r < θ_k i); push Not at hlt; exact hlt
        · simp only [hjm, ↓reduceIte] at hℓ ⊢
          exact prev.inner_guard j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i ℓ hℓ,
      inner_step := fun j hj i ℓ hℓ ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte] at hℓ ⊢
          exact innerTrace_succ P hsip hreg.2.1.1 hG0_pos (z_k i) (hzX i) k (Finset.mem_Icc.mp hℓ).1
        · simp only [hjm, ↓reduceIte] at hℓ ⊢
          exact prev.inner_step j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i ℓ hℓ,
      inner_active := fun j hj i ℓ hℓ ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte] at hℓ ⊢; exact (tr i (ℓ + 1)).2.2
        · simp only [hjm, ↓reduceIte] at hℓ ⊢
          exact prev.inner_active j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i ℓ hℓ,
      inner_exit := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte]; exact Nat.find_spec (hterm i)
        · simp [hjm, prev.inner_exit j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      next_iterate := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp
        · simp [hjm, prev.next_iterate j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i] }

private noncomputable def buildPartialExecution {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hstoch : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V))
    (hG0_pos : 0 < G_0)
    (hG0_strict : ∀ x ∈ P.levelSet 0,
      ∀ c ∈ convexHull ℝ
        ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
        G_0 ≤ ‖c‖)
    (x0 : Fin V → EuclideanSpace ℝ (Fin n))
    (hx0 : ∀ i : Fin V, x0 i ∈ P.X ∧ P.maxConstraint (x0 i) ≤ feasTol 1)
    (hbdy : ∀ y ∈ P.X,
      y ∈ P.feasibleSet ∨ Optimization.metricProj P.feasibleSet y ∈ interior P.X) :
    ∀ M : ℕ, PartialExecution P net F_X G_0 M
  | 0 =>
    { x := fun _ ↦ x0, y := fun _ ↦ x0, z := fun _ ↦ x0, u := fun _ _ ↦ 0,
      θ := fun _ _ ↦ 0, zbar := fun i _ _ ↦ x0 i, ubar := fun _ _ _ ↦ 0,
      x_inv := fun k hk i ↦ by
        have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
        subst hk1; exact hx0 i,
      consensus_step := fun _ hk ↦ by simp at hk, outer_step := fun _ hk ↦ by simp at hk,
      outer_active := fun _ hk ↦ by simp at hk, inner_init_z := fun _ hk ↦ by simp at hk,
      inner_init_u := fun _ hk ↦ by simp at hk, inner_guard := fun _ hk ↦ by simp at hk,
      inner_step := fun _ hk ↦ by simp at hk, inner_active := fun _ hk ↦ by simp at hk,
      inner_exit := fun _ hk ↦ by simp at hk, next_iterate := fun _ hk ↦ by simp at hk }
  | M + 1 => extendPartialExecution hsip hreg hG0_pos hG0_strict hbdy (hstoch (M + 1) (by omega))
      (buildPartialExecution hsip hreg hstoch hG0_pos hG0_strict x0 hx0 hbdy M)

end ExecutionExistence

/-- **Constructive existence of Algorithm 1 executions** (`S3_Algorithm.tex`): for any horizon
`K : ℕ`, any initial node estimates `x0` satisfying `x0 i ∈ 𝕏` and `f̄(x0 i) ≤ η_1`, and boundary
regularity on `𝕏`, there exists a valid `DAGDExecution P net F_X G_0 K`. -/
theorem exists_dagdExecution {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hstoch : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (hG0_pos : 0 < G_0)
    (hG0_strict : ∀ x ∈ P.levelSet 0,
      ∀ c ∈ convexHull ℝ
        ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x), G_0 ≤ ‖c‖)
    (x0 : Fin V → EuclideanSpace ℝ (Fin n))
    (hx0 : ∀ i : Fin V, x0 i ∈ P.X ∧ P.maxConstraint (x0 i) ≤ feasTol 1)
    (hbdy : ∀ y ∈ P.X,
      y ∈ P.feasibleSet ∨ Optimization.metricProj P.feasibleSet y ∈ interior P.X) (K : ℕ) :
    Nonempty (DAGDExecution P net F_X G_0 K) :=
  let pe := buildPartialExecution hsip hreg hstoch hG0_pos hG0_strict x0 hx0 hbdy K
  ⟨{ x := pe.x, y := pe.y, z := pe.z, u := pe.u, θ := pe.θ, zbar := pe.zbar, ubar := pe.ubar,
     init_mem := fun i ↦ (pe.x_inv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) i).1,
     consensus_step := pe.consensus_step, outer_step := pe.outer_step,
     outer_active := pe.outer_active, inner_init_z := pe.inner_init_z,
     inner_init_u := pe.inner_init_u, inner_guard := pe.inner_guard, inner_step := pe.inner_step,
     inner_active := pe.inner_active, inner_exit := pe.inner_exit,
     next_iterate := pe.next_iterate }⟩

end Papers.arxiv_2408_11937

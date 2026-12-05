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
public import Papers.arxiv_2408_11937.NetworkConsensus
public import Papers.arxiv_2408_11937.LocalStepAndBall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
# Cumulative Subgradient Bound, Consensus Disagreement, and Main Convergence Theorem

Formalization of the global network consensus bound and main convergence and feasibility theorem
for Algorithm 1 of `arXiv:2408.11937` (`S3_Lemmas.tex`, Lines 144–457) under standard Lean axioms:

- **Cumulative subgradient inner-product bound** (`\label{lem:sum_grad}`):
  `lemma_strict_feasibility_grad_lower_bound_nonneg`, `lemma_sum_grad_bound`, and
  `lemma_sum_grad_bound_paper`.
- **Network consensus disagreement bound** (`\label{lem:consensus}`):
  `consensusDisagreementBound` (`Λ_k`) and `lemma_consensus_disagreement_bound`.
- **Harmonic and inverse-square-root ergodic window bounds**:
  `sum_inv_sqrt_averagingWindow_ge`, `sum_inv_averagingWindow_le_two_log_two`,
  `sum_inv_averagingWindow_le_eleven_sixths`, and `counterexample_harmonic_window_small_K`.
- **Main optimality and feasibility theorem** (`\label{thm:optimality}`):
  `suboptimalityConst` (`C̄`), `theorem_optimality_and_feasibility`,
  `theorem_optimality_and_feasibility_ge_two`, `theorem_optimality_uncond`, and
  `theorem_optimality_small_network`.

## Main declarations (`namespace Papers.«arxiv-2408.11937»`)

- `lemma_strict_feasibility_grad_lower_bound_nonneg`, `lemma_sum_grad_bound`,
  `lemma_sum_grad_bound_paper` (`S3_Lemmas.tex`, `\label{lem:sum_grad}`, Lines 144–223).
- `consensusDisagreementBound`, `lemma_consensus_disagreement_bound` (`\label{lem:consensus}`,
  Lines 247–310).
- `sum_inv_sqrt_averagingWindow_ge`, `sum_inv_averagingWindow_le_two_log_two`,
  `sum_inv_averagingWindow_le_eleven_sixths`, `counterexample_harmonic_window_small_K`.
- `suboptimalityConst`, `theorem_optimality_and_feasibility`,
  `theorem_optimality_and_feasibility_ge_two`, `theorem_optimality_uncond`,
  `theorem_optimality_small_network` (`\label{thm:optimality}`, Lines 317–457).
-/

@[expose] public section

open Filter Set BigOperators Matrix Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2408_11937

/-! ### 1. Shared algebraic and execution helper lemmas -/

section Helpers

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq' (by linarith) hab

private lemma sum_Icc_sub_succ_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a b, (f k - f (k + 1)) = f a - f (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]; ring

private lemma sum_Icc_one_sub_succ_eq (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 M, (f k - f (k + 1)) = f 1 - f (M + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact sum_Icc_sub_succ_eq hM f

private lemma diameter_nonneg_of {V n m : ℕ} (P : DistConvexSIP V n m) : 0 ≤ P.diameter :=
  DistConvexSIP.diameter_def P ▸ Metric.diam_nonneg

private lemma outerStepSize_nonneg_of {V n m : ℕ} (P : DistConvexSIP V n m) (k : ℕ) :
    0 ≤ outerStepSize P.diameter k :=
  div_nonneg (diameter_nonneg_of P) (Real.sqrt_nonneg _)

private lemma feasTol_nonneg_of (k : ℕ) : 0 ≤ feasTol k := by rw [feasTol_def]; positivity

private lemma feasTol_pos_of {k : ℕ} (hk : 1 ≤ k) : 0 < feasTol k := by
  rw [feasTol_def]; exact div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

private lemma convexComb_mem_X_of {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {A : Matrix (Fin V) (Fin V) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin V)) {x : Fin V → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j : Fin V, x j ∈ P.X) (i : Fin V) : ∑ j : Fin V, A i j • x j ∈ P.X :=
  hsip.1.2.2.sum_mem (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
    (sum_row_of_mem_doublyStochastic hA i) (fun j _ ↦ hx j)

private lemma convexComb_norm_sub_sq_le {V n : ℕ} {A : Matrix (Fin V) (Fin V) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin V)) (i : Fin V)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : Fin V → EuclideanSpace ℝ (Fin n)) :
    ‖xStar - ∑ j : Fin V, A i j • x j‖ ^ 2 ≤ ∑ j : Fin V, A i j * ‖xStar - x j‖ ^ 2 := by
  have hrow : ∑ j : Fin V, A i j = 1 := sum_row_of_mem_doublyStochastic hA i
  have ha_nn : ∀ j : Fin V, 0 ≤ A i j := fun _ ↦ nonneg_of_mem_doublyStochastic hA
  have hdiff : xStar - ∑ j : Fin V, A i j • x j = ∑ j : Fin V, A i j • (xStar - x j) := by
    conv_lhs => rw [show xStar = (∑ j : Fin V, A i j) • xStar by rw [hrow, one_smul]]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hnorm_le : ‖xStar - ∑ j : Fin V, A i j • x j‖ ≤ ∑ j : Fin V, A i j * ‖xStar - x j‖ := by
    rw [hdiff]; refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (ha_nn j)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin V))
    (fun j ↦ Real.sqrt (A i j)) (fun j ↦ Real.sqrt (A i j) * ‖xStar - x j‖)
  have hleft : (∑ j : Fin V, Real.sqrt (A i j) * (Real.sqrt (A i j) * ‖xStar - x j‖)) ^ 2 =
      (∑ j : Fin V, A i j * ‖xStar - x j‖) ^ 2 := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ha_nn j)]
  have hright1 : ∑ j : Fin V, Real.sqrt (A i j) ^ 2 = 1 :=
    (Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (ha_nn j)).trans hrow
  have hright2 : ∑ j : Fin V, (Real.sqrt (A i j) * ‖xStar - x j‖) ^ 2 =
      ∑ j : Fin V, A i j * ‖xStar - x j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn j)]
  rw [hleft, hright1, hright2, one_mul] at hcs
  exact (sq_le_sq_of_nonneg (norm_nonneg _) hnorm_le).trans hcs

private lemma innerBall_nonempty_closed_convex_of {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {F_X G_0 : ℝ} (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ P.X) (k : ℕ) :
    let B := innerBall P z (outerStepSize P.diameter k) (feasTol k) F_X G_0
    B.Nonempty ∧ IsClosed B ∧ Convex ℝ B := by
  intro B
  set r := outerStepSize P.diameter k * F_X + feasTol k / G_0
  have hr_nn : 0 ≤ r := add_nonneg (mul_nonneg (outerStepSize_nonneg_of P k) hFX)
    (div_nonneg (feasTol_nonneg_of k) hG0.le)
  have hBeq : B = P.X ∩ Metric.closedBall z r := by
    ext x; simp [B, innerBall_def, Metric.mem_closedBall, dist_eq_norm, r]
  exact ⟨⟨z, hz, by simp [r, hr_nn]⟩,
    hBeq ▸ hsip.1.2.1.isClosed.inter Metric.isClosed_closedBall,
    hBeq ▸ hsip.1.2.2.inter (convex_closedBall z r)⟩

private lemma exec_zbar_mem_innerBall {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    (i : Fin V) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 (exec.θ i k + 1)) :
    exec.zbar i k ℓ ∈
      innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0 := by
  have hzX : exec.z k i ∈ P.X := by
    rw [exec.outer_step k hk i]
    exact Optimization.metricProj_mem (hsip.1.1.mono interior_subset) hsip.1.2.1.isClosed
      hsip.1.2.2 _
  obtain ⟨hB_ne, hB_cl, hB_conv⟩ := innerBall_nonempty_closed_convex_of hsip hFX hG0 hzX k
  obtain ⟨hℓ1, _⟩ := Finset.mem_Icc.mp hℓ; clear hℓ
  induction ℓ, hℓ1 using Nat.le_induction with
  | base =>
    rw [exec.inner_init_z k hk i]
    have hr_nn : 0 ≤ outerStepSize P.diameter k * F_X + feasTol k / G_0 :=
      add_nonneg (mul_nonneg (outerStepSize_nonneg_of P k) hFX)
        (div_nonneg (feasTol_nonneg_of k) hG0.le)
    exact ⟨hzX, by simp [hr_nn]⟩
  | succ r hr _ =>
    rw [exec.inner_step k hk i r (Finset.mem_Icc.mpr ⟨hr, by omega⟩)]
    exact Optimization.metricProj_mem hB_ne hB_cl hB_conv _

private lemma exec_ubar_last_active {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K) (i : Fin V) :
    exec.ubar i k (exec.θ i k + 1) ∈ P.activeConstraintSet (exec.x (k + 1) i) := by
  rw [exec.next_iterate k hk i]
  rcases Nat.eq_zero_or_pos (exec.θ i k) with h0 | hpos
  · rw [h0, zero_add, exec.inner_init_u k hk i, exec.inner_init_z k hk i]
    exact exec.outer_active k hk i
  · exact exec.inner_active k hk i (exec.θ i k) (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)

private lemma exec_x_succ_mem_X {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hFX : 0 ≤ F_X) (hG0 : 0 < G_0)
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K) (i : Fin V) :
    exec.x (k + 1) i ∈ P.X := by
  rw [exec.next_iterate k hk i]
  exact (exec_zbar_mem_innerBall hsip hFX hG0 exec hk i (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1

private lemma exec_x_succ_maxConstraint_le {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk : k ∈ Finset.Icc 1 K) (i : Fin V) :
    P.maxConstraint (exec.x (k + 1) i) ≤ feasTol (k + 1) := by
  have hact := exec_ubar_last_active exec hk i
  rw [exec.next_iterate k hk i] at hact ⊢; rw [DistConvexSIP.maxConstraint_def, ← hact.2]
  exact exec.inner_exit k hk i

private lemma continuousOn_f_snd_of {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X) :
    ContinuousOn (fun u ↦ P.f x u) P.Uset :=
  hsip.2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hu ↦ ⟨hx, hu⟩

private lemma le_maxConstraint_of {V n m : ℕ} {P : DistConvexSIP V n m}
    (hsip : IsConvexSIPProblem P) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.X)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ P.Uset) : P.f x u ≤ P.maxConstraint x := by
  rw [DistConvexSIP.maxConstraint_def]
  exact Optimization.le_supEnvelope (Φ := fun u y ↦ P.f y u)
    hsip.2.2.1.2 (continuousOn_f_snd_of hsip hx) hu

end Helpers

/-! ### 2. Cumulative subgradient inner-product bound (`lem:sum_grad`) -/

/-- Uniform gradient lower bound on `{x ∈ 𝕏 | f̄(x) ≥ 0}` (and on `𝕃_0(f)`) implied by Slater's
strict feasibility condition `(A1)`. -/
theorem lemma_strict_feasibility_grad_lower_bound_nonneg {V n m : ℕ} {P : DistConvexSIP V n m}
    {F_X G_X : ℝ} (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) :
    ∃ G_0 > 0,
      (∀ x ∈ P.levelSet 0,
        ∀ c ∈ convexHull ℝ
          ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
          G_0 ≤ ‖c‖) ∧
      (∀ x ∈ P.X, 0 ≤ P.maxConstraint x → ∀ uStar ∈ P.activeConstraintSet x,
        G_0 ≤ ‖gradient (fun w ↦ P.f w uStar) x‖) := by
  classical
  obtain ⟨xBar, hxBar_feas, hxBar_lt⟩ := hreg.1
  obtain ⟨u₀, hu₀U, hu₀_eq⟩ := Optimization.nonempty_activeSupSet (Φ := fun u y ↦ P.f y u)
    hsip.2.2.1.1 hsip.2.2.1.2 (continuousOn_f_snd_of hsip hxBar_feas.1)
  have hxBar_neg : P.maxConstraint xBar < 0 := by
    rw [DistConvexSIP.maxConstraint_def, ← hu₀_eq]; exact hxBar_lt u₀ hu₀U
  by_cases hne : ∃ y ∈ P.X, 0 ≤ P.maxConstraint y
  · obtain ⟨y₀, hy₀X, hy₀_nn⟩ := hne
    have hy₀_ne : xBar ≠ y₀ := fun h ↦ by rw [← h] at hy₀_nn; linarith
    have hdiam_pos : 0 < P.diameter := by
      rw [DistConvexSIP.diameter_def]
      exact (dist_pos.mpr hy₀_ne).trans_le
        (Metric.dist_le_diam_of_mem hsip.1.2.1.isBounded hxBar_feas.1 hy₀X)
    set G_0 : ℝ := (-P.maxConstraint xBar) / P.diameter
    have hG0_pos : 0 < G_0 := div_pos (neg_pos.mpr hxBar_neg) hdiam_pos
    have hhull : ∀ x ∈ P.X, 0 ≤ P.maxConstraint x →
        ∀ c ∈ convexHull ℝ
          ((fun u ↦ gradient (fun w ↦ P.f w u) x) '' P.activeConstraintSet x),
          G_0 ≤ ‖c‖ := by
      intro x hxX hx_nn c hc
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
          have hact_eq : P.f x u = Optimization.supEnvelope P.Uset (fun u y ↦ P.f y u) x := hu.2
          have hfxu : 0 ≤ P.f x u := by
            rw [hact_eq, ← DistConvexSIP.maxConstraint_def]; exact hx_nn
          have hxBaru := le_maxConstraint_of hsip hxBar_feas.1 hu.1
          have hneg : ⟪gradient (fun w ↦ P.f w u) x, x - xBar⟫_ℝ =
              -⟪gradient (fun w ↦ P.f w u) x, xBar - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
          linarith
        · change -P.maxConstraint xBar ≤ ⟪g₁, x - xBar⟫_ℝ at hg₁
          change -P.maxConstraint xBar ≤ ⟪g₂, x - xBar⟫_ℝ at hg₂
          change -P.maxConstraint xBar ≤ ⟪a • g₁ + b • g₂, x - xBar⟫_ℝ
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; nlinarith
      have hcs : -P.maxConstraint xBar ≤ ‖c‖ * P.diameter :=
        (hinner_ge c hc).trans ((real_inner_le_norm c (x - xBar)).trans
          (mul_le_mul_of_nonneg_left (by
            rw [← dist_eq_norm, DistConvexSIP.diameter_def]
            exact Metric.dist_le_diam_of_mem hsip.1.2.1.isBounded hxX hxBar_feas.1)
            (norm_nonneg c)))
      exact (div_le_iff₀ hdiam_pos).mpr hcs
    exact ⟨G_0, hG0_pos, fun x hx ↦ hhull x hx.1 (by linarith [hx.2]),
      fun x hxX hx_nn uStar huStar ↦
        hhull x hxX hx_nn _ (subset_convexHull ℝ _ ⟨uStar, huStar, rfl⟩)⟩
  · push Not at hne
    exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (by linarith [hne x hx.1, hx.2]),
      fun x hxX hx_nn ↦ False.elim (by linarith [hne x hxX])⟩

private lemma one_outer_step_sum_grad_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hA : ∀ k ∈ Finset.Icc 1 K, net.A k ∈ doublyStochastic ℝ (Fin V))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    (hxStar_ball : ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0) :
    2 * outerStepSize P.diameter k *
      ∑ i : Fin V, ⟪P.ζ i (exec.y k i), exec.y k i - xStar⟫_ℝ ≤
      (∑ i : Fin V, ‖xStar - exec.x k i‖ ^ 2 - ∑ i : Fin V, ‖xStar - exec.x (k + 1) i‖ ^ 2) +
        (V : ℝ) * (maxGradBound F_X G_X) ^ 2 *
          ((outerStepSize P.diameter k) ^ 2 +
            (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) := by
  have hFX : 0 ≤ F_X := hreg.2.1.1
  set H_X := maxGradBound F_X G_X
  have hHX_FX : F_X ≤ H_X := le_max_left F_X G_X
  have hnode : ∀ i : Fin V,
      2 * outerStepSize P.diameter k * ⟪P.ζ i (exec.y k i), exec.y k i - xStar⟫_ℝ ≤
        (∑ j : Fin V, net.A k i j * ‖xStar - exec.x k j‖ ^ 2) -
          ‖xStar - exec.x (k + 1) i‖ ^ 2 +
          H_X ^ 2 * ((outerStepSize P.diameter k) ^ 2 +
            (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) := by
    intro i
    have hyX : exec.y k i ∈ P.X := by
      rw [exec.consensus_step k hk i]
      exact convexComb_mem_X_of hsip (hA k hk) (fun j ↦ (hx_mem_feas k hk j).1) i
    set t_k := outerStepSize P.diameter k
    set g_i := P.ζ i (exec.y k i)
    have ht_nn : 0 ≤ t_k := outerStepSize_nonneg_of P k
    have hproj1 : ‖xStar - exec.z k i‖ ≤ ‖(xStar - exec.y k i) + t_k • g_i‖ := by
      rw [norm_sub_rev xStar (exec.z k i), exec.outer_step k hk i,
        show (xStar - exec.y k i) + t_k • g_i = -((exec.y k i - t_k • g_i) - xStar) by abel,
        norm_neg]
      simpa [Optimization.projSubgradStep_def] using
        Optimization.norm_projSubgradStep_sub_le t_k g_i (exec.y k i) hxStar.1.1
    have hproj1_sq := sq_le_sq_of_nonneg (norm_nonneg _) hproj1
    have hexp1 : ‖(xStar - exec.y k i) + t_k • g_i‖ ^ 2 =
        ‖xStar - exec.y k i‖ ^ 2 - 2 * t_k * ⟪g_i, exec.y k i - xStar⟫_ℝ + t_k ^ 2 * ‖g_i‖ ^ 2 := by
      have hinner_neg : ⟪xStar - exec.y k i, g_i⟫_ℝ = -⟪g_i, exec.y k i - xStar⟫_ℝ := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_nn, mul_pow,
        real_inner_smul_right, hinner_neg]; ring
    have houter_ineq : 2 * t_k * ⟪g_i, exec.y k i - xStar⟫_ℝ ≤
        ‖xStar - exec.y k i‖ ^ 2 - ‖xStar - exec.z k i‖ ^ 2 + t_k ^ 2 * ‖g_i‖ ^ 2 := by linarith
    have hmaxstep := (prop_maxstep_inner_iter_bound hsip hreg hG0_pos exec hk i
      ⟨hxStar_ball i, hxStar.1⟩).1
    have hinner_nonneg : 0 ≤ ‖xStar - exec.z k i‖ ^ 2 - ‖xStar - exec.x (k + 1) i‖ ^ 2 := by
      have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (exec.θ i k),
          (P.f (exec.zbar i k ℓ) (exec.ubar i k ℓ)) ^ 2 / G_X ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have htel := Finset.sum_le_sum hmaxstep
      rw [sum_Icc_one_sub_succ_eq (exec.θ i k) (fun ℓ ↦ ‖xStar - exec.zbar i k ℓ‖ ^ 2),
        exec.inner_init_z k hk i, ← exec.next_iterate k hk i] at htel
      linarith
    have hy_conv : ‖xStar - exec.y k i‖ ^ 2 ≤
        ∑ j : Fin V, net.A k i j * ‖xStar - exec.x k j‖ ^ 2 := by
      rw [exec.consensus_step k hk i]; exact convexComb_norm_sub_sq_le (hA k hk) i xStar (exec.x k)
    have hgi_sq : ‖g_i‖ ^ 2 ≤ H_X ^ 2 :=
      sq_le_sq_of_nonneg (norm_nonneg _) ((hreg.2.1.2 i (exec.y k i) hyX).trans hHX_FX)
    have hmul_sq : t_k ^ 2 * ‖g_i‖ ^ 2 ≤ H_X ^ 2 * t_k ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgi_sq (sq_nonneg t_k)
    have htail_nn : 0 ≤ H_X ^ 2 * ((feasTol k + t_k * F_X * G_0) ^ 2 / G_0 ^ 4) := by positivity
    have hcombine : H_X ^ 2 * t_k ^ 2 + H_X ^ 2 * ((feasTol k + t_k * F_X * G_0) ^ 2 / G_0 ^ 4) =
        H_X ^ 2 * (t_k ^ 2 + (feasTol k + t_k * F_X * G_0) ^ 2 / G_0 ^ 4) := by ring
    linarith [houter_ineq, hy_conv, hinner_nonneg, hmul_sq, htail_nn, hcombine]
  have hsum_nodes := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin V))) ↦ hnode i
  rw [← Finset.mul_sum] at hsum_nodes
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_nodes
  have hcol_swap : ∑ i : Fin V, ∑ j : Fin V, net.A k i j * ‖xStar - exec.x k j‖ ^ 2 =
      ∑ i : Fin V, ‖xStar - exec.x k i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic (hA k hk) j, one_mul]
  rw [hcol_swap] at hsum_nodes
  linarith [show (V : ℝ) * (H_X ^ 2 * ((outerStepSize P.diameter k) ^ 2 +
    (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4)) =
    (V : ℝ) * H_X ^ 2 * ((outerStepSize P.diameter k) ^ 2 +
      (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) by ring]

/-- **Lemma `lem:sum_grad`** (`S3_Lemmas.tex:147`): cumulative inner-product bound over
`𝕃 = Finset.Icc L_0 K` (`1 ≤ L_0 ≤ K`),
`∑_{k ∈ 𝕃} t_k ∑_{i=1}^V ⟪ζ_{i, y^k_i}, y^k_i - x*⟫ ≤ V R² / 2 + (V H_𝕏² / 2) ∑_{k ∈ 𝕃} ...`,
under `x* ∈ 𝔹^k_i` (`hxStar_ball`, required by `eq:pgd2` at `S3_Lemmas.tex:174, 195`; see
`counterexample_pgd2_outside_ball` and `README.md#formalization-notes` Item 4). -/
theorem lemma_sum_grad_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K L_0 : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hA : ∀ k ∈ Finset.Icc 1 K, net.A k ∈ doublyStochastic ℝ (Fin V))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ Finset.Icc L_0 K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hL0_one : 1 ≤ L_0) (hL0_K : L_0 ≤ K) :
    ∑ k ∈ Finset.Icc L_0 K, outerStepSize P.diameter k *
      ∑ i : Fin V, ⟪P.ζ i (exec.y k i), exec.y k i - xStar⟫_ℝ ≤
      ((V : ℝ) * P.diameter ^ 2) / 2 +
        ((V : ℝ) * (maxGradBound F_X G_X) ^ 2) / 2 *
          ∑ k ∈ Finset.Icc L_0 K,
            ((outerStepSize P.diameter k) ^ 2 +
              (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) := by
  have hstep : ∀ k ∈ Finset.Icc L_0 K,
      2 * (outerStepSize P.diameter k *
        ∑ i : Fin V, ⟪P.ζ i (exec.y k i), exec.y k i - xStar⟫_ℝ) ≤
        (∑ i : Fin V, ‖xStar - exec.x k i‖ ^ 2 - ∑ i : Fin V, ‖xStar - exec.x (k + 1) i‖ ^ 2) +
          (V : ℝ) * (maxGradBound F_X G_X) ^ 2 *
            ((outerStepSize P.diameter k) ^ 2 +
              (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) := by
    intro k hk
    have hk_full : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr
      ⟨hL0_one.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
    simpa only [mul_assoc] using
      one_outer_step_sum_grad_bound hsip hreg hG0_pos hA exec hx_mem_feas hxStar
        hk_full (hxStar_ball k hk)
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_Icc_sub_succ_eq hL0_K (fun k ↦ ∑ i : Fin V, ‖xStar - exec.x k i‖ ^ 2),
    ← Finset.mul_sum] at hsum
  have hL0_mem : L_0 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hL0_one, hL0_K⟩
  have hinit_sq : ∑ i : Fin V, ‖xStar - exec.x L_0 i‖ ^ 2 ≤ (V : ℝ) * P.diameter ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hdist : ‖xStar - exec.x L_0 i‖ ≤ P.diameter := by
      rw [← dist_eq_norm, DistConvexSIP.diameter_def]
      exact Metric.dist_le_diam_of_mem hsip.1.2.1.isBounded hxStar.1.1 (hx_mem_feas L_0 hL0_mem i).1
    exact sq_le_sq_of_nonneg (norm_nonneg _) hdist
  have hnonneg_tail : 0 ≤ ∑ i : Fin V, ‖xStar - exec.x (K + 1) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Normalized-diameter form (`P.diameter ≤ 1`) of Lemma `lem:sum_grad` (`\eqref{eq:sum_grad}`),
replacing `V R² / 2` with `V R / 2`. -/
theorem lemma_sum_grad_bound_paper {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K L_0 : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0)
    (hA : ∀ k ∈ Finset.Icc 1 K, net.A k ∈ doublyStochastic ℝ (Fin V))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ Finset.Icc L_0 K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hL0_one : 1 ≤ L_0) (hL0_K : L_0 ≤ K) (hR_le_one : P.diameter ≤ 1) :
    ∑ k ∈ Finset.Icc L_0 K, outerStepSize P.diameter k *
      ∑ i : Fin V, ⟪P.ζ i (exec.y k i), exec.y k i - xStar⟫_ℝ ≤
      ((V : ℝ) * P.diameter) / 2 +
        ((V : ℝ) * (maxGradBound F_X G_X) ^ 2) / 2 *
          ∑ k ∈ Finset.Icc L_0 K,
            ((outerStepSize P.diameter k) ^ 2 +
              (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) := by
  have hbase := lemma_sum_grad_bound hsip hreg hG0_pos hA exec hx_mem_feas hxStar
    hxStar_ball hL0_one hL0_K
  have hR_nn := diameter_nonneg_of P
  have hR_sq : P.diameter ^ 2 ≤ P.diameter := by nlinarith
  have hVR : ((V : ℝ) * P.diameter ^ 2) / 2 ≤ ((V : ℝ) * P.diameter) / 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) V]
  linarith

/-! ### 3. Network consensus disagreement bound (`lem:consensus`) -/

/-- Consensus disagreement bound `Λ_k` defined in Lemma `lem:consensus` (`S3_Lemmas.tex:260`). -/
noncomputable def consensusDisagreementBound (V : ℕ) (Γ γ F_X G_0 R : ℝ)
    (initNormSum : ℝ) (k : ℕ) : ℝ :=
  (V : ℝ) * Γ * ∑ s ∈ Finset.Icc 1 (k - 1),
      γ ^ (k - s - 1) * (2 * outerStepSize R s * F_X + feasTol s / G_0) +
    Γ * γ ^ (k - 1) * initNormSum + 2 * (2 * outerStepSize R k * F_X + feasTol k / G_0)

/-- Definitional unfolding of `consensusDisagreementBound`. -/
theorem consensusDisagreementBound_def (V : ℕ) (Γ γ F_X G_0 R initNormSum : ℝ) (k : ℕ) :
    consensusDisagreementBound V Γ γ F_X G_0 R initNormSum k =
      (V : ℝ) * Γ * ∑ s ∈ Finset.Icc 1 (k - 1),
          γ ^ (k - s - 1) * (2 * outerStepSize R s * F_X + feasTol s / G_0) +
        Γ * γ ^ (k - 1) * initNormSum + 2 * (2 * outerStepSize R k * F_X + feasTol k / G_0) := rfl

private lemma exec_iterate_transitionMatrix_expansion {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (i : Fin V) :
    exec.x (k + 1) i =
      (∑ j : Fin V, (net.transitionMatrix k 1) i j • exec.x 1 j) +
      (∑ s ∈ Finset.Icc 1 (k - 1), ∑ j : Fin V,
        (net.transitionMatrix k (s + 1)) i j • (exec.x (s + 1) j - exec.y s j)) +
      (exec.x (k + 1) i - exec.y k i) := by
  induction k, hk1 using Nat.le_induction generalizing i with
  | base =>
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty,
      add_zero, net.transitionMatrix_self le_rfl,
      ← exec.consensus_step 1 (Finset.mem_Icc.mpr ⟨le_rfl, hkK⟩) i]; abel
  | succ m hm ih =>
    have hm1_mem : m + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, hkK⟩
    have hstep : exec.x (m + 2) i = (∑ r : Fin V, net.A (m + 1) i r • exec.x (m + 1) r) +
        (exec.x (m + 2) i - exec.y (m + 1) i) := by
      rw [exec.consensus_step (m + 1) hm1_mem i]; abel
    have hsub_ih : ∑ r : Fin V, net.A (m + 1) i r • exec.x (m + 1) r =
        (∑ r : Fin V, net.A (m + 1) i r •
          ∑ j : Fin V, (net.transitionMatrix m 1) r j • exec.x 1 j) +
        (∑ r : Fin V, net.A (m + 1) i r • ∑ s ∈ Finset.Icc 1 (m - 1), ∑ j : Fin V,
          (net.transitionMatrix m (s + 1)) r j • (exec.x (s + 1) j - exec.y s j)) +
        (∑ r : Fin V, net.A (m + 1) i r • (exec.x (m + 1) r - exec.y m r)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_lhs => rw [ih (by omega) r]
      rw [smul_add, smul_add]
    have hterm1 : ∑ r : Fin V, net.A (m + 1) i r •
        ∑ j : Fin V, (net.transitionMatrix m 1) r j • exec.x 1 j =
        ∑ j : Fin V, (net.transitionMatrix (m + 1) 1) i j • exec.x 1 j := by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, net.transitionMatrix_succ hm, Matrix.mul_apply, Finset.sum_smul]
    have hterm2 : ∑ r : Fin V, net.A (m + 1) i r • ∑ s ∈ Finset.Icc 1 (m - 1), ∑ j : Fin V,
        (net.transitionMatrix m (s + 1)) r j • (exec.x (s + 1) j - exec.y s j) =
        ∑ s ∈ Finset.Icc 1 (m - 1), ∑ j : Fin V,
          (net.transitionMatrix (m + 1) (s + 1)) i j • (exec.x (s + 1) j - exec.y s j) := by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s + 1 ≤ m := by have := (Finset.mem_Icc.mp hs).2; omega
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, net.transitionMatrix_succ hsm, Matrix.mul_apply, Finset.sum_smul]
    have hterm3 : ∑ r : Fin V, net.A (m + 1) i r • (exec.x (m + 1) r - exec.y m r) =
        ∑ j : Fin V, (net.transitionMatrix (m + 1) (m + 1)) i j •
          (exec.x (m + 1) j - exec.y m j) := by
      rw [net.transitionMatrix_self (by omega)]
    have hsplit_s : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hstep, hsub_ih, hterm1, hterm2, hterm3]
    rw [Nat.add_sub_cancel, hsplit_s, Finset.sum_insert (by simp; omega)]
    generalize ∑ j : Fin V, (net.transitionMatrix (m + 1) 1) i j • exec.x 1 j = T1
    generalize ∑ s ∈ Finset.Icc 1 (m - 1), ∑ j : Fin V,
      (net.transitionMatrix (m + 1) (s + 1)) i j • (exec.x (s + 1) j - exec.y s j) = T2
    generalize ∑ j : Fin V, (net.transitionMatrix (m + 1) (m + 1)) i j •
      (exec.x (m + 1) j - exec.y m j) = T3
    generalize exec.x (m + 2) i - exec.y (m + 1) i = T4; abel

private lemma exec_networkAvg_expansion {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_0 : ℝ} {K : ℕ}
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V))
    (exec : DAGDExecution P net F_X G_0 K) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    exec.networkAvg (k + 1) =
      (∑ j : Fin V, (V : ℝ)⁻¹ • exec.x 1 j) +
      (∑ s ∈ Finset.Icc 1 (k - 1), ∑ j : Fin V,
        (V : ℝ)⁻¹ • (exec.x (s + 1) j - exec.y s j)) +
      ((V : ℝ)⁻¹ • ∑ j : Fin V, (exec.x (k + 1) j - exec.y k j)) := by
  have hsum :
      ∑ i : Fin V, exec.x (k + 1) i =
        (∑ i : Fin V, ∑ j : Fin V, (net.transitionMatrix k 1) i j • exec.x 1 j) +
        (∑ i : Fin V, ∑ s ∈ Finset.Icc 1 (k - 1), ∑ j : Fin V,
          (net.transitionMatrix k (s + 1)) i j • (exec.x (s + 1) j - exec.y s j)) +
        (∑ i : Fin V, (exec.x (k + 1) i - exec.y k i)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ exec_iterate_transitionMatrix_expansion exec hk1 hkK i
  rw [DAGDExecution.networkAvg_def, hsum, smul_add, smul_add]
  congr 1
  · congr 1
    · rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, net.transitionMatrix_col_sum hG1 k 1 j, one_smul]
    · rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, net.transitionMatrix_col_sum hG1 k (s + 1) j, one_smul]

private lemma exec_inner_drift_norm_le {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0) (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V, exec.x k j ∈ P.X)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 K) (j : Fin V) :
    ‖exec.x (s + 1) j - exec.y s j‖ ≤ 2 * outerStepSize P.diameter s * F_X + feasTol s / G_0 := by
  have hxz : ‖exec.x (s + 1) j - exec.z s j‖ ≤
      outerStepSize P.diameter s * F_X + feasTol s / G_0 := by
    rw [exec.next_iterate s hs j]
    exact (exec_zbar_mem_innerBall hsip hreg.2.1.1 hG0_pos exec hs j
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
  have hyz : ‖exec.y s j - exec.z s j‖ ≤ outerStepSize P.diameter s * F_X :=
    (lemma_loc_consensus_step_bound hsip hreg (fun m hm ↦ hG1 m (Finset.mem_Icc.mp hm).1)
      exec hx_mem hs j).2
  rw [show exec.x (s + 1) j - exec.y s j =
    (exec.x (s + 1) j - exec.z s j) - (exec.y s j - exec.z s j) by abel]
  linarith [norm_sub_le (exec.x (s + 1) j - exec.z s j) (exec.y s j - exec.z s j)]

/-- **Lemma `lem:consensus`** (`S3_Lemmas.tex:247`): network consensus disagreement bound
`‖x̂^{k+1} - x^{k+1}_i‖ ≤ Λ_k` and pairwise bound `‖x^{k+1}_j - x^{k+1}_i‖ ≤ 2 Λ_k` for all
`1 ≤ k ≤ K` and nodes `i, j ∈ Fin V`. -/
theorem lemma_consensus_disagreement_bound {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 Γ γ : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0) (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V))
    (hflow : ∀ t s, 1 ≤ s → s ≤ t → t ≤ K → ∀ i j : Fin V,
      |(net.transitionMatrix t s) i j - (V : ℝ)⁻¹| ≤ Γ * γ ^ (t - s))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V, exec.x k j ∈ P.X)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (i j : Fin V) :
    ‖exec.networkAvg (k + 1) - exec.x (k + 1) i‖ ≤
      consensusDisagreementBound V Γ γ F_X G_0 P.diameter (∑ r : Fin V, ‖exec.x 1 r‖) k ∧
    ‖exec.x (k + 1) j - exec.x (k + 1) i‖ ≤
      2 * consensusDisagreementBound V Γ γ F_X G_0 P.diameter (∑ r : Fin V, ‖exec.x 1 r‖) k := by
  have hsingle : ∀ u : Fin V,
      ‖exec.networkAvg (k + 1) - exec.x (k + 1) u‖ ≤
        consensusDisagreementBound V Γ γ F_X G_0 P.diameter (∑ r : Fin V, ‖exec.x 1 r‖) k := by
    intro u
    have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos u).ne'
    have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
    have hsub1 : (∑ r : Fin V, (V : ℝ)⁻¹ • exec.x 1 r) -
        (∑ r : Fin V, (net.transitionMatrix k 1) u r • exec.x 1 r) =
        ∑ r : Fin V, ((V : ℝ)⁻¹ - (net.transitionMatrix k 1) u r) • exec.x 1 r := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
    have hsub2 :
        (∑ s ∈ Finset.Icc 1 (k - 1), ∑ r : Fin V,
          (V : ℝ)⁻¹ • (exec.x (s + 1) r - exec.y s r)) -
        (∑ s ∈ Finset.Icc 1 (k - 1), ∑ r : Fin V,
          (net.transitionMatrix k (s + 1)) u r • (exec.x (s + 1) r - exec.y s r)) =
          ∑ s ∈ Finset.Icc 1 (k - 1), ∑ r : Fin V,
            ((V : ℝ)⁻¹ - (net.transitionMatrix k (s + 1)) u r) •
              (exec.x (s + 1) r - exec.y s r) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
    have hdiff : exec.networkAvg (k + 1) - exec.x (k + 1) u =
        (∑ r : Fin V, ((V : ℝ)⁻¹ - (net.transitionMatrix k 1) u r) • exec.x 1 r) +
        (∑ s ∈ Finset.Icc 1 (k - 1), ∑ r : Fin V,
          ((V : ℝ)⁻¹ - (net.transitionMatrix k (s + 1)) u r) • (exec.x (s + 1) r - exec.y s r)) +
        ((V : ℝ)⁻¹ • ∑ r : Fin V, (exec.x (k + 1) r - exec.y k r)) -
        (exec.x (k + 1) u - exec.y k u) := by
      conv_lhs =>
        rw [exec_networkAvg_expansion hG1 exec hk1 hkK,
          exec_iterate_transitionMatrix_expansion exec hk1 hkK u]
      rw [← hsub1, ← hsub2]
      abel
    have ht1 : ‖∑ r : Fin V, ((V : ℝ)⁻¹ - (net.transitionMatrix k 1) u r) • exec.x 1 r‖ ≤
        Γ * γ ^ (k - 1) * ∑ r : Fin V, ‖exec.x 1 r‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hflow k 1 le_rfl hk1 hkK u r) (norm_nonneg _)
    have ht2 :
        ‖∑ s ∈ Finset.Icc 1 (k - 1), ∑ r : Fin V,
          ((V : ℝ)⁻¹ - (net.transitionMatrix k (s + 1)) u r) • (exec.x (s + 1) r - exec.y s r)‖ ≤
          (V : ℝ) * Γ * ∑ s ∈ Finset.Icc 1 (k - 1),
            γ ^ (k - s - 1) * (2 * outerStepSize P.diameter s * F_X + feasTol s / G_0) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsk : s + 1 ≤ k := by have := (Finset.mem_Icc.mp hs).2; omega
      have hs_mem : s ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hs1, by omega⟩
      have hidx : k - (s + 1) = k - s - 1 := by omega
      have hinner_s :
          ∑ r : Fin V, ‖((V : ℝ)⁻¹ - (net.transitionMatrix k (s + 1)) u r) •
            (exec.x (s + 1) r - exec.y s r)‖ ≤
            ∑ _ : Fin V, (Γ * γ ^ (k - s - 1)) *
              (2 * outerStepSize P.diameter s * F_X + feasTol s / G_0) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        have hfl := hflow k (s + 1) (by omega) hsk hkK u r
        rw [hidx] at hfl
        exact mul_le_mul hfl (exec_inner_drift_norm_le hsip hreg hG0_pos hG1 exec
          hx_mem hs_mem r) (norm_nonneg _) ((abs_nonneg _).trans hfl)
      refine (norm_sum_le _ _).trans (hinner_s.trans_eq ?_)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hkK⟩
    have ht3 : ‖(V : ℝ)⁻¹ • ∑ r : Fin V, (exec.x (k + 1) r - exec.y k r)‖ ≤
        2 * outerStepSize P.diameter k * F_X + feasTol k / G_0 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV_nn)]
      have hsum3 : ‖∑ r : Fin V, (exec.x (k + 1) r - exec.y k r)‖ ≤
          ∑ _ : Fin V, (2 * outerStepSize P.diameter k * F_X + feasTol k / G_0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
          exec_inner_drift_norm_le hsip hreg hG0_pos hG1 exec hx_mem hk_mem r)
      refine (mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr hV_nn)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hVne, one_mul]
    have ht4 := exec_inner_drift_norm_le hsip hreg hG0_pos hG1 exec hx_mem hk_mem u
    rw [hdiff, consensusDisagreementBound_def]
    refine ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith [ht1, ht2, ht3, ht4]
  refine ⟨hsingle i, ?_⟩
  rw [show exec.x (k + 1) j - exec.x (k + 1) i =
    (exec.networkAvg (k + 1) - exec.x (k + 1) i) -
      (exec.networkAvg (k + 1) - exec.x (k + 1) j) by abel]
  linarith [norm_sub_le (exec.networkAvg (k + 1) - exec.x (k + 1) i)
    (exec.networkAvg (k + 1) - exec.x (k + 1) j), hsingle i, hsingle j]

/-! ### 4. Harmonic and inverse-square-root ergodic window bounds -/

private lemma two_mul_sqrt_sub_le_inv_sqrt {k : ℕ} (hk : 1 ≤ k) :
    2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk1_ge : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff_sq : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
      (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
    have h1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    nlinarith
  rw [le_div_iff₀ hsk_pos]
  have hmul : 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) *
      (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) ≤
      1 * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
    have hid : 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) *
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 2 * Real.sqrt (k : ℝ) := by
      calc _ = 2 * Real.sqrt (k : ℝ) * ((Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))) := by ring
        _ = 2 * Real.sqrt (k : ℝ) := by rw [hdiff_sq, mul_one]
    linarith
  exact le_of_mul_le_mul_right hmul (by linarith)

/-- Lower bound `(2 - √2) √K ≤ ∑_{k ∈ 𝕃} 1 / √k` over `𝕃 = {⌊K/2⌋, …, K}` for all `K ≥ 2`. -/
theorem sum_inv_sqrt_averagingWindow_ge {K : ℕ} (hK : 2 ≤ K) :
    (2 - Real.sqrt 2) * Real.sqrt (K : ℝ) ≤
      ∑ k ∈ averagingWindow K, 1 / Real.sqrt (k : ℝ) := by
  rw [averagingWindow_def]
  have ha1 : 1 ≤ K / 2 := by omega
  have haK : K / 2 ≤ K := Nat.div_le_self K 2
  have htel : ∑ k ∈ Finset.Icc (K / 2) K, 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) =
      2 * (Real.sqrt ((K : ℝ) + 1) - Real.sqrt ((K / 2 : ℕ) : ℝ)) := by
    have h1 := sum_Icc_sub_succ_eq haK (fun k ↦ 2 * Real.sqrt (k : ℝ))
    push_cast at h1
    have hcongr :
        ∑ k ∈ Finset.Icc (K / 2) K, (2 * Real.sqrt (k : ℝ) - 2 * Real.sqrt ((k : ℝ) + 1)) =
        -(∑ k ∈ Finset.Icc (K / 2) K, 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hsum_ge : 2 * (Real.sqrt ((K : ℝ) + 1) - Real.sqrt ((K / 2 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Icc (K / 2) K, 1 / Real.sqrt (k : ℝ) :=
    htel ▸ Finset.sum_le_sum fun k hk ↦
      two_mul_sqrt_sub_le_inv_sqrt (ha1.trans (Finset.mem_Icc.mp hk).1)
  have hhalf_le : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := by
    have : (2 : ℝ) * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.mul_div_le K 2
    linarith
  have hsqrt_half : Real.sqrt ((K / 2 : ℕ) : ℝ) ≤ (Real.sqrt 2 / 2) * Real.sqrt (K : ℝ) := by
    refine (Real.sqrt_le_sqrt hhalf_le).trans_eq ?_
    rw [Real.sqrt_div (Nat.cast_nonneg K) 2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; linarith
  have hsqrt_K1 : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma log_two_rational_bounds :
    (1627 : ℝ) / 2520 ≤ Real.log 2 ∧ Real.log 2 ≤ 1879 / 2520 := by
  have hdecomp : Real.log 2 = Real.log (6 / 5) + Real.log (7 / 6) +
      Real.log (8 / 7) + Real.log (9 / 8) + Real.log (10 / 9) := by
    rw [show (2 : ℝ) = (6 / 5) * (7 / 6) * (8 / 7) * (9 / 8) * (10 / 9) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hlo1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
  have hlo2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)
  have hlo3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  have hlo4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  have hlo5 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
  have hhi1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
  have hhi2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 6 by norm_num)
  have hhi3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  have hhi4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  have hhi5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
  norm_num at hlo1 hlo2 hlo3 hlo4 hlo5 hhi1 hhi2 hhi3 hhi4 hhi5
  exact ⟨by linarith, by linarith⟩

private lemma inv_nat_le_log_sub_pred {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne', inv_div] at hlog
  conv_lhs at hlog => rw [hk1_cast]
  have hid : (1 : ℝ) / (k : ℝ) = 1 - ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hk_pos.ne']; ring
  exact hid.trans_le hlog

private lemma sum_inv_Icc_le_log_div {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ≤ Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
  have hshift : ∑ k ∈ Finset.Icc a b, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Icc (a - 1) (b - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro k hk; rw [Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hk).1; omega)]
  have h1 := sum_Icc_sub_succ_eq (show a - 1 ≤ b - 1 by omega) (fun m ↦ Real.log (m : ℝ))
  rw [show b - 1 + 1 = b by omega] at h1
  have hcongr : ∑ m ∈ Finset.Icc (a - 1) (b - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
      -(∑ m ∈ Finset.Icc (a - 1) (b - 1), (Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.log_div hb_pos.ne' ha1_pos.ne', ← show
    ∑ k ∈ Finset.Icc a b, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
      Real.log (b : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) by linarith [hshift, hcongr, h1]]
  exact Finset.sum_le_sum fun k hk ↦ inv_nat_le_log_sub_pred (ha.trans (Finset.mem_Icc.mp hk).1)

/-- Harmonic window upper bound `∑_{k ∈ 𝕃} 1 / k ≤ 2 ln 2` for all `K ≥ 4`. -/
theorem sum_inv_averagingWindow_le_two_log_two {K : ℕ} (hK : 4 ≤ K) :
    ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log 2 := by
  have hlog2 := log_two_rational_bounds.1
  rcases eq_or_lt_of_le hK with rfl | hK5
  · have hset : averagingWindow 4 = {2, 3, 4} := by decide
    rw [hset]; norm_num; linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK5) with rfl | hK6
    · have hset : averagingWindow 5 = {2, 3, 4, 5} := by decide
      rw [hset]; norm_num; linarith
    · rw [averagingWindow_def]
      have ha2 : 2 ≤ K / 2 := by omega
      have haK : K / 2 ≤ K := Nat.div_le_self K 2
      have hden_pos : (0 : ℝ) < ((K / 2 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio : (K : ℝ) / ((K / 2 - 1 : ℕ) : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hden_pos]; exact_mod_cast (show K ≤ 4 * (K / 2 - 1) by omega)
      refine (sum_inv_Icc_le_log_div ha2 haK).trans ((Real.log_le_log
        (div_pos (Nat.cast_pos.mpr (by omega)) hden_pos) hratio).trans_eq ?_)
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring

/-- Universal harmonic window upper bound `∑_{k ∈ 𝕃} 1 / k ≤ 11 / 6` valid for all `K ≥ 2`. -/
theorem sum_inv_averagingWindow_le_eleven_sixths {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ) ≤ 11 / 6 := by
  rcases eq_or_lt_of_le hK with rfl | hK3
  · have hset : averagingWindow 2 = {1, 2} := by decide
    rw [hset]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK3) with rfl | hK4
    · have hset : averagingWindow 3 = {1, 2, 3} := by decide
      rw [hset]; norm_num
    · exact (sum_inv_averagingWindow_le_two_log_two hK4).trans
        (by linarith [log_two_rational_bounds.2])

/-- Small-horizon counterexample (`README.md#formalization-notes`): for `K = 2`
(`∑_{k=1}^2 1/k = 3/2`) and `K = 3`
(`∑_{k=1}^3 1/k = 11/6`), the harmonic window sum strictly exceeds `2 ln 2 ≈ 1.3863`. -/
theorem counterexample_harmonic_window_small_K :
    2 * Real.log 2 < ∑ k ∈ averagingWindow 2, (1 : ℝ) / (k : ℝ) ∧
    2 * Real.log 2 < ∑ k ∈ averagingWindow 3, (1 : ℝ) / (k : ℝ) := by
  have hlog2 := log_two_rational_bounds.2
  have h2 : averagingWindow 2 = {1, 2} := by decide
  have h3 : averagingWindow 3 = {1, 2, 3} := by decide
  rw [h2, h3]; refine ⟨?_, ?_⟩ <;> norm_num <;> linarith

/-! ### 5. Main convergence and feasibility theorem (`thm:optimality`) -/

/-- Suboptimality constant `C̄(γ, Γ, F_𝕏, G_0, G_𝕏, H_𝕏, R, V, ∑_j ‖x^1_j‖)` from Theorem
`thm:optimality` (`S3_Lemmas.tex:329, 432–438`), parameterized by the harmonic window bound
`logBound` (`2 ln 2` for `K ≥ 4` and `11 / 6` for `K ≥ 2`). -/
noncomputable def suboptimalityConst (V : ℕ) (Γ γ F_X G_0 H_X R : ℝ)
    (initNormSum logBound : ℝ) : ℝ :=
  let M_0 : ℝ := 2 * R * F_X + 1 / G_0
  let A_num : ℝ :=
    ((V : ℝ) * R ^ 2) / 2 +
      ((V : ℝ) * H_X ^ 2) / 2 * (R ^ 2 + (1 + R * F_X * G_0) ^ 2 / G_0 ^ 4) * logBound
  let C_over_R : ℝ :=
    ((V : ℝ) * Γ * M_0 / (1 - γ)) * (1 / (1 - γ) + logBound) +
      (Γ / (1 - γ)) * initNormSum +
      2 * M_0 * logBound
  let D_over_R : ℝ := M_0 * logBound
  (A_num / R + 2 * F_X * (V : ℝ) * C_over_R + F_X * (V : ℝ) * D_over_R) /
    (2 - Real.sqrt 2)

/-- Definitional unfolding of `suboptimalityConst`. -/
theorem suboptimalityConst_def (V : ℕ) (Γ γ F_X G_0 H_X R initNormSum logBound : ℝ) :
    suboptimalityConst V Γ γ F_X G_0 H_X R initNormSum logBound =
      let M_0 : ℝ := 2 * R * F_X + 1 / G_0
      let A_num : ℝ :=
        ((V : ℝ) * R ^ 2) / 2 +
          ((V : ℝ) * H_X ^ 2) / 2 * (R ^ 2 + (1 + R * F_X * G_0) ^ 2 / G_0 ^ 4) * logBound
      let C_over_R : ℝ :=
        ((V : ℝ) * Γ * M_0 / (1 - γ)) * (1 / (1 - γ) + logBound) +
          (Γ / (1 - γ)) * initNormSum +
          2 * M_0 * logBound
      let D_over_R : ℝ := M_0 * logBound
      (A_num / R + 2 * F_X * (V : ℝ) * C_over_R + F_X * (V : ℝ) * D_over_R) /
        (2 - Real.sqrt 2) := rfl

section OptimalityHelpers

private lemma geom_sum_range_le_inv {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, γ ^ m ≤ 1 / (1 - γ) := by
  have h1m : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [geom_sum_eq (ne_of_lt hγ1)]
  have heq : (γ ^ N - 1) / (γ - 1) = (1 - γ ^ N) / (1 - γ) := by
    field_simp [h1m.ne', sub_ne_zero.mpr (ne_of_lt hγ1)]; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ0 N]) h1m.le

private lemma double_sum_window_geom_bound {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {K : ℕ} (hK : 2 ≤ K) {logBound : ℝ}
    (hlog : ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ) ≤ logBound) :
    ∑ k ∈ averagingWindow K, ∑ s ∈ Finset.Icc 1 (k - 1),
      γ ^ (k - s - 1) * ((1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ))) ≤
      (1 / (1 - γ)) * (1 / (1 - γ) + logBound) := by
  obtain ⟨H, hH⟩ : ∃ H, K / 2 = H := ⟨K / 2, rfl⟩
  have ha1 : 1 ≤ H := by omega
  have haK : H ≤ K := hH ▸ Nat.div_le_self K 2
  have hstep1 :
      ∑ k ∈ averagingWindow K, ∑ s ∈ Finset.Icc 1 (k - 1),
        γ ^ (k - s - 1) * ((1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ))) ≤
        ∑ k ∈ averagingWindow K, ∑ s ∈ Finset.Icc 1 (k - 1),
          γ ^ (k - s - 1) * ((1 : ℝ) / (s : ℝ)) := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsk : s ≤ k := by have := (Finset.mem_Icc.mp hs).2; omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_le : 1 / Real.sqrt (k : ℝ) ≤ 1 / Real.sqrt (s : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs_pos)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hsk))
    have hprod : (1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ)) ≤ (1 : ℝ) / (s : ℝ) :=
      (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans_eq
        (by rw [← sq, _root_.one_div_pow, Real.sq_sqrt hs_pos.le])
    exact mul_le_mul_of_nonneg_left hprod (pow_nonneg hγ0 _)
  have hswap :
      ∑ k ∈ averagingWindow K, ∑ s ∈ Finset.Icc 1 (k - 1),
        γ ^ (k - s - 1) * ((1 : ℝ) / (s : ℝ)) =
        ∑ s ∈ Finset.Icc 1 (K - 1),
          ((1 : ℝ) / (s : ℝ)) * ∑ k ∈ Finset.Icc (max H (s + 1)) K, γ ^ (k - s - 1) := by
    have hinner_k : ∀ k ∈ averagingWindow K,
        ∑ s ∈ Finset.Icc 1 (k - 1), γ ^ (k - s - 1) * ((1 : ℝ) / (s : ℝ)) =
          ∑ s ∈ Finset.Icc 1 (K - 1),
            if s < k then γ ^ (k - s - 1) * ((1 : ℝ) / (s : ℝ)) else 0 := by
      intro k hk; rw [averagingWindow_def] at hk
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter]; congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_congr rfl hinner_k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (averagingWindow K).filter (fun k ↦ s < k) = Finset.Icc (max H (s + 1)) K := by
      rw [averagingWindow_def, hH]; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hinner_geom : ∀ s ∈ Finset.Icc 1 (K - 1),
      ∑ k ∈ Finset.Icc (max H (s + 1)) K, γ ^ (k - s - 1) ≤
        γ ^ (max H (s + 1) - s - 1) * (1 / (1 - γ)) := by
    intro s hs; set L := max H (s + 1)
    have hLK : L ≤ K := max_le haK (by have := (Finset.mem_Icc.mp hs).2; omega)
    have hLs : s + 1 ≤ L := le_max_right _ _
    have hshift : ∑ k ∈ Finset.Icc L K, γ ^ (k - s - 1) =
        γ ^ (L - s - 1) * ∑ m ∈ Finset.range (K + 1 - L), γ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - L) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; refine ⟨L + m, ?_, by omega⟩
        simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro k hk; have hkL : L ≤ k := (Finset.mem_Icc.mp hk).1
        rw [show k - s - 1 = (L - s - 1) + (k - L) by omega, pow_add]
    rw [hshift]
    exact mul_le_mul_of_nonneg_left (geom_sum_range_le_inv hγ0 hγ1 _) (pow_nonneg hγ0 _)
  have hsplit_s : Finset.Icc 1 (K - 1) = Finset.Icc 1 (H - 1) ∪ Finset.Icc H (K - 1) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_s : Disjoint (Finset.Icc 1 (H - 1)) (Finset.Icc H (K - 1)) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2; simp only [Finset.mem_Icc] at hs1 hs2; omega
  have hpart1 :
      ∑ s ∈ Finset.Icc 1 (H - 1),
        ((1 : ℝ) / (s : ℝ)) * (γ ^ (max H (s + 1) - s - 1) * (1 / (1 - γ))) ≤
        (1 / (1 - γ)) * (1 / (1 - γ)) := by
    have h1 :
        ∑ s ∈ Finset.Icc 1 (H - 1),
          ((1 : ℝ) / (s : ℝ)) * (γ ^ (max H (s + 1) - s - 1) * (1 / (1 - γ))) ≤
          ∑ s ∈ Finset.Icc 1 (H - 1), γ ^ (H - s - 1) * (1 / (1 - γ)) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hs2 : s ≤ H - 1 := (Finset.mem_Icc.mp hs).2
      rw [max_eq_left (by omega)]
      have hinv1 : (1 : ℝ) / (s : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast (show 0 < s by omega))).mpr (by exact_mod_cast hs1)
      simpa using mul_le_mul_of_nonneg_right hinv1
        (show 0 ≤ γ ^ (H - s - 1) * (1 / (1 - γ)) by positivity)
    have h2 : ∑ s ∈ Finset.Icc 1 (H - 1), γ ^ (H - s - 1) = ∑ m ∈ Finset.range (H - 1), γ ^ m := by
      refine Finset.sum_bij (fun s _ ↦ H - s - 1) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        refine ⟨H - 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.sub_sub]; omega
      · intro _ _; rfl
    rw [← Finset.sum_mul, h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (geom_sum_range_le_inv hγ0 hγ1 _) (by positivity))
  have hpart2 :
      ∑ s ∈ Finset.Icc H (K - 1),
        ((1 : ℝ) / (s : ℝ)) * (γ ^ (max H (s + 1) - s - 1) * (1 / (1 - γ))) ≤
        (1 / (1 - γ)) * logBound := by
    have h1 :
        ∑ s ∈ Finset.Icc H (K - 1),
          ((1 : ℝ) / (s : ℝ)) * (γ ^ (max H (s + 1) - s - 1) * (1 / (1 - γ))) =
          (1 / (1 - γ)) * ∑ s ∈ Finset.Icc H (K - 1), (1 : ℝ) / (s : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_ge : H ≤ s := (Finset.mem_Icc.mp hs).1
      rw [max_eq_right (by omega), show s + 1 - s - 1 = 0 by omega, pow_zero]; ring
    have hsub : Finset.Icc H (K - 1) ⊆ averagingWindow K := by
      rw [averagingWindow_def, hH]; intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
    have hsum_le : ∑ s ∈ Finset.Icc H (K - 1), (1 : ℝ) / (s : ℝ) ≤ logBound :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hlog
    rw [h1]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hbound_sum := (Finset.sum_le_sum fun s hs ↦
    mul_le_mul_of_nonneg_left (hinner_geom s hs)
      (show 0 ≤ (1 : ℝ) / (s : ℝ) by positivity)).trans_eq
        (by rw [hsplit_s, Finset.sum_union hdisj_s])
  calc ∑ k ∈ averagingWindow K, ∑ s ∈ Finset.Icc 1 (k - 1),
        γ ^ (k - s - 1) * ((1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ)))
      ≤ ∑ s ∈ Finset.Icc 1 (K - 1),
          ((1 : ℝ) / (s : ℝ)) * ∑ k ∈ Finset.Icc (max H (s + 1)) K, γ ^ (k - s - 1) :=
        hstep1.trans_eq hswap
    _ ≤ (1 / (1 - γ)) * (1 / (1 - γ)) + (1 / (1 - γ)) * logBound :=
        hbound_sum.trans (add_le_add hpart1 hpart2)
    _ = (1 / (1 - γ)) * (1 / (1 - γ) + logBound) := by ring

private lemma theorem_optimality_and_feasibility_of_logBound {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 Γ γ : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X)
    (hG0_pos : 0 < G_0) (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V))
    (hΓ : 0 ≤ Γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hflow : ∀ t s, 1 ≤ s → s ≤ t → t ≤ K → ∀ i j : Fin V,
      |(net.transitionMatrix t s) i j - (V : ℝ)⁻¹| ≤ Γ * γ ^ (t - s))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ averagingWindow K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hR_pos : 0 < P.diameter) (hK : 2 ≤ K) {logBound : ℝ}
    (hlog : ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ) ≤ logBound) (i : Fin V) :
    (∀ k ∈ averagingWindow K, ∀ j : Fin V,
      (exec.θ j k : ℝ) ≤ 2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2) ∧
    (P.totalObj (exec.output i) - P.totalObj xStar ≤
      suboptimalityConst V Γ γ F_X G_0 (maxGradBound F_X G_X) P.diameter
        (∑ j : Fin V, ‖exec.x 1 j‖) logBound / Real.sqrt (K : ℝ)) ∧
    (P.maxConstraint (exec.output i) ≤
      logBound / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ))) := by
  have hFX : 0 ≤ F_X := hreg.2.1.1
  have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have h2m_pos : 0 < 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hwin_sub : averagingWindow K ⊆ Finset.Icc 1 K := by
    rw [averagingWindow_def]; intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hclaim_a : ∀ k ∈ averagingWindow K, ∀ j : Fin V,
      (exec.θ j k : ℝ) ≤ 2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2 := by
    intro k hk j
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hwin_sub hk)).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmax := (prop_maxstep_inner_iter_bound hsip hreg hG0_pos exec (hwin_sub hk) j
      ⟨hxStar_ball k hk j, hxStar.1⟩).2
    rw [feasTol_def, feasTol_def, outerStepSize_def] at hmax
    have hid :
        (G_X ^ 2 / (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2) *
          (P.diameter / Real.sqrt (k : ℝ) * F_X + 1 / Real.sqrt (k : ℝ) / G_0) ^ 2 =
          2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2 * (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      rw [_root_.one_div_pow, hsq1,
        show (P.diameter / Real.sqrt (k : ℝ) * F_X + 1 / Real.sqrt (k : ℝ) / G_0) ^ 2 =
          (P.diameter * F_X + 1 / G_0) ^ 2 / Real.sqrt (k : ℝ) ^ 2 by ring, hsq2]
      field_simp [hG0_pos.ne', hk_pos.ne']
    have hratio : ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    exact hmax.trans_eq hid |>.trans (mul_le_of_le_one_right (by positivity) hratio)
  set S_t : ℝ := ∑ k ∈ averagingWindow K, outerStepSize P.diameter k
  have hSt_eq : S_t = P.diameter * ∑ k ∈ averagingWindow K, 1 / Real.sqrt (k : ℝ) := by
    dsimp [S_t]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [outerStepSize_def, div_eq_mul_inv, one_div]
  have hSt_lb : P.diameter * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ) ≤ S_t := by
    rw [hSt_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_averagingWindow_ge hK) hR_pos.le
  have hSt_pos : 0 < S_t := lt_of_lt_of_le (by positivity) hSt_lb
  have hw_nn : ∀ k ∈ averagingWindow K, 0 ≤ S_t⁻¹ * outerStepSize P.diameter k := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr hSt_pos.le) (outerStepSize_nonneg_of P k)
  have hw_sum : ∑ k ∈ averagingWindow K, S_t⁻¹ * outerStepSize P.diameter k = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hSt_pos.ne']
  have hout_eq : exec.output i =
      ∑ k ∈ averagingWindow K, (S_t⁻¹ * outerStepSize P.diameter k) • exec.x (k + 1) i := by
    rw [DAGDExecution.output_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hx_succ_mem : ∀ k ∈ averagingWindow K, ∀ j : Fin V, exec.x (k + 1) j ∈ P.X := fun k hk j ↦
    exec_x_succ_mem_X hsip hFX hG0_pos exec (hwin_sub hk) j
  have hy_mem : ∀ k ∈ averagingWindow K, ∀ j : Fin V, exec.y k j ∈ P.X := fun k hk j ↦ by
    rw [exec.consensus_step k (hwin_sub hk) j]
    exact convexComb_mem_X_of hsip (hG1 k (Finset.mem_Icc.mp (hwin_sub hk)).1)
      (fun r ↦ (hx_mem_feas k (hwin_sub hk) r).1) j
  have htot_conv : ConvexOn ℝ P.X P.totalObj := by
    have heq : P.totalObj = fun x ↦ ∑ j ∈ (Finset.univ : Finset (Fin V)), (1 : ℝ) * P.F j x := by
      ext x; simp [DistConvexSIP.totalObj_def]
    rw [heq]
    exact Optimization.convexOn_finset_sum_mul hsip.1.2.2 _ (fun _ _ ↦ zero_le_one)
      (fun j _ ↦ (hsip.2.1 j).1)
  have hobj_jensen :
      P.totalObj (exec.output i) - P.totalObj xStar ≤
        S_t⁻¹ * ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
          (P.totalObj (exec.x (k + 1) i) - P.totalObj xStar) := by
    rw [hout_eq]
    have hmap := htot_conv.map_sum_le hw_nn hw_sum (fun k hk ↦ hx_succ_mem k hk i)
    simp only [smul_eq_mul] at hmap
    have hrhs :
        (∑ k ∈ averagingWindow K, (S_t⁻¹ * outerStepSize P.diameter k) *
          P.totalObj (exec.x (k + 1) i)) -
        (∑ k ∈ averagingWindow K, S_t⁻¹ * outerStepSize P.diameter k) * P.totalObj xStar =
          S_t⁻¹ * ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
            (P.totalObj (exec.x (k + 1) i) - P.totalObj xStar) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hw_sum, one_mul] at hrhs; linarith
  set A_val : ℝ := S_t⁻¹ * ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
    ∑ j : Fin V, ⟪P.ζ j (exec.y k j), exec.y k j - xStar⟫_ℝ
  set B_val : ℝ := S_t⁻¹ * ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
    ∑ j : Fin V, ⟪P.ζ j (exec.x (k + 1) i), exec.x (k + 1) i - exec.y k j⟫_ℝ
  have hAB_split :
      S_t⁻¹ * ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
        (P.totalObj (exec.x (k + 1) i) - P.totalObj xStar) ≤ A_val + B_val := by
    dsimp [A_val, B_val]; rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (inv_nonneg.mpr hSt_pos.le)
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (outerStepSize_nonneg_of P k)
    simp only [DistConvexSIP.totalObj_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsub1 := (Optimization.mem_subdiffOn_iff (hy_mem k hk j)).mp
      ((hsip.2.1 j).2 (exec.y k j) (hy_mem k hk j)) xStar hxStar.1.1
    have hsub2 := (Optimization.mem_subdiffOn_iff (hx_succ_mem k hk i)).mp
      ((hsip.2.1 j).2 (exec.x (k + 1) i) (hx_succ_mem k hk i)) (exec.y k j) (hy_mem k hk j)
    have hneg1 : ⟪P.ζ j (exec.y k j), xStar - exec.y k j⟫_ℝ =
        -⟪P.ζ j (exec.y k j), exec.y k j - xStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hneg2 : ⟪P.ζ j (exec.x (k + 1) i), exec.y k j - exec.x (k + 1) i⟫_ℝ =
        -⟪P.ζ j (exec.x (k + 1) i), exec.x (k + 1) i - exec.y k j⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  set H_X := maxGradBound F_X G_X
  set M_0 := 2 * P.diameter * F_X + 1 / G_0
  have hM0_nn : 0 ≤ M_0 := by positivity
  set initNormSum := ∑ j : Fin V, ‖exec.x 1 j‖
  have hA_bound :
      A_val ≤ S_t⁻¹ * (((V : ℝ) * P.diameter ^ 2) / 2 + ((V : ℝ) * H_X ^ 2) / 2 *
        (P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) * logBound) := by
    have hsg := lemma_sum_grad_bound hsip hreg hG0_pos
      (fun k hk ↦ hG1 k (Finset.mem_Icc.mp hk).1) exec hx_mem_feas hxStar hxStar_ball
      (by omega : 1 ≤ K / 2) (Nat.div_le_self K 2)
    rw [← averagingWindow_def] at hsg
    have hsum_eq :
        ∑ k ∈ averagingWindow K, ((outerStepSize P.diameter k) ^ 2 +
          (feasTol k + outerStepSize P.diameter k * F_X * G_0) ^ 2 / G_0 ^ 4) =
          (P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) *
            ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp (hwin_sub hk)).1; omega)
      rw [outerStepSize_def, feasTol_def]
      calc (P.diameter / Real.sqrt (k : ℝ)) ^ 2 +
            (1 / Real.sqrt (k : ℝ) + P.diameter / Real.sqrt (k : ℝ) * F_X * G_0) ^ 2 / G_0 ^ 4
          = (P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) *
              (1 / Real.sqrt (k : ℝ) ^ 2) := by ring
        _ = (P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) *
              ((1 : ℝ) / (k : ℝ)) := by rw [Real.sq_sqrt hk_pos.le]
    rw [hsum_eq] at hsg
    have hmul_log : ((V : ℝ) * H_X ^ 2) / 2 *
        ((P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) *
          ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ)) ≤
        ((V : ℝ) * H_X ^ 2) / 2 *
          (P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) * logBound := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hSt_pos.le)
  set C_val : ℝ := ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
    consensusDisagreementBound V Γ γ F_X G_0 P.diameter initNormSum k
  set D_val : ℝ := ∑ k ∈ averagingWindow K, outerStepSize P.diameter k *
    (2 * outerStepSize P.diameter k * F_X + feasTol k / G_0)
  have hB_CD : B_val ≤ S_t⁻¹ * (2 * F_X * (V : ℝ) * C_val + F_X * (V : ℝ) * D_val) := by
    dsimp [B_val, C_val, D_val]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hSt_pos.le)
    have hstep_k : ∀ k ∈ averagingWindow K,
        outerStepSize P.diameter k *
          ∑ j : Fin V, ⟪P.ζ j (exec.x (k + 1) i), exec.x (k + 1) i - exec.y k j⟫_ℝ ≤
          outerStepSize P.diameter k * (2 * F_X * (V : ℝ) *
            consensusDisagreementBound V Γ γ F_X G_0 P.diameter initNormSum k +
            F_X * (V : ℝ) * (2 * outerStepSize P.diameter k * F_X + feasTol k / G_0)) := by
      intro k hk; refine mul_le_mul_of_nonneg_left ?_ (outerStepSize_nonneg_of P k)
      have hk_full := hwin_sub hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_full).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk_full).2
      have hnode_j : ∀ j : Fin V,
          ⟪P.ζ j (exec.x (k + 1) i), exec.x (k + 1) i - exec.y k j⟫_ℝ ≤ F_X *
            (2 * consensusDisagreementBound V Γ γ F_X G_0 P.diameter initNormSum k +
              (2 * outerStepSize P.diameter k * F_X + feasTol k / G_0)) := by
        intro j
        have hcons := (lemma_consensus_disagreement_bound hsip hreg hG0_pos hG1 hflow exec
          (fun m hm r ↦ (hx_mem_feas m hm r).1) hk1 hkK j i).2
        have hdrift := exec_inner_drift_norm_le hsip hreg hG0_pos hG1 exec
          (fun m hm r ↦ (hx_mem_feas m hm r).1) hk_full j
        have htri : ‖exec.x (k + 1) i - exec.y k j‖ ≤
            2 * consensusDisagreementBound V Γ γ F_X G_0 P.diameter initNormSum k +
              (2 * outerStepSize P.diameter k * F_X + feasTol k / G_0) := by
          rw [show exec.x (k + 1) i - exec.y k j =
            (exec.x (k + 1) i - exec.x (k + 1) j) + (exec.x (k + 1) j - exec.y k j) by abel]
          exact (norm_add_le _ _).trans (add_le_add hcons hdrift)
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul (hreg.2.1.2 j _ (hx_succ_mem k hk i)) htri (norm_nonneg _) hFX)
      refine (Finset.sum_le_sum fun j _ ↦ hnode_j j).trans_eq ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine (Finset.sum_le_sum hstep_k).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hD_bound : D_val ≤ P.diameter * (M_0 * logBound) := by
    have hDeq : D_val = P.diameter * M_0 * ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ) := by
      dsimp [D_val, M_0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp (hwin_sub hk)).1; omega)
      rw [outerStepSize_def, feasTol_def]
      calc P.diameter / Real.sqrt (k : ℝ) *
            (2 * (P.diameter / Real.sqrt (k : ℝ)) * F_X + 1 / Real.sqrt (k : ℝ) / G_0)
          = P.diameter * (2 * P.diameter * F_X + 1 / G_0) * (1 / Real.sqrt (k : ℝ) ^ 2) := by ring
        _ = P.diameter * (2 * P.diameter * F_X + 1 / G_0) * ((1 : ℝ) / (k : ℝ)) := by
            rw [Real.sq_sqrt hk_pos.le]
    rw [hDeq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hC_bound :
      C_val ≤ P.diameter * (((V : ℝ) * Γ * M_0 / (1 - γ)) * (1 / (1 - γ) + logBound) +
        (Γ / (1 - γ)) * initNormSum + 2 * M_0 * logBound) := by
    have hterm_split : ∀ k : ℕ,
        outerStepSize P.diameter k *
          consensusDisagreementBound V Γ γ F_X G_0 P.diameter initNormSum k =
          ((V : ℝ) * Γ * P.diameter * M_0 * ∑ s ∈ Finset.Icc 1 (k - 1),
            γ ^ (k - s - 1) * ((1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ)))) +
          (Γ * (outerStepSize P.diameter k * γ ^ (k - 1)) * initNormSum) +
          2 * (outerStepSize P.diameter k *
            (2 * outerStepSize P.diameter k * F_X + feasTol k / G_0)) := by
      intro k
      have hinner :
          outerStepSize P.diameter k * ((V : ℝ) * Γ * ∑ s ∈ Finset.Icc 1 (k - 1),
            γ ^ (k - s - 1) * (2 * outerStepSize P.diameter s * F_X + feasTol s / G_0)) =
            (V : ℝ) * Γ * P.diameter * M_0 * ∑ s ∈ Finset.Icc 1 (k - 1),
              γ ^ (k - s - 1) * ((1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [outerStepSize_def, outerStepSize_def, feasTol_def]; dsimp [M_0]; ring
      rw [consensusDisagreementBound_def, mul_add, mul_add, hinner]; ring
    have hC_split :
        C_val = ((V : ℝ) * Γ * P.diameter * M_0 *
            ∑ k ∈ averagingWindow K, ∑ s ∈ Finset.Icc 1 (k - 1),
              γ ^ (k - s - 1) * ((1 / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (s : ℝ)))) +
          (Γ * (∑ k ∈ averagingWindow K, outerStepSize P.diameter k * γ ^ (k - 1)) * initNormSum) +
          2 * D_val := by
      dsimp [C_val, D_val]; simp_rw [hterm_split, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hE := mul_le_mul_of_nonneg_left
      (double_sum_window_geom_bound hγ0 hγ1 hK hlog)
      (by positivity : 0 ≤ (V : ℝ) * Γ * P.diameter * M_0)
    have hF :
        Γ * (∑ k ∈ averagingWindow K, outerStepSize P.diameter k * γ ^ (k - 1)) * initNormSum ≤
          P.diameter * ((Γ / (1 - γ)) * initNormSum) := by
      have hgeom_Icc : ∑ k ∈ Finset.Icc 1 K, γ ^ (k - 1) ≤ 1 / (1 - γ) := by
        have hreindex : ∑ k ∈ Finset.Icc 1 K, γ ^ (k - 1) = ∑ m ∈ Finset.range K, γ ^ m := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro m hm; refine ⟨m + 1, ?_, by omega⟩
            simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
          · intro _ _; rfl
        rw [hreindex]; exact geom_sum_range_le_inv hγ0 hγ1 K
      have hsum_γ : ∑ k ∈ averagingWindow K, outerStepSize P.diameter k * γ ^ (k - 1) ≤
          P.diameter * (1 / (1 - γ)) := by
        calc ∑ k ∈ averagingWindow K, outerStepSize P.diameter k * γ ^ (k - 1)
            ≤ ∑ k ∈ averagingWindow K, P.diameter * γ ^ (k - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hwin_sub hk)).1
              have hsk : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
              exact mul_le_mul_of_nonneg_right
                (by rw [outerStepSize_def]; exact div_le_self hR_pos.le hsk) (pow_nonneg hγ0 _)
          _ = P.diameter * ∑ k ∈ averagingWindow K, γ ^ (k - 1) := by rw [← Finset.mul_sum]
          _ ≤ P.diameter * ∑ k ∈ Finset.Icc 1 K, γ ^ (k - 1) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hwin_sub
                fun _ _ _ ↦ pow_nonneg hγ0 _) hR_pos.le
          _ ≤ P.diameter * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left hgeom_Icc hR_pos.le
      have hinit_nn : 0 ≤ initNormSum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_γ hΓ) hinit_nn
      linarith [show Γ * (P.diameter * (1 / (1 - γ))) * initNormSum =
        P.diameter * ((Γ / (1 - γ)) * initNormSum) by ring]
    linarith [show ((V : ℝ) * Γ * P.diameter * M_0) * ((1 / (1 - γ)) * (1 / (1 - γ) + logBound)) =
      P.diameter * (((V : ℝ) * Γ * M_0 / (1 - γ)) * (1 / (1 - γ) + logBound)) by ring]
  have hclaim_b :
      P.totalObj (exec.output i) - P.totalObj xStar ≤
        suboptimalityConst V Γ γ F_X G_0 H_X P.diameter initNormSum logBound /
          Real.sqrt (K : ℝ) := by
    set A_num : ℝ := ((V : ℝ) * P.diameter ^ 2) / 2 + ((V : ℝ) * H_X ^ 2) / 2 *
      (P.diameter ^ 2 + (1 + P.diameter * F_X * G_0) ^ 2 / G_0 ^ 4) * logBound
    set C_over_R : ℝ := ((V : ℝ) * Γ * M_0 / (1 - γ)) * (1 / (1 - γ) + logBound) +
      (Γ / (1 - γ)) * initNormSum + 2 * M_0 * logBound
    set D_over_R : ℝ := M_0 * logBound
    have hnum_tot :
        P.totalObj (exec.output i) - P.totalObj xStar ≤
          S_t⁻¹ * (A_num + 2 * F_X * (V : ℝ) * (P.diameter * C_over_R) +
            F_X * (V : ℝ) * (P.diameter * D_over_R)) := by
      have h1 : A_val + B_val ≤
          S_t⁻¹ * (A_num + 2 * F_X * (V : ℝ) * C_val + F_X * (V : ℝ) * D_val) := by
        have hsum := add_le_add hA_bound hB_CD
        linarith [show S_t⁻¹ * A_num + S_t⁻¹ * (2 * F_X * (V : ℝ) * C_val + F_X * (V : ℝ) * D_val) =
          S_t⁻¹ * (A_num + 2 * F_X * (V : ℝ) * C_val + F_X * (V : ℝ) * D_val) by ring]
      have h2 : A_num + 2 * F_X * (V : ℝ) * C_val + F_X * (V : ℝ) * D_val ≤
          A_num + 2 * F_X * (V : ℝ) * (P.diameter * C_over_R) +
            F_X * (V : ℝ) * (P.diameter * D_over_R) := by
        have hC_mul := mul_le_mul_of_nonneg_left hC_bound (by positivity : 0 ≤ 2 * F_X * (V : ℝ))
        have hD_mul := mul_le_mul_of_nonneg_left hD_bound (by positivity : 0 ≤ F_X * (V : ℝ))
        linarith
      exact hobj_jensen.trans (hAB_split.trans
        (h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hSt_pos.le))))
    have hinv_le : S_t⁻¹ ≤ (P.diameter * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hSt_lb
    have hnum_nn : 0 ≤ A_num + 2 * F_X * (V : ℝ) * (P.diameter * C_over_R) +
        F_X * (V : ℝ) * (P.diameter * D_over_R) := by
      have hlog_nn : 0 ≤ logBound := (Finset.sum_nonneg fun _ _ ↦ by positivity).trans hlog
      dsimp [A_num, C_over_R, D_over_R, M_0]; positivity
    have hquot_eq :
        (P.diameter * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ))⁻¹ *
          (A_num + 2 * F_X * (V : ℝ) * (P.diameter * C_over_R) +
            F_X * (V : ℝ) * (P.diameter * D_over_R)) =
          suboptimalityConst V Γ γ F_X G_0 H_X P.diameter initNormSum logBound /
            Real.sqrt (K : ℝ) := by
      rw [suboptimalityConst_def]; dsimp only [M_0, A_num, C_over_R, D_over_R]
      field_simp [hR_pos.ne', h2m_pos.ne', hsqrtK_pos.ne']
    exact hnum_tot.trans ((mul_le_mul_of_nonneg_right hinv_le hnum_nn).trans_eq hquot_eq)
  have hclaim_c :
      P.maxConstraint (exec.output i) ≤
        logBound / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ)) := by
    have hconv_max : ConvexOn ℝ P.X P.maxConstraint := by
      have heq : P.maxConstraint = fun x ↦ Optimization.supEnvelope P.Uset (fun u y ↦ P.f y u) x :=
        funext fun x ↦ DistConvexSIP.maxConstraint_def P x
      rw [heq]
      exact Optimization.convexOn_supEnvelope hsip.1.2.2 hsip.2.2.1.1 hsip.2.2.1.2
        (fun u hu ↦ (hsip.2.2.2.2 u hu).1.subset (Set.subset_univ _) hsip.1.2.2)
        (fun _ hx ↦ continuousOn_f_snd_of hsip hx)
    rw [hout_eq]
    have hmap := hconv_max.map_sum_le hw_nn hw_sum (fun k hk ↦ hx_succ_mem k hk i)
    simp only [smul_eq_mul] at hmap
    have hsum_feas :
        ∑ k ∈ averagingWindow K,
          (S_t⁻¹ * outerStepSize P.diameter k) * P.maxConstraint (exec.x (k + 1) i) ≤
          S_t⁻¹ * (P.diameter * logBound) := by
      have hterm_k : ∀ k ∈ averagingWindow K,
          (S_t⁻¹ * outerStepSize P.diameter k) * P.maxConstraint (exec.x (k + 1) i) ≤
            S_t⁻¹ * (P.diameter * ((1 : ℝ) / (k : ℝ))) := by
        intro k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) :=
          Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp (hwin_sub hk)).1; omega)
        have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hinv : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (k : ℝ) :=
          one_div_le_one_div_of_le hsk_pos (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
        have hterm : outerStepSize P.diameter k * feasTol (k + 1) ≤
            P.diameter * ((1 : ℝ) / (k : ℝ)) := by
          rw [outerStepSize_def, feasTol_def]
          calc (P.diameter / Real.sqrt (k : ℝ)) * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ))
              ≤ (P.diameter / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv (div_nonneg hR_pos.le hsk_pos.le)
            _ = P.diameter * ((1 : ℝ) / (k : ℝ)) := by
                rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hk_pos.le, mul_one_div]
        exact (mul_le_mul_of_nonneg_left (exec_x_succ_maxConstraint_le exec (hwin_sub hk) i)
          (hw_nn k hk)).trans (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hSt_pos.le))
      calc ∑ k ∈ averagingWindow K,
            (S_t⁻¹ * outerStepSize P.diameter k) * P.maxConstraint (exec.x (k + 1) i)
          ≤ ∑ k ∈ averagingWindow K, S_t⁻¹ * (P.diameter * ((1 : ℝ) / (k : ℝ))) :=
            Finset.sum_le_sum hterm_k
        _ = S_t⁻¹ * (P.diameter * ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ S_t⁻¹ * (P.diameter * logBound) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hR_pos.le)
              (inv_nonneg.mpr hSt_pos.le)
    have hinv_le : S_t⁻¹ ≤ (P.diameter * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hSt_lb
    have hlog_nn : 0 ≤ logBound := (Finset.sum_nonneg fun _ _ ↦ by positivity).trans hlog
    have hquot :
        (P.diameter * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ))⁻¹ * (P.diameter * logBound) =
          logBound / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ)) := by
      field_simp [hR_pos.ne', h2m_pos.ne', hsqrtK_pos.ne']
    exact hmap.trans (hsum_feas.trans
      ((mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hR_pos.le hlog_nn)).trans_eq hquot))
  exact ⟨hclaim_a, hclaim_b, hclaim_c⟩

end OptimalityHelpers

/-- **Theorem `thm:optimality`** (`S3_Lemmas.tex:317`): for `K ≥ 4` and node `i ∈ Fin V`, under the
repaired ball-membership hypothesis `hxStar_ball` (`x* ∈ 𝔹^k_i` for `k ∈ 𝕃`, see
`README.md#formalization-notes` Item 4
and `counterexample_pgd2_outside_ball`), the ergodic output `x̄^K_i` satisfies:
- `(a)` every inner loop over `k ∈ 𝕃` terminates in at most `2 G_𝕏² (R F_𝕏 + 1 / G_0)²` steps;
- `(b)` `F(x̄^K_i) - F(x*) ≤ C̄ / √K` with `logBound = 2 ln 2`;
- `(c)` `f̄(x̄^K_i) ≤ (2 ln 2) / ((2 - √2) √K)`. -/
theorem theorem_optimality_and_feasibility {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 Γ γ : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) (hG0_pos : 0 < G_0)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (hΓ : 0 ≤ Γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hflow : ∀ t s, 1 ≤ s → s ≤ t → t ≤ K → ∀ i j : Fin V,
      |(net.transitionMatrix t s) i j - (V : ℝ)⁻¹| ≤ Γ * γ ^ (t - s))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ averagingWindow K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hR_pos : 0 < P.diameter) (hK : 4 ≤ K) (i : Fin V) :
    (∀ k ∈ averagingWindow K, ∀ j : Fin V,
      (exec.θ j k : ℝ) ≤ 2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2) ∧
    (P.totalObj (exec.output i) - P.totalObj xStar ≤
      suboptimalityConst V Γ γ F_X G_0 (maxGradBound F_X G_X) P.diameter
        (∑ j : Fin V, ‖exec.x 1 j‖) (2 * Real.log 2) / Real.sqrt (K : ℝ)) ∧
    (P.maxConstraint (exec.output i) ≤
      (2 * Real.log 2) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ))) :=
  theorem_optimality_and_feasibility_of_logBound hsip hreg hG0_pos hG1 hΓ hγ0 hγ1 hflow exec
    hx_mem_feas hxStar hxStar_ball hR_pos (by omega)
    (sum_inv_averagingWindow_le_two_log_two hK) i

/-- All-horizon version of Theorem `thm:optimality` valid for every `K ≥ 2` (including `K = 2, 3`),
with `logBound = 11 / 6`. -/
theorem theorem_optimality_and_feasibility_ge_two {V n m : ℕ} {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {F_X G_X G_0 Γ γ : ℝ} {K : ℕ}
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) (hG0_pos : 0 < G_0)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (hΓ : 0 ≤ Γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hflow : ∀ t s, 1 ≤ s → s ≤ t → t ≤ K → ∀ i j : Fin V,
      |(net.transitionMatrix t s) i j - (V : ℝ)⁻¹| ≤ Γ * γ ^ (t - s))
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ averagingWindow K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hR_pos : 0 < P.diameter) (hK : 2 ≤ K) (i : Fin V) :
    (∀ k ∈ averagingWindow K, ∀ j : Fin V,
      (exec.θ j k : ℝ) ≤ 2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2) ∧
    (P.totalObj (exec.output i) - P.totalObj xStar ≤
      suboptimalityConst V Γ γ F_X G_0 (maxGradBound F_X G_X) P.diameter
        (∑ j : Fin V, ‖exec.x 1 j‖) (11 / 6) / Real.sqrt (K : ℝ)) ∧
    (P.maxConstraint (exec.output i) ≤
      (11 / 6) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ))) :=
  theorem_optimality_and_feasibility_of_logBound hsip hreg hG0_pos hG1 hΓ hγ0 hγ1 hflow exec
    hx_mem_feas hxStar hxStar_ball hR_pos hK (sum_inv_averagingWindow_le_eleven_sixths hK) i

private lemma consensusScaleConst_nonneg_of {V : ℕ} [NeZero V] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : 0 ≤ consensusScaleConst V ε := by
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  have hVsq : (1 : ℝ) ≤ (V : ℝ) ^ 2 := by nlinarith [sq_nonneg ((V : ℝ) - 1)]
  have hq : ε / (4 * (V : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [consensusScaleConst_def]; exact Real.rpow_nonneg (by linarith) _

private lemma uncondDecayRate_bounds {V T : ℕ} [NeZero V] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 1 ≤ T) :
    0 ≤ uncondDecayRate V ε T ∧ uncondDecayRate V ε T < 1 := by
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  have hVsq : (1 : ℝ) ≤ (V : ℝ) ^ 2 := by nlinarith [sq_nonneg ((V : ℝ) - 1)]
  have hVcube : (1 : ℝ) ≤ (V : ℝ) ^ 3 := by
    nlinarith [show (V : ℝ) ^ 3 = (V : ℝ) * (V : ℝ) ^ 2 by ring]
  have hq : ε / (V : ℝ) ^ 3 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [uncondDecayRate_def]
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_lt_one (by linarith) (by linarith [show 0 < ε / (V : ℝ) ^ 3 by positivity])
      (by positivity)⟩

private lemma consensusDecayRate_bounds {V T : ℕ} [NeZero V] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 1 ≤ T) :
    0 ≤ consensusDecayRate V ε T ∧ consensusDecayRate V ε T < 1 := by
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  have hVsq : (1 : ℝ) ≤ (V : ℝ) ^ 2 := by nlinarith [sq_nonneg ((V : ℝ) - 1)]
  have hq : ε / (4 * (V : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [consensusDecayRate_def]
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_lt_one (by linarith) (by linarith [show 0 < ε / (4 * (V : ℝ) ^ 2) by positivity])
      (by positivity)⟩

/-- Unconditional end-to-end convergence corollary combining `lemma_graph_flow_uncond` with
`theorem_optimality_and_feasibility` for any network size `V ≥ 1` (`[NeZero V]`) and `K ≥ 4`. -/
theorem theorem_optimality_uncond {V n m T : ℕ} [NeZero V] {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {ε F_X G_X G_0 : ℝ} {K : ℕ}
    (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε)
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) (hG0_pos : 0 < G_0)
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ averagingWindow K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hR_pos : 0 < P.diameter) (hK : 4 ≤ K) (i : Fin V) :
    (∀ k ∈ averagingWindow K, ∀ j : Fin V,
      (exec.θ j k : ℝ) ≤ 2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2) ∧
    (P.totalObj (exec.output i) - P.totalObj xStar ≤
      suboptimalityConst V (consensusScaleConst V ε) (uncondDecayRate V ε T) F_X G_0
        (maxGradBound F_X G_X) P.diameter (∑ j : Fin V, ‖exec.x 1 j‖) (2 * Real.log 2) /
        Real.sqrt (K : ℝ)) ∧
    (P.maxConstraint (exec.output i) ≤
      (2 * Real.log 2) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ))) := by
  have ⟨hγ0, hγ1⟩ := uncondDecayRate_bounds (V := V) hnet.2.1.1 hnet.2.1.2.1 hnet.2.2.1
  exact theorem_optimality_and_feasibility hsip hreg hG0_pos hnet.1
    (consensusScaleConst_nonneg_of (V := V) hnet.2.1.1 hnet.2.1.2.1) hγ0 hγ1
    (fun t s hs hst _ i' j' ↦ lemma_graph_flow_uncond net hnet hloops hs hst i' j')
    exec hx_mem_feas hxStar hxStar_ball hR_pos hK i

/-- Small-network (`1 ≤ V ≤ 5`) convergence corollary combining `lemma_graph_flow_exact` (with
exact paper decay rate `γ = (1 - ε / (4 V²))^{1/T}`) with `theorem_optimality_and_feasibility`
for `K ≥ 4`. -/
theorem theorem_optimality_small_network {V n m T : ℕ} [NeZero V] {P : DistConvexSIP V n m}
    {net : TimeVaryingNetwork V} {ε F_X G_X G_0 : ℝ} {K : ℕ}
    (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε) (hV : V ≤ 5)
    (hsip : IsConvexSIPProblem P) (hreg : RegularityAssumptions P F_X G_X) (hG0_pos : 0 < G_0)
    (exec : DAGDExecution P net F_X G_0 K)
    (hx_mem_feas : ∀ k ∈ Finset.Icc 1 K, ∀ j : Fin V,
      exec.x k j ∈ P.X ∧ P.maxConstraint (exec.x k j) ≤ feasTol k)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.optimizerSet)
    (hxStar_ball : ∀ k ∈ averagingWindow K, ∀ i : Fin V,
      xStar ∈ innerBall P (exec.z k i) (outerStepSize P.diameter k) (feasTol k) F_X G_0)
    (hR_pos : 0 < P.diameter) (hK : 4 ≤ K) (i : Fin V) :
    (∀ k ∈ averagingWindow K, ∀ j : Fin V,
      (exec.θ j k : ℝ) ≤ 2 * G_X ^ 2 * (P.diameter * F_X + 1 / G_0) ^ 2) ∧
    (P.totalObj (exec.output i) - P.totalObj xStar ≤
      suboptimalityConst V (consensusScaleConst V ε) (consensusDecayRate V ε T) F_X G_0
        (maxGradBound F_X G_X) P.diameter (∑ j : Fin V, ‖exec.x 1 j‖) (2 * Real.log 2) /
        Real.sqrt (K : ℝ)) ∧
    (P.maxConstraint (exec.output i) ≤
      (2 * Real.log 2) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ))) := by
  have ⟨hγ0, hγ1⟩ := consensusDecayRate_bounds (V := V) hnet.2.1.1 hnet.2.1.2.1 hnet.2.2.1
  exact theorem_optimality_and_feasibility hsip hreg hG0_pos hnet.1
    (consensusScaleConst_nonneg_of (V := V) hnet.2.1.1 hnet.2.1.2.1) hγ0 hγ1
    (fun t s hs hst _ i' j' ↦ lemma_graph_flow_exact net hnet hloops hV hs hst i' j')
    exec hx_mem_feas hxStar hxStar_ball hR_pos hK i

end Papers.arxiv_2408_11937

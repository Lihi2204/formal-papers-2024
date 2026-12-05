module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import Papers.arxiv_2403_10232.PenaltyProperties
public import Papers.arxiv_2403_10232.ProximalUpdates

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Block Descent, Proposition 2 (Lyapunov Summability), Trajectory Existence, and Proposition 3

This module formalizes the blockwise descent inequalities, Lyapunov telescoping, Proposition 2,
existence of `DNNNSRRun` trajectories, and Proposition 3 from Section IV-A and Appendices B–C of
Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas (`arXiv:2403.10232v1`) under standard Lean
axioms:

1. **Blockwise descent inequalities**: single-block descent bounds for `h` (`hiddenBlock_descent`),
   `V` (`weightBlock_descent`), and extrapolated `θ` (`thetaBlock_descent`).
2. **Lyapunov telescoping & Proposition 2 (Appendix B)**: one-epoch Lyapunov inequality
   (`oneStep_lyapunov_descent`), finite-horizon telescoping (`finite_horizon_telescoping`),
   objective monotonicity (`totalObjectiveReal_le_init`), infinite-series weighted step-difference
   summability for both the `/ 4` (`proposition_2_summable_weighted`) and `/ 2`
   (`proposition_2_summable_weighted_half`) factors, uniform-bound squared-step summability
   (`proposition_2_summable_sq_of_bounds`), and step differences vanishing at infinity
   (`tendsto_step_diff_zero_of_bounds`).
3. **Existence of `DNNNSRRun`**: existence of an infinite alternating proximal trajectory
   (`exists_dnnnsrRun`) for any initial state satisfying `paramsLinfNorm ξ₀.snd.snd ≤ M`.
4. **Proposition 3 (Appendix C)**: invariance of the initial sublevel set
   (`dnnnsrRun_mem_sublevelSetQ`) and boundedness of the generated sequence
   (`proposition_3_isBounded_of_sublevel`, `proposition_3_isBounded_range`).

## Source correspondence

Read against `main.tex`:
- Section IV-A, Proposition 2 (`\label{summable_property}`, lines 755–776) and Appendix B
  (`\label{appendixB}`, `\label{eq54-ap}`–`\label{eq64}`, lines 1291–1484):
  `hiddenBlock_descent`, `weightBlock_descent`, `thetaBlock_descent`, `oneStep_lyapunov_descent`,
  `finite_horizon_telescoping`, `totalObjectiveReal_le_init`, `proposition_2_summable_weighted`,
  `proposition_2_summable_weighted_half`, `proposition_2_summable_sq_of_bounds`,
  `tendsto_step_diff_zero_of_bounds`, `exists_dnnnsrRun`.
- Section IV-A, Proposition 3 (lines 799–804) and Appendix C (`\label{appendixC}`, lines 1485–1506):
  `dnnnsrRun_mem_sublevelSetQ`, `proposition_3_isBounded_of_sublevel`,
  `proposition_3_isBounded_range`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Matrix Optimization
open scoped Topology NNReal ENNReal Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Block Descent Inequalities, Lyapunov Telescoping, and Proposition 2 -/

section BlockDescentAndProp2

private lemma scaled_l1_prox_descent {m : ℕ} {a μ γ : ℝ} (ha : 0 ≤ a) (hμ : 0 < μ) (hγ : 0 < γ)
    (y z : EuclideanSpace ℝ (Fin m)) :
    let p := l1ProxVec ((μ / γ) * a) (y - (1 / γ) • (y - z))
    weightedL1 a p + (1 / (2 * μ)) * ‖z - p‖ ^ 2 + ((2 * γ - 1) / (2 * μ)) * ‖p - y‖ ^ 2 ≤
      weightedL1 a y + (1 / (2 * μ)) * ‖z - y‖ ^ 2 := by
  intro p
  let μ' : ℝ := μ / γ
  let x : EuclideanSpace ℝ (Fin m) := y - (1 / γ) • (y - z)
  have hμ' : 0 < μ' := div_pos hμ hγ
  have hgap := weightedL1_scaled_prox_gap_l1ProxVec hμ' ha x y
  change weightedL1 a p + (1 / (2 * μ')) * ‖p - x‖ ^ 2 + (1 / (2 * μ')) * ‖y - p‖ ^ 2 ≤
    weightedL1 a y + (1 / (2 * μ')) * ‖y - x‖ ^ 2 at hgap
  have hpx : p - x = (p - y) + (1 / γ) • (y - z) := by dsimp [x]; abel
  have hyx : y - x = (1 / γ) • (y - z) := by dsimp [x]; abel
  have hpx_sq : ‖p - x‖ ^ 2 =
      ‖p - y‖ ^ 2 + 2 * (1 / γ) * ⟪p - y, y - z⟫_ℝ + (1 / γ) ^ 2 * ‖y - z‖ ^ 2 := by
    rw [hpx, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
      (one_div_nonneg.mpr hγ.le), mul_pow]
    ring
  have hyx_sq : ‖y - x‖ ^ 2 = (1 / γ) ^ 2 * ‖y - z‖ ^ 2 := by
    rw [hyx, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hγ.le), mul_pow]
  have hyp_sq : ‖y - p‖ ^ 2 = ‖p - y‖ ^ 2 := by rw [norm_sub_rev]
  have h3pt : ‖z - p‖ ^ 2 - ‖z - y‖ ^ 2 = 2 * ⟪p - y, y - z⟫_ℝ + ‖p - y‖ ^ 2 := by
    rw [norm_sub_rev z p, norm_sub_rev z y]
    exact norm_sub_sq_sub_norm_sub_sq p y z
  rw [hpx_sq, hyx_sq, hyp_sq] at hgap
  have halg : (1 / (2 * μ)) * (‖z - p‖ ^ 2 - ‖z - y‖ ^ 2) +
      ((2 * γ - 1) / (2 * μ)) * ‖p - y‖ ^ 2 =
      (1 / (2 * μ')) * (‖p - y‖ ^ 2 + 2 * (1 / γ) * ⟪p - y, y - z⟫_ℝ +
        (1 / γ) ^ 2 * ‖y - z‖ ^ 2) +
        (1 / (2 * μ')) * ‖p - y‖ ^ 2 - (1 / (2 * μ')) * ((1 / γ) ^ 2 * ‖y - z‖ ^ 2) := by
    rw [h3pt]
    dsimp [μ']
    field_simp [hμ.ne', hγ.ne']
    ring
  linarith

private lemma scaled_nuclear_prox_descent {m k : ℕ} {b μ γ : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ)
    (hγ : 0 < γ) (Y W : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin k))) :
    let Y_mat : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun r c ↦ Y r c
    let W_mat : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun r c ↦ W r c
    let P_mat := Matrix.singularValueThreshold ((μ / γ) * b) (Y_mat - (1 / γ) • (Y_mat - W_mat))
    let P := matrixToLayerWeightSpace P_mat
    b * Matrix.nuclearNorm P_mat + (1 / (2 * μ)) * ‖P - W‖ ^ 2 +
        ((2 * γ - 1) / (2 * μ)) * ‖P - Y‖ ^ 2 ≤
      b * Matrix.nuclearNorm Y_mat + (1 / (2 * μ)) * ‖Y - W‖ ^ 2 := by
  intro Y_mat W_mat P_mat P
  open scoped Matrix.Norms.Frobenius in
  let μ' : ℝ := μ / γ
  let X_mat := Y_mat - (1 / γ) • (Y_mat - W_mat)
  let X := Y - (1 / γ) • (Y - W)
  have hμ' : 0 < μ' := div_pos hμ hγ
  have hgap := nuclearNorm_scaled_prox_gap_singularValueThreshold hμ' hb X_mat Y_mat
  change b * Matrix.nuclearNorm P_mat + (1 / (2 * μ')) * ‖P_mat - X_mat‖ ^ 2 +
      (1 / (2 * μ')) * ‖Y_mat - P_mat‖ ^ 2 ≤
    b * Matrix.nuclearNorm Y_mat + (1 / (2 * μ')) * ‖Y_mat - X_mat‖ ^ 2 at hgap
  have hmat_sub : ∀ U V : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin k)),
      ‖U - V‖ ^ 2 = ‖(Matrix.of fun r c ↦ U r c) - (Matrix.of fun r c ↦ V r c)‖ ^ 2 := by
    intro U V
    rw [PiLp.norm_sq_eq_of_L2, ← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq]
  have hP_entry : (Matrix.of fun r c ↦ P r c) = P_mat := by
    ext r c; simp [P]
  have hX_entry : (Matrix.of fun r c ↦ X r c) = X_mat := by
    ext r c; simp [X, X_mat, Y_mat, W_mat]
  have hPX : ‖P_mat - X_mat‖ ^ 2 = ‖P - X‖ ^ 2 := by
    rw [← hP_entry, ← hX_entry, ← hmat_sub P X]
  have hYP : ‖Y_mat - P_mat‖ ^ 2 = ‖Y - P‖ ^ 2 := by
    change ‖(Matrix.of fun r c ↦ Y r c) - P_mat‖ ^ 2 = _
    rw [← hP_entry, ← hmat_sub Y P]
  have hYX : ‖Y_mat - X_mat‖ ^ 2 = ‖Y - X‖ ^ 2 := by
    change ‖(Matrix.of fun r c ↦ Y r c) - X_mat‖ ^ 2 = _
    rw [← hX_entry, ← hmat_sub Y X]
  rw [hPX, hYP, hYX] at hgap
  have hpx : P - X = (P - Y) + (1 / γ) • (Y - W) := by dsimp [X]; abel
  have hyx : Y - X = (1 / γ) • (Y - W) := by dsimp [X]; abel
  have hpx_sq : ‖P - X‖ ^ 2 =
      ‖P - Y‖ ^ 2 + 2 * (1 / γ) * ⟪P - Y, Y - W⟫_ℝ + (1 / γ) ^ 2 * ‖Y - W‖ ^ 2 := by
    rw [hpx, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
      (one_div_nonneg.mpr hγ.le), mul_pow]
    ring
  have hyx_sq : ‖Y - X‖ ^ 2 = (1 / γ) ^ 2 * ‖Y - W‖ ^ 2 := by
    rw [hyx, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hγ.le), mul_pow]
  have hyp_sq : ‖Y - P‖ ^ 2 = ‖P - Y‖ ^ 2 := by rw [norm_sub_rev]
  have h3pt : ‖P - W‖ ^ 2 - ‖Y - W‖ ^ 2 = 2 * ⟪P - Y, Y - W⟫_ℝ + ‖P - Y‖ ^ 2 :=
    norm_sub_sq_sub_norm_sub_sq P Y W
  rw [hpx_sq, hyx_sq, hyp_sq] at hgap
  have halg : (1 / (2 * μ)) * (‖P - W‖ ^ 2 - ‖Y - W‖ ^ 2) +
      ((2 * γ - 1) / (2 * μ)) * ‖P - Y‖ ^ 2 =
      (1 / (2 * μ')) * (‖P - Y‖ ^ 2 + 2 * (1 / γ) * ⟪P - Y, Y - W⟫_ℝ +
        (1 / γ) ^ 2 * ‖Y - W‖ ^ 2) +
        (1 / (2 * μ')) * ‖P - Y‖ ^ 2 - (1 / (2 * μ')) * ((1 / γ) ^ 2 * ‖Y - W‖ ^ 2) := by
    rw [h3pt]
    dsimp [μ']
    field_simp [hμ.ne', hγ.ne']
    ring
  linarith

/-- Descent inequality for the hidden-layer slack block `updateHiddenBlock`,
giving the sharp strong-convexity weight `(2 * γ_h - 1) / (2 * μ_h i) ≥ 1 / (2 * μ_h i) > 0`
for all `1 ≤ γ_h` (and all `0 < γ_h`). -/
theorem hiddenBlock_descent {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hμ_h : ∀ i, 0 < μ_h i) {γ_h : ℝ} (hγ_h : 0 < γ_h)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    let h_next := updateHiddenBlock l d act X α μ_h γ_h h θ
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h_next V θ +
      (∑ q : Fin n, ∑ i : Fin l,
        ((2 * γ_h - 1) / (2 * μ_h i)) * ‖h_next q i - h q i‖ ^ 2) ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  intro h_next
  have hterm : ∀ (q : Fin n) (i : Fin l),
      rH α i (h_next q i) +
          (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h_next q i‖ ^ 2 +
          ((2 * γ_h - 1) / (2 * μ_h i)) * ‖h_next q i - h q i‖ ^ 2 ≤
        rH α i (h q i) +
          (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2 := by
    intro q i
    simpa only [h_next, updateHiddenBlock_apply, rH_def] using
      scaled_l1_prox_descent (hα i) (hμ_h i) hγ_h (h q i) (hiddenOutput l d act θ (colVec X q) i)
  have hsum : (∑ q : Fin n, ∑ i : Fin l, (rH α i (h_next q i) +
        (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h_next q i‖ ^ 2 +
        ((2 * γ_h - 1) / (2 * μ_h i)) * ‖h_next q i - h q i‖ ^ 2)) ≤
      ∑ q : Fin n, ∑ i : Fin l, (rH α i (h q i) +
        (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2) :=
    Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun i _ ↦ hterm q i
  simp only [Finset.sum_add_distrib] at hsum
  simp only [totalObjectiveReal_def, smoothCoupling_def]
  linarith

/-- Descent inequality for the weight-matrix slack block `updateWeightBlock`,
giving the sharp strong-convexity weight `(2 * γ_v - 1) / (2 * μ_v j) ≥ 1 / (2 * μ_v j) > 0`
for all `1 ≤ γ_v` (and all `0 < γ_v`). -/
theorem weightBlock_descent {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    (hβ : ∀ j, 0 ≤ β j) (hμ_v : ∀ j, 0 < μ_v j) {γ_v : ℝ} (hγ_v : 0 < γ_v)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    let V_next := updateWeightBlock l d β μ_v γ_v V θ
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V_next θ +
      (∑ j : Fin (l + 1), ((2 * γ_v - 1) / (2 * μ_v j)) * ‖V_next j - V j‖ ^ 2) ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  intro V_next
  have hterm : ∀ j : Fin (l + 1),
      rV β j (slackMatrix V_next j) +
          (1 / (2 * μ_v j)) * ‖V_next j - (θ j).fst‖ ^ 2 +
          ((2 * γ_v - 1) / (2 * μ_v j)) * ‖V_next j - V j‖ ^ 2 ≤
        rV β j (slackMatrix V j) + (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2 := by
    intro j
    have hsc := scaled_nuclear_prox_descent (hβ j) (hμ_v j) hγ_v (V j) (θ j).fst
    have hV_eq : (Matrix.of fun r c ↦ (V j) r c) = slackMatrix V j := (slackMatrix_def V j).symm
    have hW_eq : (Matrix.of fun r c ↦ ((θ j).fst) r c) = paramWeight θ j := by
      ext r c; simp
    have hP_eq : matrixToLayerWeightSpace
        (Matrix.singularValueThreshold ((μ_v j / γ_v) * β j)
          (slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j))) =
        V_next j := by
      ext r c; simp [V_next, updateWeightBlock_def]
    have hPmat_eq : Matrix.singularValueThreshold ((μ_v j / γ_v) * β j)
        (slackMatrix V j - (1 / γ_v) • (slackMatrix V j - paramWeight θ j)) =
        slackMatrix V_next j := by
      simp [V_next]
    dsimp only at hsc
    rw [hV_eq, hW_eq, hP_eq, hPmat_eq] at hsc
    simpa only [rV_def] using hsc
  have hsum : (∑ j : Fin (l + 1), (rV β j (slackMatrix V_next j) +
        (1 / (2 * μ_v j)) * ‖V_next j - (θ j).fst‖ ^ 2 +
        ((2 * γ_v - 1) / (2 * μ_v j)) * ‖V_next j - V j‖ ^ 2)) ≤
      ∑ j : Fin (l + 1),
        (rV β j (slackMatrix V j) + (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ hterm j
  simp only [Finset.sum_add_distrib] at hsum
  simp only [totalObjectiveReal_def, smoothCoupling_def]
  linarith

/-- Descent inequality for the extrapolated parameter block `updateThetaExtrapolated`
(Appendix B, `\label{eq54-ap}`–`\label{second_part_of_edition}`). -/
theorem thetaBlock_descent {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ}
    {M γ L_θ ω : ℝ} (hM : 0 ≤ M) (hγ : 1 < γ) (hL : 0 < L_θ) (hω : 0 ≤ ω)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d)
    {θ_curr θ_prev : FCNNParams l d} (hcurr : paramsLinfNorm θ_curr ≤ M) :
    let θ_hat := extrapolateTheta ω θ_curr θ_prev
    let μ_θ := 1 / (γ * L_θ)
    let θ_next := updateThetaExtrapolated M μ_θ l d act Ω X hdim lam μ_h μ_v h V θ_hat
    IsLSmoothOn L_θ (convexHull ℝ {θ_curr, θ_next, θ_hat})
      (fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ) →
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ_next +
      ((γ - 1) * L_θ / 4) * ‖θ_next - θ_curr‖ ^ 2 ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ_curr +
        (((γ + 1) ^ 2 * L_θ / (γ - 1)) * ω ^ 2) * ‖θ_curr - θ_prev‖ ^ 2 := by
  intro θ_hat μ_θ θ_next hsmooth
  let g : FCNNParams l d → ℝ := fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ
  have hμ_θ : 0 < μ_θ := by positivity
  let C : Set (FCNNParams l d) := convexHull ℝ {θ_curr, θ_next, θ_hat}
  have hcurr_mem : θ_curr ∈ C := subset_convexHull ℝ _ (by simp)
  have hnext_mem : θ_next ∈ C := subset_convexHull ℝ _ (by simp)
  have hhat_mem : θ_hat ∈ C := subset_convexHull ℝ _ (by simp)
  have hdesc := descent_lemma_on (convex_convexHull ℝ _) hsmooth hcurr_mem hnext_mem
  have hprox := thetaProxMajorizer_updateThetaExtrapolated_le (act := act) hμ_θ hM Ω X hdim lam
    μ_h μ_v h V θ_hat hcurr
  change g θ_next ≤ g θ_curr + ⟪gradient g θ_curr, θ_next - θ_curr⟫_ℝ +
    (L_θ / 2) * ‖θ_next - θ_curr‖ ^ 2 at hdesc
  change ⟪gradient g θ_hat, θ_next - θ_hat⟫_ℝ + (1 / (2 * μ_θ)) * ‖θ_next - θ_hat‖ ^ 2 ≤
    ⟪gradient g θ_hat, θ_curr - θ_hat⟫_ℝ + (1 / (2 * μ_θ)) * ‖θ_curr - θ_hat‖ ^ 2 at hprox
  have hinner_diff : ⟪gradient g θ_hat, θ_next - θ_hat⟫_ℝ - ⟪gradient g θ_hat, θ_curr - θ_hat⟫_ℝ =
      ⟪gradient g θ_hat, θ_next - θ_curr⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have h3pt := norm_sub_sq_sub_norm_sub_sq θ_next θ_curr θ_hat
  have hinner_rev : ⟪θ_next - θ_curr, θ_curr - θ_hat⟫_ℝ = -⟪θ_hat - θ_curr, θ_next - θ_curr⟫_ℝ := by
    rw [real_inner_comm, show θ_curr - θ_hat = -(θ_hat - θ_curr) from (neg_sub _ _).symm,
      inner_neg_left]
  have hμ_two : 1 / (2 * μ_θ) = (γ * L_θ) / 2 := by dsimp [μ_θ]; field_simp
  rw [hμ_two] at hprox
  have hprox_alg : ((γ * L_θ) / 2) * (‖θ_next - θ_hat‖ ^ 2 - ‖θ_curr - θ_hat‖ ^ 2) =
      -(γ * L_θ) * ⟪θ_hat - θ_curr, θ_next - θ_curr⟫_ℝ +
        ((γ * L_θ) / 2) * ‖θ_next - θ_curr‖ ^ 2 := by
    rw [h3pt, hinner_rev]
    ring
  have hprox' : ⟪gradient g θ_hat, θ_next - θ_curr⟫_ℝ + ((γ * L_θ) / 2) * ‖θ_next - θ_curr‖ ^ 2 ≤
      (γ * L_θ) * ⟪θ_hat - θ_curr, θ_next - θ_curr⟫_ℝ := by
    linarith
  have hgrad_diff : ⟪gradient g θ_curr, θ_next - θ_curr⟫_ℝ - ⟪gradient g θ_hat, θ_next - θ_curr⟫_ℝ =
      ⟪gradient g θ_curr - gradient g θ_hat, θ_next - θ_curr⟫_ℝ := (inner_sub_left _ _ _).symm
  have hcs1 : ⟪gradient g θ_curr - gradient g θ_hat, θ_next - θ_curr⟫_ℝ ≤
      (L_θ * ‖θ_curr - θ_hat‖) * ‖θ_next - θ_curr‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right
        (hsmooth.lipschitz hcurr_mem hhat_mem) (norm_nonneg _))
  have hcs2 : ⟪θ_hat - θ_curr, θ_next - θ_curr⟫_ℝ ≤ ‖θ_curr - θ_hat‖ * ‖θ_next - θ_curr‖ := by
    rw [norm_sub_rev θ_curr θ_hat]
    exact real_inner_le_norm _ _
  have hγL_nn : 0 ≤ γ * L_θ := mul_nonneg (by linarith) hL.le
  have hcs2_mul : (γ * L_θ) * ⟪θ_hat - θ_curr, θ_next - θ_curr⟫_ℝ ≤
      (γ * L_θ) * (‖θ_curr - θ_hat‖ * ‖θ_next - θ_curr‖) :=
    mul_le_mul_of_nonneg_left hcs2 hγL_nn
  have hext_norm : ‖θ_curr - θ_hat‖ = ω * ‖θ_curr - θ_prev‖ :=
    norm_sub_extrapolateTheta_of_nonneg hω θ_curr θ_prev
  have hcomb : g θ_next - g θ_curr + ((γ - 1) * L_θ / 2) * ‖θ_next - θ_curr‖ ^ 2 ≤
      ((γ + 1) * L_θ * ω * ‖θ_curr - θ_prev‖) * ‖θ_next - θ_curr‖ := by
    have hlin : (L_θ * ‖θ_curr - θ_hat‖) * ‖θ_next - θ_curr‖ +
        (γ * L_θ) * (‖θ_curr - θ_hat‖ * ‖θ_next - θ_curr‖) =
        ((γ + 1) * L_θ * ω * ‖θ_curr - θ_prev‖) * ‖θ_next - θ_curr‖ := by
      rw [hext_norm]
      ring
    have hdiff_l : ((γ * L_θ) / 2) * ‖θ_next - θ_curr‖ ^ 2 - (L_θ / 2) * ‖θ_next - θ_curr‖ ^ 2 =
        ((γ - 1) * L_θ / 2) * ‖θ_next - θ_curr‖ ^ 2 := by
      ring
    linarith
  have hyoung := young_ineq (a := (γ + 1) * L_θ * ω * ‖θ_curr - θ_prev‖) (b := ‖θ_next - θ_curr‖)
    (ε := (γ - 1) * L_θ / 2) (by linarith [mul_pos (sub_pos.mpr hγ) hL])
  have hyoung_alg : ((γ + 1) * L_θ * ω * ‖θ_curr - θ_prev‖) ^ 2 / (2 * ((γ - 1) * L_θ / 2)) =
      (((γ + 1) ^ 2 * L_θ / (γ - 1)) * ω ^ 2) * ‖θ_curr - θ_prev‖ ^ 2 := by
    field_simp [(by linarith : γ - 1 ≠ 0), hL.ne']
  have hyoung_sub : ((γ - 1) * L_θ / 2) * ‖θ_next - θ_curr‖ ^ 2 -
      ((γ - 1) * L_θ / 2) * ‖θ_next - θ_curr‖ ^ 2 / 2 =
      ((γ - 1) * L_θ / 4) * ‖θ_next - θ_curr‖ ^ 2 := by
    ring
  rw [hyoung_alg] at hyoung
  simp only [totalObjectiveReal_def]
  linarith

/-- One-epoch Lyapunov descent inequality for any `DNNNSRRun`. -/
theorem oneStep_lyapunov_descent {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (k : ℕ) :
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ (k + 1)).fst (ξ (k + 1)).snd.fst (ξ (k + 1)).snd.snd +
      (∑ q : Fin n, ∑ i : Fin l,
        ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
      (∑ j : Fin (l + 1),
        ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
      ((R.γ - 1) * R.L_θ (k + 1) / 4) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd +
      (R.δ (k + 1) * (R.γ - 1) * R.L_θ k / 4) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by
  have hh := hiddenBlock_descent (act := act) (Ω := Ω) (X := X) (hdim := hdim) (lam := lam)
    (β := β) (μ_v := μ_v) hα hμ_h (lt_of_lt_of_le zero_lt_one R.hγ_h_ge_one)
    (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd
  rw [← R.hHidden k] at hh
  have hv := weightBlock_descent (act := act) (Ω := Ω) (X := X) (hdim := hdim) (lam := lam)
    (α := α) (μ_h := μ_h) hβ hμ_v (lt_of_lt_of_le zero_lt_one R.hγ_v_ge_one)
    (ξ (k + 1)).fst (ξ k).snd.fst (ξ k).snd.snd
  rw [← R.hWeight k] at hv
  have hθ := thetaBlock_descent (α := α) (β := β) (ω := R.ω (k + 1)) (θ_prev := thetaPrev ξ k)
    hM R.hγ_gt_one (R.hL_pos (k + 1)) (R.hω_nonneg (k + 1))
    (ξ (k + 1)).fst (ξ (k + 1)).snd.fst (R.paramsLinfNorm_le hM k)
    (by have h := R.hSmooth_step k; rw [R.hTheta k] at h; exact h)
  rw [← R.hTheta k] at hθ
  have hω_sq : R.ω (k + 1) ^ 2 ≤
      (((R.γ - 1) / (2 * (R.γ + 1))) ^ 2) * (R.δ (k + 1) * (R.L_θ k / R.L_θ (k + 1))) := by
    have h1 := pow_le_pow_left₀ (R.hω_nonneg (k + 1)) (R.hω_bound (k + 1) (Nat.succ_pos k)) 2
    rw [Nat.add_sub_cancel, mul_pow, Real.sq_sqrt (mul_nonneg (R.hδ_nonneg (k + 1))
      (div_nonneg (R.hL_pos k).le (R.hL_pos (k + 1)).le))] at h1
    exact h1
  have hcoeff_pos : 0 ≤ (R.γ + 1) ^ 2 * R.L_θ (k + 1) / (R.γ - 1) := by
    have hγ := R.hγ_gt_one
    have hL := R.hL_pos (k + 1)
    positivity
  have hcoeff_le : ((R.γ + 1) ^ 2 * R.L_θ (k + 1) / (R.γ - 1)) * R.ω (k + 1) ^ 2 ≤
      R.δ (k + 1) * (R.γ - 1) * R.L_θ k / 4 := by
    calc ((R.γ + 1) ^ 2 * R.L_θ (k + 1) / (R.γ - 1)) * R.ω (k + 1) ^ 2
        ≤ ((R.γ + 1) ^ 2 * R.L_θ (k + 1) / (R.γ - 1)) *
            ((((R.γ - 1) / (2 * (R.γ + 1))) ^ 2) * (R.δ (k + 1) * (R.L_θ k / R.L_θ (k + 1)))) :=
          mul_le_mul_of_nonneg_left hω_sq hcoeff_pos
      _ = R.δ (k + 1) * (R.γ - 1) * R.L_θ k / 4 := by
          field_simp [(by linarith [R.hγ_gt_one] : R.γ - 1 ≠ 0),
            (by linarith [R.hγ_gt_one] : R.γ + 1 ≠ 0), (R.hL_pos (k + 1)).ne']
          ring
  have hprev_le := mul_le_mul_of_nonneg_right hcoeff_le
    (sq_nonneg ‖(ξ k).snd.snd - thetaPrev ξ k‖)
  linarith

private lemma finite_horizon_lyapunov_invariant {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (K : ℕ) :
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ K).fst (ξ K).snd.fst (ξ K).snd.snd +
      (R.δ (K + 1) * (R.γ - 1) * R.L_θ K / 4) * ‖(ξ K).snd.snd - thetaPrev ξ K‖ ^ 2 +
      ∑ k ∈ Finset.range K,
        ((∑ q : Fin n, ∑ i : Fin l,
            ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
          (∑ j : Fin (l + 1),
            ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
          ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
            ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ 0).fst (ξ 0).snd.fst (ξ 0).snd.snd := by
  induction K with
  | zero => simp [thetaPrev_zero]
  | succ K ih =>
    have hstep := oneStep_lyapunov_descent R hM hα hβ hμ_h hμ_v K
    have hsplit : ((R.γ - 1) * R.L_θ (K + 1) / 4) * ‖(ξ (K + 1)).snd.snd - (ξ K).snd.snd‖ ^ 2 =
        (R.δ (K + 2) * (R.γ - 1) * R.L_θ (K + 1) / 4) *
          ‖(ξ (K + 1)).snd.snd - thetaPrev ξ (K + 1)‖ ^ 2 +
        ((1 - R.δ (K + 2)) * (R.γ - 1) * R.L_θ (K + 1) / 4) *
          ‖(ξ (K + 1)).snd.snd - (ξ K).snd.snd‖ ^ 2 := by
      rw [thetaPrev_succ]
      ring
    rw [Finset.sum_range_succ]
    linarith

/-- Finite-horizon telescoping energy inequality, bounding `Q(ξ_K)` plus the
accumulated weighted step differences up to horizon `K` by the initial objective `Q(ξ_0)`. -/
theorem finite_horizon_telescoping {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (K : ℕ) :
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ K).fst (ξ K).snd.fst (ξ K).snd.snd +
      ∑ k ∈ Finset.range K,
        ((∑ q : Fin n, ∑ i : Fin l,
            ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
          (∑ j : Fin (l + 1),
            ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
          ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
            ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ 0).fst (ξ 0).snd.fst (ξ 0).snd.snd := by
  have hinv := finite_horizon_lyapunov_invariant R hM hα hβ hμ_h hμ_v K
  have htail_nn : 0 ≤ (R.δ (K + 1) * (R.γ - 1) * R.L_θ K / 4) *
      ‖(ξ K).snd.snd - thetaPrev ξ K‖ ^ 2 := by
    have hδ := R.hδ_nonneg (K + 1)
    have hγ : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
    have hL := R.hL_pos K
    positivity
  linarith

/-- Nonincreasing objective bound relative to initialization:
`Q(ξ_K) ≤ Q(ξ_0)` for every epoch `K`. -/
theorem totalObjectiveReal_le_init {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (K : ℕ) :
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ K).fst (ξ K).snd.fst (ξ K).snd.snd ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ 0).fst (ξ 0).snd.fst (ξ 0).snd.snd := by
  have htel := finite_horizon_telescoping R hM hα hβ hμ_h hμ_v K
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
      ((∑ q : Fin n, ∑ i : Fin l,
          ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
        (∑ j : Fin (l + 1),
          ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
        ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
          ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ add_nonneg (add_nonneg ?_ ?_) ?_
    · refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
      have hgh : 0 < 2 * R.γ_h - 1 := by linarith [R.hγ_h_ge_one]
      have hμ := hμ_h i
      positivity
    · refine Finset.sum_nonneg fun j _ ↦ ?_
      have hgv : 0 < 2 * R.γ_v - 1 := by linarith [R.hγ_v_ge_one]
      have hμ := hμ_v j
      positivity
    · have hδ : 0 < 1 - R.δ (k + 2) := sub_pos.mpr (R.hδ_lt_one (k + 2))
      have hγ : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
      have hL := R.hL_pos (k + 1)
      positivity
  linarith

/-- **Proposition 2 (`arXiv:2403.10232v1`, Section IV-A & Appendix B `\label{eq64}`)**:
infinite-series summability of weighted squared step differences with the Appendix B `/ 4` factor
on the $\theta$-block. -/
theorem proposition_2_summable_weighted {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) :
    Summable (fun k ↦ ∑ q : Fin n, ∑ i : Fin l,
        ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) ∧
      Summable (fun k ↦ ∑ j : Fin (l + 1),
        ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) ∧
      Summable (fun k ↦
        ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
          ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) := by
  let S_h : ℕ → ℝ := fun k ↦ ∑ q : Fin n, ∑ i : Fin l,
    ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2
  let S_v : ℕ → ℝ := fun k ↦ ∑ j : Fin (l + 1),
    ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2
  let S_θ : ℕ → ℝ := fun k ↦
    ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
      ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2
  have hS_h_nn : ∀ k, 0 ≤ S_h k := fun k ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ by
      have hgh : 0 < 2 * R.γ_h - 1 := by linarith [R.hγ_h_ge_one]
      have hμ := hμ_h i
      positivity
  have hS_v_nn : ∀ k, 0 ≤ S_v k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by
    have hgv : 0 < 2 * R.γ_v - 1 := by linarith [R.hγ_v_ge_one]
    have hμ := hμ_v j
    positivity
  have hS_θ_nn : ∀ k, 0 ≤ S_θ k := fun k ↦ by
    have hδ : 0 < 1 - R.δ (k + 2) := sub_pos.mpr (R.hδ_lt_one (k + 2))
    have hγ : 0 < R.γ - 1 := sub_pos.mpr R.hγ_gt_one
    have hL := R.hL_pos (k + 1)
    positivity
  have hsum_tot : Summable (fun k ↦ S_h k + S_v k + S_θ k) := by
    refine summable_of_sum_range_le
      (c := totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ 0).fst (ξ 0).snd.fst (ξ 0).snd.snd)
      (fun k ↦ add_nonneg (add_nonneg (hS_h_nn k) (hS_v_nn k)) (hS_θ_nn k)) fun K ↦ ?_
    have htel := finite_horizon_telescoping R hM hα hβ hμ_h hμ_v K
    have hQ_nn := totalObjectiveReal_nonneg l d act Ω X hdim hlam hα hβ
      (fun i ↦ (hμ_h i).le) (fun j ↦ (hμ_v j).le)
      (ξ K).fst (ξ K).snd.fst (ξ K).snd.snd
    linarith
  refine ⟨Summable.of_nonneg_of_le hS_h_nn (fun k ↦ by
        change S_h k ≤ S_h k + S_v k + S_θ k; linarith [hS_v_nn k, hS_θ_nn k]) hsum_tot,
    Summable.of_nonneg_of_le hS_v_nn (fun k ↦ by
        change S_v k ≤ S_h k + S_v k + S_θ k; linarith [hS_h_nn k, hS_θ_nn k]) hsum_tot,
    Summable.of_nonneg_of_le hS_θ_nn (fun k ↦ by
        change S_θ k ≤ S_h k + S_v k + S_θ k; linarith [hS_h_nn k, hS_v_nn k]) hsum_tot⟩

/-- **Proposition 2 (`arXiv:2403.10232v1`, `\label{summable_property}` line 770)**:
the weighted summability corollary with the `/ 2` factor on the $\theta$-block stated in
Proposition 2 (`ν_{θ,k} = (1 - δ_{k+1})(γ - 1) L_{θ,k} / 2`), obtained by doubling the
Appendix B `/ 4` summability bound. -/
theorem proposition_2_summable_weighted_half {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) :
    Summable (fun k ↦ ∑ q : Fin n, ∑ i : Fin l,
        ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) ∧
      Summable (fun k ↦ ∑ j : Fin (l + 1),
        ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) ∧
      Summable (fun k ↦
        ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 2) *
          ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) := by
  obtain ⟨hh, hv, hθ⟩ := proposition_2_summable_weighted R hM hlam hα hβ hμ_h hμ_v
  refine ⟨hh, hv, (hθ.mul_left 2).congr fun k ↦ by ring⟩

private lemma norm_sq_dnnnsrState {l n : ℕ} {d : Fin (l + 2) → ℕ} (ξ : DNNNSRState l n d) :
    ‖ξ‖ ^ 2 = (∑ q : Fin n, ∑ i : Fin l, ‖ξ.fst q i‖ ^ 2) +
      (∑ j : Fin (l + 1), ‖ξ.snd.fst j‖ ^ 2) + ‖ξ.snd.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  have hfst : (∑ q : Fin n, ‖ξ.fst q‖ ^ 2) = ∑ q : Fin n, ∑ i : Fin l, ‖ξ.fst q i‖ ^ 2 :=
    Finset.sum_congr rfl fun q _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
  rw [hfst]
  ring

/-- Under uniform positive lower bounds on `L_θ (k + 1)` and strict upper bounds
`δ (k + 2) ≤ δ_max < 1`, the full squared step differences `‖ξ (k + 1) - ξ k‖ ^ 2` are summable. -/
theorem proposition_2_summable_sq_of_bounds {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    {L_min δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ (k + 1))
    (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max) :
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖ ^ 2) := by
  obtain ⟨hh, hv, hθ⟩ := proposition_2_summable_weighted R hM hlam hα hβ hμ_h hμ_v
  let μ_h_max : ℝ := 1 + ∑ i : Fin l, μ_h i
  let μ_v_max : ℝ := 1 + ∑ j : Fin (l + 1), μ_v j
  have hμh_pos : 0 < μ_h_max :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hμ_h i).le)
  have hμv_pos : 0 < μ_v_max :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (hμ_v j).le)
  let c_h : ℝ := 1 / (2 * μ_h_max)
  let c_v : ℝ := 1 / (2 * μ_v_max)
  let c_θ : ℝ := (1 - δ_max) * (R.γ - 1) * L_min / 4
  have hch : 0 < c_h := by positivity
  have hcv : 0 < c_v := by positivity
  have hcθ : 0 < c_θ := by
    have hγ := R.hγ_gt_one
    have hδ : 0 < 1 - δ_max := by linarith
    positivity
  let c : ℝ := min c_h (min c_v c_θ)
  have hc_pos : 0 < c := lt_min hch (lt_min hcv hcθ)
  have hbound : ∀ k, c * ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
      (∑ q : Fin n, ∑ i : Fin l,
        ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
      (∑ j : Fin (l + 1),
        ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
      ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
        ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 := by
    intro k
    rw [norm_sq_dnnnsrState (ξ (k + 1) - ξ k)]
    have hc1 : c * (∑ q : Fin n, ∑ i : Fin l, ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) ≤
        ∑ q : Fin n, ∑ i : Fin l,
          ((2 * R.γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hμ := hμ_h i
      have hμ_le : μ_h i ≤ μ_h_max :=
        (Finset.single_le_sum (fun i' _ ↦ (hμ_h i').le) (Finset.mem_univ i)).trans (by linarith)
      have hinv : 1 / (2 * μ_h_max) ≤ 1 / (2 * μ_h i) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hgam : 1 / (2 * μ_h i) ≤ (2 * R.γ_h - 1) / (2 * μ_h i) :=
        div_le_div_of_nonneg_right (by linarith [R.hγ_h_ge_one]) (by positivity)
      exact (min_le_left _ _).trans (hinv.trans hgam)
    have hc2 : c * (∑ j : Fin (l + 1), ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) ≤
        ∑ j : Fin (l + 1),
          ((2 * R.γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hμ := hμ_v j
      have hμ_le : μ_v j ≤ μ_v_max :=
        (Finset.single_le_sum (fun j' _ ↦ (hμ_v j').le) (Finset.mem_univ j)).trans (by linarith)
      have hinv : 1 / (2 * μ_v_max) ≤ 1 / (2 * μ_v j) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hgam : 1 / (2 * μ_v j) ≤ (2 * R.γ_v - 1) / (2 * μ_v j) :=
        div_le_div_of_nonneg_right (by linarith [R.hγ_v_ge_one]) (by positivity)
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hinv.trans hgam)
    have hc3 : c * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 ≤
        ((1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4) *
          ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hδ_le : 1 - δ_max ≤ 1 - R.δ (k + 2) := by linarith [hδ_ub k]
      have hγ_nn : 0 ≤ R.γ - 1 := sub_nonneg.mpr R.hγ_gt_one.le
      have hδ_nn : 0 ≤ 1 - R.δ (k + 2) := sub_nonneg.mpr (R.hδ_lt_one (k + 2)).le
      have h1 : (1 - δ_max) * (R.γ - 1) * L_min ≤
          (1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hδ_le hγ_nn) (hL_lb k) hL_min.le
          (mul_nonneg hδ_nn hγ_nn)
      have hcθ_le : c_θ ≤ (1 - R.δ (k + 2)) * (R.γ - 1) * R.L_θ (k + 1) / 4 := by
        dsimp [c_θ]; linarith
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans hcθ_le
    change c * ((∑ q : Fin n, ∑ i : Fin l, ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2) +
      (∑ j : Fin (l + 1), ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2) +
      ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2) ≤ _
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add hc1 hc2) hc3
  have hsum_c : Summable (fun k ↦ c * ‖ξ (k + 1) - ξ k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _)) hbound
      ((hh.add hv).add hθ)
  simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_c.mul_left c⁻¹

/-- Step differences `‖ξ (k + 1) - ξ k‖` and all blockwise differences converge to `0`. -/
theorem tendsto_step_diff_zero_of_bounds {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    {L_min δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ (k + 1))
    (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max) :
    Tendsto (fun k ↦ ‖ξ (k + 1) - ξ k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(ξ (k + 1)).fst - (ξ k).fst‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(ξ (k + 1)).snd.fst - (ξ k).snd.fst‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖) atTop (𝓝 0) := by
  have hsum := proposition_2_summable_sq_of_bounds R hM hlam hα hβ hμ_h hμ_v
    hL_min hL_lb hδ_max hδ_ub
  have hsq0 : Tendsto (fun k ↦ ‖ξ (k + 1) - ξ k‖ ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hfull : Tendsto (fun k ↦ ‖ξ (k + 1) - ξ k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hfst : Tendsto (fun k ↦ ‖(ξ (k + 1)).fst - (ξ k).fst‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have h1 : ‖(ξ (k + 1) - ξ k).fst‖ ^ 2 ≤ ‖ξ (k + 1) - ξ k‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 (x := ξ (k + 1) - ξ k)]
        linarith [sq_nonneg ‖(ξ (k + 1) - ξ k).snd‖]
      have h1' : ‖(ξ (k + 1)).fst - (ξ k).fst‖ ^ 2 ≤ ‖ξ (k + 1) - ξ k‖ ^ 2 := h1
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (norm_nonneg _)))) hfull
  have hsnd_fst : Tendsto (fun k ↦ ‖(ξ (k + 1)).snd.fst - (ξ k).snd.fst‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have h1 : ‖(ξ (k + 1) - ξ k).snd.fst‖ ^ 2 ≤ ‖ξ (k + 1) - ξ k‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 (x := ξ (k + 1) - ξ k),
          WithLp.prod_norm_sq_eq_of_L2 (x := (ξ (k + 1) - ξ k).snd)]
        linarith [sq_nonneg ‖(ξ (k + 1) - ξ k).fst‖, sq_nonneg ‖(ξ (k + 1) - ξ k).snd.snd‖]
      have h1' : ‖(ξ (k + 1)).snd.fst - (ξ k).snd.fst‖ ^ 2 ≤ ‖ξ (k + 1) - ξ k‖ ^ 2 := h1
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (norm_nonneg _)))) hfull
  have hsnd_snd : Tendsto (fun k ↦ ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have h1 : ‖(ξ (k + 1) - ξ k).snd.snd‖ ^ 2 ≤ ‖ξ (k + 1) - ξ k‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2 (x := ξ (k + 1) - ξ k),
          WithLp.prod_norm_sq_eq_of_L2 (x := (ξ (k + 1) - ξ k).snd)]
        linarith [sq_nonneg ‖(ξ (k + 1) - ξ k).fst‖, sq_nonneg ‖(ξ (k + 1) - ξ k).snd.fst‖]
      have h1' : ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 ≤ ‖ξ (k + 1) - ξ k‖ ^ 2 := h1
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (norm_nonneg _)))) hfull
  exact ⟨hfull, hfst, hsnd_fst, hsnd_snd⟩

end BlockDescentAndProp2

/-! ### 2. Trajectory Existence (`exists_dnnnsrRun`) and Proposition 3 (Boundedness) -/

section TrajectoryExistenceAndProp3

/-- Existence of a constant-`L_θ` `DNNNSRRun` starting at any feasible `ξ₀` with
`paramsLinfNorm ξ₀.snd.snd ≤ M`, for any `γ > 1`, `γ_h ≥ 1`, `γ_v ≥ 1`, and constant
extrapolation factor `δ₀ ∈ [0, 1)`. -/
theorem exists_dnnnsrRun {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M γ γ_h γ_v δ₀ : ℝ}
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hM : 0 ≤ M) (hγ : 1 < γ) (hγ_h : 1 ≤ γ_h) (hγ_v : 1 ≤ γ_v)
    (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt_one : δ₀ < 1)
    (hact : ∀ j, ContDiff ℝ 2 (act j))
    (ξ₀ : DNNNSRState l n d) (hInit : paramsLinfNorm ξ₀.snd.snd ≤ M) :
    ∃ ξ : ℕ → DNNNSRState l n d,
      ξ 0 = ξ₀ ∧
      ∃ R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ,
        R.γ = γ ∧ R.γ_h = γ_h ∧ R.γ_v = γ_v ∧
        (∀ k, R.δ k = δ₀) ∧ ∃ L_θ > 0, ∀ k, R.L_θ k = L_θ := by
  let ω₀ : ℝ := ((γ - 1) / (2 * (γ + 1))) * Real.sqrt δ₀
  have hω₀_nonneg : 0 ≤ ω₀ :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.sqrt_nonneg _)
  let c₀ : ℝ := totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
    ξ₀.fst ξ₀.snd.fst ξ₀.snd.snd
  let S : Set (DNNNSRState l n d) :=
    sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M (c₀ : EReal)
  have hS_comp : IsCompact S := isCompact_sublevel_totalObjectiveEReal hlam hα hβ hμ_h hμ_v
    (fun j ↦ (hact j).continuous) c₀
  let projHV : DNNNSRState l n d → HiddenSlackSpace l n d × WeightSlackSpace l d :=
    fun ξ ↦ (ξ.fst, ξ.snd.fst)
  have hproj_cont : Continuous projHV := by
    have h1 : Continuous (fun ξ : DNNNSRState l n d ↦ ξ.fst) :=
      (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
        (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).fst
    have h2 : Continuous (fun ξ : DNNNSRState l n d ↦ ξ.snd.fst) :=
      ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
        (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
          (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).fst
    exact h1.prodMk h2
  let K : Set (HiddenSlackSpace l n d × WeightSlackSpace l d) := projHV '' S
  have hK_comp : IsCompact K := hS_comp.image hproj_cont
  obtain ⟨L_θ, hL_pos, hunif⟩ := exists_uniform_theta_isLSmoothOn Ω X hdim lam μ_h μ_v
    hK_comp ((1 + 2 * ω₀) * M) hact
  let step : FCNNParams l d × DNNNSRState l n d → FCNNParams l d × DNNNSRState l n d :=
    fun ⟨θ_prev, ξ_curr⟩ ↦
      let h_next := updateHiddenBlock l d act X α μ_h γ_h ξ_curr.fst ξ_curr.snd.snd
      let V_next := updateWeightBlock l d β μ_v γ_v ξ_curr.snd.fst ξ_curr.snd.snd
      let θ_hat := extrapolateTheta ω₀ ξ_curr.snd.snd θ_prev
      let θ_next := updateThetaExtrapolated M (1 / (γ * L_θ)) l d act Ω X hdim lam μ_h μ_v
        h_next V_next θ_hat
      (ξ_curr.snd.snd, WithLp.toLp 2 (h_next, WithLp.toLp 2 (V_next, θ_next)))
  let pairSeq : ℕ → FCNNParams l d × DNNNSRState l n d :=
    Nat.rec (ξ₀.snd.snd, ξ₀) (fun _ p ↦ step p)
  let ξ : ℕ → DNNNSRState l n d := fun k ↦ (pairSeq k).2
  have hξ0 : ξ 0 = ξ₀ := rfl
  have hpair_fst : ∀ k, (pairSeq k).1 = thetaPrev ξ k := fun k ↦ by
    cases k with
    | zero => rw [thetaPrev_zero]; rfl
    | succ k => rw [thetaPrev_succ]
  have hHidden : ∀ k, (ξ (k + 1)).fst =
      updateHiddenBlock l d act X α μ_h γ_h (ξ k).fst (ξ k).snd.snd := fun k ↦ rfl
  have hWeight : ∀ k, (ξ (k + 1)).snd.fst =
      updateWeightBlock l d β μ_v γ_v (ξ k).snd.fst (ξ k).snd.snd := fun k ↦ rfl
  have hTheta : ∀ k, (ξ (k + 1)).snd.snd =
      updateThetaExtrapolated M (1 / (γ * L_θ)) l d act Ω X hdim lam μ_h μ_v
        (ξ (k + 1)).fst (ξ (k + 1)).snd.fst
        (extrapolateTheta ω₀ (ξ k).snd.snd (thetaPrev ξ k)) := fun k ↦ by
    change (step (pairSeq k)).2.snd.snd = _
    rw [← hpair_fst k]
    rfl
  have hbox : ∀ k, paramsLinfNorm (ξ k).snd.snd ≤ M := fun k ↦ by
    cases k with
    | zero => exact hInit
    | succ k =>
      rw [hTheta k]
      exact paramsLinfNorm_updateThetaExtrapolated_le hM _ _ _ _ _ _ _ _ _ _
  have hbox_prev : ∀ k, paramsLinfNorm (thetaPrev ξ k) ≤ M := fun k ↦ by
    cases k with
    | zero => rw [thetaPrev_zero, hξ0]; exact hInit
    | succ k => rw [thetaPrev_succ]; exact hbox k
  have hSmooth_of_energy : ∀ k,
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd ≤ c₀ →
      IsLSmoothOn L_θ
        (convexHull ℝ {(ξ k).snd.snd, (ξ (k + 1)).snd.snd,
          extrapolateTheta ω₀ (ξ k).snd.snd (thetaPrev ξ k)})
        (fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v
          (ξ (k + 1)).fst (ξ (k + 1)).snd.fst θ) := by
    intro k hQk
    have hh_desc := hiddenBlock_descent (act := act) (Ω := Ω) (X := X) (hdim := hdim)
      (lam := lam) (β := β) (μ_v := μ_v) hα hμ_h (lt_of_lt_of_le zero_lt_one hγ_h)
      (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd
    rw [← hHidden k] at hh_desc
    have hv_desc := weightBlock_descent (act := act) (Ω := Ω) (X := X) (hdim := hdim)
      (lam := lam) (α := α) (μ_h := μ_h) hβ hμ_v (lt_of_lt_of_le zero_lt_one hγ_v)
      (ξ (k + 1)).fst (ξ k).snd.fst (ξ k).snd.snd
    rw [← hWeight k] at hv_desc
    have hsum_h : 0 ≤ ∑ q : Fin n, ∑ i : Fin l,
        ((2 * γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ by
        have hgh : 0 < 2 * γ_h - 1 := by linarith
        have hμ := hμ_h i
        positivity
    have hsum_v : 0 ≤ ∑ j : Fin (l + 1),
        ((2 * γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ by
        have hgv : 0 < 2 * γ_v - 1 := by linarith
        have hμ := hμ_v j
        positivity
    have hmid_le : totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        (ξ (k + 1)).fst (ξ (k + 1)).snd.fst (ξ k).snd.snd ≤ c₀ := by linarith
    let ξ_mid : DNNNSRState l n d :=
      WithLp.toLp 2 ((ξ (k + 1)).fst, WithLp.toLp 2 ((ξ (k + 1)).snd.fst, (ξ k).snd.snd))
    have hmid_mem : ξ_mid ∈ S :=
      mem_sublevelSetQ_coe_iff.mpr ⟨hbox k, hmid_le⟩
    have hpair_mem : ((ξ (k + 1)).fst, (ξ (k + 1)).snd.fst) ∈ K :=
      ⟨ξ_mid, hmid_mem, rfl⟩
    exact isLSmoothOn_convexHull_of_paramsLinfBall hM hω₀_nonneg
      (hbox k) (hbox (k + 1)) (hbox_prev k) (hunif _ hpair_mem)
  have hInv : ∀ k,
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
          (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd +
        (δ₀ * (γ - 1) * L_θ / 4) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 ≤ c₀ := by
    intro k
    induction k with
    | zero =>
      simp only [hξ0, thetaPrev_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact le_rfl
    | succ k ih =>
      have htail_k : 0 ≤ (δ₀ * (γ - 1) * L_θ / 4) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by
        have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
        positivity
      have hQk : totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
          (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd ≤ c₀ := by linarith
      have hSm := hSmooth_of_energy k hQk
      have hh_desc := hiddenBlock_descent (act := act) (Ω := Ω) (X := X) (hdim := hdim)
        (lam := lam) (β := β) (μ_v := μ_v) hα hμ_h (lt_of_lt_of_le zero_lt_one hγ_h)
        (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd
      rw [← hHidden k] at hh_desc
      have hv_desc := weightBlock_descent (act := act) (Ω := Ω) (X := X) (hdim := hdim)
        (lam := lam) (α := α) (μ_h := μ_h) hβ hμ_v (lt_of_lt_of_le zero_lt_one hγ_v)
        (ξ (k + 1)).fst (ξ k).snd.fst (ξ k).snd.snd
      rw [← hWeight k] at hv_desc
      have hθ_desc := thetaBlock_descent (α := α) (β := β) (ω := ω₀) (θ_prev := thetaPrev ξ k)
        hM hγ hL_pos hω₀_nonneg (ξ (k + 1)).fst (ξ (k + 1)).snd.fst (hbox k)
        (by have h := hSm; rw [hTheta k] at h; exact h)
      rw [← hTheta k] at hθ_desc
      have hsum_h : 0 ≤ ∑ q : Fin n, ∑ i : Fin l,
          ((2 * γ_h - 1) / (2 * μ_h i)) * ‖(ξ (k + 1)).fst q i - (ξ k).fst q i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ by
          have hgh : 0 < 2 * γ_h - 1 := by linarith
          have hμ := hμ_h i
          positivity
      have hsum_v : 0 ≤ ∑ j : Fin (l + 1),
          ((2 * γ_v - 1) / (2 * μ_v j)) * ‖(ξ (k + 1)).snd.fst j - (ξ k).snd.fst j‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ by
          have hgv : 0 < 2 * γ_v - 1 := by linarith
          have hμ := hμ_v j
          positivity
      have hω_alg : ((γ + 1) ^ 2 * L_θ / (γ - 1)) * ω₀ ^ 2 = δ₀ * (γ - 1) * L_θ / 4 := by
        dsimp [ω₀]
        rw [mul_pow, Real.sq_sqrt hδ₀_nonneg]
        field_simp [(by linarith : γ - 1 ≠ 0), (by linarith : γ + 1 ≠ 0)]
        ring
      have hδ_le : (δ₀ * (γ - 1) * L_θ / 4) * ‖(ξ (k + 1)).snd.snd - thetaPrev ξ (k + 1)‖ ^ 2 ≤
          ((γ - 1) * L_θ / 4) * ‖(ξ (k + 1)).snd.snd - (ξ k).snd.snd‖ ^ 2 := by
        rw [thetaPrev_succ]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
        have hcoef_nonneg : 0 ≤ (γ - 1) * L_θ / 4 := by positivity
        nlinarith [hδ₀_lt_one, hcoef_nonneg]
      rw [hω_alg] at hθ_desc
      linarith
  have hSmooth_step : ∀ k, IsLSmoothOn L_θ
      (convexHull ℝ {(ξ k).snd.snd, (ξ (k + 1)).snd.snd,
        extrapolateTheta ω₀ (ξ k).snd.snd (thetaPrev ξ k)})
      (fun θ ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v
        (ξ (k + 1)).fst (ξ (k + 1)).snd.fst θ) := fun k ↦ by
    refine hSmooth_of_energy k ?_
    have htail_k : 0 ≤ (δ₀ * (γ - 1) * L_θ / 4) * ‖(ξ k).snd.snd - thetaPrev ξ k‖ ^ 2 := by
      have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
      positivity
    linarith [hInv k]
  refine ⟨ξ, hξ0, ⟨γ, γ_h, γ_v, fun _ ↦ L_θ, fun _ ↦ δ₀, fun _ ↦ ω₀, hγ, hγ_h, hγ_v,
    hξ0 ▸ hInit, fun _ ↦ hL_pos, fun _ ↦ hδ₀_nonneg, fun _ ↦ hδ₀_lt_one, fun _ ↦ hω₀_nonneg,
    fun k _ ↦ by rw [div_self hL_pos.ne', mul_one], hHidden, hWeight, hSmooth_step, hTheta⟩,
    rfl, rfl, rfl, fun _ ↦ rfl, L_θ, hL_pos, fun _ ↦ rfl⟩

/-- **Proposition 3 (`arXiv:2403.10232v1`, Appendix C)**: every iterate `ξ k` of a `DNNNSRRun`
lies in the initial sublevel set `sublevelSetQ ... (totalObjectiveEReal ... (ξ 0))`. -/
theorem dnnnsrRun_mem_sublevelSetQ {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (k : ℕ) :
    ξ k ∈ sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M (ξ 0)) := by
  rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v R.hInit, mem_sublevelSetQ_coe_iff]
  exact ⟨R.paramsLinfNorm_le hM k, totalObjectiveReal_le_init R hM hα hβ hμ_h hμ_v k⟩

/-- **Proposition 3 (`arXiv:2403.10232v1`, Section IV-A, line 800)**: if the initial sublevel set
of `Q` is bounded, then every `DNNNSRRun` trajectory `ξ` is bounded. -/
theorem proposition_3_isBounded_of_sublevel {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hbdd : Bornology.IsBounded (sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M
      (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M (ξ 0)))) :
    Bornology.IsBounded (Set.range ξ) :=
  hbdd.subset <| Set.range_subset_iff.mpr (dnnnsrRun_mem_sublevelSetQ R hM hα hβ hμ_h hμ_v)

/-- Unconditional Proposition 3 boundedness of any `DNNNSRRun` under `0 ≤ lam`, `0 ≤ α`, `0 ≤ β`,
`0 < μ_h`, `0 < μ_v`, and `C^1` activations. -/
theorem proposition_3_isBounded_range {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j)
    (hact : ∀ j, ContDiff ℝ 1 (act j)) :
    Bornology.IsBounded (Set.range ξ) := by
  refine proposition_3_isBounded_of_sublevel R hM hα hβ hμ_h hμ_v ?_
  rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v R.hInit]
  exact isBounded_sublevel_totalObjectiveEReal hlam hα hβ hμ_h hμ_v
    (fun j ↦ (hact j).continuous) _

end TrajectoryExistenceAndProp3

end Papers.arxiv_2403_10232

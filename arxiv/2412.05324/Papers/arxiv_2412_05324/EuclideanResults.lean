module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
   general maps and an approximate inverse function result", arXiv:2412.05324,
   https://arxiv.org/abs/2412.05324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
general maps and an approximate inverse function result", arXiv:2412.05324 (v1),
https://arxiv.org/abs/2412.05324v1 (Archiv der Mathematik, 2024,
https://doi.org/10.1007/s00013-024-02035-4). Original paper copyright (c) 2024 Mario Amrein,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2412_05324/README.md.
-/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2412_05324.OdeMotivation

import Papers.arxiv_2412_05324.BanachCore

/-!
# Finite-Dimensional Residual Growth Control and Approximate Inverse Theorems

This module formalizes the finite-dimensional Euclidean theory of residual growth control,
Lipschitz residual-control paths, approximate inverse function theorems, iterated residual-decay
sequences, and global ray paths from Mario Amrein, *Residual growth control for general maps and an
approximate inverse function result* (arXiv:2412.05324v1, Section 1, Section 2, and Section 3), in
standard Lean axioms.

Working on canonical Euclidean spaces `EuclideanSpace ℝ (Fin n)` equipped with the standard $L^2$
norm and square real matrices `Matrix (Fin m) (Fin m) ℝ` equipped with the $L^2$ operator norm
(`Matrix.Norms.L2Operator`) via `Matrix.toEuclideanCLM`, we establish:
1. **Euclidean $L^2$ operator-norm ratio supremum and matrix bridge**: the ratio-supremum identity
   $\|L\| = \sup_{\|w\| \neq 0} \|Lw\| / \|w\|$ for `[NeZero m]` and the operator-norm comparison
   identities $\|M + I\| = \|\mathrm{toEuclideanCLM}(M) + \mathrm{Id}\|$ and
   $\|M - I\| = \|\mathrm{toEuclideanCLM}(M) - \mathrm{Id}\|$.
2. **Local residual bounds, incremental steps, and Lipschitz homotopy paths**: attainment of
   $\kappa = \max_{x \in B_r(x_0)} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$, existence of
   points $u \in B_r(x_0)$ with $\|\mathcal{F}(u)\| \le \kappa \|\mathcal{F}(x_0)\|$, open-ball
   incremental step bounds, and existence of $r$-Lipschitz paths $x : [0, 1] \to \mathbb{R}^n$
   satisfying $\|\mathcal{F}(x(t)) - (1 - t)\mathcal{F}(x_0)\| \le \kappa t \|\mathcal{F}(x_0)\|$
   in both continuous-linear-operator and matrix formulations, together with a non-degenerate
   coupled two-dimensional nonlinear benchmark.
3. **Approximate inverse function theorems**: all three sharp Euclidean formulations for maps
   $\Psi : \mathbb{R}^n \to \mathbb{R}^m$ with $\Psi(0) = 0$ (negated right-hand slope, subtracted
   identity in $\kappa$, and two-sided line derivatives), alongside matrix versions and a
   one-dimensional counterexample to the unadjusted one-sided sign combination.
4. **Iterated residual sequences, zero-finding, and global ray paths**: local step-product bounds,
   globally bounded geometric decay bounds $\kappa^i \|\mathcal{F}(u_0)\|$ (accompanied by a
   counterexample showing necessity of a global bound beyond the initial ball), compactness-based
   zero existence on bounded iterates when $\kappa < 1$, and coherent inductive construction of
   continuous ray paths $x : [0, \infty) \to \mathbb{R}^n$ satisfying
   $\|\mathcal{F}(x(k))\| \le \kappa^k \|\mathcal{F}(x_0)\|$.

## Main declarations

- **Euclidean $L^2$ operator norm and `Matrix.toEuclideanCLM` bridge**:
  - `Papers.arxiv_2412_05324.opNorm_euclidean_eq_sSup_div`,
    `Papers.arxiv_2412_05324.residualDeviationSup_eq_sSup_ratio_euclidean`,
    `Papers.arxiv_2412_05324.norm_toEuclideanCLM_add_id`,
    `Papers.arxiv_2412_05324.norm_toEuclideanCLM_sub_id`,
    `Papers.arxiv_2412_05324.residualDeviationSup_toEuclideanCLM`.
- **Point bounds, incremental step bounds, and Lipschitz homotopy paths**:
  - `Papers.arxiv_2412_05324.isGreatest_norm_add_id_closedBall_euclidean`,
    `Papers.arxiv_2412_05324.exists_mem_closedBall_norm_le_euclidean`,
    `Papers.arxiv_2412_05324.isGreatest_norm_add_one_closedBall_matrix`,
    `Papers.arxiv_2412_05324.exists_mem_closedBall_norm_le_matrix`.
  - `Papers.arxiv_2412_05324.exists_ball_step_norm_le_euclidean`,
    `Papers.arxiv_2412_05324.exists_ball_step_norm_le_matrix`.
  - `Papers.arxiv_2412_05324.exists_continuous_path_norm_sub_le_euclidean`,
    `Papers.arxiv_2412_05324.exists_continuous_path_norm_sub_le_matrix`,
    `Papers.arxiv_2412_05324.exists_continuous_path_residualHomotopy_le_euclidean`,
    `Papers.arxiv_2412_05324.nonneg_and_exists_mem_closedBall_norm_le_euclidean`.
- **Finite-dimensional approximate inverse function theorems**:
  - `Papers.arxiv_2412_05324.isGreatest_norm_sub_id_closedBall_euclidean`,
    `Papers.arxiv_2412_05324.isGreatest_norm_sub_one_closedBall_matrix`,
    `Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_euclidean`,
    `Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_matrix`,
    `Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_euclidean`,
    `Papers.arxiv_2412_05324.exists_approx_inverse_sub_one_matrix`,
    `Papers.arxiv_2412_05324.exists_approx_inverse_hasLineDerivAt_euclidean`,
    `Papers.arxiv_2412_05324.not_exists_approx_inverse_pos_slope_add_id_euclidean`.
- **Iterated residual sequences, zero existence, and global ray paths**:
  - `Papers.arxiv_2412_05324.exists_iterated_seq_prod_le_euclidean`,
    `Papers.arxiv_2412_05324.exists_iterated_seq_pow_le_euclidean`,
    `Papers.arxiv_2412_05324.not_forall_iterated_pow_local_kappa_euclidean`,
    `Papers.arxiv_2412_05324.exists_zero_of_isBounded_seq_pow_le`,
    `Papers.arxiv_2412_05324.exists_zero_of_iterated_seq_isBounded_euclidean`.
  - `Papers.arxiv_2412_05324.exists_ray_path_pow_le_euclidean`,
    `Papers.arxiv_2412_05324.exists_zero_of_ray_path_isBounded_euclidean`.
- **Two-dimensional coupled nonlinear benchmark**:
  - `Papers.arxiv_2412_05324.coupledQuadraticMap`,
  `Papers.arxiv_2412_05324.coupledQuadraticMap_def`,
    `Papers.arxiv_2412_05324.coupledQuadraticMap_zero`,
    `Papers.arxiv_2412_05324.coupledQuadraticMap_one`,
    `Papers.arxiv_2412_05324.coupledQuadraticOp`,
    `Papers.arxiv_2412_05324.coupledQuadraticOp_def`,
    `Papers.arxiv_2412_05324.coupledQuadraticOp_zero`,
    `Papers.arxiv_2412_05324.coupledQuadraticOp_one`,
    `Papers.arxiv_2412_05324.residualDeviationSup_coupledQuadraticOp_closedBall`,
    `Papers.arxiv_2412_05324.exists_path_coupledQuadraticMap_norm_sub_le`.

## Source correspondence

References to arXiv:2412.05324v1:
- Section 1:
  `Papers.arxiv_2412_05324.opNorm_euclidean_eq_sSup_div`,
  `Papers.arxiv_2412_05324.residualDeviationSup_eq_sSup_ratio_euclidean`,
  `Papers.arxiv_2412_05324.norm_toEuclideanCLM_add_id`,
  `Papers.arxiv_2412_05324.residualDeviationSup_toEuclideanCLM`.
- Section 2:
  `Papers.arxiv_2412_05324.isGreatest_norm_add_id_closedBall_euclidean`,
  `Papers.arxiv_2412_05324.exists_mem_closedBall_norm_le_euclidean`,
  `Papers.arxiv_2412_05324.isGreatest_norm_add_one_closedBall_matrix`,
  `Papers.arxiv_2412_05324.exists_mem_closedBall_norm_le_matrix`.
- Section 2 (`\label{cor:02}` and unlabelled zero-finding corollary):
  `Papers.arxiv_2412_05324.exists_iterated_seq_prod_le_euclidean`,
  `Papers.arxiv_2412_05324.exists_iterated_seq_pow_le_euclidean`,
  `Papers.arxiv_2412_05324.not_forall_iterated_pow_local_kappa_euclidean`,
  `Papers.arxiv_2412_05324.exists_zero_of_isBounded_seq_pow_le`,
  `Papers.arxiv_2412_05324.exists_zero_of_iterated_seq_isBounded_euclidean`.
- Section 2:
  `Papers.arxiv_2412_05324.isGreatest_norm_sub_id_closedBall_euclidean`,
  `Papers.arxiv_2412_05324.isGreatest_norm_sub_one_closedBall_matrix`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_euclidean`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_matrix`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_euclidean`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_sub_one_matrix`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_hasLineDerivAt_euclidean`,
  `Papers.arxiv_2412_05324.not_exists_approx_inverse_pos_slope_add_id_euclidean`.
- Section 2 (`\label{theo:03}`, unlabelled endpoint and ray-path
  corollaries) and Section 3 (residual homotopy bound):
  `Papers.arxiv_2412_05324.exists_ball_step_norm_le_euclidean`,
  `Papers.arxiv_2412_05324.exists_ball_step_norm_le_matrix`,
  `Papers.arxiv_2412_05324.exists_continuous_path_norm_sub_le_euclidean`,
  `Papers.arxiv_2412_05324.exists_continuous_path_norm_sub_le_matrix`,
  `Papers.arxiv_2412_05324.exists_continuous_path_residualHomotopy_le_euclidean`,
  `Papers.arxiv_2412_05324.nonneg_and_exists_mem_closedBall_norm_le_euclidean`,
  `Papers.arxiv_2412_05324.exists_ray_path_pow_le_euclidean`,
  `Papers.arxiv_2412_05324.exists_zero_of_ray_path_isBounded_euclidean`,
  `Papers.arxiv_2412_05324.exists_path_coupledQuadraticMap_norm_sub_le`.

## Formalization Notes

- In Section 2 (`\label{cor:02}`, arXiv:2412.05324v1), the constant
  $\kappa = \max_{x \in B_r(x_0)} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$ from
  `\label{theo:02}` depends on the ball center $x_0$. Applying `\label{theo:02}` inductively at
  $x_0 = u_0, u_1, \dots, u_{i-1}$ yields the step-product bound
  $\prod_{j=0}^{i-1} \max_{x \in B_r(u_j)} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$
  (`Papers.arxiv_2412_05324.exists_iterated_seq_prod_le_euclidean`). Replacing this product by a
  uniform
  power $\kappa^i$ requires the global finiteness assumption
  $\kappa = \sup_{x \in \mathbb{R}^n} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\| < \infty$
  (`Papers.arxiv_2412_05324.exists_iterated_seq_pow_le_euclidean`), as assumed in the subsequent
  global
  ray-path corollary; `Papers.arxiv_2412_05324.not_forall_iterated_pow_local_kappa_euclidean`
  shows that the
  initial-ball constant $\kappa(u_0)$ alone does not suffice.
- In Section 2 (`\label{theo:invers_finite}`, arXiv:2412.05324v1), setting
  $\mathcal{F}(x) = \Psi(x) - g$ with $\Psi(0) = 0$ gives $\mathcal{F}(0) = -g$, so
  $\mathcal{A}(y)\mathcal{F}(0) = -\mathcal{A}(y)g$. Under a purely one-sided right-hand
  directional derivative equal to $\mathcal{A}(y)g$, the literal combination with
  $\kappa = \max_{x \in B_r(0)} \|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$ does not hold in
  general (`Papers.arxiv_2412_05324.not_exists_approx_inverse_pos_slope_add_id_euclidean`, using
  $\Psi(x) = -\|x\|$ on $\mathbb{R}$). All three sharp formulations are proved: right-hand
  directional derivative $-\mathcal{A}(x)g$ with $\|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$
  (`Papers.arxiv_2412_05324.exists_approx_inverse_neg_slope_euclidean`), right-hand directional
  derivative
  $\mathcal{A}(x)g$ with $\|\mathcal{A}(x) - \mathrm{Id}_{\mathbb{R}^m}\|$
  (`Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_euclidean`), and two-sided line
  derivative
  `HasLineDerivAt ℝ Ψ (A x g) x h` with $\|\mathcal{A}(x) + \mathrm{Id}_{\mathbb{R}^m}\|$
  (`Papers.arxiv_2412_05324.exists_approx_inverse_hasLineDerivAt_euclidean`).
-/

public section

namespace Papers.arxiv_2412_05324

/-! ### Euclidean $L^2$ operator norm and `Matrix.toEuclideanCLM` bridge -/

section EuclideanOpNormAndMatrixBridge

/-- On a positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin m)` (`[NeZero m]`), the
operator norm of a continuous linear endomorphism `L` equals the supremum of the ratios
`‖L w‖ / ‖w‖` over all vectors `w` with `‖w‖ ≠ 0`. -/
theorem opNorm_euclidean_eq_sSup_div {m : ℕ} [NeZero m]
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖L‖ = sSup {q : ℝ | ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≠ 0 ∧ q = ‖L w‖ / ‖w‖} := by
  let S : Set ℝ := {q : ℝ | ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≠ 0 ∧ q = ‖L w‖ / ‖w‖}
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : ‖e₀‖ ≠ 0 := by rw [he₀_norm]; exact one_ne_zero
  have he₀_mem : ‖L e₀‖ / ‖e₀‖ ∈ S := ⟨e₀, he₀_ne, rfl⟩
  have hS_ne : S.Nonempty := ⟨‖L e₀‖ / ‖e₀‖, he₀_mem⟩
  have hS_ub : ∀ q ∈ S, q ≤ ‖L‖ := by
    rintro q ⟨w, -, rfl⟩
    exact L.ratio_le_opNorm w
  have hS_bdd : BddAbove S := ⟨‖L‖, hS_ub⟩
  have hle₁ : sSup S ≤ ‖L‖ := csSup_le hS_ne hS_ub
  have hsSup_nonneg : 0 ≤ sSup S :=
    (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hS_bdd he₀_mem)
  have hle₂ : ‖L‖ ≤ sSup S := by
    refine L.opNorm_le_bound' hsSup_nonneg fun w hw ↦ ?_
    have hw_pos : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne' hw
    have hw_mem : ‖L w‖ / ‖w‖ ∈ S := ⟨w, hw, rfl⟩
    exact (div_le_iff₀ hw_pos).mp (le_csSup hS_bdd hw_mem)
  exact le_antisymm hle₂ hle₁

/-- Ratio-supremum representation of `residualDeviationSup` on Euclidean spaces for `[NeZero m]`:
$\kappa = \sup_{x \in U} \sup_{\|w\| \neq 0} \|(\mathcal{A}(x) + \mathrm{Id})(w)\| / \|w\|$. -/
theorem residualDeviationSup_eq_sSup_ratio_euclidean {n m : ℕ} [NeZero m]
    (A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    residualDeviationSup A U =
      sSup ((fun x ↦ sSup {q : ℝ | ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≠ 0 ∧
        q = ‖(A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) w‖ / ‖w‖}) '' U) := by
  rw [residualDeviationSup_def]
  congr 1
  exact Set.image_congr fun x _ ↦ opNorm_euclidean_eq_sSup_div _

open scoped Matrix.Norms.L2Operator

private lemma continuous_toEuclideanCLM_real (m : ℕ) :
    Continuous (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) := by
  refine Isometry.continuous fun M₁ M₂ ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub]
  rfl

/-- Under the $L^2$ matrix operator norm, the operator norm of
`Matrix.toEuclideanCLM M + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))` coincides with the
matrix norm `‖M + 1‖`. -/
theorem norm_toEuclideanCLM_add_id {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M +
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖ =
      ‖M + 1‖ := by
  have hid : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) :=
    (map_one (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))).symm
  rw [hid, ← map_add, Matrix.l2_opNorm_toEuclideanCLM]

/-- Under the $L^2$ matrix operator norm, the operator norm of
`Matrix.toEuclideanCLM M - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))` coincides with the
matrix norm `‖M - 1‖`. -/
theorem norm_toEuclideanCLM_sub_id {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖ =
      ‖M - 1‖ := by
  have hid : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) :=
    (map_one (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))).symm
  rw [hid, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]

/-- Expressing `residualDeviationSup` of a matrix family lifted via `Matrix.toEuclideanCLM` as the
supremum of the $L^2$ operator norms `‖A x + 1‖` over `U`. -/
theorem residualDeviationSup_toEuclideanCLM {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    residualDeviationSup (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x)) U =
      sSup ((fun x ↦ ‖A x + 1‖) '' U) := by
  rw [residualDeviationSup_def]
  congr 1
  ext q
  simp only [Set.mem_image, norm_toEuclideanCLM_add_id]

end EuclideanOpNormAndMatrixBridge

/-! ### Local residual bounds, incremental steps, and Lipschitz homotopy paths -/

section PointAndPathBounds

private lemma isCompact_id_image_unitBall_euclidean (n : ℕ) :
    IsCompact ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simpa using isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

private lemma tendsto_comap_id_closedBall {X Z : Type*} [NormedAddCommGroup X]
    [TopologicalSpace Z] {x₀ : X} {r : ℝ} {F : X → Z}
    (hF : ContinuousOn F (Metric.closedBall x₀ r)) :
    ∀ ⦃x : X⦄, x ∈ Metric.closedBall x₀ r →
      Filter.Tendsto F
        (Filter.comap (id : X → X) (nhds x) ⊓ Filter.principal (Metric.closedBall x₀ r))
        (nhds (F x)) :=
  tendsto_comap_closedBall_of_continuousOn_image (j := id) (by simpa using hF) (fun _ _ ↦ rfl)

/-- For a continuous operator-valued map `A` on `Metric.closedBall x₀ r` (`0 < r`) in Euclidean
space, the supremum `residualDeviationSup A (Metric.closedBall x₀ r)` is attained as a maximum on
`Metric.closedBall x₀ r`. -/
theorem isGreatest_norm_add_id_closedBall_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r)) :
    IsGreatest
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) ''
        Metric.closedBall x₀ r)
      (residualDeviationSup A (Metric.closedBall x₀ r)) := by
  rw [residualDeviationSup_def]
  exact isGreatest_norm_add_id_on_closedBall (j := ContinuousLinearMap.id ℝ _)
    (isCompact_id_image_unitBall_euclidean n) x₀ hr (tendsto_comap_id_closedBall hA)

/-- Finite-dimensional residual bound on a closed Euclidean ball: if `F` and `A` are continuous on
`Metric.closedBall x₀ r` (`0 < r`) and at every `x ∈ Metric.ball x₀ r` there exists a direction
`h ∈ Metric.closedBall 0 r` along which the right-hand directional derivative of `F` equals
`A x (F x₀)`, then there exists `u ∈ Metric.closedBall x₀ r` with
`‖F u‖ ≤ residualDeviationSup A (Metric.closedBall x₀ r) * ‖F x₀‖`. -/
theorem exists_mem_closedBall_norm_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    ∃ u ∈ Metric.closedBall x₀ r,
      ‖F u‖ ≤ residualDeviationSup A (Metric.closedBall x₀ r) * ‖F x₀‖ := by
  rw [residualDeviationSup_def]
  exact exists_mem_closedBall_norm_le_banach (j := ContinuousLinearMap.id ℝ _) hr
    Function.injective_id (isCompact_id_image_unitBall_euclidean n)
    (tendsto_comap_id_closedBall hF)
    (bddAbove_norm_add_id_on_closedBall (isCompact_id_image_unitBall_euclidean n) x₀ hr
      (tendsto_comap_id_closedBall hA))
    hdir

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of maximum attainment on `Metric.closedBall x₀ r` (`0 < r`): for a continuous
matrix-valued map `A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ`, the $L^2$ operator
norms `‖A x + 1‖` attain their supremum on `Metric.closedBall x₀ r`. -/
theorem isGreatest_norm_add_one_closedBall_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall x₀ r)) :
    IsGreatest ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall x₀ r)
      (sSup ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall x₀ r)) := by
  have hA' : ContinuousOn
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x)) (Metric.closedBall x₀ r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  have hgr := isGreatest_norm_add_id_closedBall_euclidean hr hA'
  rw [residualDeviationSup_toEuclideanCLM] at hgr
  convert hgr using 1
  ext q
  simp only [Set.mem_image, norm_toEuclideanCLM_add_id]

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of the local residual bound on `Metric.closedBall x₀ r` (`0 < r`): if `F` and
`A` are continuous on `Metric.closedBall x₀ r` and at every `x ∈ Metric.ball x₀ r` there exists a
direction `h ∈ Metric.closedBall 0 r` along which the right-hand directional derivative of `F`
equals `Matrix.toEuclideanCLM (A x) (F x₀)`, then there exists `u ∈ Metric.closedBall x₀ r` with
`‖F u‖ ≤ sSup ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall x₀ r) * ‖F x₀‖`. -/
theorem exists_mem_closedBall_norm_le_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) (F x₀)))) :
    ∃ u ∈ Metric.closedBall x₀ r,
      ‖F u‖ ≤ sSup ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall x₀ r) * ‖F x₀‖ := by
  have hA' : ContinuousOn
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x)) (Metric.closedBall x₀ r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  rw [← residualDeviationSup_toEuclideanCLM]
  exact exists_mem_closedBall_norm_le_euclidean hr hF hA' hdir

/-- Incremental open-ball step bound in Euclidean space: given `0 < r`, `t ∈ Set.Ioo 0 1`,
`y ∈ Metric.ball x₀ (t * r)`, `s ∈ Set.Ioc 0 (1 - t)`, `0 < ε`, continuous maps `F` and `A` on
`Metric.closedBall x₀ r`, and right-hand directional derivatives `A x (F x₀)` on
`Metric.ball x₀ r`, there exists `w ∈ Metric.closedBall y (r * s)` with
`‖F w - F y + s • F x₀‖ ≤ s * ε + s * residualDeviationSup A (Metric.closedBall x₀ r) * ‖F x₀‖`. -/
theorem exists_ball_step_norm_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball x₀ (t * r))
    {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 - t))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.closedBall y (r * s),
      ‖F w - F y + s • F x₀‖ ≤
        s * ε + s * residualDeviationSup A (Metric.closedBall x₀ r) * ‖F x₀‖ := by
  rw [residualDeviationSup_def]
  exact exists_ball_step_norm_le (j := ContinuousLinearMap.id ℝ _) hr
    (isCompact_id_image_unitBall_euclidean n)
    (tendsto_comap_id_closedBall hF)
    (bddAbove_norm_add_id_on_closedBall (isCompact_id_image_unitBall_euclidean n) x₀ hr
      (tendsto_comap_id_closedBall hA))
    hdir ht hy hs hε

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of the incremental open-ball step bound in Euclidean space. -/
theorem exists_ball_step_norm_le_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball x₀ (t * r))
    {s : ℝ} (hs : s ∈ Set.Ioc 0 (1 - t))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹ • (F (x + τ • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) (F x₀))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ Metric.closedBall y (r * s),
      ‖F w - F y + s • F x₀‖ ≤
        s * ε + s * sSup ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall x₀ r) * ‖F x₀‖ := by
  have hA' : ContinuousOn
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x)) (Metric.closedBall x₀ r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  rw [← residualDeviationSup_toEuclideanCLM]
  exact exists_ball_step_norm_le_euclidean hr ht hy hs hF hA' hdir hε

/-- Finite-dimensional Lipschitz path existence theorem: if `F` and `A` are continuous on
`Metric.closedBall x₀ r` (`0 < r`) and at every `x ∈ Metric.ball x₀ r` there exists a direction
`h ∈ Metric.closedBall 0 r` along which the right-hand directional derivative of `F` equals
`A x (F x₀)`, then there exists an `r`-Lipschitz (hence continuous) path `x : ℝ → ℝⁿ` on `[0, 1]`
with `x 0 = x₀`, `x([0, 1]) ⊆ Metric.closedBall x₀ r`, and
`‖F (x t) - (1 - t) • F x₀‖ ≤ residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖` for
all `t ∈ [0, 1]`. -/
theorem exists_continuous_path_norm_sub_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖F (x t) - (1 - t) • F x₀‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ := by
  rw [residualDeviationSup_def]
  exact exists_lipschitz_path_norm_sub_le (j := ContinuousLinearMap.id ℝ _) hr
    Function.injective_id (isCompact_id_image_unitBall_euclidean n)
    (tendsto_comap_id_closedBall hF)
    (bddAbove_norm_add_id_on_closedBall (isCompact_id_image_unitBall_euclidean n) x₀ hr
      (tendsto_comap_id_closedBall hA))
    hdir

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of the finite-dimensional Lipschitz path existence theorem on
`Metric.closedBall x₀ r` (`0 < r`). -/
theorem exists_continuous_path_norm_sub_le_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) (F x₀)))) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖F (x t) - (1 - t) • F x₀‖ ≤
          sSup ((fun u ↦ ‖A u + 1‖) '' Metric.closedBall x₀ r) * t * ‖F x₀‖ := by
  have hA' : ContinuousOn
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x)) (Metric.closedBall x₀ r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  rw [← residualDeviationSup_toEuclideanCLM]
  exact exists_continuous_path_norm_sub_le_euclidean hr hF hA' hdir

/-- Homotopy formulation of the finite-dimensional residual-control path theorem: along the
constructed `r`-Lipschitz curve `x` on `[0, 1]`, the norm of `residualHomotopy F x₀ (x t) t` is
bounded by `residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖`. -/
theorem exists_continuous_path_residualHomotopy_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      LipschitzOnWith (Real.toNNReal r) x (Set.Icc 0 1) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall x₀ r) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖residualHomotopy F x₀ (x t) t‖ ≤
          residualDeviationSup A (Metric.closedBall x₀ r) * t * ‖F x₀‖ := by
  rcases exists_continuous_path_norm_sub_le_euclidean hr hF hA hdir with
    ⟨x, hx0, hlip, hcont, hmaps, hest⟩
  refine ⟨x, hx0, hlip, hcont, hmaps, fun t ht ↦ ?_⟩
  rw [residualHomotopy_def]
  exact hest t ht

/-- Nonnegativity of `residualDeviationSup A (Metric.closedBall x₀ r)` combined with endpoint
evaluation of the continuous residual-control path on `Metric.closedBall x₀ r`. -/
theorem nonneg_and_exists_mem_closedBall_norm_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : ContinuousOn F (Metric.closedBall x₀ r))
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r))
    (hdir : ∀ x ∈ Metric.ball x₀ r, ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) :
    0 ≤ residualDeviationSup A (Metric.closedBall x₀ r) ∧
      ∃ u ∈ Metric.closedBall x₀ r,
        ‖F u‖ ≤ residualDeviationSup A (Metric.closedBall x₀ r) * ‖F x₀‖ := by
  have hbdd : BddAbove
      ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) ''
        Metric.closedBall x₀ r) :=
    (isGreatest_norm_add_id_closedBall_euclidean hr hA).bddAbove
  have hnonneg : 0 ≤ residualDeviationSup A (Metric.closedBall x₀ r) :=
    residualDeviationSup_nonneg ⟨x₀, Metric.mem_closedBall_self hr.le⟩ hbdd
  rcases exists_continuous_path_norm_sub_le_euclidean hr hF hA hdir with
    ⟨x, -, -, -, hmaps, hest⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hnonneg, x 1, hmaps h1, ?_⟩
  simpa using hest 1 h1

end PointAndPathBounds

/-! ### Finite-dimensional approximate inverse function theorems -/

section ApproximateInverse

/-- For a continuous operator-valued map `A` on `Metric.closedBall x₀ r` (`0 < r`) in Euclidean
space, the subtracted-identity operator norms `‖A x - ContinuousLinearMap.id ℝ _‖` attain their
supremum on `Metric.closedBall x₀ r`. -/
theorem isGreatest_norm_sub_id_closedBall_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall x₀ r)) :
    IsGreatest
      ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) ''
        Metric.closedBall x₀ r)
      (sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) ''
        Metric.closedBall x₀ r)) := by
  have hnorm_eq :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖(-A) x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) =
      (fun x ↦ ‖A x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) := by
    ext x
    have hsub : (-A) x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) =
        -(A x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) := by
      change -A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) = _
      abel
    rw [hsub, norm_neg]
  have hgr := isGreatest_norm_add_id_closedBall_euclidean hr hA.neg
  rw [residualDeviationSup_def, hnorm_eq] at hgr
  exact hgr

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of maximum attainment for `‖A x - 1‖` on `Metric.closedBall x₀ r` (`0 < r`). -/
theorem isGreatest_norm_sub_one_closedBall_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall x₀ r)) :
    IsGreatest ((fun x ↦ ‖A x - 1‖) '' Metric.closedBall x₀ r)
      (sSup ((fun x ↦ ‖A x - 1‖) '' Metric.closedBall x₀ r)) := by
  have hA' : ContinuousOn
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x)) (Metric.closedBall x₀ r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  have hgr := isGreatest_norm_sub_id_closedBall_euclidean hr hA'
  have himg : ((fun x ↦ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) '' Metric.closedBall x₀ r) =
      ((fun x ↦ ‖A x - 1‖) '' Metric.closedBall x₀ r) := by
    ext q
    simp only [Set.mem_image, norm_toEuclideanCLM_sub_id]
  rwa [himg] at hgr

/-- Finite-dimensional approximate inverse function theorem under negated right-hand directional
derivatives: if `Ψ 0 = 0`, `Ψ` and `A` are continuous on `Metric.closedBall 0 r` (`0 < r`), and at
every `x ∈ Metric.ball 0 r` there exists `h ∈ Metric.closedBall 0 r` along which the right-hand
directional derivative of `Ψ` equals `-(A x g)`, then there exists `u ∈ Metric.closedBall 0 r` with
`‖Ψ u - g‖ ≤ residualDeviationSup A (Metric.closedBall 0 r) * ‖g‖`. -/
theorem exists_approx_inverse_neg_slope_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hΨ0 : Ψ 0 = 0)
    (hΨ : ContinuousOn Ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {g : EuclideanSpace ℝ (Fin m)}
    (hdir : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Ψ (x + t • h) - Ψ x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(A x g)))) :
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖Ψ u - g‖ ≤
        residualDeviationSup A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) * ‖g‖ := by
  rw [residualDeviationSup_def]
  exact exists_approx_inverse_of_neg_slope (j := ContinuousLinearMap.id ℝ _) hr
    Function.injective_id (isCompact_id_image_unitBall_euclidean n) hΨ0
    (tendsto_comap_id_closedBall hΨ)
    (isGreatest_norm_add_id_closedBall_euclidean hr hA).bddAbove hdir

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of `exists_approx_inverse_neg_slope_euclidean` with right-hand directional
derivative `-(Matrix.toEuclideanCLM (A x) g)` and bound
`sSup ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall 0 r) * ‖g‖`. -/
theorem exists_approx_inverse_neg_slope_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hΨ0 : Ψ 0 = 0)
    (hΨ : ContinuousOn Ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {g : EuclideanSpace ℝ (Fin m)}
    (hdir : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Ψ (x + t • h) - Ψ x))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (-(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) g)))) :
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x + 1‖) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) * ‖g‖ := by
  have hA' : ContinuousOn (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  rw [← residualDeviationSup_toEuclideanCLM]
  exact exists_approx_inverse_neg_slope_euclidean hr hΨ0 hΨ hA' hdir

/-- Finite-dimensional approximate inverse function theorem with subtracted identity in the
deviation constant: if `Ψ 0 = 0`, `Ψ` and `A` are continuous on `Metric.closedBall 0 r` (`0 < r`),
and at every `x ∈ Metric.ball 0 r` there exists `h ∈ Metric.closedBall 0 r` along which the
right-hand directional derivative of `Ψ` equals `A x g`, then there exists
`u ∈ Metric.closedBall 0 r` satisfying
`‖Ψ u - g‖ ≤ sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ _‖) '' Metric.closedBall 0 r) * ‖g‖`. -/
theorem exists_approx_inverse_sub_id_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hΨ0 : Ψ 0 = 0)
    (hΨ : ContinuousOn Ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {g : EuclideanSpace ℝ (Fin m)}
    (hdir : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Ψ (x + t • h) - Ψ x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x g))) :
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) * ‖g‖ :=
  exists_approx_inverse_of_sub_id (j := ContinuousLinearMap.id ℝ _) hr
    Function.injective_id (isCompact_id_image_unitBall_euclidean n) hΨ0
    (tendsto_comap_id_closedBall hΨ)
    (isGreatest_norm_sub_id_closedBall_euclidean hr hA).bddAbove hdir

open scoped Matrix.Norms.L2Operator in
/-- Matrix version of `exists_approx_inverse_sub_id_euclidean` with right-hand directional
derivative `Matrix.toEuclideanCLM (A x) g` and bound
`sSup ((fun x ↦ ‖A x - 1‖) '' Metric.closedBall 0 r) * ‖g‖`. -/
theorem exists_approx_inverse_sub_one_matrix {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hΨ0 : Ψ 0 = 0)
    (hΨ : ContinuousOn Ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {g : EuclideanSpace ℝ (Fin m)}
    (hdir : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Ψ (x + t • h) - Ψ x))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) g))) :
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖Ψ u - g‖ ≤
        sSup ((fun x ↦ ‖A x - 1‖) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) * ‖g‖ := by
  have hA' : ContinuousOn (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (continuous_toEuclideanCLM_real m).comp_continuousOn hA
  have himg : ((fun x ↦ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A x) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) =
      ((fun x ↦ ‖A x - 1‖) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
    ext q; simp only [Set.mem_image, norm_toEuclideanCLM_sub_id]
  rw [← himg]
  exact exists_approx_inverse_sub_id_euclidean hr hΨ0 hΨ hA' hdir

/-- Finite-dimensional approximate inverse function theorem under two-sided line derivatives: if
`Ψ 0 = 0`, `Ψ` and `A` are continuous on `Metric.closedBall 0 r` (`0 < r`), and at every
`x ∈ Metric.ball 0 r` there exists `h ∈ Metric.closedBall 0 r` with
`HasLineDerivAt ℝ Ψ (A x g) x h`, then there exists `u ∈ Metric.closedBall 0 r` with
`‖Ψ u - g‖ ≤ residualDeviationSup A (Metric.closedBall 0 r) * ‖g‖`. -/
theorem exists_approx_inverse_hasLineDerivAt_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hΨ0 : Ψ 0 = 0)
    (hΨ : ContinuousOn Ψ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r))
    {g : EuclideanSpace ℝ (Fin m)}
    (hdir : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        HasLineDerivAt ℝ Ψ (A x g) x h) :
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖Ψ u - g‖ ≤
        residualDeviationSup A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) * ‖g‖ := by
  rw [residualDeviationSup_def]
  exact exists_approx_inverse_of_hasLineDerivAt (j := ContinuousLinearMap.id ℝ _) hr
    Function.injective_id (isCompact_id_image_unitBall_euclidean n) hΨ0
    (tendsto_comap_id_closedBall hΨ)
    (isGreatest_norm_add_id_closedBall_euclidean hr hA).bddAbove hdir

/-- One-dimensional Euclidean counterexample showing that under a purely one-sided right-hand
directional derivative equal to `A x g`, the unadjusted constant
`residualDeviationSup A (Metric.closedBall 0 1)` cannot replace `‖A x - Id‖`: for
`Ψ x = -‖x‖ • e₀`, `g = e₀`, and `A x = -Id` on `EuclideanSpace ℝ (Fin 1)`, `Ψ 0 = 0`, `Ψ` and `A`
are globally continuous, and every `x ∈ Metric.ball 0 1` admits `h ∈ Metric.closedBall 0 1` with
right-hand directional derivative `A x g`, yet `‖Ψ u - g‖ > 0 = κ * ‖g‖` for all `u`. -/
theorem not_exists_approx_inverse_pos_slope_add_id_euclidean :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -‖x‖ • e₀
    let A : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    Ψ 0 = 0 ∧
      Continuous Ψ ∧
      Continuous A ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Ψ (x + t • h) - Ψ x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x e₀))) ∧
      ¬ ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖Ψ u - e₀‖ ≤
          residualDeviationSup A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) * ‖e₀‖ := by
  intro e₀ Ψ A
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1), x = (x 0) • e₀ := by
    intro x
    ext i
    fin_cases i
    simp [e₀]
  have hnorm_coord : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := by
    intro x
    nth_rw 1 [hcoord x]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hΨ_cont : Continuous Ψ :=
    (continuous_norm.neg.smul (continuous_const : Continuous fun _ ↦ e₀))
  refine ⟨by simp [Ψ], hΨ_cont, continuous_const, ?_, ?_⟩
  · intro x _
    by_cases hx : 0 ≤ x 0
    · refine ⟨e₀, ?_, ?_⟩
      · simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
      · have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
            (-e₀ : EuclideanSpace ℝ (Fin 1)) = t⁻¹ • (Ψ (x + t • e₀) - Ψ x) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have hpos : 0 ≤ (x + t • e₀) 0 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
            linarith
          have hdiff : ‖x + t • e₀‖ = ‖x‖ + t := by
            rw [hnorm_coord (x + t • e₀), hnorm_coord x, abs_of_nonneg hpos, abs_of_nonneg hx]
            simp only [PiLp.add_apply, PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one]
          simp only [Ψ, hdiff]
          have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
          calc (-e₀ : EuclideanSpace ℝ (Fin 1))
              = -(t⁻¹ * t) • e₀ := by rw [hinv]; module
            _ = t⁻¹ • (-(‖x‖ + t) • e₀ - -‖x‖ • e₀) := by module
        simpa [A] using tendsto_const_nhds.congr' hev
    · push Not at hx
      refine ⟨-e₀, ?_, ?_⟩
      · simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
      · have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
            (-e₀ : EuclideanSpace ℝ (Fin 1)) = t⁻¹ • (Ψ (x + t • (-e₀)) - Ψ x) := by
          have hmem : Set.Ioo (0 : ℝ) (-x 0) ∈ nhdsWithin 0 (Set.Ioi 0) :=
            Ioo_mem_nhdsGT (neg_pos.mpr hx)
          filter_upwards [hmem] with t ht
          have hneg : (x + t • (-e₀)) 0 < 0 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, he₀_0, smul_eq_mul,
              mul_neg, mul_one]
            linarith [ht.1]
          have hdiff : ‖x + t • (-e₀)‖ = ‖x‖ + t := by
            rw [hnorm_coord (x + t • (-e₀)), hnorm_coord x, abs_of_neg hneg, abs_of_neg hx]
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, he₀_0, smul_eq_mul,
              mul_neg, mul_one]
            ring
          simp only [Ψ, hdiff]
          have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.1.ne'
          calc (-e₀ : EuclideanSpace ℝ (Fin 1))
              = -(t⁻¹ * t) • e₀ := by rw [hinv]; module
            _ = t⁻¹ • (-(‖x‖ + t) • e₀ - -‖x‖ • e₀) := by module
        simpa [A] using tendsto_const_nhds.congr' hev
  · rintro ⟨u, -, hu⟩
    rw [residualDeviationSup_neg_id, zero_mul] at hu
    have hpos : 1 ≤ ‖Ψ u - e₀‖ := by
      have hvec : Ψ u - e₀ = (-(‖u‖ + 1)) • e₀ := by
        dsimp only [Ψ]
        module
      rw [hvec, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity)]
      linarith [norm_nonneg u]
    linarith

end ApproximateInverse

/-! ### Iterated residual sequences and compactness-based zero existence -/

section IteratedSequencesAndZeros

/-- Local step-product iteration of the closed-ball residual bound: if `F` and `A` are continuous on
`EuclideanSpace ℝ (Fin n)` and the one-sided directional derivative condition holds on every ball of
radius `r > 0`, then from any initial point `u₀` there exists a sequence `u : ℕ → ℝⁿ` with
`u 0 = u₀`, `u (i + 1) ∈ Metric.closedBall (u i) r`, and
`‖F (u i)‖ ≤ (∏ j ∈ Finset.range i, residualDeviationSup A (Metric.closedBall (u j) r)) * ‖F u₀‖`
for all `i : ℕ`. -/
theorem exists_iterated_seq_prod_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Continuous F)
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : Continuous A)
    (hdir : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x ∈ Metric.ball x₀ r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin n),
      u 0 = u₀ ∧
      (∀ i : ℕ, u (i + 1) ∈ Metric.closedBall (u i) r) ∧
      ∀ i : ℕ,
        ‖F (u i)‖ ≤
          (∏ j ∈ Finset.range i, residualDeviationSup A (Metric.closedBall (u j) r)) * ‖F u₀‖ := by
  classical
  have hstep : ∀ x : EuclideanSpace ℝ (Fin n), ∃ v ∈ Metric.closedBall x r,
      ‖F v‖ ≤ residualDeviationSup A (Metric.closedBall x r) * ‖F x‖ :=
    fun x ↦ exists_mem_closedBall_norm_le_euclidean hr hF.continuousOn hA.continuousOn (hdir x)
  let next : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Classical.choose (hstep x)
  have hnext_mem : ∀ x, next x ∈ Metric.closedBall x r :=
    fun x ↦ (Classical.choose_spec (hstep x)).1
  have hnext_le : ∀ x, ‖F (next x)‖ ≤ residualDeviationSup A (Metric.closedBall x r) * ‖F x‖ :=
    fun x ↦ (Classical.choose_spec (hstep x)).2
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ Nat.rec u₀ (fun _ prev ↦ next prev) i
  have hu_zero : u 0 = u₀ := rfl
  have hu_succ : ∀ i, u (i + 1) = next (u i) := fun _ ↦ rfl
  refine ⟨u, hu_zero, fun i ↦ hu_succ i ▸ hnext_mem (u i), ?_⟩
  intro i
  induction i with
  | zero => simp [hu_zero]
  | succ i ih =>
      have hκ_nonneg : 0 ≤ residualDeviationSup A (Metric.closedBall (u i) r) :=
        residualDeviationSup_nonneg ⟨u i, Metric.mem_closedBall_self hr.le⟩
          (isGreatest_norm_add_id_closedBall_euclidean hr hA.continuousOn).bddAbove
      rw [hu_succ i, Finset.prod_range_succ, mul_comm _ (residualDeviationSup A _), mul_assoc]
      exact (hnext_le (u i)).trans (mul_le_mul_of_nonneg_left ih hκ_nonneg)

private lemma residualDeviationSup_closedBall_le_univ {n m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n))
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hbdd : BddAbove
      (Set.range fun u ↦ ‖A u + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖)) :
    residualDeviationSup A (Metric.closedBall x r) ≤ residualDeviationSup A Set.univ := by
  rw [residualDeviationSup_def, residualDeviationSup_def, Set.image_univ]
  exact csSup_le_csSup hbdd
    ⟨‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖,
      Set.mem_image_of_mem _ (Metric.mem_closedBall_self hr)⟩
    (by intro _ ⟨y, _, hy⟩; exact ⟨y, hy⟩)

private lemma residualDeviationSup_univ_nonneg {n m : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hbdd : BddAbove
      (Set.range fun u ↦ ‖A u + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖)) :
    0 ≤ residualDeviationSup A Set.univ :=
  residualDeviationSup_nonneg ⟨0, trivial⟩ (by rwa [Set.image_univ])

/-- Global geometric-decay iteration in Euclidean space: when `‖A x + Id‖` is bounded above on all
of `EuclideanSpace ℝ (Fin n)`, iterating the closed-ball residual bound produces a coherent sequence
`u : ℕ → ℝⁿ` starting at `u₀` with `u (i + 1) ∈ Metric.closedBall (u i) r` and
`‖F (u i)‖ ≤ (residualDeviationSup A Set.univ) ^ i * ‖F u₀‖` for every `i : ℕ`. -/
theorem exists_iterated_seq_pow_le_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Continuous F)
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : Continuous A)
    (hdir : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x ∈ Metric.ball x₀ r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    (hbdd : BddAbove
      (Set.range fun x ↦ ‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖))
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin n),
      u 0 = u₀ ∧
      (∀ i : ℕ, u (i + 1) ∈ Metric.closedBall (u i) r) ∧
      ∀ i : ℕ, ‖F (u i)‖ ≤ (residualDeviationSup A Set.univ) ^ i * ‖F u₀‖ := by
  rcases exists_iterated_seq_prod_le_euclidean hr hF hA hdir u₀ with ⟨u, hu0, hu_mem, hu_prod⟩
  refine ⟨u, hu0, hu_mem, fun i ↦ (hu_prod i).trans ?_⟩
  have hprod_le : (∏ j ∈ Finset.range i, residualDeviationSup A (Metric.closedBall (u j) r)) ≤
      (residualDeviationSup A Set.univ) ^ i := by
    induction i with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (residualDeviationSup_closedBall_le_univ hr.le (u k) hbdd)
          (residualDeviationSup_nonneg ⟨u k, Metric.mem_closedBall_self hr.le⟩
            (isGreatest_norm_add_id_closedBall_euclidean hr hA.continuousOn).bddAbove)
          (pow_nonneg (residualDeviationSup_univ_nonneg hbdd) k)
  exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)

/-- One-dimensional Euclidean counterexample showing that the local initial-ball constant
`κ₀ = residualDeviationSup A (Metric.closedBall u₀ r)` cannot replace the global supremum
`residualDeviationSup A Set.univ` in iterated residual bounds: on `EuclideanSpace ℝ (Fin 1)` with
`r = 1`, `u₀ = 0`, and `F x = (1/2 + (2 * (1 + exp (x 0)))⁻¹) • e₀`, all local directional
derivative hypotheses hold at every center `x₀`, `κ₀ < 1`, and yet `‖F u‖ > 1/2` for all `u`,
refuting `∀ i, ∃ u_i, ‖F u_i‖ ≤ κ₀ ^ i * ‖F u₀‖`. -/
theorem not_forall_iterated_pow_local_kappa_euclidean :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : ℝ → ℝ := fun s ↦ 2⁻¹ + (2 * (1 + Real.exp s))⁻¹
    let df : ℝ → ℝ := fun s ↦ -(Real.exp s / (2 * (1 + Real.exp s) ^ 2))
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ f (x 0) • e₀
    let A : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ df (x 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    Continuous F ∧
      Continuous A ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 1), ∀ x ∈ Metric.ball x₀ 1,
        ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀)))) ∧
      ¬ ∀ i : ℕ, ∃ u : EuclideanSpace ℝ (Fin 1),
        ‖F u‖ ≤
          (residualDeviationSup A (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ^ i *
            ‖F 0‖ := by
  intro e₀ f df F A
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hden_pos : ∀ s : ℝ, 0 < 2 * (1 + Real.exp s) := fun s ↦ by positivity
  have hf_bounds : ∀ s : ℝ, 2⁻¹ < f s ∧ f s < 1 := by
    intro s
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hinv_pos : 0 < (2 * (1 + Real.exp s))⁻¹ := inv_pos.mpr (hden_pos s)
    have hinv_lt : (2 * (1 + Real.exp s))⁻¹ < 2⁻¹ :=
      (inv_lt_inv₀ (hden_pos s) zero_lt_two).mpr (by linarith)
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (df s) s := by
    intro s
    have hg : HasDerivAt (fun u : ℝ ↦ 2 * (1 + Real.exp u)) (2 * Real.exp s) s := by
      simpa using ((Real.hasDerivAt_exp s).const_add 1).const_mul 2
    have hinv : HasDerivAt (fun u : ℝ ↦ (2 * (1 + Real.exp u))⁻¹)
        (-(2 * Real.exp s) / (2 * (1 + Real.exp s)) ^ 2) s := hg.inv (hden_pos s).ne'
    have hsum := hinv.const_add (2⁻¹ : ℝ)
    convert hsum using 1
    dsimp [df]
    field_simp [(hden_pos s).ne']
  have hproj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj 0).continuous
  have hF_cont : Continuous F := by
    have hf_cont : Continuous f :=
      continuous_const.add ((continuous_const.mul (continuous_const.add Real.continuous_exp)).inv₀
        fun s ↦ (hden_pos s).ne')
    exact (hf_cont.comp hproj_cont).smul continuous_const
  have hA_cont : Continuous A := by
    have hdf_cont : Continuous df := by
      refine Continuous.neg (Real.continuous_exp.div ?_ fun s ↦ by positivity)
      exact continuous_const.mul ((continuous_const.add Real.continuous_exp).pow 2)
    exact (hdf_cont.comp hproj_cont).smul continuous_const
  refine ⟨hF_cont, hA_cont, ?_, ?_⟩
  · intro x₀ x _
    refine ⟨F x₀, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hfx₀ := hf_bounds (x₀ 0)
      rw [show F x₀ = f (x₀ 0) • e₀ from rfl, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by linarith [hfx₀.1])]
      exact hfx₀.2.le
    · have hline : HasDerivAt (fun t : ℝ ↦ F (x + t • F x₀)) (A x (F x₀)) 0 := by
        have hlin : (fun t : ℝ ↦ (x + t • F x₀) 0) = fun t : ℝ ↦ x 0 + t * f (x₀ 0) := by
          ext t
          simp [F, e₀]
        have hcoord_deriv : HasDerivAt (fun t : ℝ ↦ x 0 + t * f (x₀ 0)) (f (x₀ 0)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f (x₀ 0))).const_add (x 0)
        have hcomp : HasDerivAt (fun t : ℝ ↦ f ((x + t • F x₀) 0)) (df (x 0) * f (x₀ 0)) 0 := by
          have hlin_f : (fun t : ℝ ↦ f ((x + t • F x₀) 0)) =
              f ∘ (fun t : ℝ ↦ x 0 + t * f (x₀ 0)) := by
            ext t
            simp [Function.comp_apply, congrFun hlin t]
          rw [hlin_f]
          have hbase : HasDerivAt f (df (x 0)) (x 0 + (0 : ℝ) * f (x₀ 0)) := by
            simpa using hf_deriv (x 0)
          exact HasDerivAt.comp (0 : ℝ) hbase hcoord_deriv
        have hsmul := hcomp.smul_const e₀
        convert hsmul using 1
        simp [A, F, smul_smul, mul_comm]
      have hsl : HasLineDerivAt ℝ F (A x (F x₀)) x (F x₀) := hline
      exact hsl.tendsto_slope_zero_right
  · intro hall
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    let κ₀ := residualDeviationSup A B
    have hr1 : (0 : ℝ) < 1 := zero_lt_one
    have hgr := isGreatest_norm_add_id_closedBall_euclidean hr1 (x₀ := 0) hA_cont.continuousOn
    rcases hgr.1 with ⟨y, hyB, hy_eq⟩
    have hdf_bounds : 0 < -df (y 0) ∧ -df (y 0) < 1 := by
      have hexp : 0 < Real.exp (y 0) := Real.exp_pos (y 0)
      have hnum_lt : Real.exp (y 0) < 2 * (1 + Real.exp (y 0)) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (y 0))]
      have hpos : 0 < Real.exp (y 0) / (2 * (1 + Real.exp (y 0)) ^ 2) :=
        div_pos hexp (by positivity)
      have hlt : Real.exp (y 0) / (2 * (1 + Real.exp (y 0)) ^ 2) < 1 :=
        (div_lt_one (by positivity)).mpr hnum_lt
      simpa [df] using And.intro hpos hlt
    have hκ₀_eq : κ₀ = 1 + df (y 0) := by
      have hop : A y + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
          (1 + df (y 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        ext w
        simp [A, add_smul, add_comm]
      calc κ₀ = ‖A y + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ := hy_eq.symm
        _ = |1 + df (y 0)| := by rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one,
            Real.norm_eq_abs]
        _ = 1 + df (y 0) := abs_of_nonneg (by linarith [hdf_bounds.2])
    have hκ₀_nonneg : 0 ≤ κ₀ := by linarith [hκ₀_eq, hdf_bounds.2]
    have hκ₀_lt_one : κ₀ < 1 := by linarith [hκ₀_eq, hdf_bounds.1]
    have hlim : Filter.Tendsto (fun i : ℕ ↦ κ₀ ^ i * ‖F 0‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀_nonneg hκ₀_lt_one).mul_const ‖F 0‖
    rcases (Metric.tendsto_atTop.mp hlim) (2⁻¹ : ℝ) (by positivity) with ⟨N, hN⟩
    rcases hall N with ⟨uN, huN⟩
    have hsmall : κ₀ ^ N * ‖F 0‖ < 2⁻¹ := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hκ₀_nonneg N)
        (norm_nonneg _))] at hd
      exact hd
    have hlarge : 2⁻¹ < ‖F uN‖ := by
      have hfu := (hf_bounds (uN 0)).1
      rw [show F uN = f (uN 0) • e₀ from rfl, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (by linarith)]
      exact hfu
    linarith

/-- Compactness-based zero existence for bounded geometric-decay sequences in Euclidean space: if
`F` is continuous, `u : ℕ → EuclideanSpace ℝ (Fin n)` has bounded range, `0 ≤ κ < 1`, and
`‖F (u i)‖ ≤ κ ^ i * ‖F (u 0)‖` for all `i : ℕ`, then `closure (Set.range u)` contains a zero of
`F`. -/
theorem exists_zero_of_isBounded_seq_pow_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Continuous F)
    {u : ℕ → EuclideanSpace ℝ (Fin n)} (hu_bdd : Bornology.IsBounded (Set.range u))
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hu_pow : ∀ i : ℕ, ‖F (u i)‖ ≤ κ ^ i * ‖F (u 0)‖) :
    ∃ u_star ∈ closure (Set.range u), F u_star = 0 := by
  have hK : IsCompact (closure (Set.range u)) := hu_bdd.isCompact_closure
  rcases hK.isSeqCompact (fun i ↦ subset_closure (Set.mem_range_self i)) with
    ⟨u_star, hu_mem, φ, hφ, hlim_u⟩
  have hlim_norm : Filter.Tendsto (fun k : ℕ ↦ ‖F (u (φ k))‖) Filter.atTop (nhds ‖F u_star‖) :=
    ((hF.tendsto u_star).comp hlim_u).norm
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ κ ^ φ k * ‖F (u 0)‖) Filter.atTop (nhds 0) := by
    have hpow0 : Filter.Tendsto (fun i : ℕ ↦ κ ^ i * ‖F (u 0)‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀ hκ₁).mul_const ‖F (u 0)‖
    exact hpow0.comp hφ.tendsto_atTop
  have hlim_zero : Filter.Tendsto (fun k : ℕ ↦ ‖F (u (φ k))‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hu_pow (φ k)) hlim_rhs
  have hzero : ‖F u_star‖ = 0 := tendsto_nhds_unique hlim_norm hlim_zero
  exact ⟨u_star, hu_mem, norm_eq_zero.mp hzero⟩

/-- Combined iterated zero-finding theorem in Euclidean space: under the global directional
derivative hypotheses, `hbdd`, `residualDeviationSup A Set.univ < 1`, and boundedness of iterated
residual-decay sequences starting at `u₀`, there exists a zero `u` of `F`. -/
theorem exists_zero_of_iterated_seq_isBounded_euclidean {n m : ℕ} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Continuous F)
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : Continuous A)
    (hdir : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x ∈ Metric.ball x₀ r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • h) - F x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x (F x₀))))
    (hbdd : BddAbove
      (Set.range fun x ↦ ‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖))
    (hκ : residualDeviationSup A Set.univ < 1)
    (u₀ : EuclideanSpace ℝ (Fin n))
    (hu_bdd : ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
      u 0 = u₀ →
      (∀ i : ℕ, u (i + 1) ∈ Metric.closedBall (u i) r) →
      (∀ i : ℕ, ‖F (u i)‖ ≤ (residualDeviationSup A Set.univ) ^ i * ‖F u₀‖) →
      Bornology.IsBounded (Set.range u)) :
    ∃ u : EuclideanSpace ℝ (Fin n), F u = 0 := by
  rcases exists_iterated_seq_pow_le_euclidean hr hF hA hdir hbdd u₀ with ⟨u, hu0, hu_step, hu_pow⟩
  have hbdd_u : Bornology.IsBounded (Set.range u) := hu_bdd u hu0 hu_step hu_pow
  have hpow' : ∀ i : ℕ, ‖F (u i)‖ ≤ (residualDeviationSup A Set.univ) ^ i * ‖F (u 0)‖ := by
    simpa only [hu0] using hu_pow
  rcases exists_zero_of_isBounded_seq_pow_le hF hbdd_u (residualDeviationSup_univ_nonneg hbdd) hκ
      hpow' with ⟨u_star, -, hu_zero⟩
  exact ⟨u_star, hu_zero⟩

end IteratedSequencesAndZeros

/-! ### Coherent global ray paths and asymptotic zero existence -/

section GlobalRayPaths

/-- Global continuous ray-path theorem in Euclidean space: if `F` and `A` are continuous on
`EuclideanSpace ℝ (Fin n)`, at every `x` there exists `r > 0` on `Metric.ball x r` with right-hand
directional derivatives `A y (F x)` along directions in `Metric.closedBall 0 r`, and `‖A x + Id‖` is
bounded above on `EuclideanSpace ℝ (Fin n)`, then from any `x₀` there exists a continuous ray path
`x : ℝ → EuclideanSpace ℝ (Fin n)` on `[0, ∞)` starting at `x₀` that satisfies segment-wise linear
homotopy bounds on `[k, k + 1]`, geometric residual decay `‖F (x k)‖ ≤ κ ^ k * ‖F x₀‖` at all
integer times `k : ℕ`, and produces a zero of `F` whenever `(x k)_{k : ℕ}` is bounded and `κ < 1`.
-/
theorem exists_ray_path_pow_le_euclidean {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Continuous F)
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : Continuous A)
    (hdir : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∀ y ∈ Metric.ball x r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (y + t • h) - F y))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A y (F x))))
    (hbdd : BddAbove
      (Set.range fun x ↦ ‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      ContinuousOn x (Set.Ici 0) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖F (x ((k : ℝ) + t)) - (1 - t) • F (x k)‖ ≤
          residualDeviationSup A Set.univ * t * ‖F (x k)‖) ∧
      (∀ k : ℕ, ‖F (x k)‖ ≤ (residualDeviationSup A Set.univ) ^ k * ‖F x₀‖) ∧
      (Bornology.IsBounded (Set.range fun k : ℕ ↦ x k) →
        residualDeviationSup A Set.univ < 1 →
        ∃ u : EuclideanSpace ℝ (Fin n), F u = 0) := by
  classical
  let κ := residualDeviationSup A Set.univ
  have hκ_nonneg : 0 ≤ κ := residualDeviationSup_univ_nonneg hbdd
  have hloc : ∀ p : EuclideanSpace ℝ (Fin n), ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = p ∧
      ContinuousOn γ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (γ t) - (1 - t) • F p‖ ≤ κ * t * ‖F p‖ := by
    intro p
    rcases hdir p with ⟨r, hr, hp_dir⟩
    rcases exists_continuous_path_norm_sub_le_euclidean hr hF.continuousOn hA.continuousOn
        hp_dir with ⟨γ, hγ0, -, hγ_cont, -, hγ_est⟩
    refine ⟨γ, hγ0, hγ_cont, fun t ht ↦ (hγ_est t ht).trans ?_⟩
    have hκ_le : residualDeviationSup A (Metric.closedBall p r) ≤ κ :=
      residualDeviationSup_closedBall_le_univ hr.le p hbdd
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le ht.1) (norm_nonneg _)
  let seg : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ Classical.choose (hloc p)
  have hseg_zero : ∀ p, seg p 0 = p := fun p ↦ (Classical.choose_spec (hloc p)).1
  have hseg_cont : ∀ p, ContinuousOn (seg p) (Set.Icc 0 1) :=
    fun p ↦ (Classical.choose_spec (hloc p)).2.1
  have hseg_est : ∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖F (seg p t) - (1 - t) • F p‖ ≤ κ * t * ‖F p‖ :=
    fun p ↦ (Classical.choose_spec (hloc p)).2.2
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Nat.rec x₀ (fun _ prev ↦ seg prev 1) k
  have hu_zero : u 0 = x₀ := rfl
  have hu_succ : ∀ k : ℕ, u (k + 1) = seg (u k) 1 := fun _ ↦ rfl
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    if s ≤ 0 then x₀ else seg (u ⌊s⌋₊) (s - (⌊s⌋₊ : ℝ))
  have hx_zero : x 0 = x₀ := by simp [x]
  have hx_nat : ∀ k : ℕ, x k = u k := by
    intro k
    rcases k with _ | k
    · simp [hx_zero, hu_zero]
    · have hk_pos : ¬ (((k + 1 : ℕ) : ℝ) ≤ 0) := by
        push Not
        exact Nat.cast_pos.mpr (Nat.succ_pos k)
      simp only [x, hk_pos, ↓reduceIte, Nat.floor_natCast, sub_self, hseg_zero]
  have hx_seg : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, x ((k : ℝ) + t) = seg (u k) t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [add_zero, hx_nat k, hseg_zero]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt_one
      · have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, hx_nat (k + 1), hu_succ k]
      · have hs_pos : ¬ ((k : ℝ) + t ≤ 0) := by
          push Not
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hfl : ⌊(k : ℝ) + t⌋₊ = k := by
          have hcomm : (k : ℝ) + t = t + (k : ℝ) := add_comm _ _
          rw [hcomm, Nat.floor_add_natCast ht_pos.le k, Nat.floor_eq_zero.mpr ht_lt_one, zero_add]
        simp only [x, hs_pos, ↓reduceIte, hfl, add_sub_cancel_left]
  have hx_on_Icc : ∀ k : ℕ, ContinuousOn x (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k
    have hshift : ContinuousOn (fun s : ℝ ↦ seg (u k) (s - (k : ℝ)))
        (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (hseg_cont (u k)).comp (continuousOn_id.sub continuousOn_const) fun s hs ↦
        ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    refine hshift.congr fun s hs ↦ ?_
    have ht : s - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have heq := hx_seg k (s - (k : ℝ)) ht
    rwa [add_sub_cancel] at heq
  have hx_cont : ContinuousOn x (Set.Ici 0) := by
    intro s (hs : 0 ≤ s)
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have h0 : ContinuousWithinAt x (Set.Icc (0 : ℝ) 1) 0 := by
        simpa using hx_on_Icc 0 0 ⟨by norm_num, by norm_num⟩
      exact h0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    · have hk_le : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs_pos.le
      have hs_lt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
      rcases eq_or_lt_of_le hk_le with hs_eq | hk_lt
      · rcases hfl_s : ⌊s⌋₊ with _ | m
        · rw [hfl_s, Nat.cast_zero] at hs_eq
          linarith
        · rw [hfl_s] at hs_eq
          have hs_m1 : s = (m : ℝ) + 1 := by
            rw [← hs_eq]
            push_cast
            ring
          have hleft : ContinuousWithinAt x (Set.Icc (m : ℝ) ((m : ℝ) + 1)) s :=
            hx_on_Icc m s ⟨by linarith, by linarith⟩
          have hright : ContinuousWithinAt x (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) s := by
            have hset_eq : Set.Icc (((m + 1 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ) + 1) =
                Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) := by
              congr 1 <;> push_cast <;> ring
            rw [← hset_eq]
            exact hx_on_Icc (m + 1) s ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hunion : ContinuousWithinAt x
              (Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) s :=
            hleft.union hright
          have hIcc_eq : Set.Icc (m : ℝ) ((m : ℝ) + 1) ∪ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) =
              Set.Icc (m : ℝ) ((m : ℝ) + 2) :=
            Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
          rw [hIcc_eq] at hunion
          exact (hunion.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
      · have hin : ContinuousWithinAt x (Set.Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ : ℝ) + 1)) s :=
          hx_on_Icc ⌊s⌋₊ s ⟨hk_lt.le, hs_lt.le⟩
        exact (hin.continuousAt (Icc_mem_nhds hk_lt hs_lt)).continuousWithinAt
  have hx_hom_est : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖F (x ((k : ℝ) + t)) - (1 - t) • F (x k)‖ ≤ κ * t * ‖F (x k)‖ := by
    intro k t ht
    rw [hx_seg k t ht, hx_nat k]
    exact hseg_est (u k) t ht
  have hx_pow : ∀ k : ℕ, ‖F (x k)‖ ≤ κ ^ k * ‖F x₀‖ := by
    intro k
    induction k with
    | zero => simp [hx_zero]
    | succ k ih =>
        have hstep1 := hx_hom_est k 1 ⟨zero_le_one, le_rfl⟩
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have h1 : ‖F (x ((k : ℝ) + 1))‖ ≤ κ * ‖F (x k)‖ := by simpa using hstep1
        rw [pow_succ', mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left ih hκ_nonneg)
  refine ⟨x, hx_zero, hx_cont, hx_hom_est, hx_pow, ?_⟩
  intro hbdd_seq hκ_lt
  have hpow0 : ∀ k : ℕ, ‖F (x k)‖ ≤ κ ^ k * ‖F (x (0 : ℕ))‖ := by
    simpa [hx_zero] using hx_pow
  rcases exists_zero_of_isBounded_seq_pow_le hF hbdd_seq hκ_nonneg hκ_lt hpow0 with
    ⟨u_star, -, hu_zero⟩
  exact ⟨u_star, hu_zero⟩

/-- Zero-finding corollary of the global ray-path theorem when `residualDeviationSup A Set.univ < 1`
and integer evaluations along global residual-decay ray paths starting at `x₀` are bounded. -/
theorem exists_zero_of_ray_path_isBounded_euclidean {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hF : Continuous F)
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hA : Continuous A)
    (hdir : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∀ y ∈ Metric.ball x r,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (F (y + t • h) - F y))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (A y (F x))))
    (hbdd : BddAbove
      (Set.range fun x ↦ ‖A x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖))
    (hκ : residualDeviationSup A Set.univ < 1)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hx_bdd : ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ →
      ContinuousOn x (Set.Ici 0) →
      (∀ k : ℕ, ‖F (x k)‖ ≤ (residualDeviationSup A Set.univ) ^ k * ‖F x₀‖) →
      Bornology.IsBounded (Set.range fun k : ℕ ↦ x k)) :
    ∃ u : EuclideanSpace ℝ (Fin n), F u = 0 := by
  rcases exists_ray_path_pow_le_euclidean hF hA hdir hbdd x₀ with
    ⟨x, hx0, hx_cont, -, hx_pow, hx_zero⟩
  exact hx_zero (hx_bdd x hx0 hx_cont hx_pow) hκ

end GlobalRayPaths

/-! ### Coupled two-dimensional nonlinear Euclidean benchmark -/

section CoupledNonlinearBenchmark

/-- Coupled nonlinear map $\mathcal{F} : \mathbb{R}^2 \to \mathbb{R}^2$ given in coordinates by
$\mathcal{F}(x_0, x_1) = (x_0 + \tfrac{1}{8} x_1^2 - \tfrac{1}{2},\; x_1 + \tfrac{1}{8} x_0^2 -
\tfrac{1}{2})$, serving as a concrete two-dimensional benchmark for directional-derivative residual
path control. -/
noncomputable def coupledQuadraticMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + 8⁻¹ * (x 1) ^ 2 - 2⁻¹, x 1 + 8⁻¹ * (x 0) ^ 2 - 2⁻¹]

/-- Explicit coordinate formula for `coupledQuadraticMap`. -/
theorem coupledQuadraticMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticMap x =
      WithLp.toLp 2 ![x 0 + 8⁻¹ * (x 1) ^ 2 - 2⁻¹, x 1 + 8⁻¹ * (x 0) ^ 2 - 2⁻¹] := by
  rfl

@[simp, grind =]
theorem coupledQuadraticMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticMap x 0 = x 0 + 8⁻¹ * (x 1) ^ 2 - 2⁻¹ := by
  rfl

@[simp, grind =]
theorem coupledQuadraticMap_one (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticMap x 1 = x 1 + 8⁻¹ * (x 0) ^ 2 - 2⁻¹ := by
  rfl

/-- Non-constant continuous operator family $\mathcal{A}(x) \in \mathcal{L}(\mathbb{R}^2)$ with
off-diagonal coupling $\mathcal{A}(x)(w_0, w_1) = (-w_0 - \tfrac{1}{4} x_1 w_1,\;
-\tfrac{1}{4} x_0 w_0 - w_1)$ matching the directional derivative of `coupledQuadraticMap` along
$h = -\mathcal{F}(0)$. -/
noncomputable def coupledQuadraticOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
    (Matrix.of ![![-1, -(4⁻¹ * x 1)], ![-(4⁻¹ * x 0), -1]])

/-- Explicit matrix formula for `coupledQuadraticOp`. -/
theorem coupledQuadraticOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticOp x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (Matrix.of ![![-1, -(4⁻¹ * x 1)], ![-(4⁻¹ * x 0), -1]]) := by
  rfl

@[simp, grind =]
theorem coupledQuadraticOp_zero (x w : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticOp x w 0 = -w 0 - 4⁻¹ * x 1 * w 1 := by
  simp only [coupledQuadraticOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

@[simp, grind =]
theorem coupledQuadraticOp_one (x w : EuclideanSpace ℝ (Fin 2)) :
    coupledQuadraticOp x w 1 = -(4⁻¹ * x 0) * w 0 - w 1 := by
  simp only [coupledQuadraticOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On the closed unit ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the operator
deviation supremum `residualDeviationSup coupledQuadraticOp (Metric.closedBall 0 1)` equals
`1 / 4`. -/
theorem residualDeviationSup_coupledQuadraticOp_closedBall :
    residualDeviationSup coupledQuadraticOp
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 4⁻¹ := by
  rw [residualDeviationSup_def]
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ‖coupledQuadraticOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖
  have hshift_apply : ∀ (x w : EuclideanSpace ℝ (Fin 2)),
      ‖(coupledQuadraticOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) w‖ ^ 2 =
        16⁻¹ * ((x 1) ^ 2 * (w 1) ^ 2 + (x 0) ^ 2 * (w 0) ^ 2) := by
    intro x w
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [add_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
      coupledQuadraticOp_zero, coupledQuadraticOp_one, Real.norm_eq_abs, sq_abs]
    ring
  have hub : ∀ q ∈ f '' B, q ≤ 4⁻¹ := by
    rintro _ ⟨x, hxB, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    have hx_sq : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq₀ (norm_nonneg x) zero_le_one |>.mpr hxB
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hsq
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hshift_apply x w, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hx0_le : (x 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
    have hx1_le : (x 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_B : e₀ ∈ B := by simp [B, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hfe₀_ge : 4⁻¹ ≤ f e₀ := by
    have hval : ‖(coupledQuadraticOp e₀ +
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀‖ = 4⁻¹ := by
      have hsq := hshift_apply e₀ e₀
      have h1 : (e₀ 0 : ℝ) = 1 := by simp [e₀]
      have h2 : (e₀ 1 : ℝ) = 0 := by simp [e₀]
      rw [h1, h2] at hsq
      have hsq' : ‖(coupledQuadraticOp e₀ +
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e₀‖ ^ 2 = (4⁻¹ : ℝ) ^ 2 := by
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
    have hle := (coupledQuadraticOp e₀ +
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).le_opNorm e₀
    rwa [hval, he₀_norm, mul_one] at hle
  exact le_antisymm (csSup_le ⟨f e₀, Set.mem_image_of_mem f he₀_B⟩ hub)
    (hfe₀_ge.trans (le_csSup ⟨4⁻¹, hub⟩ (Set.mem_image_of_mem f he₀_B)))

/-- Joint non-vacuity and homotopy residual contraction on `EuclideanSpace ℝ (Fin 2)` for the
coupled nonlinear map `coupledQuadraticMap` and non-constant operator family `coupledQuadraticOp`:
all hypotheses of the finite-dimensional residual-control path theorem hold on
`Metric.closedBall 0 1` with nonzero initial residual `coupledQuadraticMap 0 ≠ 0` and contraction
factor `1 / 4`, yielding a `1`-Lipschitz path `x` on `[0, 1]` satisfying
`‖coupledQuadraticMap (x t) - (1 - t) • coupledQuadraticMap 0‖ ≤ 4⁻¹ * t * ‖coupledQuadraticMap 0‖`
for all `t ∈ [0, 1]`. -/
theorem exists_path_coupledQuadraticMap_norm_sub_le :
    coupledQuadraticMap 0 ≠ 0 ∧
      residualDeviationSup coupledQuadraticOp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 4⁻¹ ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 = 0 ∧
        LipschitzOnWith 1 x (Set.Icc 0 1) ∧
        ContinuousOn x (Set.Icc 0 1) ∧
        Set.MapsTo x (Set.Icc 0 1) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖coupledQuadraticMap (x t) - (1 - t) • coupledQuadraticMap 0‖ ≤
            4⁻¹ * t * ‖coupledQuadraticMap 0‖ := by
  have hF0_ne : coupledQuadraticMap 0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at hc
  have hproj0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0).continuous
  have hproj1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj 1).continuous
  have hF_cont : Continuous coupledQuadraticMap := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (hproj0.add (continuous_const.mul (hproj1.pow 2))).sub continuous_const
    · exact (hproj1.add (continuous_const.mul (hproj0.pow 2))).sub continuous_const
  have hA_cont : Continuous coupledQuadraticOp := by
    open scoped Matrix.Norms.L2Operator in
    have hmat : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Matrix.of ![![-1, -(4⁻¹ * x 1)], ![-(4⁻¹ * x 0), -1]] : Matrix (Fin 2) (Fin 2) ℝ)) := by
      refine continuous_matrix ?_
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · exact continuous_const
      · exact (continuous_const.mul hproj1).neg
      · exact (continuous_const.mul hproj0).neg
      · exact continuous_const
    exact (continuous_toEuclideanCLM_real 2).comp hmat
  have hdir : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Filter.Tendsto
          (fun t : ℝ ↦ t⁻¹ • (coupledQuadraticMap (x + t • h) - coupledQuadraticMap x))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (coupledQuadraticOp x (coupledQuadraticMap 0))) := by
    intro x _
    let h : EuclideanSpace ℝ (Fin 2) := -coupledQuadraticMap 0
    have hh_0 : h 0 = 2⁻¹ := by simp [h]
    have hh_1 : h 1 = 2⁻¹ := by simp [h]
    have hh_mem : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (sq_le_sq₀ (norm_nonneg h) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hh_0, hh_1]
      norm_num
    refine ⟨h, hh_mem, ?_⟩
    have hlim_vec : Filter.Tendsto
        (fun t : ℝ ↦ WithLp.toLp 2
          ![h 0 + 4⁻¹ * x 1 * h 1 + 8⁻¹ * t * (h 1) ^ 2,
            h 1 + 4⁻¹ * x 0 * h 0 + 8⁻¹ * t * (h 0) ^ 2])
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (coupledQuadraticOp x (coupledQuadraticMap 0))) := by
      have htarget : coupledQuadraticOp x (coupledQuadraticMap 0) =
          WithLp.toLp 2 ![h 0 + 4⁻¹ * x 1 * h 1 + 8⁻¹ * (0 : ℝ) * (h 1) ^ 2,
            h 1 + 4⁻¹ * x 0 * h 0 + 8⁻¹ * (0 : ℝ) * (h 0) ^ 2] := by
        ext i; revert i; refine Fin.forall_fin_two.mpr ⟨by simp [h], by simp [h]; ring⟩
      rw [htarget]
      have hcont_t : Continuous (fun t : ℝ ↦ WithLp.toLp 2
          ![h 0 + 4⁻¹ * x 1 * h 1 + 8⁻¹ * t * (h 1) ^ 2,
            h 1 + 4⁻¹ * x 0 * h 0 + 8⁻¹ * t * (h 0) ^ 2]) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
          exact continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
      exact (hcont_t.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim_vec.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, coupledQuadraticMap_zero,
        Matrix.cons_val_zero, smul_eq_mul]
      field_simp [ht.ne']; ring
    · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, coupledQuadraticMap_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      field_simp [ht.ne']; ring
  rcases exists_continuous_path_norm_sub_le_euclidean zero_lt_one hF_cont.continuousOn
      hA_cont.continuousOn hdir with ⟨x, hx0, hlip, hcont, hmaps, hest⟩
  rw [residualDeviationSup_coupledQuadraticOp_closedBall] at hest
  have hnn : Real.toNNReal 1 = (1 : NNReal) := by ext; simp
  rw [hnn] at hlip
  exact ⟨hF0_ne, residualDeviationSup_coupledQuadraticOp_closedBall,
    x, hx0, hlip, hcont, hmaps, hest⟩

end CoupledNonlinearBenchmark

end Papers.arxiv_2412_05324

end

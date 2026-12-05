module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roland Becker, Stéphane P. A. Bordas, Franz
   Chouly, Pascal Omnes, "A short perspective on a posteriori error control and adaptive
   discretizations", arXiv:2407.07768, https://arxiv.org/abs/2407.07768, DOI:
   https://doi.org/10.1016/bs.aams.2024.03.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07768.AdaptiveRefinement

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Goal-Oriented Error Estimation, Adaptive Quasi-Optimality, and 1D Finite Element Instantiation

Formalization of Section 2.5 ("The goal-oriented paradigm", ) and Section 3.1
("Optimality of adaptive algorithms") of Becker–Bordas–Chouly–Omnes (`arXiv:2407.07768`),
together with a concrete infinite-dimensional PDE/FEM instantiation on `UnitIntervalL2` and
`unitP1Submodule`:

* Goal-oriented error `|J(u) - J(u_N)|`, dual problem `B(v, z) = J(v)`, exact dual-weighted
  residual representation via `IsCoercive.dwr_error_solutionOfFunctional_sub_galerkinSolution`,
  primal–dual product bounds, and nonlinear DWR remainder bounds.
* Nonlinear approximation class `InApproxClass` (`inf_{dim V_K ≤ N} ‖u - v_K‖ ≤ C N^{-s}` for
  `N ≥ 1`) and quasi-optimality `IsQuasiOptimalAdaptive` (`‖u - u_ℓ‖ ≤ C N(K_ℓ)^{-s}`), with the
  Céa + near-best subspace selection theorem.
* Nestedness `unitP1Submodule_le_of_dvd` (`N₁ + 1 ∣ N₂ + 1 → V_{N₁} ≤ V_{N₂}`),
  dyadic conforming hierarchy `dyadicP1Submodule`, `s = 2` Poisson approximation and Ritz
  quasi-optimality, and a joint non-degenerate intended-domain witness uniting Sections 2.2–3.1.

## Main declarations

* `Papers.arxiv_2407_07768.goalError`
* `Papers.arxiv_2407_07768.IsDualProblemSolution`
* `Papers.arxiv_2407_07768.goalError_eq_abs_weakResidual_sub`
* `Papers.arxiv_2407_07768.goalError_le_dualResidual_mul_dualError`
* `Papers.arxiv_2407_07768.goalError_le_primal_dual_product`
* `Papers.arxiv_2407_07768.bestApproxSet`
* `Papers.arxiv_2407_07768.bestApproxError`
* `Papers.arxiv_2407_07768.InApproxClass`
* `Papers.arxiv_2407_07768.IsQuasiOptimalAdaptive`
* `Papers.arxiv_2407_07768.isQuasiOptimalAdaptive_of_cea_nearBest`
* `Papers.arxiv_2407_07768.unitP1Submodule_le_of_dvd`
* `Papers.arxiv_2407_07768.dyadicP1Submodule`
* `Papers.arxiv_2407_07768.dirichletPoisson_inApproxClass_two`
* `Papers.arxiv_2407_07768.dirichletPoisson_isQuasiOptimalAdaptive_two`
* `Papers.arxiv_2407_07768.exists_joint_paper_pipeline_witness`

## Source correspondence

* `ch1arXiv.tex`:
  * Section 2.5: `goalError`, `IsDualProblemSolution`,
    `goalError_eq_abs_weakResidual_sub`, `goalError_le_dualResidual_mul_dualError`,
    `goalError_le_primal_dual_product`, `goalError_nonlinear_le`
  * Section 3.1 (lines 518–575): `bestApproxSet`, `bestApproxError`, `InApproxClass`,
    `IsQuasiOptimalAdaptive`, `isQuasiOptimalAdaptive_of_cea_nearBest`,
    `dirichletPoisson_inApproxClass_two`, `dirichletPoisson_isQuasiOptimalAdaptive_two`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07768

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Goal-Oriented Error Estimation (Section 2.5) -/

section GoalOriented

/-- Goal-oriented quantity-of-interest error `|J(u) - J(u_N)|`. -/
def goalError {V : Type*} (J : V → ℝ) (u u_N : V) : ℝ := |J u - J u_N|

/-- Definitional unfolding of `goalError`. -/
theorem goalError_def {V : Type*} (J : V → ℝ) (u u_N : V) :
    goalError J u u_N = |J u - J u_N| := rfl

/-- Goal error against `u` itself vanishes. -/
@[simp, grind =]
theorem goalError_self {V : Type*} (J : V → ℝ) (u : V) : goalError J u u = 0 := by
  simp [goalError_def]

/-- Nonnegativity of `goalError`. -/
theorem goalError_nonneg {V : Type*} (J : V → ℝ) (u u_N : V) : 0 ≤ goalError J u u_N :=
  abs_nonneg _

/-- Symmetry of `goalError`. -/
theorem goalError_comm {V : Type*} (J : V → ℝ) (u u_N : V) :
    goalError J u u_N = goalError J u_N u := by
  simp only [goalError_def, abs_sub_comm]

/-- Dual problem solution predicate: `z : W` satisfies `B(v, z) = J(v)` for all `v : V`. -/
def IsDualProblemSolution {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (B : V →L[ℝ] W →L[ℝ] ℝ) (J : StrongDual ℝ V) (z : W) : Prop :=
  ∀ v : V, B v z = J v

/-- Definitional unfolding of `IsDualProblemSolution`. -/
theorem isDualProblemSolution_def {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (B : V →L[ℝ] W →L[ℝ] ℝ) (J : StrongDual ℝ V) (z : W) :
    IsDualProblemSolution B J z = (∀ v : V, B v z = J v) := rfl

/-- Characterization of `IsDualProblemSolution`. -/
@[simp, grind =]
theorem isDualProblemSolution_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (B : V →L[ℝ] W →L[ℝ] ℝ) (J : StrongDual ℝ V) (z : W) :
    IsDualProblemSolution B J z ↔ ∀ v : V, B v z = J v := Iff.rfl

section CoerciveDWR

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- For a coercive bilinear form `B`, `hB.flip.solutionOfFunctional J` solves the dual problem
`IsDualProblemSolution B J`. -/
theorem isDualProblemSolution_flip_solutionOfFunctional {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (J : StrongDual ℝ V) :
    IsDualProblemSolution B J (hB.flip.solutionOfFunctional J) := fun v ↦ by
  simpa only [ContinuousLinearMap.flip_apply] using hB.flip.apply_solutionOfFunctional_eq J v

/-- **Exact dual-weighted residual goal-error identity**: for coercive `B`, primal solution `u`,
discrete Galerkin solution `u_N ∈ V_N`, dual solution `z`, and any discrete test vector `z_N ∈ V_N`,
`|J(u) - J(u_N)| = |weakResidual B ℓ u_N (z - z_N)|`. -/
theorem goalError_eq_abs_weakResidual_sub {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (V_N : Submodule ℝ V) [CompleteSpace V_N] (ℓ J : StrongDual ℝ V)
    {z_N : V} (hz_N : z_N ∈ V_N) :
    goalError J (hB.solutionOfFunctional ℓ) (hB.galerkinSolution V_N ℓ : V) =
      |ContinuousLinearMap.weakResidual B ℓ (hB.galerkinSolution V_N ℓ : V)
        (hB.flip.solutionOfFunctional J - z_N)| := by
  rw [goalError_def, ← J.map_sub]
  exact congrArg abs
    (hB.dwr_error_solutionOfFunctional_sub_galerkinSolution V_N ℓ J hz_N)

/-- **Dual-norm residual × dual-error upper bound** for linear goal functionals:
`|J(u) - J(u_N)| ≤ dualResidualEstimator (fun x ↦ B x) ℓ u_N * discretizationError z z_N`. -/
theorem goalError_le_dualResidual_mul_dualError {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (V_N : Submodule ℝ V) [CompleteSpace V_N] (ℓ J : StrongDual ℝ V)
    {z_N : V} (hz_N : z_N ∈ V_N) :
    goalError J (hB.solutionOfFunctional ℓ) (hB.galerkinSolution V_N ℓ : V) ≤
      dualResidualEstimator (fun x ↦ B x) ℓ (hB.galerkinSolution V_N ℓ : V) *
        discretizationError (hB.flip.solutionOfFunctional J) z_N := by
  rw [goalError_eq_abs_weakResidual_sub hB V_N ℓ J hz_N,
    dualResidualEstimator_eq_norm_weakResidual, discretizationError_def]
  exact (ContinuousLinearMap.weakResidual B ℓ (hB.galerkinSolution V_N ℓ : V)).le_opNorm _

/-- **Primal–dual estimator product bound** (Mommer–Stevenson form): if primal and dual errors are
bounded by `C_p * η_p` and `C_d * η_d` (`0 ≤ C_p, η_p`), then
`|J(u) - J(u_N)| ≤ (‖B‖ * C_p * C_d) * (η_p * η_d)`. -/
theorem goalError_le_primal_dual_product {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (V_N : Submodule ℝ V) [CompleteSpace V_N] (ℓ J : StrongDual ℝ V)
    {z_N : V} (hz_N : z_N ∈ V_N) {C_p η_p C_d η_d : ℝ}
    (hCp : 0 ≤ C_p) (hηp : 0 ≤ η_p)
    (hp : discretizationError (hB.solutionOfFunctional ℓ) (hB.galerkinSolution V_N ℓ : V) ≤
      C_p * η_p)
    (hd : discretizationError (hB.flip.solutionOfFunctional J) z_N ≤ C_d * η_d) :
    goalError J (hB.solutionOfFunctional ℓ) (hB.galerkinSolution V_N ℓ : V) ≤
      (‖B‖ * C_p * C_d) * (η_p * η_d) := by
  have h1 := goalError_le_dualResidual_mul_dualError hB V_N ℓ J hz_N
  have hres := dualResidualEstimator_le_opNorm_mul_discretizationError B ℓ
    (isWeakProblemSolution_solutionOfFunctional hB ℓ) (hB.galerkinSolution V_N ℓ : V)
  have hres_le : dualResidualEstimator (fun x ↦ B x) ℓ (hB.galerkinSolution V_N ℓ : V) ≤
      ‖B‖ * (C_p * η_p) :=
    hres.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg B))
  calc goalError J (hB.solutionOfFunctional ℓ) (hB.galerkinSolution V_N ℓ : V)
      ≤ dualResidualEstimator (fun x ↦ B x) ℓ (hB.galerkinSolution V_N ℓ : V) *
          discretizationError (hB.flip.solutionOfFunctional J) z_N := h1
    _ ≤ (‖B‖ * (C_p * η_p)) * (C_d * η_d) :=
        mul_le_mul hres_le hd (discretizationError_nonneg _ _) (by positivity)
    _ = (‖B‖ * C_p * C_d) * (η_p * η_d) := by ring

end CoerciveDWR

section NonlinearDWR

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Nonlinear goal-oriented error bound** via
`ContinuousLinearMap.abs_dwr_nonlinear_remainder_le`. -/
theorem goalError_nonlinear_le {J : V → ℝ} {res : V → V → ℝ} {u u_N z : V}
    {dJ dRes : V → StrongDual ℝ V} {M_J M_R : ℝ}
    (hres : res u z = 0) (hdual : dRes u = -dJ u)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt J (dJ (u + t • (u_N - u))) (u + t • (u_N - u)))
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun x ↦ res x z) (dRes (u + t • (u_N - u))) (u + t • (u_N - u)))
    (hlipJ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖dJ (u + t • (u_N - u)) - dJ u‖ ≤ M_J * ‖(u + t • (u_N - u)) - u‖)
    (hlipR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖dRes (u + t • (u_N - u)) - dRes u‖ ≤ M_R * ‖(u + t • (u_N - u)) - u‖) :
    goalError J u u_N ≤ |res u_N z| + ((M_J + M_R) / 2) * ‖u - u_N‖ ^ 2 := by
  rw [goalError_def, ContinuousLinearMap.dwr_nonlinear_error_split J res u u_N z]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    (ContinuousLinearMap.abs_dwr_nonlinear_remainder_le hres hdual hJ hR hlipJ hlipR))

end NonlinearDWR

end GoalOriented

/-! ### 2. Approximation Classes and Quasi-Optimal Adaptive Convergence (Section 3.1) -/

section Optimality

section SubspaceApprox

variable {ι V : Type*} [NormedAddCommGroup V] [Module ℝ V]

/-- Set of achievable approximation distances `‖u - v‖` across all discrete spaces `spaceOf K`
satisfying the DOF budget `dimOf K ≤ N`. -/
def bestApproxSet (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (N : ℕ) : Set ℝ :=
  { d : ℝ | ∃ K : ι, dimOf K ≤ N ∧ ∃ v ∈ spaceOf K, d = ‖u - v‖ }

/-- Definitional unfolding of `bestApproxSet`. -/
theorem bestApproxSet_def (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (N : ℕ) :
    bestApproxSet u dimOf spaceOf N =
      { d : ℝ | ∃ K : ι, dimOf K ≤ N ∧ ∃ v ∈ spaceOf K, d = ‖u - v‖ } := rfl

/-- Best approximation error `inf_{v_K ∈ V_K, N(K) ≤ N} ‖u - v_K‖`. -/
noncomputable def bestApproxError (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V)
    (N : ℕ) : ℝ :=
  sInf (bestApproxSet u dimOf spaceOf N)

/-- Definitional unfolding of `bestApproxError`. -/
theorem bestApproxError_def (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (N : ℕ) :
    bestApproxError u dimOf spaceOf N = sInf (bestApproxSet u dimOf spaceOf N) := rfl

/-- `bestApproxSet` is bounded below by `0`. -/
theorem bddBelow_bestApproxSet (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (N : ℕ) :
    BddBelow (bestApproxSet u dimOf spaceOf N) :=
  ⟨0, by rintro d ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩

/-- Every element `v ∈ spaceOf K` with `dimOf K ≤ N` bounds `bestApproxError` from above. -/
theorem bestApproxError_le_norm_sub {u : V} {dimOf : ι → ℕ} {spaceOf : ι → Submodule ℝ V} {N : ℕ}
    {K : ι} (hK : dimOf K ≤ N) {v : V} (hv : v ∈ spaceOf K) :
    bestApproxError u dimOf spaceOf N ≤ ‖u - v‖ :=
  csInf_le (bddBelow_bestApproxSet u dimOf spaceOf N) ⟨K, hK, v, hv, rfl⟩

/-- If `K` satisfies `dimOf K ≤ N`, then `bestApproxError ≤ Metric.infDist u (spaceOf K)`. -/
theorem bestApproxError_le_infDist {u : V} {dimOf : ι → ℕ} {spaceOf : ι → Submodule ℝ V} {N : ℕ}
    {K : ι} (hK : dimOf K ≤ N) :
    bestApproxError u dimOf spaceOf N ≤ Metric.infDist u (spaceOf K : Set V) := by
  refine Metric.le_infDist ⟨0, (spaceOf K).zero_mem⟩ |>.mpr fun v hv ↦ ?_
  rw [dist_eq_norm]
  exact bestApproxError_le_norm_sub hK hv

/-- Nonlinear approximation class `u ∈ A^s`: `0 < s` and there exists `C > 0` such that for every
DOF budget `N ≥ 1`, the best-approximation set is nonempty and
`bestApproxError u dimOf spaceOf N ≤ C * N ^ (-s)`. -/
def InApproxClass (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (s : ℝ) : Prop :=
  0 < s ∧ ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
    (bestApproxSet u dimOf spaceOf N).Nonempty ∧
      bestApproxError u dimOf spaceOf N ≤ C * (N : ℝ) ^ (-s)

/-- Definitional unfolding of `InApproxClass`. -/
theorem inApproxClass_def (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (s : ℝ) :
    InApproxClass u dimOf spaceOf s =
      (0 < s ∧ ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
        (bestApproxSet u dimOf spaceOf N).Nonempty ∧
          bestApproxError u dimOf spaceOf N ≤ C * (N : ℝ) ^ (-s)) := rfl

/-- Characterization of `InApproxClass`. -/
@[simp, grind =]
theorem inApproxClass_iff (u : V) (dimOf : ι → ℕ) (spaceOf : ι → Submodule ℝ V) (s : ℝ) :
    InApproxClass u dimOf spaceOf s ↔
      0 < s ∧ ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
        (bestApproxSet u dimOf spaceOf N).Nonempty ∧
          bestApproxError u dimOf spaceOf N ≤ C * (N : ℝ) ^ (-s) := Iff.rfl

end SubspaceApprox

section QuasiOptimal

variable {ι V : Type*} [NormedAddCommGroup V]

/-- Quasi-optimality of an adaptive sequence `(uSeq ℓ)` with degree-of-freedom counts `(N_dof ℓ)`
at rate `s > 0`: there exists `C > 0` such that `‖u - uSeq ℓ‖ ≤ C * (N_dof ℓ) ^ (-s)` whenever
`1 ≤ N_dof ℓ`. -/
def IsQuasiOptimalAdaptive (u : V) (N_dof : ℕ → ℕ) (uSeq : ℕ → V) (s : ℝ) : Prop :=
  0 < s ∧ ∃ C > 0, ∀ ℓ : ℕ, 1 ≤ N_dof ℓ → ‖u - uSeq ℓ‖ ≤ C * (N_dof ℓ : ℝ) ^ (-s)

/-- Definitional unfolding of `IsQuasiOptimalAdaptive`. -/
theorem isQuasiOptimalAdaptive_def (u : V) (N_dof : ℕ → ℕ) (uSeq : ℕ → V) (s : ℝ) :
    IsQuasiOptimalAdaptive u N_dof uSeq s =
      (0 < s ∧ ∃ C > 0, ∀ ℓ : ℕ, 1 ≤ N_dof ℓ → ‖u - uSeq ℓ‖ ≤ C * (N_dof ℓ : ℝ) ^ (-s)) := rfl

/-- Characterization of `IsQuasiOptimalAdaptive`. -/
@[simp, grind =]
theorem isQuasiOptimalAdaptive_iff (u : V) (N_dof : ℕ → ℕ) (uSeq : ℕ → V) (s : ℝ) :
    IsQuasiOptimalAdaptive u N_dof uSeq s ↔
      0 < s ∧ ∃ C > 0, ∀ ℓ : ℕ, 1 ≤ N_dof ℓ → ‖u - uSeq ℓ‖ ≤ C * (N_dof ℓ : ℝ) ^ (-s) := Iff.rfl

/-- **Quasi-optimality via Céa's lemma and near-best mesh selection**: if `u ∈ InApproxClass s`
and the adaptive spaces `(spaceOf (K_ℓ))` are complete subspaces attaining within a constant factor
`κ > 0` of `bestApproxError`, then the coercive Galerkin sequence `u_ℓ = P_{V_{K_ℓ}} u` is
quasi-optimal at rate `s`. -/
theorem isQuasiOptimalAdaptive_of_cea_nearBest {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : H, α * ‖v‖ ^ 2 ≤ B v v) {u : H} {dimOf : ι → ℕ}
    {spaceOf : ι → Submodule ℝ H} {s κ : ℝ} (hκ : 0 < κ)
    (happ : InApproxClass u dimOf spaceOf s)
    (KSeq : ℕ → ι) (hcomp : ∀ ℓ : ℕ, CompleteSpace (spaceOf (KSeq ℓ)))
    (hnear : ∀ ℓ : ℕ, 1 ≤ dimOf (KSeq ℓ) →
      Metric.infDist u (spaceOf (KSeq ℓ) : Set H) ≤
        κ * bestApproxError u dimOf spaceOf (dimOf (KSeq ℓ))) :
    IsQuasiOptimalAdaptive u (fun ℓ ↦ dimOf (KSeq ℓ))
      (fun ℓ ↦ hB.galerkinProjector (spaceOf (KSeq ℓ)) u) s := by
  obtain ⟨hs, C, hC, hbest⟩ := happ
  have hBpos : 0 < max ‖B‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨hs, (max ‖B‖ 1 / α) * κ * C, by positivity, fun ℓ hN ↦ ?_⟩
  have hcea := hB.norm_sub_galerkinProjector_le_mul_infDist (spaceOf (KSeq ℓ)) hα hcoer u
  have hcea' : ‖u - hB.galerkinProjector (spaceOf (KSeq ℓ)) u‖ ≤
      (max ‖B‖ 1 / α) * Metric.infDist u (spaceOf (KSeq ℓ) : Set H) :=
    hcea.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hα.le) Metric.infDist_nonneg)
  have hstep1 := hcea'.trans (mul_le_mul_of_nonneg_left (hnear ℓ hN) (by positivity))
  have hstep2 := hstep1.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbest (dimOf (KSeq ℓ)) hN).2 hκ.le)
      (by positivity))
  simpa only [mul_assoc] using hstep2

end QuasiOptimal

end Optimality

/-! ### 3. Concrete 1D Poisson / `P_1` Finite Element Instantiation (`UnitIntervalL2`) -/

section Concrete1DPoisson

/-- **Subdivision inclusion for uniform `P_1` spaces**: whenever `N₁ + 1 ∣ N₂ + 1`, every coarse
conforming `P_1` element in `unitP1Submodule N₁` lies in `unitP1Submodule N₂`. -/
theorem unitP1Submodule_le_of_dvd {N₁ N₂ : ℕ} (hdvd : N₁ + 1 ∣ N₂ + 1) :
    unitP1Submodule N₁ ≤ unitP1Submodule N₂ := by
  rw [unitP1Submodule_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    rw [hm', mul_zero] at hm
    omega
  let φ : ℝ → ℝ := Real.hatBasisFun 0 1 (N₁ + 1) (j.1 + 1)
  have hφ_mem : φ ∈ Real.homogP1Submodule 0 1 (N₁ + 1) :=
    Real.hatBasisFun_mem_homogP1Submodule 0 1 (N₁ + 1) (Nat.succ_pos j.1) (Nat.succ_lt_succ j.isLt)
  have hφ_repro : Real.globalP1Interp 0 1 (N₁ + 1) φ = φ :=
    Real.globalP1Interp_eq_self_of_mem_homogP1Submodule zero_lt_one hφ_mem
  have hφ0 : φ 0 = 0 := by rw [← hφ_repro, Real.globalP1Interp_left zero_lt_one]
  have hφ1 : φ 1 = 0 := by rw [← hφ_repro, Real.globalP1Interp_right zero_lt_one]
  have hfine_repro : ∀ x ∈ Icc (0 : ℝ) 1, Real.globalP1Interp 0 1 (N₂ + 1) φ x = φ x := by
    intro x hx
    have hN₂ : 1 ≤ N₂ + 1 := Nat.succ_pos N₂
    have hstep2_pos : 0 < Real.uniformMeshStep 0 1 (N₂ + 1) :=
      Real.uniformMeshStep_pos zero_lt_one hN₂
    let r_nat := min N₂ (Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1)))
    have hr1 : 1 ≤ r_nat + 1 := Nat.succ_pos _
    have hrN : r_nat + 1 ≤ N₂ + 1 := Nat.succ_le_succ (min_le_left _ _)
    have hx_cell : x ∈ Icc (Real.uniformMeshNode 0 1 (N₂ + 1) r_nat)
        (Real.uniformMeshNode 0 1 (N₂ + 1) (r_nat + 1)) := by
      have hdiv_nn : 0 ≤ x / Real.uniformMeshStep 0 1 (N₂ + 1) := div_nonneg hx.1 hstep2_pos.le
      by_cases htop : N₂ ≤ Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1))
      · have hr_eq : r_nat = N₂ := min_eq_left htop
        rw [hr_eq]
        constructor
        · rw [Real.uniformMeshNode_def, zero_add]
          have hle_fl : (N₂ : ℝ) ≤ Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1)) :=
            Nat.cast_le.mpr htop
          have hfl_le : (Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1)) : ℝ) ≤
              x / Real.uniformMeshStep 0 1 (N₂ + 1) := Nat.floor_le hdiv_nn
          exact (mul_le_mul_of_nonneg_right (hle_fl.trans hfl_le) hstep2_pos.le).trans_eq
            (div_mul_cancel₀ x hstep2_pos.ne')
        · rw [Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N₂)]; exact hx.2
      · have hlt_top : Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1)) < N₂ := not_le.mp htop
        have hr_eq : r_nat = Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1)) :=
          min_eq_right hlt_top.le
        rw [hr_eq, Real.uniformMeshNode_def, Real.uniformMeshNode_def, zero_add, zero_add]
        constructor
        · exact (mul_le_mul_of_nonneg_right (Nat.floor_le hdiv_nn) hstep2_pos.le).trans_eq
            (div_mul_cancel₀ x hstep2_pos.ne')
        · have hlt_fl : x / Real.uniformMeshStep 0 1 (N₂ + 1) <
              (Nat.floor (x / Real.uniformMeshStep 0 1 (N₂ + 1)) : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [Nat.cast_add, Nat.cast_one]
          exact (mul_lt_mul_of_pos_right hlt_fl hstep2_pos).le.trans_eq'
            (div_mul_cancel₀ x hstep2_pos.ne')
    have hfine_loc := Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one hN₂ hφ0 hφ1
      hr1 hrN (by simpa only [Nat.add_sub_cancel] using hx_cell)
    simp only [Nat.add_sub_cancel] at hfine_loc
    let q_nat : ℕ := r_nat / m
    have hqN : q_nat + 1 ≤ N₁ + 1 := by
      have hr_lt : r_nat < (N₁ + 1) * m := by rw [← hm]; exact Nat.lt_succ_of_le (min_le_left _ _)
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hnode_rel : ∀ k : ℕ,
        Real.uniformMeshNode 0 1 (N₁ + 1) k = Real.uniformMeshNode 0 1 (N₂ + 1) (m * k) := by
      intro k
      rw [Real.uniformMeshNode_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def,
        Real.uniformMeshStep_def, hm]
      push_cast; field_simp
    have hq_left : Real.uniformMeshNode 0 1 (N₁ + 1) q_nat ≤
        Real.uniformMeshNode 0 1 (N₂ + 1) r_nat := by
      rw [hnode_rel]
      exact Real.uniformMeshNode_mono zero_le_one (N₂ + 1) (Nat.mul_div_le r_nat m)
    have hq_right : Real.uniformMeshNode 0 1 (N₂ + 1) (r_nat + 1) ≤
        Real.uniformMeshNode 0 1 (N₁ + 1) (q_nat + 1) := by
      rw [hnode_rel]
      refine Real.uniformMeshNode_mono zero_le_one (N₂ + 1) ?_
      change r_nat + 1 ≤ m * (r_nat / m + 1)
      have hdiv : r_nat < m * (r_nat / m + 1) := by
        have := Nat.lt_div_mul_add (a := r_nat) (by omega : 0 < m)
        linarith [mul_comm (r_nat / m) m]
      exact hdiv
    have hcoarse_affine : ∃ c₀ c₁ : ℝ, ∀ t ∈ Icc (Real.uniformMeshNode 0 1 (N₂ + 1) r_nat)
        (Real.uniformMeshNode 0 1 (N₂ + 1) (r_nat + 1)), φ t = c₀ + c₁ * t := by
      let a₀ := Real.uniformMeshNode 0 1 (N₁ + 1) q_nat
      let b₀ := Real.uniformMeshNode 0 1 (N₁ + 1) (q_nat + 1)
      let slope := (φ b₀ - φ a₀) / (b₀ - a₀)
      refine ⟨φ a₀ - slope * a₀, slope, fun t ht ↦ ?_⟩
      have ht_coarse : t ∈ Icc a₀ b₀ := ⟨hq_left.trans ht.1, ht.2.trans hq_right⟩
      have hcoarse := Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos N₁)
        hφ0 hφ1 (j := q_nat + 1) (Nat.succ_pos q_nat) hqN
        (by simpa only [Nat.add_sub_cancel] using ht_coarse)
      simp only [Nat.add_sub_cancel] at hcoarse
      have ht_eq : φ t = Real.globalP1Interp 0 1 N₁.succ φ t := (congrFun hφ_repro t).symm
      rw [ht_eq, hcoarse, Real.endpointLinearInterp_def]
      change φ a₀ + slope * (t - a₀) = (φ a₀ - slope * a₀) + slope * t
      ring
    obtain ⟨c₀, c₁, hc⟩ := hcoarse_affine
    let a₂ := Real.uniformMeshNode 0 1 (N₂ + 1) r_nat
    let b₂ := Real.uniformMeshNode 0 1 (N₂ + 1) (r_nat + 1)
    have ha₂ : a₂ ∈ Icc a₂ b₂ := ⟨le_rfl, (Real.uniformMeshNode_strictMono zero_lt_one hN₂
      (Nat.lt_succ_self r_nat)).le⟩
    have hb₂ : b₂ ∈ Icc a₂ b₂ := ⟨(Real.uniformMeshNode_strictMono zero_lt_one hN₂
      (Nat.lt_succ_self r_nat)).le, le_rfl⟩
    have hcongr_ep : Real.endpointLinearInterp a₂ b₂ φ x =
        Real.endpointLinearInterp a₂ b₂ (fun t ↦ c₀ + c₁ * t) x := by
      simp only [Real.endpointLinearInterp_def, hc a₂ ha₂, hc b₂ hb₂]
    rw [hfine_loc, hcongr_ep, Real.endpointLinearInterp_affine
      (Real.uniformMeshNode_strictMono zero_lt_one hN₂ (Nat.lt_succ_self r_nat)).ne, hc x hx_cell]
  have hmem_L2 : (unitP1HatL2 N₁ j : UnitIntervalL2) = (unitP1InterpL2 N₂ φ : UnitIntervalL2) := by
    rw [coe_unitP1InterpL2_eq_toLp, unitP1HatL2_def, MemLp.toLp_eq_toLp_iff]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦ (hfine_repro x ⟨hx.1.le, hx.2.le⟩).symm
  rw [hmem_L2]
  exact (unitP1InterpL2 N₂ φ).2

/-- Dyadic conforming `P_1` subspace hierarchy
`dyadicP1Submodule ℓ := unitP1Submodule (2 ^ (ℓ + 1) - 1)` in `UnitIntervalL2 = L^2((0, 1))`,
with `2 ^ (ℓ + 1)` uniform elements and `2 ^ (ℓ + 1) - 1` interior degrees of freedom. -/
noncomputable def dyadicP1Submodule (ℓ : ℕ) : Submodule ℝ UnitIntervalL2 :=
  unitP1Submodule (2 ^ (ℓ + 1) - 1)

/-- Definitional unfolding of `dyadicP1Submodule`. -/
theorem dyadicP1Submodule_def (ℓ : ℕ) :
    dyadicP1Submodule ℓ = unitP1Submodule (2 ^ (ℓ + 1) - 1) := rfl

/-- Completeness of `dyadicP1Submodule ℓ` in `UnitIntervalL2`. -/
instance instCompleteSpace_dyadicP1Submodule (ℓ : ℕ) : CompleteSpace (dyadicP1Submodule ℓ) :=
  instCompleteSpace_unitP1Submodule (2 ^ (ℓ + 1) - 1)

/-- Exact degree-of-freedom dimension `dim(dyadicP1Submodule ℓ) = 2 ^ (ℓ + 1) - 1 ≥ 1`. -/
theorem finrank_dyadicP1Submodule (ℓ : ℕ) :
    Module.finrank ℝ (dyadicP1Submodule ℓ) = 2 ^ (ℓ + 1) - 1 ∧
      1 ≤ Module.finrank ℝ (dyadicP1Submodule ℓ) := by
  have hdim : Module.finrank ℝ (dyadicP1Submodule ℓ) = 2 ^ (ℓ + 1) - 1 :=
    finrank_unitP1Submodule (2 ^ (ℓ + 1) - 1)
  have hpow : 2 ≤ 2 ^ (ℓ + 1) := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos ℓ)
  exact ⟨hdim, by omega⟩

/-- Nestedness of the dyadic conforming `P_1` finite element hierarchy:
`dyadicP1Submodule ℓ ≤ dyadicP1Submodule (ℓ + 1)`. -/
theorem dyadicP1Submodule_le_succ (ℓ : ℕ) :
    dyadicP1Submodule ℓ ≤ dyadicP1Submodule (ℓ + 1) := by
  refine unitP1Submodule_le_of_dvd ?_
  have hpow1 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow2 : 1 ≤ 2 ^ (ℓ + 2) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.sub_add_cancel hpow1, Nat.sub_add_cancel hpow2, pow_succ]
  exact dvd_mul_right _ 2

/-- Monotonicity of `dyadicP1Submodule` across refinement levels. -/
theorem monotone_dyadicP1Submodule : Monotone dyadicP1Submodule :=
  monotone_nat_of_le_succ dyadicP1Submodule_le_succ

/-- **1D Poisson `s = 2` approximation class**: for any `w ∈ L^2((0, 1))`, the exact Dirichlet
Poisson solution `u = Λ⁻¹ w` belongs to `InApproxClass` at rate `s = 2` with respect to the
uniform `P_1` subspaces `unitP1Submodule`. -/
theorem dirichletPoisson_inApproxClass_two (w : UnitIntervalL2) :
    InApproxClass (dirichletLaplacianInv w) (fun N : ℕ ↦ N) unitP1Submodule 2 := by
  refine ⟨by norm_num, max ‖w‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun N hN ↦ ?_⟩
  let rN : UnitIntervalL2 := (unitP1LaplacianInv N (unitP1Proj N w) : UnitIntervalL2)
  have hrN_mem : rN ∈ unitP1Submodule N := (unitP1LaplacianInv N (unitP1Proj N w)).2
  have hne : (bestApproxSet (dirichletLaplacianInv w) (fun N : ℕ ↦ N) unitP1Submodule N).Nonempty :=
    ⟨‖dirichletLaplacianInv w - rN‖, N, le_rfl, rN, hrN_mem, rfl⟩
  have hbound : ‖dirichletLaplacianInv w - rN‖ ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ‖w‖ := by
    rw [norm_sub_rev]
    exact norm_unitP1LaplacianInv_unitP1Proj_sub_dirichletLaplacianInv_le N w
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_le : (1 / ((N : ℝ) + 1)) ^ 2 ≤ (N : ℝ) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
      ← one_div]
    have h1 : (1 / ((N : ℝ) + 1)) ≤ 1 / (N : ℝ) := by
      gcongr; linarith
    simpa only [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) h1 2
  have hrate : ‖dirichletLaplacianInv w - rN‖ ≤ max ‖w‖ 1 * (N : ℝ) ^ (-2 : ℝ) := by
    calc ‖dirichletLaplacianInv w - rN‖ ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ‖w‖ := hbound
      _ ≤ (N : ℝ) ^ (-2 : ℝ) * max ‖w‖ 1 :=
          mul_le_mul hinv_le (le_max_left _ _) (norm_nonneg w) (by positivity)
      _ = max ‖w‖ 1 * (N : ℝ) ^ (-2 : ℝ) := mul_comm _ _
  exact ⟨hne, (bestApproxError_le_norm_sub (le_rfl) hrN_mem).trans hrate⟩

/-- **1D Poisson `s = 2` adaptive quasi-optimality**: along the nested dyadic `P_1` hierarchy
`dyadicP1Submodule ℓ`, the Ritz solutions `r_ℓ = Λ_{N_ℓ}⁻¹ (P_{N_ℓ} w)` converge at the optimal
rate `O((dim V_ℓ)^{-2})`. -/
theorem dirichletPoisson_isQuasiOptimalAdaptive_two (w : UnitIntervalL2) :
    IsQuasiOptimalAdaptive (dirichletLaplacianInv w)
      (fun ℓ ↦ Module.finrank ℝ (dyadicP1Submodule ℓ))
      (fun ℓ ↦ (unitP1LaplacianInv (2 ^ (ℓ + 1) - 1) (unitP1Proj (2 ^ (ℓ + 1) - 1) w) :
        UnitIntervalL2)) 2 := by
  refine ⟨by norm_num, max ‖w‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ℓ _ ↦ ?_⟩
  set N := 2 ^ (ℓ + 1) - 1
  have hdim : Module.finrank ℝ (dyadicP1Submodule ℓ) = N := (finrank_dyadicP1Submodule ℓ).1
  have hN1 : 1 ≤ N := by rw [← hdim]; exact (finrank_dyadicP1Submodule ℓ).2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hbound : ‖dirichletLaplacianInv w -
      (unitP1LaplacianInv N (unitP1Proj N w) : UnitIntervalL2)‖ ≤
      (1 / ((N : ℝ) + 1)) ^ 2 * ‖w‖ := by
    rw [norm_sub_rev]
    exact norm_unitP1LaplacianInv_unitP1Proj_sub_dirichletLaplacianInv_le N w
  have hinv_le : (1 / ((N : ℝ) + 1)) ^ 2 ≤ (N : ℝ) ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
      ← one_div]
    have h1 : (1 / ((N : ℝ) + 1)) ≤ 1 / (N : ℝ) := by gcongr; linarith
    simpa only [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) h1 2
  dsimp only
  rw [hdim]
  calc ‖dirichletLaplacianInv w - (unitP1LaplacianInv N (unitP1Proj N w) : UnitIntervalL2)‖
      ≤ (1 / ((N : ℝ) + 1)) ^ 2 * ‖w‖ := hbound
    _ ≤ (N : ℝ) ^ (-2 : ℝ) * max ‖w‖ 1 :=
        mul_le_mul hinv_le (le_max_left _ _) (norm_nonneg w) (by positivity)
    _ = max ‖w‖ 1 * (N : ℝ) ^ (-2 : ℝ) := mul_comm _ _

/-- **Joint intended-domain non-vacuity witness** on `UnitIntervalL2 = L^2((0, 1))` and the
nested conforming `P_1` hierarchy `dyadicP1Submodule`, simultaneously realizing:
1. Continuous and discrete weak problems
   (`B = innerₗ`, `u = dirichletLaplacianInv (dirichletSineL2 0)`),
2. Guaranteed `C = 1` dual-norm residual reliability and unit effectivity index `eff = 1`,
3. Nested Galerkin orthogonality and Pythagorean error reduction
   (`e_{ℓ+1}^2 = e_ℓ^2 - ‖u_{ℓ+1} - u_ℓ‖^2`),
4. Exact linear goal-oriented DWR representation
   (`goalError J u u_ℓ = |weakResidual B L u_ℓ (z - z_ℓ)|`),
5. Nonlinear approximation membership `InApproxClass` and quasi-optimality at rate `s = 2`. -/
theorem exists_joint_paper_pipeline_witness :
    ∃ (B : UnitIntervalL2 →L[ℝ] UnitIntervalL2 →L[ℝ] ℝ)
      (L J : StrongDual ℝ UnitIntervalL2)
      (u : UnitIntervalL2)
      (uSeq : ℕ → UnitIntervalL2),
      IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ L y) u ∧
      (∀ ℓ : ℕ, IsDiscretePetrovGalerkinSolution (dyadicP1Submodule ℓ) (dyadicP1Submodule ℓ)
        (fun x y ↦ B x y) (fun y ↦ L y) (uSeq ℓ)) ∧
      IsGuaranteedUpperBound UnitIntervalL2 {u} dyadicP1Submodule
        (fun _ v ↦ dualResidualEstimator (fun x ↦ B x) L v) ∧
      (∀ ℓ : ℕ, ‖u - uSeq (ℓ + 1)‖ ^ 2 = ‖u - uSeq ℓ‖ ^ 2 - ‖uSeq (ℓ + 1) - uSeq ℓ‖ ^ 2) ∧
      (∀ ℓ : ℕ, ∀ z_N ∈ dyadicP1Submodule ℓ,
        goalError J u (uSeq ℓ) =
          |ContinuousLinearMap.weakResidual B L (uSeq ℓ) (u - z_N)|) ∧
      InApproxClass u (fun N : ℕ ↦ N) unitP1Submodule 2 ∧
      IsQuasiOptimalAdaptive u (fun ℓ ↦ Module.finrank ℝ (dyadicP1Submodule ℓ))
        (fun ℓ ↦ (unitP1LaplacianInv (2 ^ (ℓ + 1) - 1)
          (unitP1Proj (2 ^ (ℓ + 1) - 1) (dirichletSineL2 0)) : UnitIntervalL2)) 2 := by
  let w : UnitIntervalL2 := dirichletSineL2 0
  let u : UnitIntervalL2 := dirichletLaplacianInv w
  let B : UnitIntervalL2 →L[ℝ] UnitIntervalL2 →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ UnitIntervalL2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.id ℝ UnitIntervalL2)
  let L : StrongDual ℝ UnitIntervalL2 := InnerProductSpace.toDual ℝ UnitIntervalL2 u
  let uSeq : ℕ → UnitIntervalL2 := fun ℓ ↦ (unitP1Proj (2 ^ (ℓ + 1) - 1) u : UnitIntervalL2)
  have hB : IsCoercive B := ⟨1, one_pos, fun v ↦ by
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ
    rw [one_mul, ← sq, real_inner_self_eq_norm_sq]⟩
  have hsol : ∀ v : UnitIntervalL2, B u v = L v := fun _ ↦ rfl
  have hu_eq : u = hB.solutionOfFunctional L := hB.eq_solutionOfFunctional hsol
  have huSeq_eq : ∀ ℓ : ℕ,
      uSeq ℓ = (hB.galerkinSolution (dyadicP1Submodule ℓ) L : UnitIntervalL2) :=
    fun ℓ ↦ by
      refine congrArg Subtype.val (hB.eq_galerkinSolution (dyadicP1Submodule ℓ) fun v hv ↦ ?_)
      change ⟪(unitP1Proj (2 ^ (ℓ + 1) - 1) u : UnitIntervalL2), v⟫_ℝ = ⟪u, v⟫_ℝ
      exact inner_unitP1Proj_eq (2 ^ (ℓ + 1) - 1) u ⟨v, hv⟩
  have hguar : IsGuaranteedUpperBound UnitIntervalL2 {u} dyadicP1Submodule
      (fun _ v ↦ dualResidualEstimator (fun x ↦ B x) L v) := by
    refine ⟨one_pos, fun _ _ hu_mem v _ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hu_mem
    subst hu_mem
    dsimp only
    rw [one_mul]
    have hdual_eq : dualResidualEstimator (fun x ↦ B x) L v =
        dualResidualEstimator
          (fun x : UnitIntervalL2 ↦ (InnerProductSpace.toDual ℝ UnitIntervalL2 x :
            StrongDual ℝ UnitIntervalL2)) L v := rfl
    rw [hdual_eq, dualResidualEstimator_toDual_eq_discretizationError L (fun _ ↦ rfl) v]
  have hpyth : ∀ ℓ : ℕ,
      ‖u - uSeq (ℓ + 1)‖ ^ 2 = ‖u - uSeq ℓ‖ ^ 2 - ‖uSeq (ℓ + 1) - uSeq ℓ‖ ^ 2 := by
    intro ℓ
    refine error_sq_succ_eq_sub_of_inner_eq_zero ?_
    have hdiff_mem : uSeq (ℓ + 1) - uSeq ℓ ∈ unitP1Submodule (2 ^ (ℓ + 1 + 1) - 1) := by
      rw [← dyadicP1Submodule_def]
      exact (dyadicP1Submodule (ℓ + 1)).sub_mem (unitP1Proj _ u).2
        (dyadicP1Submodule_le_succ ℓ (unitP1Proj _ u).2)
    have hproj := inner_unitP1Proj_eq (2 ^ (ℓ + 1 + 1) - 1) u ⟨uSeq (ℓ + 1) - uSeq ℓ, hdiff_mem⟩
    change ⟪(unitP1Proj (2 ^ (ℓ + 1 + 1) - 1) u : UnitIntervalL2),
      uSeq (ℓ + 1) - uSeq ℓ⟫_ℝ = ⟪u, uSeq (ℓ + 1) - uSeq ℓ⟫_ℝ at hproj
    rw [inner_sub_left]
    change ⟪u, uSeq (ℓ + 1) - uSeq ℓ⟫_ℝ - ⟪(unitP1Proj (2 ^ (ℓ + 1 + 1) - 1) u : UnitIntervalL2),
      uSeq (ℓ + 1) - uSeq ℓ⟫_ℝ = 0
    rw [hproj, sub_self]
  have hdwr : ∀ ℓ : ℕ, ∀ z_N ∈ dyadicP1Submodule ℓ,
      goalError L u (uSeq ℓ) = |ContinuousLinearMap.weakResidual B L (uSeq ℓ) (u - z_N)| := by
    intro ℓ z_N hz_N
    have hflip : u = hB.flip.solutionOfFunctional L :=
      hB.flip.eq_solutionOfFunctional fun v ↦ by
        change ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ
        exact real_inner_comm u v
    rw [huSeq_eq ℓ]
    have hd := goalError_eq_abs_weakResidual_sub hB (dyadicP1Submodule ℓ) L L hz_N
    rwa [← hu_eq, ← hflip] at hd
  exact ⟨B, L, L, u, uSeq, hsol,
    fun ℓ ↦ ⟨(unitP1Proj _ u).2, fun v hv ↦ inner_unitP1Proj_eq _ u ⟨v, hv⟩⟩,
    hguar, hpyth, hdwr,
    dirichletPoisson_inApproxClass_two w,
    dirichletPoisson_isQuasiOptimalAdaptive_two w⟩

end Concrete1DPoisson

end Papers.arxiv_2407_07768

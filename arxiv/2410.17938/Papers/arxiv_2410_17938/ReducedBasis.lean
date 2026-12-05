module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evie Nielen, Oliver Tse, Karen Veroy,
   "Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional
   Parameters", arXiv:2410.17938, https://arxiv.org/abs/2410.17938. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2410_17938.CopGsm

/-!
# Reduced Basis Method (RBM) as a Configuration Optimization Problem

Complete, `sorry`-free formalization of Section 1 (Example 1) and
Section 4.1 (`Reduced_Basis_Method.tex`) of Evie Nielen, Oliver Tse, and Karen Veroy, *Polytope
Division Method: A Scalable Sampling Method for Problems with High-Dimensional Parameters*
(`arxiv-2410.17938`), developing continuous Hilbert-space and discrete finite-element Reduced Basis
Methods (RBM) as Configuration Optimization Problems (COPs) and proving that both the orthogonal
projection RBM error and the dual-$(A(p))^{-1}$ squared residual error satisfy all four axioms of
`Optimization.IsGsmObjective`.

## Main declarations

- Continuous RBM & projection loss: `ReducedOrder.IsVariationalSolution`,
  `ReducedOrder.exactVariationalSolution`, `ReducedOrder.reducedBasisSubspace`,
  `ReducedOrder.rbProjError`, `ReducedOrder.rbProjLoss`, `ReducedOrder.rbProjError_eq_zero_of_mem`,
  `ReducedOrder.rbProjError_antitone`, `ReducedOrder.lipschitzOnWith_rbProjError`,
  `ReducedOrder.isGsmObjective_rbProjError`.
- FEM & online-offline Galerkin reduction: `ReducedOrder.IsFeSolution`,
  `ReducedOrder.affineMatrixSum`, `ReducedOrder.affineVecSum`,
  `ReducedOrder.HasAffineDecomposition`, `ReducedOrder.reducedMatrix`, `ReducedOrder.reducedRhs`,
  `ReducedOrder.reducedCoeff`, `ReducedOrder.reducedReconstruction`,
  `ReducedOrder.reducedMatrix_affineMatrixSum`, `ReducedOrder.reducedRhs_affineVecSum`,
  `ReducedOrder.isUnit_reducedMatrix_of_coercive`, `ReducedOrder.posDef_reducedMatrix`,
  `ReducedOrder.reducedMatrix_mulVec_reducedCoeff`, `ReducedOrder.reducedCoeff_mul_of_isUnit`,
  `ReducedOrder.reducedReconstruction_mul_of_isUnit`,
  `ReducedOrder.reducedReconstruction_eq_of_range_eq`, `ReducedOrder.subspaceGalerkinApprox`,
  `ReducedOrder.subspaceGalerkinApprox_eq_reducedReconstruction`,
  `ReducedOrder.subspaceGalerkinApprox_eq_qOrthProj_mulVec`.
- Dual residual & SPD Ritz GSM theory: `ReducedOrder.rbMatrixResidualSq`,
  `ReducedOrder.rbResidualError`, `ReducedOrder.rbResidualLoss`,
  `ReducedOrder.rbResidualError_eq_qNormSq`, `ReducedOrder.qNormSq_sub_eq_rbResidualError_add`,
  `ReducedOrder.rbResidualError_le_qNormSq_sub`, `ReducedOrder.rbResidualError_eq_sInf_qNormSq`,
  `ReducedOrder.rbResidualError_equiv_euclidean_sq`, `ReducedOrder.rbResidualError_eq_zero_of_mem`,
  `ReducedOrder.rbResidualError_antitone`, `ReducedOrder.IsFeSolution.norm_toLp_le`,
  `ReducedOrder.IsFeSolution.lipschitzOnWith_toLp`, `ReducedOrder.rbResidualLipConst`,
  `ReducedOrder.lipschitzOnWith_rbResidualError`, `ReducedOrder.isGsmObjective_rbResidualError`.
- Witnesses: `ReducedOrder.rbWitnessA`, `ReducedOrder.rbWitnessF`, `ReducedOrder.rbWitnessU`,
  `ReducedOrder.rb_spd_affine_witness_fin_two`,
  `ReducedOrder.not_isGsmObjective_rbResidualError_witness_zero`,
  `ReducedOrder.exists_not_isFeSolution_fin_two`,
  `ReducedOrder.exists_not_hasAffineDecomposition_fin_two`,
  `ReducedOrder.exists_isVariationalSolution_and_not_fin_two`.

## Source correspondence

- `Introduction.tex`:
  - `\label{eq: loss-reduced-basis}`: `ReducedOrder.reducedBasisSubspace`,
    `ReducedOrder.rbProjError`, `ReducedOrder.rbProjLoss`, `ReducedOrder.rbProjLoss_eq_sSup`,
    `ReducedOrder.rbProjError_eq_zero_of_mem`, `ReducedOrder.rbProjError_antitone`,
    `ReducedOrder.lipschitzOnWith_rbProjError`, `ReducedOrder.isGsmObjective_rbProjError`.
- `Reduced_Basis_Method.tex`:
  - `\label{eq: parametrized variational form}`: `ReducedOrder.IsVariationalSolution`,
    `ReducedOrder.exactVariationalSolution`, `ReducedOrder.apply_exactVariationalSolution_eq`,
    `ReducedOrder.existsUnique_variational_solution`,
    `ReducedOrder.norm_exactVariationalSolution_sub_galerkinSolution_le`.
  - `\label{eq: FE-equation}`: `ReducedOrder.IsFeSolution`,
    `ReducedOrder.IsFeSolution.eq_inv_mulVec`, `ReducedOrder.isFeSolution_inv_mulVec`,
    `ReducedOrder.existsUnique_mulVec_eq_of_isUnit`.
  - `\label{ass: affine decomposition}`: `ReducedOrder.affineMatrixSum`,
    `ReducedOrder.affineVecSum`, `ReducedOrder.HasAffineDecomposition`,
    `ReducedOrder.reducedMatrix_affineMatrixSum`, `ReducedOrder.reducedRhs_affineVecSum`,
    `ReducedOrder.HasAffineDecomposition.reducedMatrix_eq`,
    `ReducedOrder.HasAffineDecomposition.reducedRhs_eq`.
  - `\label{eq: reduced system}`: `ReducedOrder.reducedMatrix`, `ReducedOrder.reducedRhs`,
    `ReducedOrder.reducedCoeff`, `ReducedOrder.reducedReconstruction`,
    `ReducedOrder.isUnit_reducedMatrix_of_coercive`, `ReducedOrder.posDef_reducedMatrix`,
    `ReducedOrder.reducedMatrix_mulVec_reducedCoeff`,
    `ReducedOrder.reducedReconstruction_mul_of_isUnit`, `ReducedOrder.subspaceGalerkinApprox`,
    `ReducedOrder.subspaceGalerkinApprox_eq_reducedReconstruction`.
  - `\label{eq: residual}`: `ReducedOrder.rbMatrixResidualSq`, `ReducedOrder.rbResidualError`,
    `ReducedOrder.rbResidualError_eq_rbMatrixResidualSq`, `ReducedOrder.rbResidualError_eq_qNormSq`,
    `ReducedOrder.qNormSq_sub_eq_rbResidualError_add`,
    `ReducedOrder.rbResidualError_eq_sInf_qNormSq`,
    `ReducedOrder.rbResidualError_equiv_euclidean_sq`.
  - `\label{eq: loss-residual}`: `ReducedOrder.rbResidualLoss`,
    `ReducedOrder.rbResidualLoss_eq_sSup`, `ReducedOrder.rbResidualError_nonneg`,
    `ReducedOrder.rbResidualError_eq_zero_of_mem`, `ReducedOrder.rbResidualError_antitone`,
    `ReducedOrder.rbResidualLipConst`, `ReducedOrder.lipschitzOnWith_rbResidualError`,
    `ReducedOrder.isGsmObjective_rbResidualError`,
    `ReducedOrder.exists_mem_eq_rbResidualLoss_of_isCompact`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal

namespace ReducedOrder

/-! ### 1. Continuous Hilbert-Space RBM and Orthogonal Projection Loss -/

section VariationalProblem
variable {Param V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : Set Param} {a : Param → V →L[ℝ] V →L[ℝ] ℝ} {f : Param → StrongDual ℝ V} {u : Param → V}

/-- Predicate asserting that `u : Param → V` solves `a p (u p) v = f p v` for all `v : V`, `p ∈ P`.
-/
def IsVariationalSolution (a : Param → V →L[ℝ] V →L[ℝ] ℝ) (f : Param → StrongDual ℝ V)
    (u : Param → V) (P : Set Param) : Prop := ∀ p ∈ P, ∀ v : V, a p (u p) v = f p v
/-- Defining formula for `IsVariationalSolution`. -/
theorem isVariationalSolution_def (a : Param → V →L[ℝ] V →L[ℝ] ℝ) (f : Param → StrongDual ℝ V)
    (u : Param → V) (P : Set Param) :
    IsVariationalSolution a f u P = (∀ p ∈ P, ∀ v : V, a p (u p) v = f p v) := rfl
@[simp, grind =] theorem isVariationalSolution_iff :
    IsVariationalSolution a f u P ↔ ∀ p ∈ P, ∀ v : V, a p (u p) v = f p v := Iff.rfl

section CompleteHilbert
variable [CompleteSpace V]

/-- Exact parametrized Lax–Milgram solution map on `P`: sends `p ∈ P` to
`(ha p hp).solutionOfFunctional (f p)` and `p ∉ P` to `0`. -/
noncomputable def exactVariationalSolution (P : Set Param)
    (a : Param → V →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ p ∈ P, IsCoercive (a p))
    (f : Param → StrongDual ℝ V) (p : Param) : V :=
  @dite _ (p ∈ P) (Classical.propDecidable _)
    (fun hp ↦ (ha p hp).solutionOfFunctional (f p)) (fun _ ↦ 0)
/-- Defining formula for `exactVariationalSolution`. -/
theorem exactVariationalSolution_def (P : Set Param) (a : Param → V →L[ℝ] V →L[ℝ] ℝ)
    (ha : ∀ p ∈ P, IsCoercive (a p)) (f : Param → StrongDual ℝ V) (p : Param) :
    exactVariationalSolution P a ha f p = @dite _ (p ∈ P) (Classical.propDecidable _)
      (fun hp ↦ (ha p hp).solutionOfFunctional (f p)) (fun _ ↦ 0) := rfl

/-- On `p ∈ P`, `exactVariationalSolution` agrees with `(ha p hp).solutionOfFunctional (f p)`. -/
theorem exactVariationalSolution_of_mem (ha : ∀ p ∈ P, IsCoercive (a p))
    (f : Param → StrongDual ℝ V) {p : Param} (hp : p ∈ P) :
    exactVariationalSolution P a ha f p = (ha p hp).solutionOfFunctional (f p) := by
  simp [exactVariationalSolution_def, hp]

/-- Variational identity `a p (exactVariationalSolution P a ha f p) v = f p v` for `p ∈ P`. -/
@[simp, grind =] theorem apply_exactVariationalSolution_eq (ha : ∀ p ∈ P, IsCoercive (a p))
    (f : Param → StrongDual ℝ V) {p : Param} (hp : p ∈ P) (v : V) :
    a p (exactVariationalSolution P a ha f p) v = f p v := by
  rw [exactVariationalSolution_of_mem ha f hp, IsCoercive.apply_solutionOfFunctional_eq]

/-- `exactVariationalSolution` solves `IsVariationalSolution a f _ P`. -/
theorem isVariationalSolution_exactVariationalSolution (ha : ∀ p ∈ P, IsCoercive (a p))
    (f : Param → StrongDual ℝ V) :
    IsVariationalSolution a f (exactVariationalSolution P a ha f) P :=
  fun _ hp v ↦ apply_exactVariationalSolution_eq ha f hp v

/-- Any `u` satisfying `IsVariationalSolution a f u P` agrees at `p ∈ P` with
`(ha p hp).solutionOfFunctional (f p)`. -/
theorem IsVariationalSolution.eq_solutionOfFunctional (hu : IsVariationalSolution a f u P)
    (ha : ∀ p ∈ P, IsCoercive (a p)) {p : Param} (hp : p ∈ P) :
    u p = (ha p hp).solutionOfFunctional (f p) :=
  (ha p hp).eq_solutionOfFunctional (hu p hp)

/-- Uniqueness of `exactVariationalSolution` at every `p ∈ P`. -/
theorem IsVariationalSolution.eq_exactVariationalSolution (hu : IsVariationalSolution a f u P)
    (ha : ∀ p ∈ P, IsCoercive (a p)) {p : Param} (hp : p ∈ P) :
    u p = exactVariationalSolution P a ha f p := by
  rw [exactVariationalSolution_of_mem ha f hp]; exact hu.eq_solutionOfFunctional ha hp

/-- Existence and uniqueness of the exact variational solution at each `p ∈ P`. -/
theorem existsUnique_variational_solution (ha : ∀ p ∈ P, IsCoercive (a p))
    (f : Param → StrongDual ℝ V) {p : Param} (hp : p ∈ P) :
    ∃! u_p : V, ∀ v : V, a p u_p v = f p v :=
  (ha p hp).existsUnique_forall_eq (f p)

end CompleteHilbert
end VariationalProblem

section ReducedBasisSubspace
variable {Param V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The reduced basis subspace `V_γ = span_ℝ {u(p) | p ∈ γ}` generated by snapshots along `γ`. -/
def reducedBasisSubspace (u : Param → V) (γ : Finset Param) : Submodule ℝ V :=
  Submodule.span ℝ (u '' (γ : Set Param))
/-- Defining formula for `reducedBasisSubspace`. -/
theorem reducedBasisSubspace_def (u : Param → V) (γ : Finset Param) :
    reducedBasisSubspace u γ = Submodule.span ℝ (u '' (γ : Set Param)) := rfl
@[simp, grind =] theorem mem_reducedBasisSubspace_iff {u : Param → V} {γ : Finset Param} {v : V} :
    v ∈ reducedBasisSubspace u γ ↔ v ∈ Submodule.span ℝ (u '' (γ : Set Param)) := Iff.rfl
@[simp, grind =] theorem reducedBasisSubspace_empty (u : Param → V) :
    reducedBasisSubspace u ∅ = ⊥ := by
  rw [reducedBasisSubspace_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
@[simp, grind =] theorem reducedBasisSubspace_singleton (u : Param → V) (p : Param) :
    reducedBasisSubspace u {p} = ℝ ∙ u p := by
  rw [reducedBasisSubspace_def, Finset.coe_singleton, Set.image_singleton]

/-- Every snapshot `u p` for `p ∈ γ` lies in `reducedBasisSubspace u γ`. -/
theorem apply_mem_reducedBasisSubspace {u : Param → V} {γ : Finset Param} {p : Param}
    (hp : p ∈ γ) : u p ∈ reducedBasisSubspace u γ :=
  Submodule.subset_span ⟨p, Finset.mem_coe.mpr hp, rfl⟩

/-- Monotonicity of `reducedBasisSubspace` with respect to configuration inclusion `γ₁ ⊆ γ₂`. -/
theorem reducedBasisSubspace_mono {u : Param → V} {γ₁ γ₂ : Finset Param} (hsub : γ₁ ⊆ γ₂) :
    reducedBasisSubspace u γ₁ ≤ reducedBasisSubspace u γ₂ :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))

/-- Every reduced basis subspace `reducedBasisSubspace u γ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalReducedBasisSubspace (u : Param → V) (γ : Finset Param) :
    FiniteDimensional ℝ (reducedBasisSubspace u γ) :=
  FiniteDimensional.span_of_finite ℝ (γ.finite_toSet.image u)

/-- Dimension bound `finrank ℝ (reducedBasisSubspace u γ) ≤ γ.card`. -/
theorem finrank_reducedBasisSubspace_le (u : Param → V) (γ : Finset Param) :
    Module.finrank ℝ (reducedBasisSubspace u γ) ≤ γ.card :=
  (finrank_span_le_ncard _ (γ.finite_toSet.image u)).trans
    ((Set.ncard_image_le γ.finite_toSet).trans_eq (Set.ncard_coe_finset γ))

end ReducedBasisSubspace

section ContinuousProjectionLoss
variable {Param V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every reduced basis subspace is complete as a finite-dimensional real normed subspace. -/
instance instCompleteSpaceReducedBasisSubspace (u : Param → V) (γ : Finset Param) :
    CompleteSpace (reducedBasisSubspace u γ) :=
  FiniteDimensional.completeSpace ℝ (reducedBasisSubspace u γ)

/-- Every reduced basis subspace admits an orthogonal projection in `V`. -/
instance instHasOrthogonalProjectionReducedBasisSubspace (u : Param → V) (γ : Finset Param) :
    (reducedBasisSubspace u γ).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (reducedBasisSubspace u γ)

/-- Céa quasi-optimality bound connecting `exactVariationalSolution` to the continuous Galerkin
approximation `(ha q hq).galerkinSolution (reducedBasisSubspace u γ) (f q)` on `V_γ`. -/
theorem norm_exactVariationalSolution_sub_galerkinSolution_le [CompleteSpace V] {P : Set Param}
    {a : Param → V →L[ℝ] V →L[ℝ] ℝ} (ha : ∀ p ∈ P, IsCoercive (a p))
    (f : Param → StrongDual ℝ V) (u : Param → V) (γ : Finset Param) {q : Param} (hq : q ∈ P)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a q v v) :
    ‖exactVariationalSolution P a ha f q -
        ((ha q hq).galerkinSolution (reducedBasisSubspace u γ) (f q) : V)‖ ≤
      (‖a q‖ / α) * Metric.infDist (exactVariationalSolution P a ha f q)
        (reducedBasisSubspace u γ : Set V) := by
  rw [exactVariationalSolution_of_mem ha f hq,
    (ha q hq).coe_galerkinSolution_eq_galerkinProjector (reducedBasisSubspace u γ) (f q)]
  exact (ha q hq).norm_sub_galerkinProjector_le_mul_infDist (reducedBasisSubspace u γ) hα hcoer _

/-- Squared orthogonal projection error `‖u q - P_{V_γ} (u q)‖²` onto `reducedBasisSubspace u γ`. -/
noncomputable def rbProjError (u : Param → V) (q : Param) (γ : Finset Param) : ℝ :=
  ‖u q - (reducedBasisSubspace u γ).starProjection (u q)‖ ^ 2
/-- Defining formula for `rbProjError`. -/
theorem rbProjError_def (u : Param → V) (q : Param) (γ : Finset Param) :
    rbProjError u q γ = ‖u q - (reducedBasisSubspace u γ).starProjection (u q)‖ ^ 2 := rfl

@[simp, grind =] theorem rbProjError_empty (u : Param → V) (q : Param) :
    rbProjError u q ∅ = ‖u q‖ ^ 2 := by
  rw [rbProjError_def]
  have hproj : (reducedBasisSubspace u ∅).starProjection (u q) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) fun w hw ↦ ?_
    rw [reducedBasisSubspace_empty, Submodule.mem_bot] at hw; rw [hw, inner_zero_right]
  rw [hproj, sub_zero]

/-- Pointwise nonnegativity of `rbProjError`. -/
theorem rbProjError_nonneg (u : Param → V) (q : Param) (γ : Finset Param) :
    0 ≤ rbProjError u q γ := sq_nonneg _

@[simp, grind =] theorem rbProjError_eq_zero_iff {u : Param → V} {q : Param} {γ : Finset Param} :
    rbProjError u q γ = 0 ↔ u q ∈ reducedBasisSubspace u γ := by
  rw [rbProjError_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- Exact vanishing of `rbProjError` at every parameter `p ∈ γ`. -/
theorem rbProjError_eq_zero_of_mem {u : Param → V} {γ : Finset Param} {p : Param} (hp : p ∈ γ) :
    rbProjError u p γ = 0 :=
  rbProjError_eq_zero_iff.mpr (apply_mem_reducedBasisSubspace hp)

/-- Best-approximation optimality: `rbProjError u q γ ≤ ‖u q - w‖ ^ 2` for all `w ∈ V_γ`. -/
theorem rbProjError_le_norm_sub_sq {u : Param → V} {q : Param} {γ : Finset Param} {w : V}
    (hw : w ∈ reducedBasisSubspace u γ) : rbProjError u q γ ≤ ‖u q - w‖ ^ 2 := by
  rw [rbProjError_def]
  have hmin : ‖u q - (reducedBasisSubspace u γ).starProjection (u q)‖ ≤ ‖u q - w‖ := by
    rw [(reducedBasisSubspace u γ).starProjection_minimal (u q)]
    exact ciInf_le ⟨(0 : ℝ), Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨w, hw⟩ : reducedBasisSubspace u γ)
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hmin

/-- Identity `rbProjError u q γ = Metric.infDist (u q) (reducedBasisSubspace u γ) ^ 2`. -/
theorem rbProjError_eq_infDist_sq (u : Param → V) (q : Param) (γ : Finset Param) :
    rbProjError u q γ = Metric.infDist (u q) (reducedBasisSubspace u γ : Set V) ^ 2 := by
  rw [rbProjError_def, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]

/-- Configuration antitonicity: `γ₁ ⊆ γ₂ → rbProjError u q γ₂ ≤ rbProjError u q γ₁`. -/
theorem rbProjError_antitone (u : Param → V) (q : Param) {γ₁ γ₂ : Finset Param} (hsub : γ₁ ⊆ γ₂) :
    rbProjError u q γ₂ ≤ rbProjError u q γ₁ :=
  rbProjError_le_norm_sub_sq
    (reducedBasisSubspace_mono hsub ((reducedBasisSubspace u γ₁).starProjection_apply_mem (u q)))

/-- Uniform `(2 * M * L_u)`-Lipschitz continuity of `q ↦ rbProjError u q γ` on `P` when `u` is
bounded by `M` and `L_u`-Lipschitz on `P`. -/
theorem lipschitzOnWith_rbProjError [PseudoMetricSpace Param] {P : Set Param} {u : Param → V}
    {M L_u : ℝ≥0} (hbdd : ∀ p ∈ P, ‖u p‖ ≤ M) (hlip : LipschitzOnWith L_u u P)
    (γ : Finset Param) : LipschitzOnWith (2 * M * L_u) (fun q ↦ rbProjError u q γ) P := by
  set K := reducedBasisSubspace u γ
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq
  rw [Real.dist_eq, rbProjError_def, rbProjError_def, ← K.starProjection_orthogonal_val (u p),
    ← K.starProjection_orthogonal_val (u q)]
  set vp := Kᗮ.starProjection (u p); set vq := Kᗮ.starProjection (u q)
  have hvp : ‖vp‖ ≤ M := (Kᗮ.norm_starProjection_apply_le (u p)).trans (hbdd p hp)
  have hvq : ‖vq‖ ≤ M := (Kᗮ.norm_starProjection_apply_le (u q)).trans (hbdd q hq)
  have hdiff : ‖vp - vq‖ ≤ L_u * dist p q := by
    simpa only [Function.comp_apply, dist_eq_norm, NNReal.coe_one, one_mul] using
      (Kᗮ.lipschitzWith_starProjection.comp_lipschitzOnWith hlip).dist_le_mul p hp q hq
  calc |‖vp‖ ^ 2 - ‖vq‖ ^ 2|
      = |‖vp‖ - ‖vq‖| * (‖vp‖ + ‖vq‖) := by
        rw [show ‖vp‖ ^ 2 - ‖vq‖ ^ 2 = (‖vp‖ - ‖vq‖) * (‖vp‖ + ‖vq‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ‖vp - vq‖ * (2 * (M : ℝ)) :=
        mul_le_mul (abs_norm_sub_norm_le vp vq) (by linarith)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ (L_u * dist p q) * (2 * (M : ℝ)) := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = ↑(2 * M * L_u) * dist p q := by push_cast; ring

/-- **Continuous RBM GSM Objective Theorem**: whenever `u : Param → V` is bounded by `M` and
`L_u`-Lipschitz on `P`, `rbProjError u` satisfies `Optimization.IsGsmObjective` with `2 * M * L_u`.
-/
theorem isGsmObjective_rbProjError [PseudoMetricSpace Param] {P : Set Param} {u : Param → V}
    {M L_u : ℝ≥0} (hbdd : ∀ p ∈ P, ‖u p‖ ≤ M) (hlip : LipschitzOnWith L_u u P) :
    Optimization.IsGsmObjective P (rbProjError u) (2 * M * L_u) where
  nonneg _ _ γ _ := rbProjError_nonneg u _ γ
  lipschitzOn γ _ := lipschitzOnWith_rbProjError hbdd hlip γ
  vanish_mem _ _ _ hp := rbProjError_eq_zero_of_mem hp
  antitone_config q _ _ _ _ hsub := rbProjError_antitone u q hsub

/-- Worst-case RBM orthogonal-projection loss `ℒ_RB(γ) = sup_{q ∈ P} rbProjError u q γ`. -/
noncomputable def rbProjLoss (P : Set Param) (u : Param → V) (γ : Finset Param) : ℝ :=
  Optimization.maxLoss P (rbProjError u) γ
/-- Defining formula for `rbProjLoss`. -/
theorem rbProjLoss_def (P : Set Param) (u : Param → V) (γ : Finset Param) :
    rbProjLoss P u γ = Optimization.maxLoss P (rbProjError u) γ := rfl

/-- Explicit `sSup` formula for `rbProjLoss` matching `\label{eq: loss-reduced-basis}`. -/
theorem rbProjLoss_eq_sSup (P : Set Param) (u : Param → V) (γ : Finset Param) :
    rbProjLoss P u γ =
      sSup ((fun q ↦ ‖u q - (reducedBasisSubspace u γ).starProjection (u q)‖ ^ 2) '' P) := by
  rw [rbProjLoss_def, Optimization.maxLoss_def]; rfl

/-- Nonnegativity of `rbProjLoss`. -/
theorem rbProjLoss_nonneg (P : Set Param) (u : Param → V) (γ : Finset Param) :
    0 ≤ rbProjLoss P u γ := by
  rw [rbProjLoss_def, Optimization.maxLoss_def]
  exact Real.sSup_nonneg fun _ ⟨q, _, hq⟩ ↦ hq ▸ rbProjError_nonneg u q γ

/-- On compact nonempty `P`, `rbProjLoss P u γ` is attained at some `qStar ∈ P` (`γ ⊆ P`). -/
theorem exists_mem_eq_rbProjLoss_of_isCompact [PseudoMetricSpace Param] {P : Set Param}
    {u : Param → V} {M L_u : ℝ≥0} (hP : IsCompact P) (hPne : P.Nonempty)
    (hbdd : ∀ p ∈ P, ‖u p‖ ≤ M) (hlip : LipschitzOnWith L_u u P)
    {γ : Finset Param} (hγ : (γ : Set Param) ⊆ P) :
    ∃ qStar ∈ P, rbProjError u qStar γ = rbProjLoss P u γ ∧
      IsMaxOn (fun q ↦ rbProjError u q γ) P qStar := by
  let _ := isGsmObjective_rbProjError hbdd hlip
  exact Optimization.exists_mem_eq_maxLoss_of_isCompact (L_J := 2 * M * L_u) hP hPne hγ

/-- Antitonicity of `rbProjLoss` on compact nonempty `P` for `γ₁ ⊆ γ₂ ⊆ P`. -/
theorem rbProjLoss_antitone_of_isCompact [PseudoMetricSpace Param] {P : Set Param}
    {u : Param → V} {M L_u : ℝ≥0} (hP : IsCompact P) (hPne : P.Nonempty)
    (hbdd : ∀ p ∈ P, ‖u p‖ ≤ M) (hlip : LipschitzOnWith L_u u P)
    {γ₁ γ₂ : Finset Param} (hγ₂ : (γ₂ : Set Param) ⊆ P) (hsub : γ₁ ⊆ γ₂) :
    rbProjLoss P u γ₂ ≤ rbProjLoss P u γ₁ := by
  let _ := isGsmObjective_rbProjError hbdd hlip
  exact Optimization.maxLoss_antitone_of_isCompact (L_J := 2 * M * L_u) hP hPne hγ₂ hsub

end ContinuousProjectionLoss

/-! ### 2. FEM Discretization, Affine Decomposition, and Online-Offline Galerkin Reduction -/

section FemAndAffine
variable {Param : Type*} {N_h Q_a Q_f : ℕ}

/-- Full-order finite-element equation `A(p) u_fe(p) = f(p)` for all `p ∈ P`. -/
def IsFeSolution (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ) (f u_fe : Param → Fin N_h → ℝ)
    (P : Set Param) : Prop := ∀ p ∈ P, A p *ᵥ u_fe p = f p
/-- Defining formula for `IsFeSolution`. -/
theorem isFeSolution_def (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ) (f u_fe : Param → Fin N_h → ℝ)
    (P : Set Param) : IsFeSolution A f u_fe P = (∀ p ∈ P, A p *ᵥ u_fe p = f p) := rfl
@[simp, grind =] theorem isFeSolution_iff {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ}
    {f u_fe : Param → Fin N_h → ℝ} {P : Set Param} :
    IsFeSolution A f u_fe P ↔ ∀ p ∈ P, A p *ᵥ u_fe p = f p := Iff.rfl

/-- Explicit inverse formula `u_fe p = (A p)⁻¹ *ᵥ f p` at `p ∈ P` when `IsUnit (A p)`. -/
theorem IsFeSolution.eq_inv_mulVec {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ}
    {f u_fe : Param → Fin N_h → ℝ} {P : Set Param} (hfe : IsFeSolution A f u_fe P)
    {p : Param} (hp : p ∈ P) (hA : IsUnit (A p)) : u_fe p = (A p)⁻¹ *ᵥ f p := by
  rw [← hfe p hp, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (A p) ((Matrix.isUnit_iff_isUnit_det (A p)).mp hA), Matrix.one_mulVec]

/-- When `IsUnit (A p)` for all `p ∈ P`, `p ↦ (A p)⁻¹ *ᵥ f p` satisfies `IsFeSolution A f _ P`. -/
theorem isFeSolution_inv_mulVec {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ}
    (f : Param → Fin N_h → ℝ) {P : Set Param} (hA : ∀ p ∈ P, IsUnit (A p)) :
    IsFeSolution A f (fun p ↦ (A p)⁻¹ *ᵥ f p) P := fun p hp ↦ by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (A p) ((Matrix.isUnit_iff_isUnit_det (A p)).mp (hA p hp)),
    Matrix.one_mulVec]

/-- Unique solvability of `M *ᵥ x = b` when `IsUnit M`. -/
theorem existsUnique_mulVec_eq_of_isUnit {M : Matrix (Fin N_h) (Fin N_h) ℝ} (hM : IsUnit M)
    (b : Fin N_h → ℝ) : ∃! x : Fin N_h → ℝ, M *ᵥ x = b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨M⁻¹ *ᵥ b, ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- Affine matrix expansion `∑ q : Fin Q_a, θ_a q p • A_comp q`. -/
def affineMatrixSum (θ_a : Fin Q_a → Param → ℝ)
    (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ) (p : Param) :
    Matrix (Fin N_h) (Fin N_h) ℝ := ∑ q : Fin Q_a, θ_a q p • A_comp q
/-- Defining formula for `affineMatrixSum`. -/
theorem affineMatrixSum_def (θ_a : Fin Q_a → Param → ℝ)
    (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ) (p : Param) :
    affineMatrixSum θ_a A_comp p = ∑ q : Fin Q_a, θ_a q p • A_comp q := rfl
@[simp, grind =] theorem affineMatrixSum_apply (θ_a : Fin Q_a → Param → ℝ)
    (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ) (p : Param) (i j : Fin N_h) :
    affineMatrixSum θ_a A_comp p i j = ∑ q : Fin Q_a, θ_a q p * A_comp q i j := by
  simp [affineMatrixSum_def, Matrix.sum_apply]

/-- Affine vector expansion `∑ q : Fin Q_f, θ_f q p • f_comp q`. -/
def affineVecSum (θ_f : Fin Q_f → Param → ℝ) (f_comp : Fin Q_f → Fin N_h → ℝ) (p : Param) :
    Fin N_h → ℝ := ∑ q : Fin Q_f, θ_f q p • f_comp q
/-- Defining formula for `affineVecSum`. -/
theorem affineVecSum_def (θ_f : Fin Q_f → Param → ℝ) (f_comp : Fin Q_f → Fin N_h → ℝ) (p : Param) :
    affineVecSum θ_f f_comp p = ∑ q : Fin Q_f, θ_f q p • f_comp q := rfl
@[simp, grind =] theorem affineVecSum_apply (θ_f : Fin Q_f → Param → ℝ)
    (f_comp : Fin Q_f → Fin N_h → ℝ) (p : Param) (i : Fin N_h) :
    affineVecSum θ_f f_comp p i = ∑ q : Fin Q_f, θ_f q p * f_comp q i := by simp [affineVecSum_def]

/-- Affine parameter decomposition of `(A, f)` on `P` with respect to `(θ_a, A_comp, θ_f, f_comp)`.
-/
def HasAffineDecomposition (P : Set Param)
    (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ) (f : Param → Fin N_h → ℝ)
    (θ_a : Fin Q_a → Param → ℝ) (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ)
    (θ_f : Fin Q_f → Param → ℝ) (f_comp : Fin Q_f → Fin N_h → ℝ) : Prop :=
  (∀ p ∈ P, A p = affineMatrixSum θ_a A_comp p) ∧ (∀ p ∈ P, f p = affineVecSum θ_f f_comp p)
/-- Defining formula for `HasAffineDecomposition`. -/
theorem hasAffineDecomposition_def (P : Set Param)
    (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ) (f : Param → Fin N_h → ℝ)
    (θ_a : Fin Q_a → Param → ℝ) (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ)
    (θ_f : Fin Q_f → Param → ℝ) (f_comp : Fin Q_f → Fin N_h → ℝ) :
    HasAffineDecomposition P A f θ_a A_comp θ_f f_comp =
      ((∀ p ∈ P, A p = affineMatrixSum θ_a A_comp p) ∧
        (∀ p ∈ P, f p = affineVecSum θ_f f_comp p)) := rfl
@[simp, grind =] theorem hasAffineDecomposition_iff {P : Set Param}
    {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ} {f : Param → Fin N_h → ℝ}
    {θ_a : Fin Q_a → Param → ℝ} {A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ}
    {θ_f : Fin Q_f → Param → ℝ} {f_comp : Fin Q_f → Fin N_h → ℝ} :
    HasAffineDecomposition P A f θ_a A_comp θ_f f_comp ↔
      (∀ p ∈ P, A p = affineMatrixSum θ_a A_comp p) ∧
        (∀ p ∈ P, f p = affineVecSum θ_f f_comp p) := Iff.rfl

/-- Canonical affine sums satisfy `HasAffineDecomposition` on every `P`. -/
theorem hasAffineDecomposition_affineSum (P : Set Param)
    (θ_a : Fin Q_a → Param → ℝ) (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ)
    (θ_f : Fin Q_f → Param → ℝ) (f_comp : Fin Q_f → Fin N_h → ℝ) :
    HasAffineDecomposition P (affineMatrixSum θ_a A_comp) (affineVecSum θ_f f_comp)
      θ_a A_comp θ_f f_comp := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end FemAndAffine

section GalerkinReduction
variable {Param : Type*} {N_h N Q_a Q_f : ℕ}

/-- Reduced `N × N` stiffness matrix `A_N = V_matᵀ * A * V_mat`. -/
def reducedMatrix (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (A : Matrix (Fin N_h) (Fin N_h) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := V_matᵀ * A * V_mat
/-- Defining formula for `reducedMatrix`. -/
theorem reducedMatrix_def (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) : reducedMatrix V_mat A = V_matᵀ * A * V_mat := rfl
@[simp, grind =] theorem reducedMatrix_zero (V_mat : Matrix (Fin N_h) (Fin N) ℝ) :
    reducedMatrix V_mat 0 = 0 := by simp [reducedMatrix_def]
/-- Additivity of `reducedMatrix` in the full-order matrix. -/
theorem reducedMatrix_add (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A B : Matrix (Fin N_h) (Fin N_h) ℝ) :
    reducedMatrix V_mat (A + B) = reducedMatrix V_mat A + reducedMatrix V_mat B := by
  rw [reducedMatrix_def, reducedMatrix_def, reducedMatrix_def, Matrix.mul_add, Matrix.add_mul]
@[simp, grind =] theorem reducedMatrix_smul (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (c : ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) :
    reducedMatrix V_mat (c • A) = c • reducedMatrix V_mat A := by simp [reducedMatrix_def]
@[simp, grind =] theorem reducedMatrix_transpose (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) : (reducedMatrix V_mat A)ᵀ = reducedMatrix V_mat Aᵀ := by
  rw [reducedMatrix_def, reducedMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Bilinear congruence `x ⬝ᵥ (reducedMatrix V_mat A *ᵥ y) = (V_mat *ᵥ x) ⬝ᵥ (A *ᵥ (V_mat *ᵥ y))`.
-/
theorem dotProduct_reducedMatrix_mulVec (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (x y : Fin N → ℝ) :
    dotProduct x (reducedMatrix V_mat A *ᵥ y) = dotProduct (V_mat *ᵥ x) (A *ᵥ (V_mat *ᵥ y)) := by
  rw [reducedMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Reduced `N`-dimensional load vector `f_N = V_matᵀ *ᵥ f`. -/
def reducedRhs (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (f : Fin N_h → ℝ) : Fin N → ℝ := V_matᵀ *ᵥ f
/-- Defining formula for `reducedRhs`. -/
theorem reducedRhs_def (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (f : Fin N_h → ℝ) :
    reducedRhs V_mat f = V_matᵀ *ᵥ f := rfl
@[simp, grind =] theorem reducedRhs_zero (V_mat : Matrix (Fin N_h) (Fin N) ℝ) :
    reducedRhs V_mat 0 = 0 := by simp [reducedRhs_def]
/-- Additivity of `reducedRhs` in the load vector. -/
theorem reducedRhs_add (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (f g : Fin N_h → ℝ) :
    reducedRhs V_mat (f + g) = reducedRhs V_mat f + reducedRhs V_mat g := by
  rw [reducedRhs_def, reducedRhs_def, reducedRhs_def, Matrix.mulVec_add]
@[simp, grind =] theorem reducedRhs_smul (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (c : ℝ)
    (f : Fin N_h → ℝ) : reducedRhs V_mat (c • f) = c • reducedRhs V_mat f := by
  rw [reducedRhs_def, reducedRhs_def, Matrix.mulVec_smul]

/-- Pairing identity `y ⬝ᵥ reducedRhs V_mat f = (V_mat *ᵥ y) ⬝ᵥ f`. -/
theorem dotProduct_reducedRhs (V_mat : Matrix (Fin N_h) (Fin N) ℝ) (f : Fin N_h → ℝ)
    (y : Fin N → ℝ) : dotProduct y (reducedRhs V_mat f) = dotProduct (V_mat *ᵥ y) f := by
  rw [reducedRhs_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Reduced coordinate vector `u_N = (reducedMatrix V_mat A)⁻¹ *ᵥ reducedRhs V_mat f`. -/
noncomputable def reducedCoeff (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) : Fin N → ℝ :=
  (reducedMatrix V_mat A)⁻¹ *ᵥ reducedRhs V_mat f
/-- Defining formula for `reducedCoeff`. -/
theorem reducedCoeff_def (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    reducedCoeff V_mat A f = (reducedMatrix V_mat A)⁻¹ *ᵥ reducedRhs V_mat f := rfl

/-- Full-order reduced basis reconstruction `u_γ = V_mat *ᵥ reducedCoeff V_mat A f`. -/
noncomputable def reducedReconstruction (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) : Fin N_h → ℝ :=
  V_mat *ᵥ reducedCoeff V_mat A f
/-- Defining formula for `reducedReconstruction`. -/
theorem reducedReconstruction_def (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    reducedReconstruction V_mat A f = V_mat *ᵥ reducedCoeff V_mat A f := rfl

/-- Every `reducedReconstruction V_mat A f` lies in `LinearMap.range V_mat.mulVecLin`. -/
theorem reducedReconstruction_mem_range (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    reducedReconstruction V_mat A f ∈ LinearMap.range V_mat.mulVecLin :=
  ⟨reducedCoeff V_mat A f, rfl⟩

/-- **Offline-online stiffness assembly identity**: `reducedMatrix` commutes with `affineMatrixSum`.
-/
theorem reducedMatrix_affineMatrixSum (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (θ_a : Fin Q_a → Param → ℝ) (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ) (p : Param) :
    reducedMatrix V_mat (affineMatrixSum θ_a A_comp p) =
      ∑ q : Fin Q_a, θ_a q p • reducedMatrix V_mat (A_comp q) := by
  rw [affineMatrixSum_def, reducedMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, reducedMatrix_def]

/-- **Offline-online load assembly identity**: `reducedRhs` commutes with `affineVecSum`. -/
theorem reducedRhs_affineVecSum (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (θ_f : Fin Q_f → Param → ℝ) (f_comp : Fin Q_f → Fin N_h → ℝ) (p : Param) :
    reducedRhs V_mat (affineVecSum θ_f f_comp p) =
      ∑ q : Fin Q_f, θ_f q p • reducedRhs V_mat (f_comp q) := by
  rw [affineVecSum_def, reducedRhs_def]; ext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [reducedRhs_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under `HasAffineDecomposition`, `reducedMatrix V_mat (A p)` assembles online for `p ∈ P`. -/
theorem HasAffineDecomposition.reducedMatrix_eq {P : Set Param}
    {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ} {f : Param → Fin N_h → ℝ}
    {θ_a : Fin Q_a → Param → ℝ} {A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ}
    {θ_f : Fin Q_f → Param → ℝ} {f_comp : Fin Q_f → Fin N_h → ℝ}
    (h : HasAffineDecomposition P A f θ_a A_comp θ_f f_comp)
    (V_mat : Matrix (Fin N_h) (Fin N) ℝ) {p : Param} (hp : p ∈ P) :
    reducedMatrix V_mat (A p) = ∑ q : Fin Q_a, θ_a q p • reducedMatrix V_mat (A_comp q) := by
  rw [h.1 p hp, reducedMatrix_affineMatrixSum]

/-- Under `HasAffineDecomposition`, `reducedRhs V_mat (f p)` assembles online for `p ∈ P`. -/
theorem HasAffineDecomposition.reducedRhs_eq {P : Set Param}
    {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ} {f : Param → Fin N_h → ℝ}
    {θ_a : Fin Q_a → Param → ℝ} {A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ}
    {θ_f : Fin Q_f → Param → ℝ} {f_comp : Fin Q_f → Fin N_h → ℝ}
    (h : HasAffineDecomposition P A f θ_a A_comp θ_f f_comp)
    (V_mat : Matrix (Fin N_h) (Fin N) ℝ) {p : Param} (hp : p ∈ P) :
    reducedRhs V_mat (f p) = ∑ q : Fin Q_f, θ_f q p • reducedRhs V_mat (f_comp q) := by
  rw [h.2 p hp, reducedRhs_affineVecSum]

private lemma dotProduct_self_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma eq_zero_of_dotProduct_self_eq_zero {m : ℕ} {v : Fin m → ℝ}
    (hv : dotProduct v v = 0) : v = 0 := by
  ext i
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (v j))).mp hv
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

section BasisProperties
variable {V_mat : Matrix (Fin N_h) (Fin N) ℝ} {A : Matrix (Fin N_h) (Fin N_h) ℝ}

/-- **Coercive Galerkin invertibility**: if `A` is coercive and `V_mat.mulVec` is injective, then
`IsUnit (reducedMatrix V_mat A)`. -/
theorem isUnit_reducedMatrix_of_coercive {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ x : Fin N_h → ℝ, α * dotProduct x x ≤ dotProduct x (A *ᵥ x))
    (hV : Function.Injective V_mat.mulVec) : IsUnit (reducedMatrix V_mat A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro y₁ y₂ hy
  have hdot : dotProduct (y₁ - y₂) (reducedMatrix V_mat A *ᵥ (y₁ - y₂)) = 0 := by
    rw [Matrix.mulVec_sub, hy, sub_self, dotProduct_zero]
  rw [dotProduct_reducedMatrix_mulVec] at hdot
  have hle := hcoer (V_mat *ᵥ (y₁ - y₂))
  have hnn := dotProduct_self_nonneg (V_mat *ᵥ (y₁ - y₂))
  have hVz : V_mat *ᵥ (y₁ - y₂) = 0 := eq_zero_of_dotProduct_self_eq_zero (by nlinarith)
  rw [Matrix.mulVec_sub, sub_eq_zero] at hVz; exact hV hVz

/-- **SPD Galerkin preservation**: if `A.PosDef` and `V_mat.mulVec` is injective, then
`(reducedMatrix V_mat A).PosDef`. -/
theorem posDef_reducedMatrix (hA : A.PosDef) (hV : Function.Injective V_mat.mulVec) :
    (reducedMatrix V_mat A).PosDef := by
  rw [reducedMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same hV

/-- Invertibility of `reducedMatrix V_mat A` when `A.PosDef` and `V_mat.mulVec` is injective. -/
theorem isUnit_reducedMatrix_of_posDef (hA : A.PosDef) (hV : Function.Injective V_mat.mulVec) :
    IsUnit (reducedMatrix V_mat A) := (posDef_reducedMatrix hA hV).isUnit

/-- When `IsUnit (reducedMatrix V_mat A)`, `reducedCoeff V_mat A f` solves the reduced system
`reducedMatrix V_mat A *ᵥ u_N = reducedRhs V_mat f`. -/
@[simp, grind =] theorem reducedMatrix_mulVec_reducedCoeff (hM : IsUnit (reducedMatrix V_mat A))
    (f : Fin N_h → ℝ) : reducedMatrix V_mat A *ᵥ reducedCoeff V_mat A f = reducedRhs V_mat f := by
  rw [reducedCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec]

/-- Unique solvability of the reduced system `reducedMatrix V_mat A *ᵥ u_N = reducedRhs V_mat f`. -/
theorem existsUnique_reducedMatrix_mulVec (hM : IsUnit (reducedMatrix V_mat A)) (f : Fin N_h → ℝ) :
    ∃! u_N : Fin N → ℝ, reducedMatrix V_mat A *ᵥ u_N = reducedRhs V_mat f :=
  existsUnique_mulVec_eq_of_isUnit hM (reducedRhs V_mat f)

/-- Matrix Galerkin orthogonality: `V_matᵀ *ᵥ (f - A *ᵥ reducedReconstruction V_mat A f) = 0`. -/
theorem transpose_mulVec_residual_reducedReconstruction (hM : IsUnit (reducedMatrix V_mat A))
    (f : Fin N_h → ℝ) : V_matᵀ *ᵥ (f - A *ᵥ reducedReconstruction V_mat A f) = 0 := by
  rw [Matrix.mulVec_sub, ← reducedRhs_def, reducedReconstruction_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← reducedMatrix_def, reducedMatrix_mulVec_reducedCoeff hM, sub_self]

/-- Subspace Galerkin orthogonality against all `w ∈ LinearMap.range V_mat.mulVecLin`. -/
theorem dotProduct_residual_reducedReconstruction_eq_zero (hM : IsUnit (reducedMatrix V_mat A))
    (f : Fin N_h → ℝ) {w : Fin N_h → ℝ} (hw : w ∈ LinearMap.range V_mat.mulVecLin) :
    dotProduct w (f - A *ᵥ reducedReconstruction V_mat A f) = 0 := by
  obtain ⟨d, rfl⟩ := hw
  change dotProduct (V_mat *ᵥ d) (f - A *ᵥ reducedReconstruction V_mat A f) = 0
  rw [← dotProduct_reducedRhs, reducedRhs_def,
    transpose_mulVec_residual_reducedReconstruction hM, dotProduct_zero]

/-- Uniqueness of `reducedReconstruction V_mat A f` via Galerkin orthogonality on the span. -/
theorem eq_reducedReconstruction_of_mem_range_of_orth (hM : IsUnit (reducedMatrix V_mat A))
    (f : Fin N_h → ℝ) {u_γ : Fin N_h → ℝ} (hu : u_γ ∈ LinearMap.range V_mat.mulVecLin)
    (horth : ∀ w ∈ LinearMap.range V_mat.mulVecLin, dotProduct w (f - A *ᵥ u_γ) = 0) :
    u_γ = reducedReconstruction V_mat A f := by
  obtain ⟨c, rfl⟩ := hu; change V_mat *ᵥ c = reducedReconstruction V_mat A f
  have hsys : reducedMatrix V_mat A *ᵥ c = reducedRhs V_mat f := by
    ext j
    have hj : dotProduct (V_mat *ᵥ Pi.single j 1) (f - A *ᵥ (V_mat *ᵥ c)) = 0 :=
      horth (V_mat *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩
    rw [dotProduct_sub, ← dotProduct_reducedRhs, ← dotProduct_reducedMatrix_mulVec] at hj
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_eq_zero] at hj
    exact hj.symm
  have hc : c = reducedCoeff V_mat A f := by
    rw [reducedCoeff_def, ← hsys, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec]
  rw [reducedReconstruction_def, hc]

end BasisProperties

/-- Change-of-basis law `reducedCoeff (V_mat * R) A f = R⁻¹ *ᵥ reducedCoeff V_mat A f`. -/
theorem reducedCoeff_mul_of_isUnit (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : IsUnit R)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    reducedCoeff (V_mat * R) A f = R⁻¹ *ᵥ reducedCoeff V_mat A f := by
  have hRTdet : IsUnit Rᵀ.det := by
    simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hred : reducedMatrix (V_mat * R) A = Rᵀ * reducedMatrix V_mat A * R := by
    rw [reducedMatrix_def, reducedMatrix_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hsimp : (Rᵀ * reducedMatrix V_mat A * R)⁻¹ * (Rᵀ * V_matᵀ) =
      R⁻¹ * ((reducedMatrix V_mat A)⁻¹ * V_matᵀ) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc R⁻¹ * ((reducedMatrix V_mat A)⁻¹ * Rᵀ⁻¹) * (Rᵀ * V_matᵀ)
        = R⁻¹ * ((reducedMatrix V_mat A)⁻¹ * ((Rᵀ⁻¹ * Rᵀ) * V_matᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = R⁻¹ * ((reducedMatrix V_mat A)⁻¹ * V_matᵀ) := by
          rw [Matrix.nonsing_inv_mul Rᵀ hRTdet, Matrix.one_mul]
  rw [reducedCoeff_def, hred, reducedRhs_def, Matrix.transpose_mul, Matrix.mulVec_mulVec, hsimp,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← reducedRhs_def, ← reducedCoeff_def]

/-- **Unconditional change-of-basis invariance**: right-multiplying `V_mat` by any `IsUnit R`
leaves `reducedReconstruction` identically unchanged (including after orthonormalization). -/
theorem reducedReconstruction_mul_of_isUnit (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : IsUnit R)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    reducedReconstruction (V_mat * R) A f = reducedReconstruction V_mat A f := by
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [reducedReconstruction_def, reducedCoeff_mul_of_isUnit V_mat hR A f, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one, ← reducedReconstruction_def]

end GalerkinReduction

section SubspaceGalerkinSolver
variable {N_h : ℕ}

private noncomputable def subspaceBasisMatrix (W : Submodule ℝ (Fin N_h → ℝ)) :
    Matrix (Fin N_h) (Fin (Module.finrank ℝ W)) ℝ :=
  Matrix.of fun i j ↦ (Module.finBasis ℝ W j : Fin N_h → ℝ) i

private lemma subspaceBasisMatrix_mulVec (W : Submodule ℝ (Fin N_h → ℝ))
    (c : Fin (Module.finrank ℝ W) → ℝ) :
    subspaceBasisMatrix W *ᵥ c = ((Module.finBasis ℝ W).equivFun.symm c : Fin N_h → ℝ) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [subspaceBasisMatrix, Matrix.of_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, mul_comm]

private lemma subspaceBasisMatrix_mulVec_injective (W : Submodule ℝ (Fin N_h → ℝ)) :
    Function.Injective (subspaceBasisMatrix W).mulVec := fun c₁ c₂ hc ↦ by
  rw [subspaceBasisMatrix_mulVec, subspaceBasisMatrix_mulVec] at hc
  exact (Module.finBasis ℝ W).equivFun.symm.injective (Subtype.ext hc)

private lemma range_subspaceBasisMatrix_mulVecLin (W : Submodule ℝ (Fin N_h → ℝ)) :
    LinearMap.range (subspaceBasisMatrix W).mulVecLin = W := by
  ext x; refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hx ↦ ⟨(Module.finBasis ℝ W).equivFun ⟨x, hx⟩, ?_⟩⟩
  · change subspaceBasisMatrix W *ᵥ c = x at hc
    rw [← hc, subspaceBasisMatrix_mulVec]; exact ((Module.finBasis ℝ W).equivFun.symm c).2
  · change subspaceBasisMatrix W *ᵥ (Module.finBasis ℝ W).equivFun ⟨x, hx⟩ = x
    rw [subspaceBasisMatrix_mulVec, LinearEquiv.symm_apply_apply]

/-- Coordinate-free subspace Galerkin solver on `W : Submodule ℝ (Fin N_h → ℝ)`, defined via
`reducedReconstruction` in `Module.finBasis ℝ W`. -/
noncomputable def subspaceGalerkinApprox (W : Submodule ℝ (Fin N_h → ℝ))
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) : Fin N_h → ℝ :=
  reducedReconstruction (Matrix.of fun i j ↦ (Module.finBasis ℝ W j : Fin N_h → ℝ) i) A f
/-- Defining formula for `subspaceGalerkinApprox`. -/
theorem subspaceGalerkinApprox_def (W : Submodule ℝ (Fin N_h → ℝ))
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    subspaceGalerkinApprox W A f =
      reducedReconstruction (Matrix.of fun i j ↦ (Module.finBasis ℝ W j : Fin N_h → ℝ) i) A f :=
  rfl

/-- Every `subspaceGalerkinApprox W A f` belongs to `W`. -/
@[simp] theorem subspaceGalerkinApprox_mem (W : Submodule ℝ (Fin N_h → ℝ))
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) : subspaceGalerkinApprox W A f ∈ W := by
  have h := reducedReconstruction_mem_range (subspaceBasisMatrix W) A f
  rwa [range_subspaceBasisMatrix_mulVecLin W] at h

@[simp, grind =] theorem subspaceGalerkinApprox_bot (A : Matrix (Fin N_h) (Fin N_h) ℝ)
    (f : Fin N_h → ℝ) : subspaceGalerkinApprox (⊥ : Submodule ℝ (Fin N_h → ℝ)) A f = 0 :=
  (Submodule.mem_bot ℝ).mp (subspaceGalerkinApprox_mem ⊥ A f)

/-- **Basis-independence of `subspaceGalerkinApprox`**: coincides unconditionally with
`reducedReconstruction V_mat A f` whenever `LinearMap.range V_mat.mulVecLin = W` and
`Function.Injective V_mat.mulVec`. -/
theorem subspaceGalerkinApprox_eq_reducedReconstruction {N : ℕ}
    {W : Submodule ℝ (Fin N_h → ℝ)} {V_mat : Matrix (Fin N_h) (Fin N) ℝ}
    (hW : LinearMap.range V_mat.mulVecLin = W) (hV : Function.Injective V_mat.mulVec)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    subspaceGalerkinApprox W A f = reducedReconstruction V_mat A f := by
  have hNM : N = Module.finrank ℝ W := by
    have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective V_mat.mulVecLin hV)
    rw [Module.finrank_fin_fun, hW] at heq; exact heq
  subst hNM; let B := subspaceBasisMatrix W
  have hcol : ∀ j : Fin (Module.finrank ℝ W), V_mat *ᵥ Pi.single j 1 ∈ W := fun j ↦ by
    have hm := LinearMap.mem_range_self V_mat.mulVecLin (Pi.single j 1)
    rwa [Matrix.mulVecLin_apply, hW] at hm
  let R : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.of fun k j ↦ (Module.finBasis ℝ W).equivFun ⟨V_mat *ᵥ Pi.single j 1, hcol j⟩ k
  have hBR : B * R = V_mat := by
    ext i j
    have h1 : ((B * R) *ᵥ Pi.single j (1 : ℝ)) i = (B * R) i j := by simp [Matrix.mulVec_single]
    have h2 : (V_mat *ᵥ Pi.single j (1 : ℝ)) i = V_mat i j := by simp [Matrix.mulVec_single]
    rw [← h1, ← h2, ← Matrix.mulVec_mulVec]
    have hRj : R *ᵥ Pi.single j (1 : ℝ) =
        (Module.finBasis ℝ W).equivFun ⟨V_mat *ᵥ Pi.single j 1, hcol j⟩ := by
      ext k; simp [R, Matrix.mulVec_single]
    rw [hRj, subspaceBasisMatrix_mulVec, LinearEquiv.symm_apply_apply]
  have hR_unit : IsUnit R := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro c₁ c₂ hc; apply hV
    rw [← hBR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc]
  rw [← hBR, reducedReconstruction_mul_of_isUnit B hR_unit A f]; rfl

/-- Equal column-span invariance between any two injective basis matrices `V₁` and `V₂`. -/
theorem reducedReconstruction_eq_of_range_eq {N₁ N₂ : ℕ}
    {V₁ : Matrix (Fin N_h) (Fin N₁) ℝ} {V₂ : Matrix (Fin N_h) (Fin N₂) ℝ}
    (hrange : LinearMap.range V₁.mulVecLin = LinearMap.range V₂.mulVecLin)
    (hV₁ : Function.Injective V₁.mulVec) (hV₂ : Function.Injective V₂.mulVec)
    (A : Matrix (Fin N_h) (Fin N_h) ℝ) (f : Fin N_h → ℝ) :
    reducedReconstruction V₁ A f = reducedReconstruction V₂ A f := by
  rw [← subspaceGalerkinApprox_eq_reducedReconstruction rfl hV₁ A f,
    subspaceGalerkinApprox_eq_reducedReconstruction hrange.symm hV₂ A f]

/-- Existence of an `A`-orthonormal basis matrix `V_mat` with exact column span `W` for `A.PosDef`.
-/
theorem exists_isQOrthonormal_range_eq (W : Submodule ℝ (Fin N_h → ℝ))
    {A : Matrix (Fin N_h) (Fin N_h) ℝ} (hA : A.PosDef) :
    ∃ V_mat : Matrix (Fin N_h) (Fin (Module.finrank ℝ W)) ℝ,
      Matrix.IsQOrthonormal A V_mat ∧ LinearMap.range V_mat.mulVecLin = W := by
  let B := subspaceBasisMatrix W
  have hG : (reducedMatrix B A).PosDef :=
    posDef_reducedMatrix hA (subspaceBasisMatrix_mulVec_injective W)
  let R := hG.choleskyUpper
  have hRT : Rᵀ * R = reducedMatrix B A := hG.transpose_choleskyUpper_mul_self
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp
    ((Matrix.isUnit_iff_posDef_of_transpose_mul_self hRT).mpr hG)
  have hRTdet : IsUnit Rᵀ.det := by simpa only [Matrix.det_transpose] using hRdet
  refine ⟨B * R⁻¹, ?_, ?_⟩
  · rw [Matrix.isQOrthonormal_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc Rᵀ⁻¹ * Bᵀ * A * (B * R⁻¹)
        = Rᵀ⁻¹ * (Bᵀ * A * B) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Rᵀ⁻¹ * Rᵀ) * (R * R⁻¹) := by
          rw [← reducedMatrix_def, ← hRT]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul Rᵀ hRTdet, Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]
  · ext x; refine Iff.trans ?_ (SetLike.ext_iff.mp (range_subspaceBasisMatrix_mulVecLin W) x)
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨R⁻¹ *ᵥ c, ?_⟩, fun ⟨d, hd⟩ ↦ ⟨R *ᵥ d, ?_⟩⟩
    · change (B * R⁻¹) *ᵥ c = x at hc; change B *ᵥ (R⁻¹ *ᵥ c) = x; rwa [Matrix.mulVec_mulVec]
    · change (B * R⁻¹) *ᵥ (R *ᵥ d) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one]
      exact hd

/-- **Bridge to `Matrix.qOrthProj`**: for any `A`-orthonormal basis matrix `V_mat` with column span
`W`, `subspaceGalerkinApprox W A (A *ᵥ u) = Matrix.qOrthProj A V_mat *ᵥ u`. -/
theorem subspaceGalerkinApprox_eq_qOrthProj_mulVec {N : ℕ}
    {W : Submodule ℝ (Fin N_h → ℝ)} {A : Matrix (Fin N_h) (Fin N_h) ℝ}
    {V_mat : Matrix (Fin N_h) (Fin N) ℝ}
    (hQ : Matrix.IsQOrthonormal A V_mat) (hW : LinearMap.range V_mat.mulVecLin = W)
    (u : Fin N_h → ℝ) : subspaceGalerkinApprox W A (A *ᵥ u) = Matrix.qOrthProj A V_mat *ᵥ u := by
  rw [subspaceGalerkinApprox_eq_reducedReconstruction hW hQ.mulVec_injective A (A *ᵥ u),
    reducedReconstruction_def, reducedCoeff_def, reducedMatrix_def,
    (Matrix.isQOrthonormal_def A V_mat).mp hQ, inv_one, Matrix.one_mulVec, reducedRhs_def,
    Matrix.qOrthProj_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

end SubspaceGalerkinSolver

/-! ### 3. Dual-Norm Squared Residual Error, SPD Ritz Equivalence, and GSM Axioms -/

section ResidualAndRitz
variable {Param : Type*} {N_h N : ℕ}
  {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ} {f u_fe : Param → Fin N_h → ℝ}

/-- Matrix-basis dual-$(A(p))^{-1}$ squared residual `‖f(p) - A(p) V_mat u_N(p)‖²_{(A(p))⁻¹}`. -/
noncomputable def rbMatrixResidualSq (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ) (f : Param → Fin N_h → ℝ) (p : Param) : ℝ :=
  Matrix.qNormSq (A p)⁻¹ (f p - A p *ᵥ reducedReconstruction V_mat (A p) (f p))
/-- Defining formula for `rbMatrixResidualSq`. -/
theorem rbMatrixResidualSq_def (V_mat : Matrix (Fin N_h) (Fin N) ℝ)
    (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ) (f : Param → Fin N_h → ℝ) (p : Param) :
    rbMatrixResidualSq V_mat A f p =
      Matrix.qNormSq (A p)⁻¹ (f p - A p *ᵥ reducedReconstruction V_mat (A p) (f p)) := rfl

/-- Configuration-indexed dual-$(A(p))^{-1}$ squared residual error `err(p, γ)` on `V_γ`. -/
noncomputable def rbResidualError (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f u_fe : Param → Fin N_h → ℝ) (p : Param) (γ : Finset Param) : ℝ :=
  Matrix.qNormSq (A p)⁻¹
    (f p - A p *ᵥ subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p))
/-- Defining formula for `rbResidualError`. -/
theorem rbResidualError_def (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f u_fe : Param → Fin N_h → ℝ) (p : Param) (γ : Finset Param) :
    rbResidualError A f u_fe p γ =
      Matrix.qNormSq (A p)⁻¹
        (f p - A p *ᵥ subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p)) := rfl

/-- Bridge identifying `rbResidualError` with `rbMatrixResidualSq` for any injective basis matrix.
-/
theorem rbResidualError_eq_rbMatrixResidualSq {V_mat : Matrix (Fin N_h) (Fin N) ℝ}
    {γ : Finset Param} (hW : LinearMap.range V_mat.mulVecLin = reducedBasisSubspace u_fe γ)
    (hV : Function.Injective V_mat.mulVec) (p : Param) :
    rbResidualError A f u_fe p γ = rbMatrixResidualSq V_mat A f p := by
  rw [rbResidualError_def, rbMatrixResidualSq_def,
    subspaceGalerkinApprox_eq_reducedReconstruction hW hV]

/-- Worst-case residual COP loss `ℒ_res(γ) = sup_{p ∈ P} err(p, γ)`. -/
noncomputable def rbResidualLoss (P : Set Param) (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f u_fe : Param → Fin N_h → ℝ) (γ : Finset Param) : ℝ :=
  Optimization.maxLoss P (rbResidualError A f u_fe) γ
/-- Defining formula for `rbResidualLoss`. -/
theorem rbResidualLoss_def (P : Set Param) (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f u_fe : Param → Fin N_h → ℝ) (γ : Finset Param) :
    rbResidualLoss P A f u_fe γ = Optimization.maxLoss P (rbResidualError A f u_fe) γ := rfl

/-- Explicit `sSup` formula for `rbResidualLoss`. -/
theorem rbResidualLoss_eq_sSup (P : Set Param) (A : Param → Matrix (Fin N_h) (Fin N_h) ℝ)
    (f u_fe : Param → Fin N_h → ℝ) (γ : Finset Param) :
    rbResidualLoss P A f u_fe γ = sSup ((fun p ↦ rbResidualError A f u_fe p γ) '' P) :=
  Optimization.maxLoss_def P (rbResidualError A f u_fe) γ

/-- Nonnegativity of `rbResidualError A f u_fe p γ` whenever `(A p).PosDef`. -/
theorem rbResidualError_nonneg (f u_fe : Param → Fin N_h → ℝ) {p : Param} (hA : (A p).PosDef)
    (γ : Finset Param) : 0 ≤ rbResidualError A f u_fe p γ := by
  rw [rbResidualError_def]
  exact Matrix.qNormSq_nonneg ((Matrix.posDef_inv_iff (M := A p)).mpr hA).posSemidef _

/-- **Fundamental SPD Energy-Norm Identity**: when `(A p).PosDef` and `A p *ᵥ u_fe p = f p`,
`rbResidualError` equals `Matrix.qNormSq (A p) (u_fe p - u_γ p)`. -/
theorem rbResidualError_eq_qNormSq {p : Param} (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p)
    (γ : Finset Param) :
    rbResidualError A f u_fe p γ =
      Matrix.qNormSq (A p)
        (u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p)) := by
  rw [rbResidualError_def, ← hfe, ← Matrix.mulVec_sub, Matrix.qNormSq_inv_mulVec hA]

private lemma isSymm_of_posDef {Q : Matrix (Fin N_h) (Fin N_h) ℝ} (hQ : Q.PosDef) : Q.IsSymm := by
  change Qᵀ = Q
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.1

/-- **SPD `A(p)`-Pythagorean Decomposition** on `reducedBasisSubspace u_fe γ`. -/
theorem qNormSq_sub_eq_rbResidualError_add {p : Param} (hA : (A p).PosDef)
    (hfe : A p *ᵥ u_fe p = f p) {γ : Finset Param} {w : Fin N_h → ℝ}
    (hw : w ∈ reducedBasisSubspace u_fe γ) :
    Matrix.qNormSq (A p) (u_fe p - w) = rbResidualError A f u_fe p γ +
      Matrix.qNormSq (A p)
        (subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p) - w) := by
  obtain ⟨V_mat, hQ, hW⟩ := exists_isQOrthonormal_range_eq (reducedBasisSubspace u_fe γ) hA
  obtain ⟨a, rfl⟩ : w ∈ LinearMap.range V_mat.mulVecLin := hW.symm ▸ hw
  change Matrix.qNormSq (A p) (u_fe p - V_mat *ᵥ a) = _
  rw [rbResidualError_eq_qNormSq hA hfe γ, ← hfe, subspaceGalerkinApprox_eq_qOrthProj_mulVec hQ hW]
  exact hQ.qNormSq_pythagorean (isSymm_of_posDef hA) (u_fe p) a

/-- **Ritz Variational Optimality**: `rbResidualError A f u_fe p γ ≤ qNormSq (A p) (u_fe p - w)` for
all `w ∈ reducedBasisSubspace u_fe γ`. -/
theorem rbResidualError_le_qNormSq_sub {p : Param} (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p)
    {γ : Finset Param} {w : Fin N_h → ℝ} (hw : w ∈ reducedBasisSubspace u_fe γ) :
    rbResidualError A f u_fe p γ ≤ Matrix.qNormSq (A p) (u_fe p - w) := by
  rw [qNormSq_sub_eq_rbResidualError_add hA hfe hw]
  linarith [Matrix.qNormSq_nonneg hA.posSemidef
    (subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p) - w)]

/-- **Exact Ritz Variational Minimum Identity** over `reducedBasisSubspace u_fe γ`. -/
theorem rbResidualError_eq_sInf_qNormSq {p : Param} (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p)
    (γ : Finset Param) :
    rbResidualError A f u_fe p γ = sInf ((fun w ↦ Matrix.qNormSq (A p) (u_fe p - w)) ''
      (reducedBasisSubspace u_fe γ : Set (Fin N_h → ℝ))) := by
  set W := reducedBasisSubspace u_fe γ
  have hmem : rbResidualError A f u_fe p γ ∈
      (fun w ↦ Matrix.qNormSq (A p) (u_fe p - w)) '' (W : Set (Fin N_h → ℝ)) :=
    ⟨subspaceGalerkinApprox W (A p) (f p), subspaceGalerkinApprox_mem W (A p) (f p),
      (rbResidualError_eq_qNormSq hA hfe γ).symm⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le ⟨0, ?_⟩ hmem)
  · rintro _ ⟨w, hw, rfl⟩; exact rbResidualError_le_qNormSq_sub hA hfe hw
  · rintro _ ⟨w, _, rfl⟩; exact Matrix.qNormSq_nonneg hA.posSemidef (u_fe p - w)

/-- Definiteness: `rbResidualError A f u_fe p γ = 0 ↔ u_fe p ∈ reducedBasisSubspace u_fe γ`. -/
theorem rbResidualError_eq_zero_iff {p : Param} (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p)
    {γ : Finset Param} : rbResidualError A f u_fe p γ = 0 ↔ u_fe p ∈ reducedBasisSubspace u_fe γ :=
  ⟨fun h0 ↦ by
    rw [rbResidualError_eq_qNormSq hA hfe γ, Matrix.qNormSq_eq_zero_iff hA, sub_eq_zero] at h0
    exact h0 ▸ subspaceGalerkinApprox_mem (reducedBasisSubspace u_fe γ) (A p) (f p),
   fun hmem ↦ le_antisymm (by simpa only [sub_self, Matrix.qNormSq_zero] using
      rbResidualError_le_qNormSq_sub hA hfe hmem) (rbResidualError_nonneg f u_fe hA γ)⟩

/-- **Exact reproduction at configuration points**: `p ∈ γ → rbResidualError A f u_fe p γ = 0`. -/
theorem rbResidualError_eq_zero_of_mem {p : Param} {γ : Finset Param} (hpγ : p ∈ γ)
    (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p) : rbResidualError A f u_fe p γ = 0 :=
  (rbResidualError_eq_zero_iff hA hfe).mpr (apply_mem_reducedBasisSubspace hpγ)

/-- **Exact Galerkin solution recovery at configuration points**: `p ∈ γ → u_γ(p) = u_fe p`. -/
theorem subspaceGalerkinApprox_eq_fe_of_mem {p : Param} {γ : Finset Param} (hpγ : p ∈ γ)
    (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p) :
    subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p) = u_fe p := by
  have h0 := rbResidualError_eq_zero_of_mem hpγ hA hfe
  rw [rbResidualError_eq_qNormSq hA hfe γ, Matrix.qNormSq_eq_zero_iff hA, sub_eq_zero] at h0
  exact h0.symm

/-- **Configuration antitonicity**: `γ₁ ⊆ γ₂ → rbResidualError p γ₂ ≤ rbResidualError p γ₁`. -/
theorem rbResidualError_antitone {p : Param} (hA : (A p).PosDef) (hfe : A p *ᵥ u_fe p = f p)
    {γ₁ γ₂ : Finset Param} (hsub : γ₁ ⊆ γ₂) :
    rbResidualError A f u_fe p γ₂ ≤ rbResidualError A f u_fe p γ₁ := by
  rw [rbResidualError_eq_qNormSq hA hfe γ₁]
  exact rbResidualError_le_qNormSq_sub hA hfe
    (reducedBasisSubspace_mono hsub
      (subspaceGalerkinApprox_mem (reducedBasisSubspace u_fe γ₁) (A p) (f p)))

private lemma dotProduct_self_eq_norm_toLp_sq (x : Fin N_h → ℝ) :
    dotProduct x x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (WithLp.toLp 2 x), PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma abs_dotProduct_mulVec_le_opNorm (M : Matrix (Fin N_h) (Fin N_h) ℝ)
    (x y : Fin N_h → ℝ) :
    |dotProduct x (M *ᵥ y)| ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have hinner : dotProduct x (M *ᵥ y) =
      ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      (Matrix.inner_toEuclideanCLM M (WithLp.toLp 2 x) (WithLp.toLp 2 y)).symm
  rw [hinner]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M _) (norm_nonneg _)).trans_eq
      (by ring))

/-- Lower Euclidean $\ell_2$ error bound via coercivity constant `α`. -/
theorem mul_norm_toLp_sq_le_rbResidualError {p : Param} (hA : (A p).PosDef)
    (hfe : A p *ᵥ u_fe p = f p) {α : ℝ}
    (hcoer : ∀ x : Fin N_h → ℝ, α * dotProduct x x ≤ dotProduct x (A p *ᵥ x)) (γ : Finset Param) :
    α * ‖WithLp.toLp 2
      (u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p))‖ ^ 2 ≤
      rbResidualError A f u_fe p γ := by
  rw [rbResidualError_eq_qNormSq hA hfe γ, Matrix.qNormSq_def, Matrix.qInner_def,
    ← dotProduct_self_eq_norm_toLp_sq]
  exact hcoer _

/-- Upper Euclidean $\ell_2$ error bound via spectral operator-norm bound `‖A p‖ ≤ M`. -/
theorem rbResidualError_le_mul_norm_toLp_sq {p : Param} (hA : (A p).PosDef)
    (hfe : A p *ᵥ u_fe p = f p) {M : ℝ} (hM : ‖A p‖ ≤ M) (γ : Finset Param) :
    rbResidualError A f u_fe p γ ≤ M * ‖WithLp.toLp 2
      (u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p))‖ ^ 2 := by
  set e := u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p)
  rw [rbResidualError_eq_qNormSq hA hfe γ, Matrix.qNormSq_def, Matrix.qInner_def]
  exact (le_abs_self _).trans ((abs_dotProduct_mulVec_le_opNorm (A p) e e).trans
    (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)))

/-- **Two-sided equivalence between `rbResidualError` and squared Euclidean $\ell_2$ error**. -/
theorem rbResidualError_equiv_euclidean_sq {p : Param} (hA : (A p).PosDef)
    (hfe : A p *ᵥ u_fe p = f p) {α M : ℝ}
    (hcoer : ∀ x : Fin N_h → ℝ, α * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hM : ‖A p‖ ≤ M) (γ : Finset Param) :
    α * ‖WithLp.toLp 2
        (u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p))‖ ^ 2 ≤
      rbResidualError A f u_fe p γ ∧
    rbResidualError A f u_fe p γ ≤ M * ‖WithLp.toLp 2
        (u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p))‖ ^ 2 :=
  ⟨mul_norm_toLp_sq_le_rbResidualError hA hfe hcoer γ,
    rbResidualError_le_mul_norm_toLp_sq hA hfe hM γ⟩

/-- Euclidean $\ell_2$ Céa quasi-optimality `‖u_fe p - u_γ p‖₂² ≤ (M / α) * ‖u_fe p - w‖₂²`. -/
theorem norm_toLp_sub_subspaceGalerkinApprox_sq_le {p : Param} (hA : (A p).PosDef)
    (hfe : A p *ᵥ u_fe p = f p) {α M : ℝ} (hα : 0 < α)
    (hcoer : ∀ x : Fin N_h → ℝ, α * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hM : ‖A p‖ ≤ M) {γ : Finset Param} {w : Fin N_h → ℝ} (hw : w ∈ reducedBasisSubspace u_fe γ) :
    ‖WithLp.toLp 2
        (u_fe p - subspaceGalerkinApprox (reducedBasisSubspace u_fe γ) (A p) (f p))‖ ^ 2 ≤
      (M / α) * ‖WithLp.toLp 2 (u_fe p - w)‖ ^ 2 := by
  have h1 := mul_norm_toLp_sq_le_rbResidualError hA hfe hcoer γ
  have h2 := rbResidualError_le_qNormSq_sub hA hfe hw
  have h3 : Matrix.qNormSq (A p) (u_fe p - w) ≤ M * ‖WithLp.toLp 2 (u_fe p - w)‖ ^ 2 := by
    rw [Matrix.qNormSq_def, Matrix.qInner_def]
    exact (le_abs_self _).trans ((abs_dotProduct_mulVec_le_opNorm (A p) _ _).trans
      (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith

/-- Uniform $\ell_2$ norm bound `‖WithLp.toLp 2 (u_fe p)‖ ≤ M_f / α` for coercive FEM solutions. -/
theorem IsFeSolution.norm_toLp_le {P : Set Param} (hfe : IsFeSolution A f u_fe P) {α M_f : ℝ≥0}
    (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddf : ∀ p ∈ P, ‖WithLp.toLp 2 (f p)‖ ≤ M_f) {p : Param} (hp : p ∈ P) :
    ‖WithLp.toLp 2 (u_fe p)‖ ≤ (M_f / α : ℝ≥0) := by
  set xp := WithLp.toLp 2 (u_fe p)
  rcases eq_or_lt_of_le (norm_nonneg xp) with h0 | hpos
  · rw [← h0]; positivity
  · have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
    have h1 : (α : ℝ) * ‖xp‖ * ‖xp‖ ≤ M_f * ‖xp‖ := by
      calc (α : ℝ) * ‖xp‖ * ‖xp‖
          = (α : ℝ) * dotProduct (u_fe p) (u_fe p) := by rw [dotProduct_self_eq_norm_toLp_sq]; ring
        _ ≤ dotProduct (u_fe p) (A p *ᵥ u_fe p) := hcoer p hp (u_fe p)
        _ = ⟪xp, WithLp.toLp 2 (f p)⟫_ℝ := by
            rw [hfe p hp, PiLp.inner_apply]; simp [xp, dotProduct, mul_comm]
        _ ≤ ‖xp‖ * ‖WithLp.toLp 2 (f p)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ M_f * ‖xp‖ := by
            linarith [mul_le_mul_of_nonneg_left (hbddf p hp) (norm_nonneg xp)]
    rw [NNReal.coe_div, le_div_iff₀ hα_pos, mul_comm]; exact le_of_mul_le_mul_right h1 hpos

end ResidualAndRitz

section ResidualLipschitzAndGsm
variable {Param : Type*} [PseudoMetricSpace Param] {N_h Q_a Q_f : ℕ}
  {P : Set Param} {A : Param → Matrix (Fin N_h) (Fin N_h) ℝ} {f u_fe : Param → Fin N_h → ℝ}

/-- Explicit configuration-independent Lipschitz constant for `rbResidualError` obtained via the
variational envelope bound. -/
noncomputable def rbResidualLipConst (α M_A M_u L_A L_u : ℝ≥0) : ℝ≥0 :=
  2 * M_A * (M_u + NNReal.sqrt (M_A / α) * M_u) * L_u + L_A * (M_A / α) * M_u ^ 2
/-- Defining formula for `rbResidualLipConst`. -/
theorem rbResidualLipConst_def (α M_A M_u L_A L_u : ℝ≥0) :
    rbResidualLipConst α M_A M_u L_A L_u =
      2 * M_A * (M_u + NNReal.sqrt (M_A / α) * M_u) * L_u + L_A * (M_A / α) * M_u ^ 2 := rfl

/-- Lipschitz continuity of `p ↦ WithLp.toLp 2 (u_fe p)` on `P` under uniform coercivity `0 < α`.
-/
theorem IsFeSolution.lipschitzOnWith_toLp (hfe : IsFeSolution A f u_fe P) {α M_f L_A L_f : ℝ≥0}
    (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddf : ∀ p ∈ P, ‖WithLp.toLp 2 (f p)‖ ≤ M_f) (hlipA : LipschitzOnWith L_A A P)
    (hlipf : LipschitzOnWith L_f (fun p ↦ WithLp.toLp 2 (f p)) P) :
    LipschitzOnWith ((L_f + L_A * (M_f / α)) / α) (fun p ↦ WithLp.toLp 2 (u_fe p)) P := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq
  set δ := u_fe p - u_fe q; set d := WithLp.toLp 2 δ
  rw [show dist (WithLp.toLp 2 (u_fe p)) (WithLp.toLp 2 (u_fe q)) = ‖d‖ by
    rw [dist_eq_norm, ← WithLp.toLp_sub]]
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hdpos
  · rw [← hd0]; positivity
  · have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
    have hres : A p *ᵥ δ = (f p - f q) - (A p - A q) *ᵥ u_fe q := by
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec, hfe p hp, hfe q hq]; abel
    have hxq : ‖WithLp.toLp 2 (u_fe q)‖ ≤ (M_f / α : ℝ≥0) := hfe.norm_toLp_le hα hcoer hbddf hq
    have hf_dist : ‖WithLp.toLp 2 (f p - f q)‖ ≤ L_f * dist p q := by
      rw [WithLp.toLp_sub]; simpa only [dist_eq_norm] using hlipf.dist_le_mul p hp q hq
    have hA_dist : ‖A p - A q‖ ≤ L_A * dist p q := by
      simpa only [dist_eq_norm] using hlipA.dist_le_mul p hp q hq
    have hpair1 : |dotProduct δ (f p - f q)| ≤ ‖d‖ * (L_f * dist p q) := by
      rw [show dotProduct δ (f p - f q) = ⟪d, WithLp.toLp 2 (f p - f q)⟫_ℝ by
        rw [PiLp.inner_apply]; simp [d, dotProduct, mul_comm]]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hf_dist (norm_nonneg d))
    have hpair2 : |dotProduct δ ((A p - A q) *ᵥ u_fe q)| ≤ ‖d‖ * (L_A * dist p q * ↑(M_f / α)) :=
      (abs_dotProduct_mulVec_le_opNorm (A p - A q) δ (u_fe q)).trans
        ((by gcongr : ‖A p - A q‖ * ‖d‖ * ‖WithLp.toLp 2 (u_fe q)‖ ≤
          (L_A * dist p q) * ‖d‖ * ↑(M_f / α)).trans_eq (by ring))
    have h1 : (α : ℝ) * ‖d‖ * ‖d‖ ≤ ((L_f : ℝ) + L_A * ↑(M_f / α)) * dist p q * ‖d‖ := by
      calc (α : ℝ) * ‖d‖ * ‖d‖
          = (α : ℝ) * dotProduct δ δ := by rw [dotProduct_self_eq_norm_toLp_sq]; ring
        _ ≤ dotProduct δ (A p *ᵥ δ) := hcoer p hp δ
        _ = dotProduct δ (f p - f q) - dotProduct δ ((A p - A q) *ᵥ u_fe q) := by
            rw [hres, dotProduct_sub]
        _ ≤ ‖d‖ * (L_f * dist p q) + ‖d‖ * (L_A * dist p q * ↑(M_f / α)) := by
            linarith [le_abs_self (dotProduct δ (f p - f q)),
              neg_le_abs (dotProduct δ ((A p - A q) *ᵥ u_fe q)), hpair1, hpair2]
        _ = ((L_f : ℝ) + L_A * ↑(M_f / α)) * dist p q * ‖d‖ := by ring
    have h2 := le_of_mul_le_mul_right h1 hdpos
    rw [NNReal.coe_div, div_mul_eq_mul_div, le_div_iff₀ hα_pos]; push_cast at h2 ⊢; linarith

private lemma rbResidualError_sub_le (hPD : ∀ p ∈ P, (A p).PosDef) (hfe : IsFeSolution A f u_fe P)
    {α M_A M_u L_A L_u : ℝ≥0} (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddA : ∀ p ∈ P, ‖A p‖ ≤ M_A) (hlipA : LipschitzOnWith L_A A P)
    (hbddu : ∀ p ∈ P, ‖WithLp.toLp 2 (u_fe p)‖ ≤ M_u)
    (hlipu : LipschitzOnWith L_u (fun p ↦ WithLp.toLp 2 (u_fe p)) P)
    (γ : Finset Param) {p q : Param} (hp : p ∈ P) (hq : q ∈ P) :
    rbResidualError A f u_fe p γ - rbResidualError A f u_fe q γ ≤
      (rbResidualLipConst α M_A M_u L_A L_u : ℝ) * dist p q := by
  set W := reducedBasisSubspace u_fe γ; set w_q := subspaceGalerkinApprox W (A q) (f q)
  set y_p := u_fe p - w_q; set y_q := u_fe q - w_q; set R_q : ℝ≥0 := NNReal.sqrt (M_A / α) * M_u
  have hJp := rbResidualError_le_qNormSq_sub (hPD p hp) (hfe p hp)
    (subspaceGalerkinApprox_mem W (A q) (f q))
  have hJq := rbResidualError_eq_qNormSq (hPD q hq) (hfe q hq) γ
  have hyq_sq : ‖WithLp.toLp 2 y_q‖ ^ 2 ≤ ↑(M_A / α) * (M_u : ℝ) ^ 2 := by
    have hc := norm_toLp_sub_subspaceGalerkinApprox_sq_le (hPD q hq) (hfe q hq)
      (NNReal.coe_pos.mpr hα) (hcoer q hq) (hbddA q hq) (γ := γ) (Submodule.zero_mem W)
    rw [sub_zero] at hc; refine hc.trans ?_; rw [NNReal.coe_div]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg M_u) |>.mpr (hbddu q hq)) (by positivity)
  have hyq : ‖WithLp.toLp 2 y_q‖ ≤ R_q := by
    refine (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg R_q)).mp (hyq_sq.trans_eq ?_)
    dsimp only [R_q]; push_cast; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdu : ‖WithLp.toLp 2 (y_p - y_q)‖ ≤ L_u * dist p q := by
    rw [show y_p - y_q = u_fe p - u_fe q by simp [y_p, y_q], WithLp.toLp_sub]
    simpa only [dist_eq_norm] using hlipu.dist_le_mul p hp q hq
  have hyp : ‖WithLp.toLp 2 y_p‖ ≤ 2 * (M_u : ℝ) + (R_q : ℝ) := by
    rw [show WithLp.toLp 2 y_p = (WithLp.toLp 2 (u_fe p) - WithLp.toLp 2 (u_fe q)) +
      WithLp.toLp 2 y_q by ext i; simp [y_p, y_q]]
    linarith [norm_add_le (WithLp.toLp 2 (u_fe p) - WithLp.toLp 2 (u_fe q)) (WithLp.toLp 2 y_q),
      norm_sub_le (WithLp.toLp 2 (u_fe p)) (WithLp.toLp 2 (u_fe q)), hbddu p hp, hbddu q hq]
  have hdecomp : Matrix.qNormSq (A p) y_p - Matrix.qNormSq (A q) y_q =
      dotProduct (y_p - y_q) (A p *ᵥ y_p) + dotProduct y_q (A p *ᵥ (y_p - y_q)) +
        dotProduct y_q ((A p - A q) *ᵥ y_q) := by
    simp only [Matrix.qNormSq_def, Matrix.qInner_def, sub_dotProduct, Matrix.mulVec_sub,
      dotProduct_sub, Matrix.sub_mulVec]; ring
  have ht1 : dotProduct (y_p - y_q) (A p *ᵥ y_p) ≤
      (M_A : ℝ) * (L_u * dist p q) * (2 * (M_u : ℝ) + (R_q : ℝ)) :=
    (le_abs_self _).trans ((abs_dotProduct_mulVec_le_opNorm (A p) (y_p - y_q) y_p).trans
      (mul_le_mul (mul_le_mul (hbddA p hp) hdu (norm_nonneg _) (NNReal.coe_nonneg M_A))
        hyp (norm_nonneg _) (by positivity)))
  have ht2 : dotProduct y_q (A p *ᵥ (y_p - y_q)) ≤ (M_A : ℝ) * (R_q : ℝ) * (L_u * dist p q) :=
    (le_abs_self _).trans ((abs_dotProduct_mulVec_le_opNorm (A p) y_q (y_p - y_q)).trans
      (mul_le_mul (mul_le_mul (hbddA p hp) hyq (norm_nonneg _) (NNReal.coe_nonneg M_A))
        hdu (norm_nonneg _) (by positivity)))
  have ht3 : dotProduct y_q ((A p - A q) *ᵥ y_q) ≤
      (L_A * dist p q) * (↑(M_A / α) * (M_u : ℝ) ^ 2) := by
    have hAd : ‖A p - A q‖ ≤ L_A * dist p q := by
      simpa only [dist_eq_norm] using hlipA.dist_le_mul p hp q hq
    exact (le_abs_self _).trans ((abs_dotProduct_mulVec_le_opNorm (A p - A q) y_q y_q).trans
      (by rw [mul_assoc, ← sq]; exact mul_le_mul hAd hyq_sq (sq_nonneg _) (by positivity)))
  have hsum_le : rbResidualError A f u_fe p γ - rbResidualError A f u_fe q γ ≤
      (M_A : ℝ) * (L_u * dist p q) * (2 * (M_u : ℝ) + (R_q : ℝ)) +
        (M_A : ℝ) * (R_q : ℝ) * (L_u * dist p q) +
        (L_A * dist p q) * (↑(M_A / α) * (M_u : ℝ) ^ 2) := by linarith
  refine hsum_le.trans_eq ?_; rw [rbResidualLipConst_def]; dsimp only [R_q]; push_cast; ring

/-- **Variational-envelope Lipschitz continuity of `rbResidualError`** given bounds on `u_fe`. -/
theorem lipschitzOnWith_rbResidualError_of_lipschitz_u (hPD : ∀ p ∈ P, (A p).PosDef)
    (hfe : IsFeSolution A f u_fe P) {α M_A M_u L_A L_u : ℝ≥0} (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddA : ∀ p ∈ P, ‖A p‖ ≤ M_A) (hlipA : LipschitzOnWith L_A A P)
    (hbddu : ∀ p ∈ P, ‖WithLp.toLp 2 (u_fe p)‖ ≤ M_u)
    (hlipu : LipschitzOnWith L_u (fun p ↦ WithLp.toLp 2 (u_fe p)) P) (γ : Finset Param) :
    LipschitzOnWith (rbResidualLipConst α M_A M_u L_A L_u)
      (fun p ↦ rbResidualError A f u_fe p γ) P := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp q hq; rw [Real.dist_eq, abs_le]
  refine ⟨?_, rbResidualError_sub_le hPD hfe hα hcoer hbddA hlipA hbddu hlipu γ hp hq⟩
  have hqp := rbResidualError_sub_le hPD hfe hα hcoer hbddA hlipA hbddu hlipu γ hq hp
  rw [dist_comm] at hqp; linarith

/-- Uniform Lipschitz continuity of `rbResidualError` from coercivity and Lipschitz `(A, f)`. -/
theorem lipschitzOnWith_rbResidualError (hPD : ∀ p ∈ P, (A p).PosDef)
    (hfe : IsFeSolution A f u_fe P) {α M_A M_f L_A L_f : ℝ≥0} (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddA : ∀ p ∈ P, ‖A p‖ ≤ M_A) (hbddf : ∀ p ∈ P, ‖WithLp.toLp 2 (f p)‖ ≤ M_f)
    (hlipA : LipschitzOnWith L_A A P)
    (hlipf : LipschitzOnWith L_f (fun p ↦ WithLp.toLp 2 (f p)) P) (γ : Finset Param) :
    LipschitzOnWith (rbResidualLipConst α M_A (M_f / α) L_A ((L_f + L_A * (M_f / α)) / α))
      (fun p ↦ rbResidualError A f u_fe p γ) P :=
  lipschitzOnWith_rbResidualError_of_lipschitz_u hPD hfe hα hcoer hbddA hlipA
    (fun _ hp ↦ hfe.norm_toLp_le hα hcoer hbddf hp)
    (hfe.lipschitzOnWith_toLp hα hcoer hbddf hlipA hlipf) γ

/-- **Main SPD Dual-Residual `Optimization.IsGsmObjective` Theorem**: under uniform SPD coercivity
`0 < α`, spectral boundedness, and Lipschitz continuity of `(A, f)` on `P`, `rbResidualError`
satisfies all 4 axioms of `Optimization.IsGsmObjective`. -/
theorem isGsmObjective_rbResidualError (hPD : ∀ p ∈ P, (A p).PosDef)
    (hfe : IsFeSolution A f u_fe P) {α M_A M_f L_A L_f : ℝ≥0} (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddA : ∀ p ∈ P, ‖A p‖ ≤ M_A) (hbddf : ∀ p ∈ P, ‖WithLp.toLp 2 (f p)‖ ≤ M_f)
    (hlipA : LipschitzOnWith L_A A P)
    (hlipf : LipschitzOnWith L_f (fun p ↦ WithLp.toLp 2 (f p)) P) :
    Optimization.IsGsmObjective P (rbResidualError A f u_fe)
      (rbResidualLipConst α M_A (M_f / α) L_A ((L_f + L_A * (M_f / α)) / α)) where
  nonneg _ hp γ _ := rbResidualError_nonneg f u_fe (hPD _ hp) γ
  lipschitzOn γ _ := lipschitzOnWith_rbResidualError hPD hfe hα hcoer hbddA hbddf hlipA hlipf γ
  vanish_mem _ hγ p hp :=
    rbResidualError_eq_zero_of_mem hp (hPD p (hγ (Finset.mem_coe.mpr hp)))
      (hfe p (hγ (Finset.mem_coe.mpr hp)))
  antitone_config p hp _ _ _ hsub := rbResidualError_antitone (hPD p hp) (hfe p hp) hsub

/-- Lipschitz continuity of `affineMatrixSum θ_a A_comp` from Lipschitz scalar coefficients `θ_a`.
-/
theorem lipschitzOnWith_affineMatrixSum {θ_a : Fin Q_a → Param → ℝ}
    (A_comp : Fin Q_a → Matrix (Fin N_h) (Fin N_h) ℝ) {L_θ : Fin Q_a → ℝ≥0}
    (hlip : ∀ q : Fin Q_a, LipschitzOnWith (L_θ q) (θ_a q) P) :
    LipschitzOnWith (∑ q : Fin Q_a, L_θ q * ‖A_comp q‖₊) (affineMatrixSum θ_a A_comp) P := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp r hr
  rw [dist_eq_norm, affineMatrixSum_def, affineMatrixSum_def, ← Finset.sum_sub_distrib]
  calc ‖∑ q : Fin Q_a, (θ_a q p • A_comp q - θ_a q r • A_comp q)‖
      ≤ ∑ q : Fin Q_a, ‖θ_a q p • A_comp q - θ_a q r • A_comp q‖ := norm_sum_le _ _
    _ = ∑ q : Fin Q_a, |θ_a q p - θ_a q r| * ‖A_comp q‖ :=
        Finset.sum_congr rfl fun q _ ↦ by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ q : Fin Q_a, (L_θ q * dist p r) * ‖A_comp q‖ :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
          (by simpa only [Real.dist_eq] using (hlip q).dist_le_mul p hp r hr) (norm_nonneg _)
    _ = ↑(∑ q : Fin Q_a, L_θ q * ‖A_comp q‖₊) * dist p r := by
        push_cast [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lipschitz continuity of `p ↦ WithLp.toLp 2 (affineVecSum θ_f f_comp p)` from Lipschitz `θ_f`. -/
theorem lipschitzOnWith_toLp_affineVecSum {θ_f : Fin Q_f → Param → ℝ}
    (f_comp : Fin Q_f → Fin N_h → ℝ) {L_θ : Fin Q_f → ℝ≥0}
    (hlip : ∀ q : Fin Q_f, LipschitzOnWith (L_θ q) (θ_f q) P) :
    LipschitzOnWith (∑ q : Fin Q_f, L_θ q * ‖WithLp.toLp 2 (f_comp q)‖₊)
      (fun p ↦ WithLp.toLp 2 (affineVecSum θ_f f_comp p)) P := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro p hp r hr
  rw [dist_eq_norm, show WithLp.toLp 2 (affineVecSum θ_f f_comp p) -
      WithLp.toLp 2 (affineVecSum θ_f f_comp r) =
      ∑ q : Fin Q_f, (θ_f q p - θ_f q r) • WithLp.toLp 2 (f_comp q) by
    ext i; simp [affineVecSum_def, sub_mul, Finset.sum_sub_distrib]]
  calc ‖∑ q : Fin Q_f, (θ_f q p - θ_f q r) • WithLp.toLp 2 (f_comp q)‖
      ≤ ∑ q : Fin Q_f, ‖(θ_f q p - θ_f q r) • WithLp.toLp 2 (f_comp q)‖ := norm_sum_le _ _
    _ = ∑ q : Fin Q_f, |θ_f q p - θ_f q r| * ‖WithLp.toLp 2 (f_comp q)‖ :=
        Finset.sum_congr rfl fun q _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ q : Fin Q_f, (L_θ q * dist p r) * ‖WithLp.toLp 2 (f_comp q)‖ :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right
          (by simpa only [Real.dist_eq] using (hlip q).dist_le_mul p hp r hr) (norm_nonneg _)
    _ = ↑(∑ q : Fin Q_f, L_θ q * ‖WithLp.toLp 2 (f_comp q)‖₊) * dist p r := by
        push_cast [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On compact nonempty `P`, `rbResidualLoss P A f u_fe γ` is attained at some `pStar ∈ P`. -/
theorem exists_mem_eq_rbResidualLoss_of_isCompact (hP : IsCompact P) (hPne : P.Nonempty)
    (hPD : ∀ p ∈ P, (A p).PosDef) (hfe : IsFeSolution A f u_fe P)
    {α M_A M_f L_A L_f : ℝ≥0} (hα : 0 < α)
    (hcoer : ∀ p ∈ P, ∀ x : Fin N_h → ℝ, (α : ℝ) * dotProduct x x ≤ dotProduct x (A p *ᵥ x))
    (hbddA : ∀ p ∈ P, ‖A p‖ ≤ M_A) (hbddf : ∀ p ∈ P, ‖WithLp.toLp 2 (f p)‖ ≤ M_f)
    (hlipA : LipschitzOnWith L_A A P)
    (hlipf : LipschitzOnWith L_f (fun p ↦ WithLp.toLp 2 (f p)) P)
    {γ : Finset Param} (hγ : (γ : Set Param) ⊆ P) :
    ∃ pStar ∈ P, rbResidualError A f u_fe pStar γ = rbResidualLoss P A f u_fe γ ∧
      IsMaxOn (fun p ↦ rbResidualError A f u_fe p γ) P pStar := by
  let _ := isGsmObjective_rbResidualError hPD hfe hα hcoer hbddA hbddf hlipA hlipf
  exact Optimization.exists_mem_eq_maxLoss_of_isCompact
    (L_J := rbResidualLipConst α M_A (M_f / α) L_A ((L_f + L_A * (M_f / α)) / α)) hP hPne hγ

end ResidualLipschitzAndGsm

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Scalar stiffness coefficients `θ_a = (1, p)` for the 2-DOF affine SPD witness. -/
def rbWitnessThetaA : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun p ↦ p]

/-- Offline stiffness blocks `A_comp = (diag(1, 0), diag(0, 1))` on `Fin 2`. -/
def rbWitnessAComp : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]]

/-- Affine parametrized 2-DOF stiffness matrix `A(p) = diag(1, p)`. -/
def rbWitnessA (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  affineMatrixSum rbWitnessThetaA rbWitnessAComp p
/-- Defining formula for `rbWitnessA`. -/
theorem rbWitnessA_def (p : ℝ) :
    rbWitnessA p = affineMatrixSum rbWitnessThetaA rbWitnessAComp p := rfl
@[simp, grind =] theorem rbWitnessA_eq_diagonal (p : ℝ) :
    rbWitnessA p = Matrix.diagonal ![1, p] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rbWitnessA_def, Fin.sum_univ_two, rbWitnessThetaA, rbWitnessAComp]

/-- Constant load vector `f(p) = (1, 1)` in 1-term affine form on `Fin 2`. -/
def rbWitnessF (p : ℝ) : Fin 2 → ℝ :=
  affineVecSum (fun _ _ ↦ 1 : Fin 1 → ℝ → ℝ) (fun _ ↦ ![1, 1]) p
/-- Defining formula for `rbWitnessF`. -/
theorem rbWitnessF_def (p : ℝ) :
    rbWitnessF p = affineVecSum (fun _ _ ↦ 1 : Fin 1 → ℝ → ℝ) (fun _ ↦ ![1, 1]) p := rfl
@[simp, grind =] theorem rbWitnessF_eq (p : ℝ) : rbWitnessF p = ![1, 1] := by
  ext i; fin_cases i <;> simp [rbWitnessF_def]

/-- Exact 2-DOF FEM solution `u(p) = (1, p⁻¹)` for `rbWitnessA p *ᵥ u(p) = rbWitnessF p`. -/
noncomputable def rbWitnessU (p : ℝ) : Fin 2 → ℝ := ![1, p⁻¹]
/-- Defining formula for `rbWitnessU`. -/
theorem rbWitnessU_def (p : ℝ) : rbWitnessU p = ![1, p⁻¹] := rfl

private lemma rbWitnessA_posDef {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 10) : (rbWitnessA p).PosDef := by
  rw [rbWitnessA_eq_diagonal]; refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i; · norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hp.1]

private lemma rbWitness_isFeSolution :
    IsFeSolution rbWitnessA rbWitnessF rbWitnessU (Set.Icc (1 : ℝ) 10) := fun p hp ↦ by
  have hp0 : p ≠ 0 := by linarith [hp.1]
  rw [rbWitnessA_eq_diagonal, rbWitnessF_eq, rbWitnessU_def]
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, hp0]

/-- **2-DOF Affine SPD Non-Vacuity and Sharpness Witness on `Set.Icc 1 10`**: verifies
`Nontrivial (Fin 2)`, `HasAffineDecomposition`, `IsFeSolution`, `(rbWitnessA p).PosDef`,
offline-online reduced stiffness assembly, exact reproduction `rbResidualError = 0` at `p = 1`,
strict rational residual `rbResidualError = 1 / 6` off the 1D span at `p = 2`, global vanishing
`rbResidualLoss = 0` at 2 snapshots `{1, 2}`, and `Optimization.IsGsmObjective`. -/
theorem rb_spd_affine_witness_fin_two :
    let P : Set ℝ := Set.Icc 1 10
    let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    Nontrivial (Fin 2) ∧
      HasAffineDecomposition P rbWitnessA rbWitnessF rbWitnessThetaA rbWitnessAComp
        (fun _ _ ↦ 1 : Fin 1 → ℝ → ℝ) (fun _ ↦ ![1, 1]) ∧
      IsFeSolution rbWitnessA rbWitnessF rbWitnessU P ∧
      (∀ p ∈ P, (rbWitnessA p).PosDef) ∧
      (∀ p : ℝ, reducedMatrix V₁ (rbWitnessA p) = Matrix.of fun _ _ ↦ 1 + p) ∧
      rbResidualError rbWitnessA rbWitnessF rbWitnessU 1 {1} = 0 ∧
      rbResidualError rbWitnessA rbWitnessF rbWitnessU 2 {1} = 1 / 6 ∧
      rbResidualLoss P rbWitnessA rbWitnessF rbWitnessU {1, 2} = 0 ∧
      ∃ L_res : ℝ≥0,
        Optimization.IsGsmObjective P (rbResidualError rbWitnessA rbWitnessF rbWitnessU) L_res := by
  dsimp only
  have h1P : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 10 := by norm_num
  let V₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hV₁_inj : Function.Injective V₁.mulVec := fun a b hab ↦ by
    ext j; fin_cases j; simpa [V₁, Matrix.mulVec, dotProduct] using congr_fun hab 0
  have hV₁_range : LinearMap.range V₁.mulVecLin = reducedBasisSubspace rbWitnessU {1} := by
    rw [reducedBasisSubspace_singleton, show rbWitnessU 1 = ![1, 1] by
      ext i; fin_cases i <;> simp [rbWitnessU_def]]
    ext x; simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, ?_⟩⟩
    · ext i; fin_cases i <;> simpa [V₁, Matrix.mulVec, dotProduct] using congr_fun hc _
    · ext i; fin_cases i <;> simp [← hr, V₁, Matrix.mulVec, dotProduct]
  have hredV₁ : ∀ p : ℝ, reducedMatrix V₁ (rbWitnessA p) = Matrix.of fun _ _ ↦ 1 + p := fun p ↦ by
    rw [rbWitnessA_def, reducedMatrix_affineMatrixSum]; ext i j; fin_cases i; fin_cases j
    simp [V₁, reducedMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, rbWitnessThetaA,
      rbWitnessAComp]
  refine ⟨inferInstance, hasAffineDecomposition_affineSum _ _ _ _ _, rbWitness_isFeSolution,
    fun _ hp ↦ rbWitnessA_posDef hp, hredV₁,
    rbResidualError_eq_zero_of_mem (Finset.mem_singleton_self 1)
      (rbWitnessA_posDef h1P) (rbWitness_isFeSolution 1 h1P), ?_, ?_, ?_⟩
  · rw [rbResidualError_eq_rbMatrixResidualSq hV₁_range hV₁_inj 2, rbMatrixResidualSq_def]
    have hinv3 : (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ))⁻¹ = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) :=
      Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
    have hrec2 : reducedReconstruction V₁ (rbWitnessA 2) (rbWitnessF 2) = ![2 / 3, 2 / 3] := by
      rw [reducedReconstruction_def, reducedCoeff_def, hredV₁ 2, show (1 : ℝ) + 2 = 3 by norm_num,
        hinv3, reducedRhs_def, rbWitnessF_eq]
      ext i; fin_cases i <;> simp [V₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hinvA2 : (rbWitnessA 2)⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] := by
      rw [rbWitnessA_eq_diagonal]
      exact Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    rw [hrec2, hinvA2, rbWitnessA_eq_diagonal, rbWitnessF_eq, Matrix.qNormSq_def, Matrix.qInner_def]
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · have htop : reducedBasisSubspace rbWitnessU {1, 2} = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [show v = (2 * v 1 - v 0) • rbWitnessU 1 + (2 * (v 0 - v 1)) • rbWitnessU 2 by
        ext i; fin_cases i <;> simp [rbWitnessU_def] <;> ring]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (apply_mem_reducedBasisSubspace (by simp)))
        (Submodule.smul_mem _ _ (apply_mem_reducedBasisSubspace (by simp)))
    rw [rbResidualLoss_eq_sSup]
    have hzero : ∀ p ∈ Set.Icc (1 : ℝ) 10,
        rbResidualError rbWitnessA rbWitnessF rbWitnessU p {1, 2} = 0 := fun p hp ↦ by
      rw [rbResidualError_eq_zero_iff (rbWitnessA_posDef hp) (rbWitness_isFeSolution p hp), htop]
      trivial
    rw [show (fun p ↦ rbResidualError rbWitnessA rbWitnessF rbWitnessU p {1, 2}) ''
        Set.Icc (1 : ℝ) 10 = {0} by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, hp, hy⟩ ↦ by rw [← hy, hzero p hp],
        fun hy ↦ ⟨1, h1P, by rw [hy, hzero 1 h1P]⟩⟩, csSup_singleton]
  · refine ⟨_, isGsmObjective_rbResidualError (fun _ hp ↦ rbWitnessA_posDef hp)
      rbWitness_isFeSolution (α := 1) (M_A := 10) (M_f := 2) (L_A := 1) (L_f := 0)
      zero_lt_one (fun p hp x ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_) ?_ ?_⟩
    · rw [rbWitnessA_eq_diagonal]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, NNReal.coe_one, one_mul]
      nlinarith [hp.1, mul_self_nonneg (x 1)]
    · rw [rbWitnessA_eq_diagonal, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i; · norm_num
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith [hp.1])]; exact hp.2
    · rw [rbWitnessF_eq]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← dotProduct_self_eq_norm_toLp_sq]; norm_num [dotProduct, Fin.sum_univ_two]
    · rw [lipschitzOnWith_iff_dist_le_mul]; intro p _ q _
      rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul,
        show rbWitnessA p - rbWitnessA q = Matrix.diagonal ![0, p - q] by
          ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_; fin_cases i <;> simp
    · rw [lipschitzOnWith_iff_dist_le_mul]; intro _ _ _ _; simp [rbWitnessF_eq]

/-- Sharpness witness refuting `Optimization.IsGsmObjective` with Lipschitz constant `0`. -/
theorem not_isGsmObjective_rbResidualError_witness_zero :
    ¬ Optimization.IsGsmObjective (Set.Icc (1 : ℝ) 10)
        (rbResidualError rbWitnessA rbWitnessF rbWitnessU) 0 := by
  intro hobj
  have hlip := (hobj.lipschitzOn {1} (by simp)).dist_le_mul 2 (by norm_num) 1 (by norm_num)
  have hw := rb_spd_affine_witness_fin_two
  rw [hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, NNReal.coe_zero, zero_mul, Real.dist_eq] at hlip
  norm_num at hlip

/-- Negative witness for `IsFeSolution` on the `[Nontrivial]` space `Fin 2 → ℝ`. -/
theorem exists_not_isFeSolution_fin_two :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (f u_fe : ℝ → Fin 2 → ℝ),
      ¬ IsFeSolution A f u_fe (Set.Icc 1 10) :=
  ⟨rbWitnessA, rbWitnessF, fun _ ↦ 0, fun h ↦ by
    have h1 := congr_fun (h 1 (by norm_num)) 0; simp [rbWitnessF_eq] at h1⟩

/-- Negative witness for `HasAffineDecomposition` on `Fin 2` (`Q_a = 1`). -/
theorem exists_not_hasAffineDecomposition_fin_two :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → Fin 2 → ℝ),
      ∀ (θ_a : Fin 1 → ℝ → ℝ) (A_comp : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
        (θ_f : Fin 1 → ℝ → ℝ) (f_comp : Fin 1 → Fin 2 → ℝ),
        ¬ HasAffineDecomposition (Set.Icc 1 10) A f θ_a A_comp θ_f f_comp := by
  refine ⟨rbWitnessA, rbWitnessF, fun θ_a A_comp θ_f f_comp h ↦ ?_⟩
  have h1 := h.1 1 (by norm_num); have h2 := h.1 2 (by norm_num)
  have h1_00 := congr_fun (congr_fun h1 0) 0; have h1_11 := congr_fun (congr_fun h1 1) 1
  have h2_00 := congr_fun (congr_fun h2 0) 0; have h2_11 := congr_fun (congr_fun h2 1) 1
  simp only [rbWitnessA_eq_diagonal, affineMatrixSum_apply, Fin.sum_univ_one,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h1_00 h1_11 h2_00 h2_11
  nlinarith

/-- Positive and negative witnesses for `IsVariationalSolution` and `rbProjError` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isVariationalSolution_and_not_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ (a : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (f : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
          (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin 2)),
        IsVariationalSolution a f u₁ (Set.Icc 0 1) ∧
          ¬ IsVariationalSolution a f u₂ (Set.Icc 0 1) ∧
          Optimization.IsGsmObjective (Set.Icc 0 1) (rbProjError u₁) 0 ∧
          rbProjError u₂ 1 {0} > 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let u₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p = 0 then e₀ else e₁
  refine ⟨inferInstance, fun _ ↦ innerSL ℝ, fun _ ↦ innerSL ℝ e₀, u₁, u₂, fun _ _ _ ↦ rfl,
    ?_, ?_, ?_⟩
  · intro h; have h1 := h 1 (by norm_num) e₀
    have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
    have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    change ⟪u₂ 1, e₀⟫_ℝ = ⟪e₀, e₀⟫_ℝ at h1
    simp only [u₂, one_ne_zero, ↓reduceIte, he10, he00] at h1; norm_num at h1
  · have hbdd : ∀ p ∈ Set.Icc (0 : ℝ) 1, ‖u₁ p‖ ≤ (1 : ℝ≥0) := fun _ _ ↦ by
      simp [u₁, e₀, PiLp.norm_single]
    have hlip : LipschitzOnWith 0 u₁ (Set.Icc 0 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro _ _ _ _; simp [u₁]
    simpa using isGsmObjective_rbProjError hbdd hlip
  · by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (rbProjError_nonneg u₂ 1 {0})
    rw [rbProjError_eq_zero_iff, reducedBasisSubspace_singleton, Submodule.mem_span_singleton] at h0
    obtain ⟨c, hc⟩ := h0
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc; simp [u₂, e₀, e₁] at hc1

end Witnesses

end ReducedOrder

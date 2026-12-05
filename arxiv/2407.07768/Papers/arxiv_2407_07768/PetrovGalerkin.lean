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

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Petrov–Galerkin Weak Formulations, Discretization Error, and Numerical Error

Formalization of Section 2.2 ("Galerkin methods and the discretization error",
) of Becker–Bordas–Chouly–Omnes (`arXiv:2407.07768`):

* Continuous weak problem: `IsWeakProblemSolution` (`a u v = L v` for all `v : W`).
* Discrete Petrov–Galerkin problem: `IsDiscretePetrovGalerkinSolution` on finite-dimensional trial
  and test subspaces `V_N ⊆ V` and `W_N ⊆ W`, together with the standard Ritz–Galerkin
  specialization (`V_N = W_N`, `a_G = a`, `L_G = L`) and unique solvability via
  `IsCoercive.galerkinSolution`.
* Basis coordinate representation `exists_basisCoord_of_mem_finrank` recovering `u_N` from
  `(U₁, ..., U_N) ∈ ℝ^N`.
* Discretization error `discretizationError u u_N = ‖u - u_N‖`, numerical solver error
  `numericalSolverError`, `numericalSolverErrorVia`, and total error triangle bounds.

## Main declarations

* `Papers.arxiv_2407_07768.IsWeakProblemSolution`
* `Papers.arxiv_2407_07768.IsDiscretePetrovGalerkinSolution`
* `Papers.arxiv_2407_07768.isDiscretePetrovGalerkinSolution_ritz_iff`
* `Papers.arxiv_2407_07768.isDiscretePetrovGalerkinSolution_galerkinSolution`
* `Papers.arxiv_2407_07768.existsUnique_discreteRitzGalerkinSolution`
* `Papers.arxiv_2407_07768.exists_basisCoord_of_mem_finrank`
* `Papers.arxiv_2407_07768.discretizationError`
* `Papers.arxiv_2407_07768.numericalSolverError`
* `Papers.arxiv_2407_07768.numericalSolverErrorVia`
* `Papers.arxiv_2407_07768.norm_sub_computer_le`

## Source correspondence

* `ch1arXiv.tex`:
  * `\eqref{weak}`: `IsWeakProblemSolution`
  * `\eqref{weakRG}`: `IsDiscretePetrovGalerkinSolution`
  * Remark 2 (standard Ritz–Galerkin): `isDiscretePetrovGalerkinSolution_ritz_iff`,
    `isDiscretePetrovGalerkinSolution_galerkinSolution`,
    `existsUnique_discreteRitzGalerkinSolution`
  * Coordinate representation: `exists_basisCoord_of_mem_finrank`
  * `\eqref{def:discretizationerror}`: `discretizationError`
  * Numerical solver error: `numericalSolverError`, `numericalSolverErrorVia`,
    `norm_sub_computer_le`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07768

/-! ### 1. Continuous and Discrete Petrov–Galerkin Formulations -/

section WeakProblems

variable {V W : Type*}

/-- Continuous weak formulation `a(u; v) = L(v)` for all `v : W`. Here `a : V → W → ℝ` may be
nonlinear in the trial variable `u : V`. -/
def IsWeakProblemSolution (a : V → W → ℝ) (L : W → ℝ) (u : V) : Prop :=
  ∀ v : W, a u v = L v

/-- Definitional unfolding of `IsWeakProblemSolution`. -/
theorem isWeakProblemSolution_def (a : V → W → ℝ) (L : W → ℝ) (u : V) :
    IsWeakProblemSolution a L u = (∀ v : W, a u v = L v) := rfl

/-- Characterization of `IsWeakProblemSolution`. -/
@[simp, grind =]
theorem isWeakProblemSolution_iff (a : V → W → ℝ) (L : W → ℝ) (u : V) :
    IsWeakProblemSolution a L u ↔ ∀ v : W, a u v = L v := Iff.rfl

section Subspaces

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Discrete Petrov–Galerkin problem on trial subspace `V_N ⊆ V` and test subspace `W_N ⊆ W`:
`u_N ∈ V_N` satisfies `a_G(u_N; v_N) = L_G(v_N)` for all `v_N ∈ W_N`. -/
def IsDiscretePetrovGalerkinSolution (V_N : Submodule ℝ V) (W_N : Submodule ℝ W)
    (a_G : V → W → ℝ) (L_G : W → ℝ) (u_N : V) : Prop :=
  u_N ∈ V_N ∧ ∀ v_N ∈ W_N, a_G u_N v_N = L_G v_N

/-- Definitional unfolding of `IsDiscretePetrovGalerkinSolution`. -/
theorem isDiscretePetrovGalerkinSolution_def (V_N : Submodule ℝ V) (W_N : Submodule ℝ W)
    (a_G : V → W → ℝ) (L_G : W → ℝ) (u_N : V) :
    IsDiscretePetrovGalerkinSolution V_N W_N a_G L_G u_N =
      (u_N ∈ V_N ∧ ∀ v_N ∈ W_N, a_G u_N v_N = L_G v_N) := rfl

/-- Characterization of `IsDiscretePetrovGalerkinSolution`. -/
@[simp, grind =]
theorem isDiscretePetrovGalerkinSolution_iff (V_N : Submodule ℝ V) (W_N : Submodule ℝ W)
    (a_G : V → W → ℝ) (L_G : W → ℝ) (u_N : V) :
    IsDiscretePetrovGalerkinSolution V_N W_N a_G L_G u_N ↔
      u_N ∈ V_N ∧ ∀ v_N ∈ W_N, a_G u_N v_N = L_G v_N := Iff.rfl

/-- Standard Ritz–Galerkin specialization (`V_N = W_N`, `a_G = a`, `L_G = L`). -/
theorem isDiscretePetrovGalerkinSolution_ritz_iff (V_N : Submodule ℝ V)
    (a : V → V → ℝ) (L : V → ℝ) (u_N : V) :
    IsDiscretePetrovGalerkinSolution V_N V_N a L u_N ↔
      u_N ∈ V_N ∧ ∀ v_N ∈ V_N, a u_N v_N = L v_N := Iff.rfl

/-- Coordinate representation on an `N`-dimensional subspace `V_N`: any `u_N ∈ V_N` admits
coefficients `U : Fin N → ℝ` recovering `u_N` in a basis of `V_N`. -/
theorem exists_basisCoord_of_mem_finrank {N : ℕ} (V_N : Submodule ℝ V)
    [FiniteDimensional ℝ V_N] (hdim : Module.finrank ℝ V_N = N) {u_N : V} (hu : u_N ∈ V_N) :
    ∃ (b : Module.Basis (Fin N) ℝ V_N) (U : Fin N → ℝ),
      u_N = ∑ i : Fin N, U i • (b i : V) := by
  let b : Module.Basis (Fin N) ℝ V_N :=
    (Module.finBasis ℝ V_N).reindex (finCongr hdim)
  refine ⟨b, fun i ↦ b.repr ⟨u_N, hu⟩ i, ?_⟩
  have hsum : (⟨u_N, hu⟩ : V_N) = ∑ i : Fin N, b.repr ⟨u_N, hu⟩ i • b i :=
    (b.sum_repr ⟨u_N, hu⟩).symm
  have hval := congrArg Subtype.val hsum
  simpa only [Submodule.coe_sum, SetLike.val_smul] using hval

end Subspaces

section CoerciveGalerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a coercive continuous bilinear form `B` and continuous linear functional `ℓ`, the
discrete Galerkin solution `hB.galerkinSolution V_N ℓ` solves the discrete Ritz–Galerkin
problem on any complete subspace `V_N ⊆ V`. -/
theorem isDiscretePetrovGalerkinSolution_galerkinSolution {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (V_N : Submodule ℝ V) [CompleteSpace V_N] (ℓ : StrongDual ℝ V) :
    IsDiscretePetrovGalerkinSolution V_N V_N (fun x y ↦ B x y) (fun y ↦ ℓ y)
      (hB.galerkinSolution V_N ℓ : V) :=
  ⟨(hB.galerkinSolution V_N ℓ).2, fun _ hw ↦ hB.apply_galerkinSolution_eq V_N ℓ hw⟩

/-- Uniqueness of the discrete Ritz–Galerkin solution for a coercive continuous bilinear form. -/
theorem eq_galerkinSolution_of_isDiscretePetrovGalerkinSolution {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (V_N : Submodule ℝ V) [CompleteSpace V_N] (ℓ : StrongDual ℝ V)
    {u_N : V}
    (hsol : IsDiscretePetrovGalerkinSolution V_N V_N (fun x y ↦ B x y) (fun y ↦ ℓ y) u_N) :
    u_N = (hB.galerkinSolution V_N ℓ : V) :=
  congrArg Subtype.val (hB.eq_galerkinSolution V_N (u_W := ⟨u_N, hsol.1⟩) hsol.2)

/-- Existence and uniqueness of the discrete Ritz–Galerkin solution on a complete subspace
`V_N ⊆ V` for a coercive continuous bilinear form `B`. -/
theorem existsUnique_discreteRitzGalerkinSolution {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (V_N : Submodule ℝ V) [CompleteSpace V_N] (ℓ : StrongDual ℝ V) :
    ∃! u_N : V, IsDiscretePetrovGalerkinSolution V_N V_N (fun x y ↦ B x y) (fun y ↦ ℓ y) u_N :=
  ⟨(hB.galerkinSolution V_N ℓ : V),
    isDiscretePetrovGalerkinSolution_galerkinSolution hB V_N ℓ,
    fun _ h ↦ eq_galerkinSolution_of_isDiscretePetrovGalerkinSolution hB V_N ℓ h⟩

/-- On a complete Hilbert space `V`, the continuous weak problem `B u v = ℓ v` admits a unique
solution `u = hB.solutionOfFunctional ℓ`. -/
theorem isWeakProblemSolution_solutionOfFunctional [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    IsWeakProblemSolution (fun x y ↦ B x y) (fun y ↦ ℓ y) (hB.solutionOfFunctional ℓ) :=
  fun v ↦ hB.apply_solutionOfFunctional_eq ℓ v

end CoerciveGalerkin

end WeakProblems

/-! ### 2. Discretization Error and Numerical Solver Error -/

section Errors

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The **discretization error** `ε_N(u, u_N) := ‖u - u_N‖_V`. -/
def discretizationError (u u_N : V) : ℝ := ‖u - u_N‖

/-- Definitional unfolding of `discretizationError`. -/
theorem discretizationError_def (u u_N : V) : discretizationError u u_N = ‖u - u_N‖ := rfl

/-- The discretization error of `u` against itself vanishes. -/
@[simp, grind =]
theorem discretizationError_self (u : V) : discretizationError u u = 0 := by
  simp [discretizationError_def]

/-- Nonnegativity of the discretization error. -/
theorem discretizationError_nonneg (u u_N : V) : 0 ≤ discretizationError u u_N :=
  norm_nonneg _

/-- Symmetry of the discretization error. -/
theorem discretizationError_comm (u u_N : V) :
    discretizationError u u_N = discretizationError u_N u := by
  simp only [discretizationError_def, norm_sub_rev]

/-- Triangle inequality for the discretization error. -/
theorem discretizationError_triangle (u v w : V) :
    discretizationError u w ≤ discretizationError u v + discretizationError v w := by
  simpa only [discretizationError_def] using norm_sub_le_norm_sub_add_norm_sub u v w

/-- On a normed space, `discretizationError u u_N = 0` iff `u = u_N`. -/
@[simp, grind =]
theorem discretizationError_eq_zero_iff {W : Type*} [NormedAddCommGroup W] (u u_N : W) :
    discretizationError u u_N = 0 ↔ u = u_N := by
  simp [discretizationError_def, sub_eq_zero]

/-- On a normed space, `0 < discretizationError u u_N` iff `u ≠ u_N`. -/
theorem discretizationError_pos_iff {W : Type*} [NormedAddCommGroup W] (u u_N : W) :
    0 < discretizationError u u_N ↔ u ≠ u_N := by
  simp [discretizationError_def, norm_pos_iff, sub_ne_zero]

/-- The **numerical solver error** `‖u_computer - u_N‖_D` measured in a (possibly distinct)
seminormed space `D`. -/
def numericalSolverError {D : Type*} [SeminormedAddCommGroup D] (u_comp u_N : D) : ℝ :=
  ‖u_comp - u_N‖

/-- Definitional unfolding of `numericalSolverError`. -/
theorem numericalSolverError_def {D : Type*} [SeminormedAddCommGroup D] (u_comp u_N : D) :
    numericalSolverError u_comp u_N = ‖u_comp - u_N‖ := rfl

/-- Nonnegativity of `numericalSolverError`. -/
theorem numericalSolverError_nonneg {D : Type*} [SeminormedAddCommGroup D] (u_comp u_N : D) :
    0 ≤ numericalSolverError u_comp u_N :=
  norm_nonneg _

/-- The **numerical solver error** `‖u_computer - ι u_N‖_D` measured via a linear map
`ι : V →ₗ[ℝ] D` when the norm `‖·‖_D` differs from `‖·‖_V`. -/
def numericalSolverErrorVia {D : Type*} [SeminormedAddCommGroup D] [Module ℝ V] [Module ℝ D]
    (ι : V →ₗ[ℝ] D) (u_comp : D) (u_N : V) : ℝ :=
  ‖u_comp - ι u_N‖

/-- Definitional unfolding of `numericalSolverErrorVia`. -/
theorem numericalSolverErrorVia_def {D : Type*} [SeminormedAddCommGroup D] [Module ℝ V]
    [Module ℝ D] (ι : V →ₗ[ℝ] D) (u_comp : D) (u_N : V) :
    numericalSolverErrorVia ι u_comp u_N = ‖u_comp - ι u_N‖ := rfl

/-- Total error triangle bound separating discretization error and numerical solver error in `V`. -/
theorem norm_sub_computer_le (u u_N u_comp : V) :
    ‖u - u_comp‖ ≤ discretizationError u u_N + numericalSolverError u_comp u_N := by
  rw [discretizationError_def, numericalSolverError_def, norm_sub_rev u_comp u_N]
  exact norm_sub_le_norm_sub_add_norm_sub u u_N u_comp

/-- Total error triangle bound in an auxiliary normed space `D` with bounded embedding
`ι : V →ₗ[ℝ] D` (`‖ι x‖ ≤ C_D * ‖x‖`). -/
theorem norm_map_sub_computer_le {D : Type*} [SeminormedAddCommGroup D] [Module ℝ V] [Module ℝ D]
    (ι : V →ₗ[ℝ] D) {C_D : ℝ} (hι : ∀ x : V, ‖ι x‖ ≤ C_D * ‖x‖)
    (u u_N : V) (u_comp : D) :
    ‖ι u - u_comp‖ ≤ C_D * discretizationError u u_N + numericalSolverErrorVia ι u_comp u_N := by
  have htri : ‖ι u - u_comp‖ ≤ ‖ι (u - u_N)‖ + ‖u_comp - ι u_N‖ := by
    rw [map_sub, norm_sub_rev u_comp (ι u_N)]
    exact norm_sub_le_norm_sub_add_norm_sub (ι u) (ι u_N) u_comp
  exact htri.trans (add_le_add (hι (u - u_N)) le_rfl)

end Errors

end Papers.arxiv_2407_07768

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S Feinler, Bernadette N Hahn,
   "Learned RESESOP for solving inverse problems with inexact forward operator",
   arXiv:2410.23061, https://arxiv.org/abs/2410.23061, DOI:
   https://doi.org/10.1088/1361-6420/adef73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23061.HyperplaneStripe

/-!
# ReSeSOp Orthogonal Suboperators and One-Step Convergence

Formalization of Section 3.4.1 (`lines 520–577`, Definition 3.1, Lemma 3.1, Lemma 3.2) of
Mathias S. Feinler and Bernadette N. Hahn, *Learned RESESOP for solving inverse problems with
inexact forward operator* (`templateArxiv.tex`), under standard
Lean axioms.

## Main declarations

- **Definition 3.1**:
  `ReSeSOp.AreOrthogonalSuboperators`, `ReSeSOp.areOrthogonalSuboperators_def`,
  `ReSeSOp.areOrthogonalSuboperators_iff`, `ReSeSOp.AreOrthogonalSuboperators.symm`,
  `ReSeSOp.AreOrthogonalSuboperators.apply_adjoint_eq_zero`,
  `ReSeSOp.AreOrthogonalSuboperators.inner_adjoint_eq_zero`.
- **Lemma 3.1 (`\eqref{eq:simplified_quadratic_optimality_form}`)**:
  `ReSeSOp.orthogonal_offDiag_linear_eq_zero`, `ReSeSOp.orthogonal_offDiag_matrix_eq_zero`,
  `ReSeSOp.orthogonal_quadraticForm_eq`, `ReSeSOp.orthogonal_quadSystem_decouples`,
  `ReSeSOp.orthogonal_quadSystem_decouples_single`,
  `ReSeSOp.orthogonal_quadSystem_decouples_add`,
  `ReSeSOp.orthogonal_subproblem_noninterference`,
  `ReSeSOp.orthogonal_subproblem_noninterference_add`.
- **Lemma 3.2 (`\eqref{eq:AiAistar}`, one-step convergence)**:
  `ReSeSOp.optimalMetricStepSize`,
  `ReSeSOp.sub_optimalMetricStepSize_smul_eq_resesopSimplifiedStep`,
  `ReSeSOp.isSelfAdjoint_comp_eq_id_implies_eigen_dir`,
  `ReSeSOp.oneStep_optimal_sq_of_eigen_dir`, `ReSeSOp.oneStep_optimal_of_eigen_dir`,
  `ReSeSOp.pairwise_orthogonal_oneStep_simultaneous_convergence`,
  `ReSeSOp.pairwise_orthogonal_oneStep_simultaneous_convergence_of_comp_adjoint_eq_id`.
- **Non-vacuity witness & source discrepancy counterexamples**:
  `ReSeSOp.exists_orthogonal_suboperators_oneStep_witness`,
  `ReSeSOp.counterexample_line545_noninterference_sq_false`,
  `ReSeSOp.counterexample_line561_plus_sign_false`.

## Source correspondence & errata

- Definition 3.1 (`lines 524–529`): `ReSeSOp.AreOrthogonalSuboperators`.
- Lemma 3.1 (`lines 531–547`): `ReSeSOp.orthogonal_quadSystem_decouples`,
  `ReSeSOp.orthogonal_quadSystem_decouples_add`, `ReSeSOp.orthogonal_subproblem_noninterference`.
- Lemma 3.2 (`lines 551–570`): `ReSeSOp.optimalMetricStepSize`,
  `ReSeSOp.isSelfAdjoint_comp_eq_id_implies_eigen_dir`, `ReSeSOp.oneStep_optimal_of_eigen_dir`,
  and `ReSeSOp.pairwise_orthogonal_oneStep_simultaneous_convergence`.
- **Errata (`templateArxiv.tex`, lines 541, 545, and 561)**:
  1. Line 545 prints
     `\|y_i - \mathcal{A}_i(s^{(k)} + \kappa_j u_j)\| = \|y_i - \mathcal{A}_i s^{(k)}\|^2`
     with an extraneous square on the right-hand side norm; the exact un-squared identity is
     proved in `ReSeSOp.orthogonal_subproblem_noninterference_add`, and disproved with the
     square in `ReSeSOp.counterexample_line545_noninterference_sq_false`.
  2. Line 541 (`\eqref{eq:simplified_quadratic_optimality_form}`) and line 561
     (`\eqref{eq:Ei_equals_}`) write `s^{(k)} + \kappa_i u_i` with a `+` sign instead of
     `s^{(k)} - \kappa_i u_i` (`\eqref{eq:all_projection}`, line 386;
     `\eqref{eq:projection_simplified}`, line 301). When `\|w_i\| > E_i > 0`,
     `s^{(k)} + \kappa_i u_i` steps away from the target stripe; disproved in
     `ReSeSOp.counterexample_line561_plus_sign_false`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2410_23061

namespace ReSeSOp

/-! ### Definition 3.1: Orthogonal suboperators -/

section OrthogonalSuboperators

variable {X Y₁ Y₂ : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
variable [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [CompleteSpace Y₂]

/-- Two suboperators `A₁ : X →L[ℝ] Y₁` and `A₂ : X →L[ℝ] Y₂` are *orthogonal* if
`A₁ ∘L A₂^* = 0`. -/
def AreOrthogonalSuboperators (A₁ : X →L[ℝ] Y₁) (A₂ : X →L[ℝ] Y₂) : Prop :=
  A₁.comp A₂.adjoint = 0

/-- Definitional characterization of `ReSeSOp.AreOrthogonalSuboperators`. -/
theorem areOrthogonalSuboperators_def (A₁ : X →L[ℝ] Y₁) (A₂ : X →L[ℝ] Y₂) :
    AreOrthogonalSuboperators A₁ A₂ = (A₁.comp A₂.adjoint = 0) :=
  rfl

@[simp, grind =]
theorem areOrthogonalSuboperators_iff (A₁ : X →L[ℝ] Y₁) (A₂ : X →L[ℝ] Y₂) :
    AreOrthogonalSuboperators A₁ A₂ ↔ A₁.comp A₂.adjoint = 0 :=
  Iff.rfl

/-- Pointwise characterization: `AreOrthogonalSuboperators A₁ A₂ ↔ ∀ w₂, A₁ (A₂^* w₂) = 0`. -/
theorem areOrthogonalSuboperators_iff_forall (A₁ : X →L[ℝ] Y₁) (A₂ : X →L[ℝ] Y₂) :
    AreOrthogonalSuboperators A₁ A₂ ↔ ∀ w₂ : Y₂, A₁ (A₂.adjoint w₂) = 0 := by
  simp only [areOrthogonalSuboperators_iff, ContinuousLinearMap.ext_iff,
    ContinuousLinearMap.comp_apply, zero_apply]

/-- Orthogonal suboperators satisfy `A₁ (A₂^* w₂) = 0` for all `w₂ : Y₂`. -/
theorem AreOrthogonalSuboperators.apply_adjoint_eq_zero {A₁ : X →L[ℝ] Y₁} {A₂ : X →L[ℝ] Y₂}
    (h : AreOrthogonalSuboperators A₁ A₂) (w₂ : Y₂) : A₁ (A₂.adjoint w₂) = 0 :=
  (areOrthogonalSuboperators_iff_forall A₁ A₂).mp h w₂

/-- Symmetry of suboperator orthogonality: `A₁ ∘L A₂^* = 0` implies `A₂ ∘L A₁^* = 0`. -/
theorem AreOrthogonalSuboperators.symm [CompleteSpace Y₁] {A₁ : X →L[ℝ] Y₁} {A₂ : X →L[ℝ] Y₂}
    (h : AreOrthogonalSuboperators A₁ A₂) : AreOrthogonalSuboperators A₂ A₁ := by
  rw [areOrthogonalSuboperators_iff_forall]
  intro w₁
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  calc ⟪A₂ (A₁.adjoint w₁), A₂ (A₁.adjoint w₁)⟫_ℝ
      = ⟪A₁.adjoint w₁, A₂.adjoint (A₂ (A₁.adjoint w₁))⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right A₂ _ _).symm
    _ = ⟪w₁, A₁ (A₂.adjoint (A₂ (A₁.adjoint w₁)))⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left A₁ _ _
    _ = ⟪w₁, 0⟫_ℝ := by rw [h.apply_adjoint_eq_zero]
    _ = 0 := inner_zero_right _

/-- Adjoint search directions of orthogonal suboperators satisfy `⟪A₁^* w₁, A₂^* w₂⟫_ℝ = 0`. -/
theorem AreOrthogonalSuboperators.inner_adjoint_eq_zero [CompleteSpace Y₁]
    {A₁ : X →L[ℝ] Y₁} {A₂ : X →L[ℝ] Y₂}
    (h : AreOrthogonalSuboperators A₁ A₂) (w₁ : Y₁) (w₂ : Y₂) :
    ⟪A₁.adjoint w₁, A₂.adjoint w₂⟫_ℝ = 0 := by
  rw [ContinuousLinearMap.adjoint_inner_left, h.apply_adjoint_eq_zero, inner_zero_right]

/-- Cross-term inner products `⟪w₁, A₁ (A₂^* w₂)⟫_ℝ` vanish for orthogonal suboperators. -/
theorem AreOrthogonalSuboperators.inner_apply_adjoint_eq_zero {A₁ : X →L[ℝ] Y₁} {A₂ : X →L[ℝ] Y₂}
    (h : AreOrthogonalSuboperators A₁ A₂) (w₁ : Y₁) (w₂ : Y₂) :
    ⟪w₁, A₁ (A₂.adjoint w₂)⟫_ℝ = 0 := by
  rw [h.apply_adjoint_eq_zero, inner_zero_right]

end OrthogonalSuboperators

/-! ### Lemma 3.1: Decoupling of subproblems for pairwise orthogonal suboperators -/

section Lemma3_1

variable {ι : Type*} {X : Type*} {Y : ι → Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
variable [∀ i, CompleteSpace (Y i)]

/-- For pairwise orthogonal suboperators, `A_i (A_j^* v) = 0` whenever `j ≠ i`. -/
theorem orthogonal_apply_adjoint_eq_zero {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    {i j : ι} (hne : j ≠ i) (v : Y j) : A i ((A j).adjoint v) = 0 :=
  (horth hne.symm).apply_adjoint_eq_zero v

/-- Off-diagonal linear entries `(b_i)_j = -2 ⟪w_i, A_i u_j⟫_ℝ` vanish for `j ≠ i`
(`\eqref{eq:quadratic_optimality_form}`). -/
theorem orthogonal_offDiag_linear_eq_zero {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (w : ∀ i, Y i) {i j : ι} (hne : j ≠ i) : ⟪w i, A i ((A j).adjoint (w j))⟫_ℝ = 0 :=
  (horth hne.symm).inner_apply_adjoint_eq_zero (w i) (w j)

/-- Off-diagonal quadratic-form entries `(C_i)_{j,l} = ⟪A_i u_j, A_i u_l⟫_ℝ` vanish whenever
`j ≠ i` or `l ≠ i` (`\eqref{eq:quadratic_optimality_form}`). -/
theorem orthogonal_offDiag_matrix_eq_zero {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (w : ∀ i, Y i) {i j l : ι} (hne : j ≠ i ∨ l ≠ i) :
    ⟪A i ((A j).adjoint (w j)), A i ((A l).adjoint (w l))⟫_ℝ = 0 := by
  rcases hne with hj | hl
  · rw [orthogonal_apply_adjoint_eq_zero horth hj, inner_zero_left]
  · rw [orthogonal_apply_adjoint_eq_zero horth hl, inner_zero_right]

/-- Under pairwise orthogonality, `A i (∑ j, κ j • (A j)^* (w j))` collapses to the single
diagonal term `κ i • A i ((A i)^* (w i))`. -/
theorem orthogonal_apply_sum_smul_adjoint [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (κ : ι → ℝ) (w : ∀ i, Y i) (i : ι) :
    A i (∑ j : ι, κ j • (A j).adjoint (w j)) = κ i • A i ((A i).adjoint (w i)) := by
  classical
  rw [map_sum]
  refine (Finset.sum_eq_single (f := fun j ↦ A i (κ j • (A j).adjoint (w j))) i
    (fun j _ hne ↦ by rw [map_smul, orthogonal_apply_adjoint_eq_zero horth hne, smul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (map_smul _ _ _)

/-- Under pairwise orthogonality, `y i - A i (s - ∑ j, κ j • u j)` equals the single-subproblem
residual `y i - A i (s - κ i • u i)`. -/
theorem orthogonal_residual_sub_sum_eq [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) (κ : ι → ℝ) (i : ι) :
    let u : ι → X := fun j ↦ (A j).adjoint (A j s - y j)
    y i - A i (s - ∑ j : ι, κ j • u j) = y i - A i (s - κ i • u i) := by
  intro u
  rw [map_sub, map_sub, map_smul, orthogonal_apply_sum_smul_adjoint horth]

/-- Sign-reversed (`+`) variant of `orthogonal_residual_sub_sum_eq` matching
`\eqref{eq:simplified_quadratic_optimality_form}` (`line 541`). -/
theorem orthogonal_residual_add_sum_eq [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) (κ : ι → ℝ) (i : ι) :
    let u : ι → X := fun j ↦ (A j).adjoint (A j s - y j)
    y i - A i (s + ∑ j : ι, κ j • u j) = y i - A i (s + κ i • u i) := by
  intro u
  rw [map_add, map_add, map_smul, orthogonal_apply_sum_smul_adjoint horth]

/-- Quadratic expansion of `‖y_i - A_i (s - κ_i • u_i)‖ ^ 2` for `w_i = A_i s - y_i` and
`u_i = A_i^* w_i`. -/
theorem norm_residual_sub_smul_sq {Y_i : Type*} [NormedAddCommGroup Y_i] [InnerProductSpace ℝ Y_i]
    [CompleteSpace Y_i] (A_i : X →L[ℝ] Y_i) (y_i : Y_i) (s : X) (κ_i : ℝ) :
    let w_i := A_i s - y_i
    let u_i := A_i.adjoint w_i
    ‖y_i - A_i (s - κ_i • u_i)‖ ^ 2 =
      ‖w_i‖ ^ 2 - 2 * κ_i * ⟪w_i, A_i u_i⟫_ℝ + κ_i ^ 2 * ⟪A_i u_i, A_i u_i⟫_ℝ := by
  intro w_i u_i
  have hres : y_i - A_i (s - κ_i • u_i) = κ_i • A_i u_i - w_i := by
    rw [map_sub, map_smul]; dsimp [w_i]; abel
  rw [hres, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← real_inner_self_eq_norm_sq (A_i u_i), real_inner_smul_left, real_inner_comm (A_i u_i) w_i]
  ring

/-- Explicit reduction of `a_i + κ^T b_i + κ^T C_i κ` (`\eqref{eq:quadratic_optimality_form}`)
under pairwise orthogonality to the univariate diagonal quadratic expression (`lines 535–538`). -/
theorem orthogonal_quadraticForm_eq [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (w : ∀ i, Y i) (E : ι → ℝ) (κ : ι → ℝ) (i : ι) :
    let u : ι → X := fun j ↦ (A j).adjoint (w j)
    (‖w i‖ ^ 2 - (E i) ^ 2) + (∑ j : ι, κ j * (-2 * ⟪w i, A i (u j)⟫_ℝ)) +
        (∑ j : ι, ∑ l : ι, κ j * (⟪A i (u j), A i (u l)⟫_ℝ * κ l)) =
      ‖w i‖ ^ 2 - 2 * κ i * ⟪w i, A i (u i)⟫_ℝ +
        κ i ^ 2 * ⟪A i (u i), A i (u i)⟫_ℝ - (E i) ^ 2 := by
  classical
  intro u
  have hlin : ∑ j : ι, κ j * (-2 * ⟪w i, A i (u j)⟫_ℝ) = κ i * (-2 * ⟪w i, A i (u i)⟫_ℝ) :=
    Finset.sum_eq_single (f := fun j ↦ κ j * (-2 * ⟪w i, A i (u j)⟫_ℝ)) i
      (fun j _ hne ↦ by rw [orthogonal_offDiag_linear_eq_zero horth w hne, mul_zero, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have hquad : ∑ j : ι, ∑ l : ι, κ j * (⟪A i (u j), A i (u l)⟫_ℝ * κ l) =
      κ i * (⟪A i (u i), A i (u i)⟫_ℝ * κ i) := by
    refine (Finset.sum_eq_single (f := fun j ↦ ∑ l : ι, κ j * (⟪A i (u j), A i (u l)⟫_ℝ * κ l)) i
      (fun j _ hne ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [orthogonal_offDiag_matrix_eq_zero horth w (Or.inl hne), zero_mul, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    exact Finset.sum_eq_single (f := fun l ↦ κ i * (⟪A i (u i), A i (u l)⟫_ℝ * κ l)) i
      (fun l _ hne ↦ by
        rw [orthogonal_offDiag_matrix_eq_zero horth w (Or.inr hne), zero_mul, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hlin, hquad]
  ring

/-- Univariate quadratic decoupling under pairwise orthogonality (`lines 535–538`):
`‖y_i - A_i (s - ∑ j, κ_j • u_j)‖ ^ 2 = E_i ^ 2` is equivalent to the decoupled quadratic
equation in `κ_i` alone. -/
theorem orthogonal_quadSystem_decouples [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) (κ E : ι → ℝ) (i : ι) :
    let w : ∀ j, Y j := fun j ↦ A j s - y j
    let u : ι → X := fun j ↦ (A j).adjoint (w j)
    ‖y i - A i (s - ∑ j : ι, κ j • u j)‖ ^ 2 = (E i) ^ 2 ↔
      ‖w i‖ ^ 2 - 2 * κ i * ⟪w i, A i (u i)⟫_ℝ +
        κ i ^ 2 * ⟪A i (u i), A i (u i)⟫_ℝ = (E i) ^ 2 := by
  intro w u
  rw [orthogonal_residual_sub_sum_eq horth y s κ i, norm_residual_sub_smul_sq]

/-- Residual-norm decoupling (`-` convention) under pairwise orthogonality:
`‖y_i - A_i (s - ∑ j, κ_j • u_j)‖ ^ 2 = E_i ^ 2 ↔ ‖y_i - A_i (s - κ_i • u_i)‖ ^ 2 = E_i ^ 2`. -/
theorem orthogonal_quadSystem_decouples_single [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) (κ E : ι → ℝ) (i : ι) :
    let u : ι → X := fun j ↦ (A j).adjoint (A j s - y j)
    ‖y i - A i (s - ∑ j : ι, κ j • u j)‖ ^ 2 = (E i) ^ 2 ↔
      ‖y i - A i (s - κ i • u i)‖ ^ 2 = (E i) ^ 2 := by
  intro u
  rw [orthogonal_residual_sub_sum_eq horth y s κ i]

/-- Sign-reversed (`+`) residual-norm decoupling (`\eqref{eq:simplified_quadratic_optimality_form}`,
`line 541`):
`‖y_i - A_i (s + ∑ j, κ_j • u_j)‖ ^ 2 = E_i ^ 2 ↔ ‖y_i - A_i (s + κ_i • u_i)‖ ^ 2 = E_i ^ 2`. -/
theorem orthogonal_quadSystem_decouples_add [Fintype ι] {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) (κ E : ι → ℝ) (i : ι) :
    let u : ι → X := fun j ↦ (A j).adjoint (A j s - y j)
    ‖y i - A i (s + ∑ j : ι, κ j • u j)‖ ^ 2 = (E i) ^ 2 ↔
      ‖y i - A i (s + κ i • u i)‖ ^ 2 = (E i) ^ 2 := by
  intro u
  rw [orthogonal_residual_add_sum_eq horth y s κ i]

/-- Non-interference (`lines 543–546`, `-` convention): for `j ≠ i`, updating `s` along `u_j`
leaves `‖y_i - A_i s‖` unchanged. -/
theorem orthogonal_subproblem_noninterference {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) {i j : ι} (hne : j ≠ i) (κ_j : ℝ) :
    let u_j := (A j).adjoint (A j s - y j)
    ‖y i - A i (s - κ_j • u_j)‖ = ‖y i - A i s‖ := by
  intro u_j
  rw [map_sub, map_smul, orthogonal_apply_adjoint_eq_zero horth hne, smul_zero, sub_zero]

/-- Sign-reversed (`+`) non-interference (`lines 543–546`, correcting the extraneous square on
the right-hand side of `line 545`): for `j ≠ i`, `‖y_i - A_i (s + κ_j • u_j)‖ = ‖y_i - A_i s‖`. -/
theorem orthogonal_subproblem_noninterference_add {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) {i j : ι} (hne : j ≠ i) (κ_j : ℝ) :
    let u_j := (A j).adjoint (A j s - y j)
    ‖y i - A i (s + κ_j • u_j)‖ = ‖y i - A i s‖ := by
  intro u_j
  rw [map_add, map_smul, orthogonal_apply_adjoint_eq_zero horth hne, smul_zero, add_zero]

/-- Inexactness preservation (`lines 543–544`): if `‖y_i - A_i s‖ = E_i` and `j ≠ i`, then both
`s - κ_j • u_j` and `s + κ_j • u_j` preserve residual norm `E_i`. -/
theorem orthogonal_subproblem_preserves_inexactness {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (s : X) {i j : ι} (hne : j ≠ i) (κ_j E_i : ℝ)
    (hs : ‖y i - A i s‖ = E_i) :
    let u_j := (A j).adjoint (A j s - y j)
    ‖y i - A i (s - κ_j • u_j)‖ = E_i ∧ ‖y i - A i (s + κ_j • u_j)‖ = E_i := by
  intro u_j
  exact ⟨(orthogonal_subproblem_noninterference horth y s hne κ_j).trans hs,
    (orthogonal_subproblem_noninterference_add horth y s hne κ_j).trans hs⟩

end Lemma3_1

/-! ### Lemma 3.2: One-step optimal convergence of metric projection -/

section Lemma3_2

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Optimal metric-projection stepsize `κ_i = (‖w_i‖ * (‖w_i‖ - E_i)) / ‖u_i‖ ^ 2` for target
inexactness level `E_i` (`\eqref{eq:projection_simplified}`, `\eqref{eq:Ei_equals_}`). -/
def optimalMetricStepSize {Y_i : Type*} [NormedAddCommGroup Y_i]
    [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i]
    (A_i : X →L[ℝ] Y_i) (y_i : Y_i) (E_i : ℝ) (s : X) : ℝ :=
  let w_i := A_i s - y_i
  let u_i := A_i.adjoint w_i
  (‖w_i‖ * (‖w_i‖ - E_i)) / ‖u_i‖ ^ 2

/-- Definitional characterization of `ReSeSOp.optimalMetricStepSize`. -/
theorem optimalMetricStepSize_def {Y_i : Type*} [NormedAddCommGroup Y_i] [InnerProductSpace ℝ Y_i]
    [CompleteSpace Y_i] (A_i : X →L[ℝ] Y_i) (y_i : Y_i) (E_i : ℝ) (s : X) :
    optimalMetricStepSize A_i y_i E_i s =
      (‖A_i s - y_i‖ * (‖A_i s - y_i‖ - E_i)) / ‖A_i.adjoint (A_i s - y_i)‖ ^ 2 := by
  delta optimalMetricStepSize
  rfl

@[simp, grind =]
theorem optimalMetricStepSize_apply {Y_i : Type*} [NormedAddCommGroup Y_i] [InnerProductSpace ℝ Y_i]
    [CompleteSpace Y_i] (A_i : X →L[ℝ] Y_i) (y_i : Y_i) (E_i : ℝ) (s : X) :
    optimalMetricStepSize A_i y_i E_i s =
      (‖A_i s - y_i‖ * (‖A_i s - y_i‖ - E_i)) / ‖A_i.adjoint (A_i s - y_i)‖ ^ 2 :=
  optimalMetricStepSize_def A_i y_i E_i s

/-- Updating `s` with `optimalMetricStepSize A_i y_i E_i s` along `A_i^* (A_i s - y_i)` coincides
with `resesopSimplifiedStep A_i y_i E_i 0 1 s`. -/
theorem sub_optimalMetricStepSize_smul_eq_resesopSimplifiedStep {Y_i : Type*}
    [NormedAddCommGroup Y_i] [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i]
    (A_i : X →L[ℝ] Y_i) (y_i : Y_i) (E_i : ℝ) (s : X) :
    s - optimalMetricStepSize A_i y_i E_i s • A_i.adjoint (A_i s - y_i) =
      resesopSimplifiedStep A_i y_i E_i 0 1 s := by
  simp [optimalMetricStepSize_apply, resesopSimplifiedStep_apply]

/-- Identity `⟪A_i (A_i^* w_i), w_i⟫_ℝ = ‖A_i^* w_i‖ ^ 2` (`line 565`). -/
private lemma inner_apply_adjoint_self_eq_norm_adjoint_sq {Y_i : Type*} [NormedAddCommGroup Y_i]
    [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i] (A_i : X →L[ℝ] Y_i) (w_i : Y_i) :
    ⟪A_i (A_i.adjoint w_i), w_i⟫_ℝ = ‖A_i.adjoint w_i‖ ^ 2 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Sufficient condition (`line 556`) for `\eqref{eq:AiAistar}`: `A_i ∘L A_i^* = id` implies
`⟪A_i (A_i^* w_i), w_i⟫_ℝ • w_i = ‖w_i‖ ^ 2 • A_i (A_i^* w_i)` for every `w_i : Y_i`. -/
theorem isSelfAdjoint_comp_eq_id_implies_eigen_dir {Y_i : Type*} [NormedAddCommGroup Y_i]
    [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i] {A_i : X →L[ℝ] Y_i}
    (hid : A_i.comp A_i.adjoint = ContinuousLinearMap.id ℝ Y_i) (w_i : Y_i) :
    ⟪A_i (A_i.adjoint w_i), w_i⟫_ℝ • w_i = (‖w_i‖ ^ 2) • A_i (A_i.adjoint w_i) := by
  have hcomp : A_i (A_i.adjoint w_i) = w_i := by
    change (A_i.comp A_i.adjoint) w_i = w_i
    rw [hid, ContinuousLinearMap.id_apply]
  rw [hcomp, real_inner_self_eq_norm_sq]

/-- Under `\eqref{eq:AiAistar}` and `u_i ≠ 0`, a metric-projection step with
`κ_i = optimalMetricStepSize A_i y_i E_i s` rescales `w_i = A_i s - y_i` to
`(-(E_i / ‖w_i‖)) • w_i`. -/
theorem residual_sub_optimalMetricStepSize_of_eigen_dir {Y_i : Type*} [NormedAddCommGroup Y_i]
    [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i] {A_i : X →L[ℝ] Y_i} {y_i : Y_i} {E_i : ℝ}
    {s : X} (hu : A_i.adjoint (A_i s - y_i) ≠ 0)
    (heig :
      let w_i := A_i s - y_i
      ⟪A_i (A_i.adjoint w_i), w_i⟫_ℝ • w_i = (‖w_i‖ ^ 2) • A_i (A_i.adjoint w_i)) :
    let w_i := A_i s - y_i
    let u_i := A_i.adjoint w_i
    let κ_i := optimalMetricStepSize A_i y_i E_i s
    y_i - A_i (s - κ_i • u_i) = (-(E_i / ‖w_i‖)) • w_i := by
  intro w_i u_i κ_i
  have hw0 : w_i ≠ 0 := fun hw ↦ hu (by change u_i = 0; dsimp [u_i]; rw [hw, map_zero])
  have hw_ne : ‖w_i‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hu_ne : ‖u_i‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hw_sq_ne : ‖w_i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
  have heig' : (‖u_i‖ ^ 2) • w_i = (‖w_i‖ ^ 2) • A_i u_i := by
    have hinner := inner_apply_adjoint_self_eq_norm_adjoint_sq A_i w_i
    change ⟪A_i (A_i.adjoint w_i), w_i⟫_ℝ • w_i = (‖w_i‖ ^ 2) • A_i (A_i.adjoint w_i) at heig
    rwa [hinner] at heig
  have hAu : A_i u_i = (‖u_i‖ ^ 2 / ‖w_i‖ ^ 2) • w_i := by
    calc A_i u_i = ((‖w_i‖ ^ 2)⁻¹ * ‖w_i‖ ^ 2) • A_i u_i := by
          rw [inv_mul_cancel₀ hw_sq_ne, one_smul]
      _ = (‖w_i‖ ^ 2)⁻¹ • ((‖w_i‖ ^ 2) • A_i u_i) := by rw [smul_smul]
      _ = (‖w_i‖ ^ 2)⁻¹ • ((‖u_i‖ ^ 2) • w_i) := by rw [← heig']
      _ = (‖u_i‖ ^ 2 / ‖w_i‖ ^ 2) • w_i := by rw [smul_smul, div_eq_inv_mul]
  have hκAu : κ_i • A_i u_i = ((‖w_i‖ - E_i) / ‖w_i‖) • w_i := by
    rw [hAu, smul_smul]
    congr 1
    dsimp [κ_i]
    rw [optimalMetricStepSize_apply]
    change ((‖w_i‖ * (‖w_i‖ - E_i)) / ‖u_i‖ ^ 2) * (‖u_i‖ ^ 2 / ‖w_i‖ ^ 2) =
      (‖w_i‖ - E_i) / ‖w_i‖
    field_simp [hu_ne, hw_ne]
  have hres : y_i - A_i (s - κ_i • u_i) = κ_i • A_i u_i - w_i := by
    rw [map_sub, map_smul]; dsimp [w_i]; abel
  rw [hres, hκAu]
  conv_lhs => rhs; rw [← one_smul ℝ w_i]
  rw [← sub_smul]
  congr 1
  field_simp [hw_ne]
  ring

/-- Single-subproblem squared-residual optimality under `\eqref{eq:AiAistar}` and `u_i ≠ 0`:
`‖y_i - A_i (s - κ_i • u_i)‖ ^ 2 = E_i ^ 2` (`line 567`). -/
theorem oneStep_optimal_sq_of_eigen_dir {Y_i : Type*} [NormedAddCommGroup Y_i]
    [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i] {A_i : X →L[ℝ] Y_i} {y_i : Y_i} {E_i : ℝ}
    {s : X} (hu : A_i.adjoint (A_i s - y_i) ≠ 0)
    (heig :
      let w_i := A_i s - y_i
      ⟪A_i (A_i.adjoint w_i), w_i⟫_ℝ • w_i = (‖w_i‖ ^ 2) • A_i (A_i.adjoint w_i)) :
    let u_i := A_i.adjoint (A_i s - y_i)
    let κ_i := optimalMetricStepSize A_i y_i E_i s
    ‖y_i - A_i (s - κ_i • u_i)‖ ^ 2 = E_i ^ 2 := by
  intro u_i κ_i
  have hw0 : A_i s - y_i ≠ 0 := fun hw ↦ hu (by rw [hw, map_zero])
  have hw_pos : 0 < ‖A_i s - y_i‖ := norm_pos_iff.mpr hw0
  rw [residual_sub_optimalMetricStepSize_of_eigen_dir hu heig, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_div, abs_of_pos hw_pos, div_mul_cancel₀ _ hw_pos.ne', sq_abs]

/-- Single-subproblem residual optimality: under `\eqref{eq:AiAistar}`, `u_i ≠ 0`, and `0 ≤ E_i`,
`‖y_i - A_i (s - κ_i • u_i)‖ = E_i`. -/
theorem oneStep_optimal_of_eigen_dir {Y_i : Type*} [NormedAddCommGroup Y_i]
    [InnerProductSpace ℝ Y_i] [CompleteSpace Y_i] {A_i : X →L[ℝ] Y_i} {y_i : Y_i} {E_i : ℝ}
    {s : X} (hu : A_i.adjoint (A_i s - y_i) ≠ 0) (hE : 0 ≤ E_i)
    (heig :
      let w_i := A_i s - y_i
      ⟪A_i (A_i.adjoint w_i), w_i⟫_ℝ • w_i = (‖w_i‖ ^ 2) • A_i (A_i.adjoint w_i)) :
    let u_i := A_i.adjoint (A_i s - y_i)
    let κ_i := optimalMetricStepSize A_i y_i E_i s
    ‖y_i - A_i (s - κ_i • u_i)‖ = E_i := by
  intro u_i κ_i
  exact (sq_eq_sq₀ (norm_nonneg _) hE).mp (oneStep_optimal_sq_of_eigen_dir hu heig)

/-- Simultaneous one-step metric-projection optimality (`lines 551–570`): when suboperators `A i`
are pairwise orthogonal and each `i` satisfies `u_i ≠ 0`, `0 ≤ E_i`, and `\eqref{eq:AiAistar}`,
the simultaneous metric-projection step achieves `‖y_i - A_i s_next‖ = E_i` for every `i`. -/
theorem pairwise_orthogonal_oneStep_simultaneous_convergence {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (y : ∀ i, Y i) (E : ι → ℝ) (s : X)
    (hu : ∀ i, (A i).adjoint (A i s - y i) ≠ 0)
    (hE : ∀ i, 0 ≤ E i)
    (heig : ∀ i,
      let w_i := A i s - y i
      ⟪A i ((A i).adjoint w_i), w_i⟫_ℝ • w_i = (‖w_i‖ ^ 2) • A i ((A i).adjoint w_i)) :
    let s_next :=
      s - ∑ i : ι, optimalMetricStepSize (A i) (y i) (E i) s • (A i).adjoint (A i s - y i)
    ∀ i : ι, ‖y i - A i s_next‖ = E i := by
  intro s_next i
  dsimp [s_next]
  rw [orthogonal_residual_sub_sum_eq horth y s
    (fun j ↦ optimalMetricStepSize (A j) (y j) (E j) s) i]
  exact oneStep_optimal_of_eigen_dir (hu i) (hE i) (heig i)

/-- Simultaneous one-step metric-projection optimality under right-unitarity (`line 556`): if
suboperators `A i` are pairwise orthogonal and satisfy `A_i ∘L A_i^* = id`, then
`‖y_i - A_i s_next‖ = E_i` in one step. -/
theorem pairwise_orthogonal_oneStep_simultaneous_convergence_of_comp_adjoint_eq_id
    {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {A : ∀ i, X →L[ℝ] Y i}
    (horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)))
    (hid : ∀ i, (A i).comp (A i).adjoint = ContinuousLinearMap.id ℝ (Y i))
    (y : ∀ i, Y i) (E : ι → ℝ) (s : X)
    (hu : ∀ i, (A i).adjoint (A i s - y i) ≠ 0)
    (hE : ∀ i, 0 ≤ E i) :
    let s_next :=
      s - ∑ i : ι, optimalMetricStepSize (A i) (y i) (E i) s • (A i).adjoint (A i s - y i)
    ∀ i : ι, ‖y i - A i s_next‖ = E i :=
  pairwise_orthogonal_oneStep_simultaneous_convergence horth y E s hu hE
    (fun i ↦ isSelfAdjoint_comp_eq_id_implies_eigen_dir (hid i) _)

end Lemma3_2

/-! ### Non-vacuity witness and source discrepancy counterexamples -/

section Witnesses

/-- Adjoint of the `i`-th coordinate projection on `EuclideanSpace ℝ ι`:
`(EuclideanSpace.proj (𝕜 := ℝ) i).adjoint c = c • EuclideanSpace.single i 1`. -/
theorem euclideanSpace_proj_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (c : ℝ) :
    (EuclideanSpace.proj (𝕜 := ℝ) i).adjoint c = c • EuclideanSpace.single i 1 := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.proj_apply,
    real_inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
    RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- Distinct coordinate projections on `EuclideanSpace ℝ ι` are orthogonal suboperators. -/
theorem pairwise_orthogonal_euclideanSpace_proj {ι : Type*} [Fintype ι] :
    Pairwise (fun i j : ι ↦
      AreOrthogonalSuboperators (EuclideanSpace.proj (𝕜 := ℝ) i)
        (EuclideanSpace.proj (𝕜 := ℝ) j)) := by
  classical
  intro i j hij
  rw [areOrthogonalSuboperators_iff_forall]
  intro c
  rw [euclideanSpace_proj_adjoint, map_smul, PiLp.proj_apply]
  change c • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i = 0
  simp [hij]

/-- Each coordinate projection on `EuclideanSpace ℝ ι` satisfies `A_i ∘L A_i^* = id`. -/
theorem euclideanSpace_proj_comp_adjoint_eq_id {ι : Type*} [Fintype ι] (i : ι) :
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).adjoint =
      ContinuousLinearMap.id ℝ ℝ := by
  classical
  refine ContinuousLinearMap.ext fun c ↦ ?_
  simp [euclideanSpace_proj_adjoint]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: coordinate projections
`A₀, A₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ` are orthogonal suboperators satisfying
`A_i ∘L A_i^* = id`, with explicit data `y`, initial point `s`, and targets `E` achieving
simultaneous one-step convergence `∀ i, ‖y i - A i s_next‖ = E i`. -/
theorem exists_orthogonal_suboperators_oneStep_witness :
    ∃ (A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (y E : Fin 2 → ℝ)
      (s : EuclideanSpace ℝ (Fin 2)),
      AreOrthogonalSuboperators (A 0) (A 1) ∧
      Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)) ∧
      (∀ i, (A i).comp (A i).adjoint = ContinuousLinearMap.id ℝ ℝ) ∧
      (∀ i, (A i).adjoint (A i s - y i) ≠ 0) ∧
      (∀ i, 0 ≤ E i) ∧
      let s_next :=
        s - ∑ i : Fin 2, optimalMetricStepSize (A i) (y i) (E i) s • (A i).adjoint (A i s - y i)
      ∀ i : Fin 2, ‖y i - A i s_next‖ = E i := by
  let A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let y : Fin 2 → ℝ := ![1, 2]
  let E : Fin 2 → ℝ := ![1 / 2, 1]
  let s : EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (5 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  have horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)) :=
    pairwise_orthogonal_euclideanSpace_proj
  have hid : ∀ i, (A i).comp (A i).adjoint = ContinuousLinearMap.id ℝ ℝ :=
    euclideanSpace_proj_comp_adjoint_eq_id
  have hu : ∀ i, (A i).adjoint (A i s - y i) ≠ 0 := by
    intro i
    fin_cases i
    · intro h
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [A, y, s, euclideanSpace_proj_adjoint] at h0
      norm_num at h0
    · intro h
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [A, y, s, euclideanSpace_proj_adjoint] at h1
      norm_num at h1
  have hE : ∀ i, 0 ≤ E i := by
    intro i
    fin_cases i <;> simp [E]
  exact ⟨A, y, E, s, horth (by decide), horth, hid, hu, hE,
    pairwise_orthogonal_oneStep_simultaneous_convergence_of_comp_adjoint_eq_id
      horth hid y E s hu hE⟩

/-- Counterexample to the extraneous square printed on the right-hand side of
`templateArxiv.tex:545`
(`\|y_i - \mathcal{A}_i(s^{(k)} + \kappa_j u_j)\| = \|y_i - \mathcal{A}_i s^{(k)}\|^2`):
on `EuclideanSpace ℝ (Fin 2)` with orthogonal coordinate projections `A 0 = proj 0`,
`A 1 = proj 1`, `y = ![0, 0]`, `s = (2, 3)`, and `κ_1 = 1`, we have `‖y 0 - A 0 s‖ = 2`, so
`‖y 0 - A 0 (s + κ_1 • u_1)‖ = 2 ≠ 4 = ‖y 0 - A 0 s‖ ^ 2`. -/
theorem counterexample_line545_noninterference_sq_false :
    ∃ (A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (y : Fin 2 → ℝ)
      (s : EuclideanSpace ℝ (Fin 2)) (κ_1 : ℝ),
      Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)) ∧
      let u_1 := (A 1).adjoint (A 1 s - y 1)
      ‖y 0 - A 0 s‖ = 2 ∧
      ‖y 0 - A 0 (s + κ_1 • u_1)‖ ≠ ‖y 0 - A 0 s‖ ^ 2 := by
  let A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let y : Fin 2 → ℝ := ![0, 0]
  let s : EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (3 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  have horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)) :=
    pairwise_orthogonal_euclideanSpace_proj
  have hres0 : ‖y 0 - A 0 s‖ = 2 := by
    have hval : y 0 - A 0 s = -2 := by
      simp [A, y, s]
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
  refine ⟨A, y, s, 1, horth, hres0, ?_⟩
  rw [orthogonal_subproblem_noninterference_add horth y s (by decide : (1 : Fin 2) ≠ 0) 1, hres0]
  norm_num

/-- Counterexample to the `+ \kappa_i u_i` sign printed in `templateArxiv.tex:541`
(`\eqref{eq:simplified_quadratic_optimality_form}`) and `templateArxiv.tex:561`
(`\eqref{eq:Ei_equals_}`): on `EuclideanSpace ℝ (Fin 2)` with orthogonal coordinate projections
`A 0 = proj 0`, `A 1 = proj 1` (`A_i ∘L A_i^* = id`), `y = ![1, 2]`, `E = ![1 / 2, 1]`, and
`s = (3, 5)`, using `s + κ_0 • u_0` yields
`‖y 0 - A 0 (s + κ_0 • u_0)‖ ^ 2 = (7 / 2) ^ 2 ≠ (E 0) ^ 2` whereas `s - κ_0 • u_0` achieves
`‖y 0 - A 0 (s - κ_0 • u_0)‖ = E 0`. -/
theorem counterexample_line561_plus_sign_false :
    ∃ (A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (y E : Fin 2 → ℝ)
      (s : EuclideanSpace ℝ (Fin 2)),
      Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)) ∧
      (∀ i, (A i).comp (A i).adjoint = ContinuousLinearMap.id ℝ ℝ) ∧
      (∀ i, (A i).adjoint (A i s - y i) ≠ 0) ∧
      (∀ i, 0 < E i) ∧
      let u_0 := (A 0).adjoint (A 0 s - y 0)
      let κ_0 := optimalMetricStepSize (A 0) (y 0) (E 0) s
      ‖y 0 - A 0 (s + κ_0 • u_0)‖ ^ 2 ≠ (E 0) ^ 2 ∧
      ‖y 0 - A 0 (s - κ_0 • u_0)‖ = E 0 := by
  let A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let y : Fin 2 → ℝ := ![1, 2]
  let E : Fin 2 → ℝ := ![1 / 2, 1]
  let s : EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (5 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  have horth : Pairwise (fun i j ↦ AreOrthogonalSuboperators (A i) (A j)) :=
    pairwise_orthogonal_euclideanSpace_proj
  have hid : ∀ i, (A i).comp (A i).adjoint = ContinuousLinearMap.id ℝ ℝ :=
    euclideanSpace_proj_comp_adjoint_eq_id
  have hu : ∀ i, (A i).adjoint (A i s - y i) ≠ 0 := by
    intro i
    fin_cases i
    · intro h
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [A, y, s, euclideanSpace_proj_adjoint] at h0
      norm_num at h0
    · intro h
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [A, y, s, euclideanSpace_proj_adjoint] at h1
      norm_num at h1
  have hE_pos : ∀ i, 0 < E i := by
    intro i
    fin_cases i <;> simp [E]
  have hsub : ‖y 0 - A 0 (s - optimalMetricStepSize (A 0) (y 0) (E 0) s •
      (A 0).adjoint (A 0 s - y 0))‖ = E 0 :=
    oneStep_optimal_of_eigen_dir (hu 0) (hE_pos 0).le
      (isSelfAdjoint_comp_eq_id_implies_eigen_dir (hid 0) _)
  refine ⟨A, y, E, s, horth, hid, hu, hE_pos, ?_, hsub⟩
  have hAs : A 0 s = 3 := by simp [A, s]
  have hy0 : y 0 = 1 := rfl
  have hE0 : E 0 = 1 / 2 := rfl
  have hw0 : A 0 s - y 0 = 2 := by rw [hAs, hy0]; norm_num
  have hκ0 : optimalMetricStepSize (A 0) (y 0) (E 0) s = 3 / 4 := by
    rw [optimalMetricStepSize_apply, hw0, hE0, euclideanSpace_proj_adjoint, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    norm_num
  have hval : y 0 - A 0 (s + optimalMetricStepSize (A 0) (y 0) (E 0) s •
      (A 0).adjoint (A 0 s - y 0)) = -(7 / 2 : ℝ) := by
    have hcomp : A 0 ((A 0).adjoint (A 0 s - y 0)) = A 0 s - y 0 := by
      change ((A 0).comp (A 0).adjoint) (A 0 s - y 0) = A 0 s - y 0
      rw [hid 0, ContinuousLinearMap.id_apply]
    rw [map_add, map_smul, hcomp, hw0, hκ0, hAs, hy0, smul_eq_mul]
    norm_num
  rw [hval, hE0, Real.norm_eq_abs]
  norm_num

end Witnesses

end ReSeSOp

end Papers.arxiv_2410_23061

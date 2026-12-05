module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# POD-Galerkin Model Order Reduction

Formalization of Section 2.1 of Breiten, Burela, and Schulze (`arXiv:2412.18950v1`): snapshot
matrices, orthonormal POD bases and orthogonal projectors, factored truncated SVD and Eckart–Young
Frobenius optimality, and the reduced-order POD-Galerkin dynamical state system.

## Main declarations

- Snapshot & SVD: `podContinuousExpansion`, `podSnapshotMatrix`, `IsOrthonormalPodBasis`,
  `podProjector`, `podSVDApprox`, `IsPodSVDApprox`, `pod_eckartYoung_frobenius_le`,
  `isPodSVDApprox_exists`.
- Reduced state ODE: `podReducedA`, `podReducedB`, `podLift`, `IsPodStateSol`,
  `isOrthonormalPodBasis_deriv_podLift_iff`, `isPodStateSol_iff_galerkin_residual`,
  `isPodStateSol_iff_galerkin_residual_hasDerivAt`.

## Source correspondence

From `template.tex` (`arXiv:2412.18950v1`, Section 2.1):
- Eq. `(7)`, line 278: `podContinuousExpansion`, `podSnapshotMatrix`.
- Eq. `(8)`: `IsOrthonormalPodBasis`, `podProjector`, `podSVDApprox`,
  `IsPodSVDApprox`, `pod_eckartYoung_frobenius_le`.
- Eq. `(9)`, Eq. `(10)`: `podReducedA`, `podReducedB`,
  `podLift`, `IsPodStateSol`, `isPodStateSol_iff_galerkin_residual`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2412_18950

private lemma real_dotProduct_self_nonneg {k : Type*} [Fintype k] (v : k → ℝ) :
    0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_mulVec_eq {k l : Type*} [Fintype k] [Fintype l]
    (M : Matrix k l ℝ) (x : k → ℝ) (y : l → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-! ### 1. Snapshot Matrix, Orthonormal POD Basis, and Factored SVD -/

section SnapshotAndExpansion

/-- Continuous POD expansion `∑ i, φ i x * α i t` of spatial modes `φ` and coefficients `α`. -/
def podContinuousExpansion {p : ℕ} {X : Type*} (φ : Fin p → X → ℝ) (α : Fin p → ℝ → ℝ)
    (x : X) (t : ℝ) : ℝ := ∑ i : Fin p, φ i x * α i t

theorem podContinuousExpansion_def {p : ℕ} {X : Type*} (φ : Fin p → X → ℝ) (α : Fin p → ℝ → ℝ)
    (x : X) (t : ℝ) : podContinuousExpansion φ α x t = ∑ i : Fin p, φ i x * α i t := rfl

@[simp, grind =] theorem podContinuousExpansion_apply {p : ℕ} {X : Type*} (φ : Fin p → X → ℝ)
    (α : Fin p → ℝ → ℝ) (x : X) (t : ℝ) :
    podContinuousExpansion φ α x t = ∑ i : Fin p, φ i x * α i t := rfl

/-- Snapshot matrix whose `j`-th column is `q (t_grid j)`. -/
def podSnapshotMatrix {m n : Type*} (q : ℝ → m → ℝ) (t_grid : n → ℝ) : Matrix m n ℝ :=
  fun i j ↦ q (t_grid j) i

theorem podSnapshotMatrix_def {m n : Type*} (q : ℝ → m → ℝ) (t_grid : n → ℝ) :
    podSnapshotMatrix q t_grid = fun i j ↦ q (t_grid j) i := rfl

@[simp, grind =] theorem podSnapshotMatrix_apply {m n : Type*} (q : ℝ → m → ℝ) (t_grid : n → ℝ)
    (i : m) (j : n) : podSnapshotMatrix q t_grid i j = q (t_grid j) i := rfl

@[simp] theorem podSnapshotMatrix_col {m n : Type*} (q : ℝ → m → ℝ) (t_grid : n → ℝ) (j : n) :
    (podSnapshotMatrix q t_grid).col j = q (t_grid j) := rfl

end SnapshotAndExpansion

section Projector

/-- Orthogonal projector `U_p * U_pᵀ` onto the column span of `U_p`. -/
def podProjector {m p : Type*} [Fintype p] (U_p : Matrix m p ℝ) : Matrix m m ℝ := U_p * U_pᵀ

theorem podProjector_def {m p : Type*} [Fintype p] (U_p : Matrix m p ℝ) :
    podProjector U_p = U_p * U_pᵀ := rfl

@[simp, grind =] theorem podProjector_apply {m p : Type*} [Fintype p] (U_p : Matrix m p ℝ)
    (i j : m) : podProjector U_p i j = ∑ k : p, U_p i k * U_p j k := rfl

/-- Matrix-vector action of `podProjector U_p` equals `U_p *ᵥ (U_pᵀ *ᵥ q)`. -/
theorem podProjector_mulVec {m p : Type*} [Fintype m] [Fintype p] (U_p : Matrix m p ℝ)
    (q : m → ℝ) : (podProjector U_p) *ᵥ q = U_p *ᵥ (U_pᵀ *ᵥ q) := by
  rw [podProjector_def, Matrix.mulVec_mulVec]

/-- `podProjector U_p` is symmetric for any matrix `U_p`. -/
theorem podProjector_transpose {m p : Type*} [Fintype p] (U_p : Matrix m p ℝ) :
    (podProjector U_p)ᵀ = podProjector U_p := by
  rw [podProjector_def, Matrix.transpose_mul, Matrix.transpose_transpose]

end Projector

section OrthonormalBasis

variable {m p : Type*} [Fintype m] [DecidableEq p]

/-- Predicate expressing that `U_p : Matrix m p ℝ` has orthonormal columns (`U_pᵀ * U_p = 1`). -/
def IsOrthonormalPodBasis (U_p : Matrix m p ℝ) : Prop := U_pᵀ * U_p = 1

theorem isOrthonormalPodBasis_def (U_p : Matrix m p ℝ) :
    IsOrthonormalPodBasis U_p ↔ U_pᵀ * U_p = 1 := Iff.rfl

@[simp, grind =] theorem isOrthonormalPodBasis_iff {U_p : Matrix m p ℝ} :
    IsOrthonormalPodBasis U_p ↔ U_pᵀ * U_p = 1 := Iff.rfl

/-- Columnwise dot-product form of `IsOrthonormalPodBasis`. -/
theorem isOrthonormalPodBasis_dotProduct_col {U_p : Matrix m p ℝ} (hU : IsOrthonormalPodBasis U_p)
    (i j : p) : dotProduct (U_p.col i) (U_p.col j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, Matrix.col] using
    congr_fun (congr_fun hU i) j

variable [Fintype p]

/-- An orthonormal POD basis preserves the Euclidean dot product under lifting `a ↦ U_p *ᵥ a`. -/
theorem isOrthonormalPodBasis_dotProduct_mulVec {U_p : Matrix m p ℝ}
    (hU : IsOrthonormalPodBasis U_p) (a b : p → ℝ) :
    dotProduct (U_p *ᵥ a) (U_p *ᵥ b) = dotProduct a b := by
  rw [dotProduct_mulVec_eq, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU,
    Matrix.one_mulVec]

/-- Lifting by an orthonormal POD basis is injective. -/
theorem isOrthonormalPodBasis_mulVec_injective {U_p : Matrix m p ℝ}
    (hU : IsOrthonormalPodBasis U_p) : Function.Injective U_p.mulVec := fun a b hab ↦ by
  have h := congrArg (U_pᵀ *ᵥ ·) hab
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU,
    Matrix.one_mulVec, Matrix.one_mulVec] at h

/-- When `U_p` has orthonormal columns, `podProjector U_p` is idempotent. -/
theorem podProjector_mul_self {U_p : Matrix m p ℝ} (hU : IsOrthonormalPodBasis U_p) :
    podProjector U_p * podProjector U_p = podProjector U_p := by
  rw [podProjector_def, Matrix.mul_assoc, ← Matrix.mul_assoc U_pᵀ U_p U_pᵀ,
    isOrthonormalPodBasis_iff.mp hU, Matrix.one_mul]

/-- When `U_p` has orthonormal columns, `podProjector U_p` acts idempotently on vectors. -/
theorem podProjector_mulVec_self {U_p : Matrix m p ℝ} (hU : IsOrthonormalPodBasis U_p)
    (q : m → ℝ) : (podProjector U_p) *ᵥ ((podProjector U_p) *ᵥ q) = (podProjector U_p) *ᵥ q := by
  rw [Matrix.mulVec_mulVec, podProjector_mul_self hU]

/-- Galerkin projection residual orthogonality: `q - U_p *ᵥ (U_pᵀ *ᵥ q)` is orthogonal to every
vector `U_p *ᵥ b` in the column span of `U_p`. -/
theorem isOrthonormalPodBasis_dotProduct_residual {U_p : Matrix m p ℝ}
    (hU : IsOrthonormalPodBasis U_p) (q : m → ℝ) (b : p → ℝ) :
    dotProduct (q - U_p *ᵥ (U_pᵀ *ᵥ q)) (U_p *ᵥ b) = 0 := by
  rw [sub_dotProduct, isOrthonormalPodBasis_dotProduct_mulVec hU (U_pᵀ *ᵥ q) b,
    dotProduct_mulVec_eq, sub_self]

/-- Euclidean Pythagorean decomposition of `q - U_p *ᵥ a` around `U_pᵀ *ᵥ q`. -/
theorem isOrthonormalPodBasis_pythagorean {U_p : Matrix m p ℝ}
    (hU : IsOrthonormalPodBasis U_p) (q : m → ℝ) (a : p → ℝ) :
    dotProduct (q - U_p *ᵥ a) (q - U_p *ᵥ a) =
      dotProduct (q - U_p *ᵥ (U_pᵀ *ᵥ q)) (q - U_p *ᵥ (U_pᵀ *ᵥ q)) +
        dotProduct (a - U_pᵀ *ᵥ q) (a - U_pᵀ *ᵥ q) := by
  have hdecomp : q - U_p *ᵥ a = (q - U_p *ᵥ (U_pᵀ *ᵥ q)) + U_p *ᵥ (U_pᵀ *ᵥ q - a) := by
    rw [Matrix.mulVec_sub]; abel
  have horth := isOrthonormalPodBasis_dotProduct_residual hU q (U_pᵀ *ᵥ q - a)
  have horth' : dotProduct (U_p *ᵥ (U_pᵀ *ᵥ q - a)) (q - U_p *ᵥ (U_pᵀ *ᵥ q)) = 0 := by
    rw [dotProduct_comm, horth]
  rw [hdecomp, dotProduct_add, add_dotProduct, add_dotProduct, horth, horth', add_zero, zero_add,
    isOrthonormalPodBasis_dotProduct_mulVec hU, ← neg_sub a (U_pᵀ *ᵥ q), dotProduct_neg,
    neg_dotProduct, neg_neg]

/-- Best-approximation optimality of the orthogonal projection coefficients `U_pᵀ *ᵥ q`. -/
theorem isOrthonormalPodBasis_bestApprox_le {U_p : Matrix m p ℝ}
    (hU : IsOrthonormalPodBasis U_p) (q : m → ℝ) (a : p → ℝ) :
    dotProduct (q - U_p *ᵥ (U_pᵀ *ᵥ q)) (q - U_p *ᵥ (U_pᵀ *ᵥ q)) ≤
      dotProduct (q - U_p *ᵥ a) (q - U_p *ᵥ a) := by
  rw [isOrthonormalPodBasis_pythagorean hU q a]
  exact le_add_of_nonneg_right (real_dotProduct_self_nonneg _)

/-- Uniqueness of the best-approximation coefficients `U_pᵀ *ᵥ q`. -/
theorem isOrthonormalPodBasis_bestApprox_eq_iff {U_p : Matrix m p ℝ}
    (hU : IsOrthonormalPodBasis U_p) (q : m → ℝ) (a : p → ℝ) :
    dotProduct (q - U_p *ᵥ a) (q - U_p *ᵥ a) =
        dotProduct (q - U_p *ᵥ (U_pᵀ *ᵥ q)) (q - U_p *ᵥ (U_pᵀ *ᵥ q)) ↔ a = U_pᵀ *ᵥ q := by
  rw [isOrthonormalPodBasis_pythagorean hU q a, add_eq_left, dotProduct_self_eq_zero, sub_eq_zero]

end OrthonormalBasis

section PodSVD

/-- Factored rank-`p` POD SVD approximant `U_p * Matrix.diagonal σ * V_pᵀ`. -/
def podSVDApprox {m n p : Type*} [Fintype p] [DecidableEq p]
    (U_p : Matrix m p ℝ) (σ : p → ℝ) (V_p : Matrix n p ℝ) : Matrix m n ℝ :=
  U_p * Matrix.diagonal σ * V_pᵀ

theorem podSVDApprox_def {m n p : Type*} [Fintype p] [DecidableEq p]
    (U_p : Matrix m p ℝ) (σ : p → ℝ) (V_p : Matrix n p ℝ) :
    podSVDApprox U_p σ V_p = U_p * Matrix.diagonal σ * V_pᵀ := rfl

@[simp, grind =] theorem podSVDApprox_apply {m n p : Type*} [Fintype p] [DecidableEq p]
    (U_p : Matrix m p ℝ) (σ : p → ℝ) (V_p : Matrix n p ℝ) (i : m) (j : n) :
    podSVDApprox U_p σ V_p i j = ∑ k : p, U_p i k * σ k * V_p j k := by
  simp [podSVDApprox_def, Matrix.mul_apply, Matrix.diagonal]

/-- The factored POD SVD approximant `podSVDApprox U_p σ V_p` has rank at most `Fintype.card p`. -/
theorem podSVDApprox_rank_le {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (U_p : Matrix m p ℝ) (σ : p → ℝ) (V_p : Matrix n p ℝ) :
    (podSVDApprox U_p σ V_p).rank ≤ Fintype.card p :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans U_p.rank_le_card_width)

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) = (Mᵀ * M).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- For orthonormal POD factors `U_p` and `V_p`, the squared Frobenius norm of
`podSVDApprox U_p σ V_p` equals `∑ i, σ i ^ 2`. -/
theorem podSVDApprox_frobenius_norm_sq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] {U_p : Matrix m p ℝ} {σ : p → ℝ} {V_p : Matrix n p ℝ}
    (hU : IsOrthonormalPodBasis U_p) (hV : IsOrthonormalPodBasis V_p) :
    (open scoped Matrix.Norms.Frobenius in ‖podSVDApprox U_p σ V_p‖ ^ 2) = ∑ i : p, σ i ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul]
  let D := Matrix.diagonal σ
  have hmul : (podSVDApprox U_p σ V_p)ᵀ * podSVDApprox U_p σ V_p = V_p * (D * D) * V_pᵀ := by
    simp only [podSVDApprox_def, D, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_pᵀ U_p, isOrthonormalPodBasis_iff.mp hU, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, isOrthonormalPodBasis_iff.mp hV, Matrix.one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]

/-- Factored rank-`r` POD SVD of `Q : Matrix m n ℝ`. -/
def IsPodSVDApprox {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {r : ℕ}
    (Q : Matrix m n ℝ) (U_p : Matrix m (Fin r) ℝ) (σ : Fin r → ℝ)
    (V_p : Matrix n (Fin r) ℝ) : Prop :=
  IsOrthonormalPodBasis U_p ∧ IsOrthonormalPodBasis V_p ∧
    Q * V_p = U_p * Matrix.diagonal σ ∧ Qᵀ * U_p = V_p * Matrix.diagonal σ ∧
    ∀ i : Fin r, σ i = (Matrix.toEuclideanLin Q).singularValues i

theorem isPodSVDApprox_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {r : ℕ}
    (Q : Matrix m n ℝ) (U_p : Matrix m (Fin r) ℝ) (σ : Fin r → ℝ) (V_p : Matrix n (Fin r) ℝ) :
    IsPodSVDApprox Q U_p σ V_p ↔ IsOrthonormalPodBasis U_p ∧ IsOrthonormalPodBasis V_p ∧
      Q * V_p = U_p * Matrix.diagonal σ ∧ Qᵀ * U_p = V_p * Matrix.diagonal σ ∧
      ∀ i : Fin r, σ i = (Matrix.toEuclideanLin Q).singularValues i := Iff.rfl

@[simp, grind =] theorem isPodSVDApprox_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r : ℕ} {Q : Matrix m n ℝ} {U_p : Matrix m (Fin r) ℝ} {σ : Fin r → ℝ}
    {V_p : Matrix n (Fin r) ℝ} :
    IsPodSVDApprox Q U_p σ V_p ↔ IsOrthonormalPodBasis U_p ∧ IsOrthonormalPodBasis V_p ∧
      Q * V_p = U_p * Matrix.diagonal σ ∧ Qᵀ * U_p = V_p * Matrix.diagonal σ ∧
      ∀ i : Fin r, σ i = (Matrix.toEuclideanLin Q).singularValues i := Iff.rfl

/-- The singular values `σ` of `IsPodSVDApprox` are nonincreasing (`Antitone σ`). -/
theorem IsPodSVDApprox.antitone {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {r : ℕ}
    {Q : Matrix m n ℝ} {U_p : Matrix m (Fin r) ℝ} {σ : Fin r → ℝ} {V_p : Matrix n (Fin r) ℝ}
    (h : IsPodSVDApprox Q U_p σ V_p) : Antitone σ := fun i j hij ↦ by
  rw [h.2.2.2.2 i, h.2.2.2.2 j]; exact (Matrix.toEuclideanLin Q).singularValues_antitone hij

/-- The singular values `σ` of `IsPodSVDApprox` are nonnegative. -/
theorem IsPodSVDApprox.nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {r : ℕ}
    {Q : Matrix m n ℝ} {U_p : Matrix m (Fin r) ℝ} {σ : Fin r → ℝ} {V_p : Matrix n (Fin r) ℝ}
    (h : IsPodSVDApprox Q U_p σ V_p) (i : Fin r) : 0 ≤ σ i := by
  rw [h.2.2.2.2 i]; exact (Matrix.toEuclideanLin Q).singularValues_nonneg i

/-- Exact Frobenius squared-error identity for `IsPodSVDApprox`: `‖Q - podSVDApprox U_p σ V_p‖ ^ 2`
equals the tail sum `∑_{j ≥ r} σ_j(Q) ^ 2`. -/
theorem IsPodSVDApprox.frobenius_norm_sub_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r : ℕ} {Q : Matrix m n ℝ} {U_p : Matrix m (Fin r) ℝ} {σ : Fin r → ℝ}
    {V_p : Matrix n (Fin r) ℝ} (h : IsPodSVDApprox Q U_p σ V_p) :
    (open scoped Matrix.Norms.Frobenius in ‖Q - podSVDApprox U_p σ V_p‖ ^ 2) =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin Q).singularValues j) ^ 2 := by
  classical
  let Q_r := podSVDApprox U_p σ V_p
  have hU_Q : U_pᵀ * Q = Matrix.diagonal σ * V_pᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose] using congrArg Matrix.transpose h.2.2.2.1
  have hcross : Q_rᵀ * Q = Q_rᵀ * Q_r := by
    calc Q_rᵀ * Q = V_p * Matrix.diagonal σ * (U_pᵀ * Q) := by
          simp only [Q_r, podSVDApprox_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = V_p * Matrix.diagonal σ * (Matrix.diagonal σ * V_pᵀ) := by rw [hU_Q]
      _ = Q_rᵀ * Q_r := by
          simp only [Q_r, podSVDApprox_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U_pᵀ U_p, isOrthonormalPodBasis_iff.mp h.1, Matrix.one_mul]
  have hcross' : Qᵀ * Q_r = Q_rᵀ * Q_r := by
    have ht := congrArg Matrix.transpose hcross
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
  have hdiff_sq : (open scoped Matrix.Norms.Frobenius in ‖Q - Q_r‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖Q‖ ^ 2) -
        (open scoped Matrix.Norms.Frobenius in ‖Q_r‖ ^ 2) := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_sub, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hcross, hcross', Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, sub_self, sub_zero]
  have hr_le : r ≤ min (Fintype.card n) (Fintype.card m) := le_min
    (by have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by simp
        rw [← h1, ← isOrthonormalPodBasis_iff.mp h.2.1]
        exact (Matrix.rank_mul_le_right _ _).trans V_p.rank_le_card_height)
    (by have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by simp
        rw [← h1, ← isOrthonormalPodBasis_iff.mp h.1]
        exact (Matrix.rank_mul_le_right _ _).trans U_p.rank_le_card_height)
  have hQ_sq : (open scoped Matrix.Norms.Frobenius in ‖Q‖ ^ 2) =
      ∑ j : Fin (min (Fintype.card n) (Fintype.card m)),
        ((Matrix.toEuclideanLin Q).singularValues j) ^ 2 := by
    simpa [Matrix.truncatedSVD_zero] using Matrix.frobenius_norm_sub_truncatedSVD_sq Q 0
  rw [hdiff_sq, hQ_sq, podSVDApprox_frobenius_norm_sq h.1 h.2.1]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ))
    (f := fun j ↦ ((Matrix.toEuclideanLin Q).singularValues j) ^ 2)
  have hhead : ∑ j ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ ¬ r ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin Q).singularValues j) ^ 2 = ∑ i : Fin r, σ i ^ 2 := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, lt_of_not_ge (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt hr_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_gt i.isLt⟩, Fin.ext rfl⟩)
      (fun a ha ↦ by simp [h.2.2.2.2 ⟨a.1, lt_of_not_ge (Finset.mem_filter.mp ha).2⟩])
  linarith

/-- **Eckart–Young Frobenius optimality for `Matrix.truncatedSVD`**: for every matrix `Q`, rank
`r`, and matrix `B` with `B.rank ≤ r`, `‖Q - Q.truncatedSVD r‖ ≤ ‖Q - B‖` in the Frobenius norm. -/
theorem pod_eckartYoung_frobenius_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (r : ℕ) {B : Matrix m n ℝ} (hB : B.rank ≤ r) :
    open scoped Matrix.Norms.Frobenius in ‖Q - Q.truncatedSVD r‖ ≤ ‖Q - B‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq Q r]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le Q hB

/-- Any factored `IsPodSVDApprox Q U_p σ V_p` is Frobenius-optimal over rank-`≤ r` matrices. -/
theorem IsPodSVDApprox.frobenius_norm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r : ℕ} {Q : Matrix m n ℝ} {U_p : Matrix m (Fin r) ℝ} {σ : Fin r → ℝ}
    {V_p : Matrix n (Fin r) ℝ} (h : IsPodSVDApprox Q U_p σ V_p)
    {B : Matrix m n ℝ} (hB : B.rank ≤ r) :
    open scoped Matrix.Norms.Frobenius in ‖Q - podSVDApprox U_p σ V_p‖ ≤ ‖Q - B‖ := by
  open scoped Matrix.Norms.Frobenius in
  have heq : ‖Q - podSVDApprox U_p σ V_p‖ = ‖Q - Q.truncatedSVD r‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (h.frobenius_norm_sub_sq.trans (Matrix.frobenius_norm_sub_truncatedSVD_sq Q r).symm)
  rw [heq]; exact pod_eckartYoung_frobenius_le Q r hB

private lemma orthonormal_subbasis_mul {d : Type*} [Fintype d] {N r : ℕ} (hr : r ≤ N)
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ d)) :
    (Matrix.of fun i (k : Fin r) ↦ (b (Fin.castLE hr k)).ofLp i)ᵀ *
      (Matrix.of fun i (k : Fin r) ↦ (b (Fin.castLE hr k)).ofLp i) = 1 := by
  ext k l; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.transpose_apply]
  have h := (orthonormal_iff_ite.mp b.orthonormal) (Fin.castLE hr l) (Fin.castLE hr k)
  simpa only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.ext_iff, Fin.val_castLE, eq_comm] using h

/-- Existence of a factored rank-`r` POD SVD `IsPodSVDApprox Q U_p σ V_p` when
`r ≤ min (Fintype.card m) (Fintype.card n)`. -/
theorem isPodSVDApprox_exists {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) {r : ℕ} (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
    ∃ (U_p : Matrix m (Fin r) ℝ) (σ : Fin r → ℝ) (V_p : Matrix n (Fin r) ℝ),
      IsPodSVDApprox Q U_p σ V_p := by
  classical
  let L := Matrix.toEuclideanLin Q
  let v := L.rightSingularBasis
  obtain ⟨w, hw⟩ := L.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hrn : r ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)).symm ▸ hr.trans (min_le_right _ _)
  have hrm : r ≤ Module.finrank ℝ (EuclideanSpace ℝ m) :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := m)).symm ▸ hr.trans (min_le_left _ _)
  let V_p : Matrix n (Fin r) ℝ := fun i k ↦ (v (Fin.castLE hrn k)).ofLp i
  let U_p : Matrix m (Fin r) ℝ := fun i k ↦ (w (Fin.castLE hrm k)).ofLp i
  let σ : Fin r → ℝ := fun k ↦ L.singularValues k
  refine ⟨U_p, σ, V_p, orthonormal_subbasis_mul hrm w, orthonormal_subbasis_mul hrn v,
    ?_, ?_, fun _ ↦ rfl⟩
  · ext i k
    have hLk : L (v (Fin.castLE hrn k)) = σ k • w (Fin.castLE hrm k) := by
      rw [L.apply_rightSingularBasis]
      by_cases hσ : L.singularValues k = 0
      · simp [σ, hσ]
      · rw [hw (Fin.castLE hrn k) (Fin.castLE hrm k) rfl (by simpa using hσ)]; rfl
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, V_p, U_p, σ, mul_comm] using
      congr_fun (congrArg WithLp.ofLp hLk) i
  · ext i k
    have hLadj : LinearMap.adjoint L (w (Fin.castLE hrm k)) = σ k • v (Fin.castLE hrn k) := by
      by_cases hσ : L.singularValues k = 0
      · rw [show σ k = 0 from hσ, zero_smul, ← inner_self_eq_zero (𝕜 := ℝ)]
        have hadj : ∀ y : EuclideanSpace ℝ n,
            ⟪y, LinearMap.adjoint L (w (Fin.castLE hrm k))⟫_ℝ =
              ∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)), L.singularValues j *
                ⟪v j, y⟫_ℝ * ⟪L.leftSingularVector j, w (Fin.castLE hrm k)⟫_ℝ := fun y ↦ by
          rw [LinearMap.adjoint_inner_right, L.apply_eq_sum_singularValues_smul, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [v]; simp only [inner_smul_left, RCLike.conj_to_real]; ring
        rw [hadj]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : L.singularValues j = 0
        · simp [hj]
        · have hj_lt : (j : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ m) :=
            lt_of_not_ge fun hge ↦ hj (L.singularValues_of_finrank_le_right hge)
          have hne : (⟨j.1, hj_lt⟩ : Fin (Module.finrank ℝ (EuclideanSpace ℝ m))) ≠
              Fin.castLE hrm k := fun heq ↦
            hj (by simpa [show (j : ℕ) = k from congrArg Fin.val heq] using hσ)
          rw [← hw j ⟨j.1, hj_lt⟩ rfl hj,
            (orthonormal_iff_ite.mp w.orthonormal) ⟨j.1, hj_lt⟩ (Fin.castLE hrm k)]
          simp [hne]
      · rw [hw (Fin.castLE hrn k) (Fin.castLE hrm k) rfl (by simpa using hσ),
          L.adjoint_leftSingularVector]; rfl
    have hmat : LinearMap.adjoint L = Matrix.toEuclideanLin Qᵀ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q]; rfl
    have hcoord := congr_fun (congrArg WithLp.ofLp hLadj) i
    rw [hmat] at hcoord
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, U_p, V_p, σ, mul_comm] using hcoord

end PodSVD

/-! ### 2. POD-Galerkin Reduced-Order State System -/

section ReducedStateSystem

variable {m p n_c : Type*}

/-- Reduced system matrix `U_pᵀ * A * U_p`. -/
def podReducedA [Fintype m] (U_p : Matrix m p ℝ) (A : Matrix m m ℝ) : Matrix p p ℝ :=
  U_pᵀ * A * U_p

theorem podReducedA_def [Fintype m] (U_p : Matrix m p ℝ) (A : Matrix m m ℝ) :
    podReducedA U_p A = U_pᵀ * A * U_p := rfl

@[simp, grind =] theorem podReducedA_apply [Fintype m] (U_p : Matrix m p ℝ) (A : Matrix m m ℝ)
    (i j : p) : podReducedA U_p A i j = ∑ k : m, (∑ l : m, U_p l i * A l k) * U_p k j := rfl

/-- Reduced control matrix `U_pᵀ * B`. -/
def podReducedB [Fintype m] (U_p : Matrix m p ℝ) (B : Matrix m n_c ℝ) : Matrix p n_c ℝ := U_pᵀ * B

theorem podReducedB_def [Fintype m] (U_p : Matrix m p ℝ) (B : Matrix m n_c ℝ) :
    podReducedB U_p B = U_pᵀ * B := rfl

@[simp, grind =] theorem podReducedB_apply [Fintype m] (U_p : Matrix m p ℝ) (B : Matrix m n_c ℝ)
    (i : p) (j : n_c) : podReducedB U_p B i j = ∑ k : m, U_p k i * B k j := rfl

/-- Lifted full-order state `U_p *ᵥ a_p`. -/
def podLift [Fintype p] (U_p : Matrix m p ℝ) (a_p : p → ℝ) : m → ℝ := U_p *ᵥ a_p

theorem podLift_def [Fintype p] (U_p : Matrix m p ℝ) (a_p : p → ℝ) :
    podLift U_p a_p = U_p *ᵥ a_p := rfl

@[simp, grind =] theorem podLift_apply [Fintype p] (U_p : Matrix m p ℝ) (a_p : p → ℝ) (i : m) :
    podLift U_p a_p i = ∑ k : p, U_p i k * a_p k := rfl

/-- Reduced POD-Galerkin state solution predicate on `[0, t_f]`. -/
def IsPodStateSol [Fintype m] [Fintype p] [Fintype n_c] (U_p : Matrix m p ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (t_f : ℝ) (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) : Prop :=
  a_p 0 = U_pᵀ *ᵥ q₀ ∧ ContinuousOn a_p (Set.Icc 0 t_f) ∧ ContinuousOn u (Set.Icc 0 t_f) ∧
    ∀ t ∈ Set.Icc 0 t_f,
      HasDerivAt a_p ((podReducedA U_p A) *ᵥ a_p t + (podReducedB U_p B) *ᵥ u t) t

theorem isPodStateSol_def [Fintype m] [Fintype p] [Fintype n_c] (U_p : Matrix m p ℝ)
    (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (t_f : ℝ)
    (a_p : ℝ → p → ℝ) (u : ℝ → n_c → ℝ) :
    IsPodStateSol U_p A B q₀ t_f a_p u ↔
      a_p 0 = U_pᵀ *ᵥ q₀ ∧ ContinuousOn a_p (Set.Icc 0 t_f) ∧ ContinuousOn u (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f,
          HasDerivAt a_p ((podReducedA U_p A) *ᵥ a_p t + (podReducedB U_p B) *ᵥ u t) t := Iff.rfl

@[simp, grind =] theorem isPodStateSol_iff [Fintype m] [Fintype p] [Fintype n_c]
    {U_p : Matrix m p ℝ} {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {a_p : ℝ → p → ℝ} {u : ℝ → n_c → ℝ} :
    IsPodStateSol U_p A B q₀ t_f a_p u ↔
      a_p 0 = U_pᵀ *ᵥ q₀ ∧ ContinuousOn a_p (Set.Icc 0 t_f) ∧ ContinuousOn u (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f,
          HasDerivAt a_p ((podReducedA U_p A) *ᵥ a_p t + (podReducedB U_p B) *ᵥ u t) t := Iff.rfl

private lemma hasDerivAt_mulVec {k l : Type*} [Finite k] [Fintype l]
    (M : Matrix k l ℝ) {f : ℝ → l → ℝ} {v : l → ℝ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ v) t := by
  have := Fintype.ofFinite k
  exact M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

private lemma continuousOn_sum_univ {k : Type*} [Fintype k] {F : k → ℝ → ℝ} {s : Set ℝ}
    (hF : ∀ j, ContinuousOn (F j) s) : ContinuousOn (fun t ↦ ∑ j : k, F j t) s := by
  classical
  induction (Finset.univ : Finset k) using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert j S hj ih =>
    refine ((hF j).add ih).congr fun t _ ↦ ?_
    simp [Finset.sum_insert hj]

private lemma continuousOn_mulVec {k l : Type*} [Fintype l]
    (M : Matrix k l ℝ) {f : ℝ → l → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ M *ᵥ f t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_sum_univ fun j ↦
    (continuousOn_const (c := M i j)).mul ((continuous_apply j).comp_continuousOn hf)

/-- Equivalence between an ODE in reduced coordinates `a` and orthogonal Galerkin projection
of the lifted trajectory `podLift U a` along an orthonormal basis `U`. -/
theorem isOrthonormalPodBasis_deriv_podLift_iff [Fintype m] [Fintype p] [DecidableEq p]
    {U : Matrix m p ℝ} (hU : IsOrthonormalPodBasis U) {t_f : ℝ} {a rhs : ℝ → p → ℝ} :
    (ContinuousOn a (Set.Icc 0 t_f) ∧ ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a (rhs t) t) ↔
      (ContinuousOn (fun t ↦ podLift U (a t)) (Set.Icc 0 t_f) ∧
        ∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ (fun s ↦ podLift U (a s)) t ∧
          Uᵀ *ᵥ deriv (fun s ↦ podLift U (a s)) t = rhs t) := by
  have hback : ∀ t, Uᵀ *ᵥ podLift U (a t) = a t := fun t ↦ by
    simp only [podLift_def, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU,
      Matrix.one_mulVec]
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨continuousOn_mulVec U hc, fun t ht ↦ ?_⟩
    have hq : HasDerivAt (fun s ↦ podLift U (a s)) (U *ᵥ rhs t) t := hasDerivAt_mulVec U (hd t ht)
    refine ⟨hq.differentiableAt, ?_⟩
    rw [hq.deriv, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU, Matrix.one_mulVec]
  · rintro ⟨hcq, hdq⟩
    refine ⟨by simpa only [hback] using continuousOn_mulVec Uᵀ hcq, fun t ht ↦ ?_⟩
    have ha := hasDerivAt_mulVec Uᵀ (hdq t ht).1.hasDerivAt
    simpa only [hback, (hdq t ht).2] using ha

/-- **Galerkin projection equivalence (derivative form)** for `IsPodStateSol`. -/
theorem isPodStateSol_iff_galerkin_residual [Fintype m] [Fintype p] [DecidableEq p] [Fintype n_c]
    {U_p : Matrix m p ℝ} (hU : IsOrthonormalPodBasis U_p)
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {a_p : ℝ → p → ℝ} {u : ℝ → n_c → ℝ} :
    IsPodStateSol U_p A B q₀ t_f a_p u ↔
      ContinuousOn (fun t ↦ podLift U_p (a_p t)) (Set.Icc 0 t_f) ∧ ContinuousOn u (Set.Icc 0 t_f) ∧
        U_pᵀ *ᵥ (podLift U_p (a_p 0) - q₀) = 0 ∧
        ∀ t ∈ Set.Icc 0 t_f, DifferentiableAt ℝ (fun s ↦ podLift U_p (a_p s)) t ∧
          U_pᵀ *ᵥ (deriv (fun s ↦ podLift U_p (a_p s)) t -
            (A *ᵥ podLift U_p (a_p t) + B *ᵥ u t)) = 0 := by
  have hinit : a_p 0 = U_pᵀ *ᵥ q₀ ↔ U_pᵀ *ᵥ (podLift U_p (a_p 0) - q₀) = 0 := by
    rw [Matrix.mulVec_sub, podLift_def, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU,
      Matrix.one_mulVec, sub_eq_zero]
  have hres : ∀ t w, U_pᵀ *ᵥ (w - (A *ᵥ podLift U_p (a_p t) + B *ᵥ u t)) = 0 ↔
      U_pᵀ *ᵥ w = (podReducedA U_p A) *ᵥ a_p t + (podReducedB U_p B) *ᵥ u t := fun t w ↦ by
    rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_add, podReducedA_def, podReducedB_def,
      podLift_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [isPodStateSol_iff, hinit]
  have hode := isOrthonormalPodBasis_deriv_podLift_iff hU (t_f := t_f) (a := a_p)
    (rhs := fun t ↦ (podReducedA U_p A) *ᵥ a_p t + (podReducedB U_p B) *ᵥ u t)
  simp_rw [← hres] at hode; tauto

/-- **Galerkin projection equivalence (`HasDerivAt` form)** for `IsPodStateSol`. -/
theorem isPodStateSol_iff_galerkin_residual_hasDerivAt [Fintype m] [Fintype p] [DecidableEq p]
    [Fintype n_c] {U_p : Matrix m p ℝ} (hU : IsOrthonormalPodBasis U_p)
    {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {t_f : ℝ}
    {a_p : ℝ → p → ℝ} {u : ℝ → n_c → ℝ} :
    IsPodStateSol U_p A B q₀ t_f a_p u ↔
      ContinuousOn (fun t ↦ podLift U_p (a_p t)) (Set.Icc 0 t_f) ∧ ContinuousOn u (Set.Icc 0 t_f) ∧
        U_pᵀ *ᵥ (podLift U_p (a_p 0) - q₀) = 0 ∧
        ∀ t ∈ Set.Icc 0 t_f, ∃ v : p → ℝ,
          HasDerivAt (fun s ↦ podLift U_p (a_p s)) (U_p *ᵥ v) t ∧
          U_pᵀ *ᵥ (U_p *ᵥ v - (A *ᵥ podLift U_p (a_p t) + B *ᵥ u t)) = 0 := by
  rw [isPodStateSol_iff_galerkin_residual hU]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ⟨fun ⟨hd, hres⟩ ↦ ?_, fun ⟨v, hv, hres⟩ ↦ ?_⟩
  · have hda : HasDerivAt a_p (U_pᵀ *ᵥ deriv (fun s ↦ podLift U_p (a_p s)) t) t := by
      simpa only [podLift_def, Matrix.mulVec_mulVec, isOrthonormalPodBasis_iff.mp hU,
        Matrix.one_mulVec] using hasDerivAt_mulVec U_pᵀ hd.hasDerivAt
    have hq' := hasDerivAt_mulVec U_p hda
    exact ⟨U_pᵀ *ᵥ deriv (fun s ↦ podLift U_p (a_p s)) t, hq', by rwa [← hd.hasDerivAt.unique hq']⟩
  · rw [hv.deriv]; exact ⟨hv.differentiableAt, hres⟩

end ReducedStateSystem

end Papers.arxiv_2412_18950

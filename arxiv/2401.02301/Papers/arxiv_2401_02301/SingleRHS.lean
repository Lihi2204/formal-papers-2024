module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adelina Bärligea, Philipp Hochstaffl, Franz
   Schreier, "A Generalized Variable Projection Algorithm for Least Squares Problems in
   Atmospheric Remote Sensing", arXiv:2401.02301 (v1), https://arxiv.org/abs/2401.02301, DOI:
   https://doi.org/10.3390/math11132839. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.RCLike.Basic

/-!
# Single-RHS Variable Projection and QR Decomposition Reduction

Formalizes the single right-hand side separable nonlinear least squares formulation, the
Golub–Pereyra variable projection reduction via the Moore–Penrose pseudoinverse, the algebraic
projector identities, and Kaufman's QR decomposition reformulation from Sections 1, 2.1, and the
Appendix of Bärligea, Hochstaffl, and Schreier (`arXiv:2401.02301v1`).

## Main declarations

- `Papers.«arxiv-2401.02301».separableModel`, `Papers.«arxiv-2401.02301».designMatrix`,
  `Papers.«arxiv-2401.02301».separableObjective_eq_sum_sq`: separable model function and
  design matrix.
- `Papers.«arxiv-2401.02301».orthProj`, `Papers.«arxiv-2401.02301».orthProjPerp`,
  `Papers.«arxiv-2401.02301».vpOptimalLinear`, `Papers.«arxiv-2401.02301».vpFunctional`:
  orthogonal range projector, complementary projector, optimal linear parameters, and reduced
  variable projection functional.
- `Papers.«arxiv-2401.02301».norm_sub_eq_vpFunctional_add`,
  `Papers.«arxiv-2401.02301».vp_globalMinimizer_iff`: Pythagorean decomposition and variable
  projection equivalence.
- `Papers.«arxiv-2401.02301».IsThinQR`, `Papers.«arxiv-2401.02301».IsThinQR.pinv_eq`,
  `Papers.«arxiv-2401.02301».IsThinQR.norm_sub_sq_eq`,
  `Papers.«arxiv-2401.02301».IsThinQR.vpFunctional_eq`: QR decomposition formula for the
  pseudoinverse and reduced objective.

## Source correspondence

Anchored to `reference.tex` (`arXiv:2401.02301v1`):
- `eq:INnonlinearLeastSquaresProblem`, `eq:INseparablemodelfunction`, `eq:INseparableFunctional`:
  `separableModel`, `designMatrix`, `separableObjective_eq_sum_sq`.
- `eq:THtwoleastsquares`–`eq:INvariableprojectionfunctional2`, `eq:INlinearleastsquaressolution`:
  `vpOptimalLinear`, `vpFunctional`, `norm_sub_eq_vpFunctional_add`, `vp_globalMinimizer_iff`,
  `pinv_eq_transpose_mul_inv`.
- `eq:INqrdecomposition`–`eq:INqrrewrittenfrom`: `IsThinQR`, `IsThinQR.pinv_eq`,
  `IsThinQR.norm_sub_sq_eq`, `IsThinQR.vpFunctional_eq`.
- `eq:AP2`–`eq:AP5`, `eq:AP15`: `orthProj_mul_self`, `orthProj_isSymm`, `orthProj_idempotent`,
  `IsThinQR.orthProjPerp_eq`.
-/

namespace Papers.arxiv_2401_02301

open Matrix

attribute [local instance] RCLike.toStarOrderedRing

@[expose] public section

/-- Separable nonlinear model function
`η(α, β, t) = ∑ j, β_j * φ_j(α, t)` (`eq:INseparablemodelfunction`). -/
def separableModel {τ : Type*} {p n : ℕ}
    (φ : Fin n → EuclideanSpace ℝ (Fin p) → τ → ℝ)
    (α : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin n)) (x : τ) : ℝ :=
  ∑ j : Fin n, β.ofLp j * φ j α x

/-- Design matrix `Φ(α) ∈ ℝ^{m × n}` with entries `[Φ(α)]_{i,j} = φ_j(α, t_i)`
(`eq:INseparableFunctional`). -/
def designMatrix {τ : Type*} {p m n : ℕ}
    (φ : Fin n → EuclideanSpace ℝ (Fin p) → τ → ℝ) (t : Fin m → τ)
    (α : EuclideanSpace ℝ (Fin p)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ φ j α (t i)

@[simp]
theorem designMatrix_apply {τ : Type*} {p m n : ℕ}
    (φ : Fin n → EuclideanSpace ℝ (Fin p) → τ → ℝ) (t : Fin m → τ)
    (α : EuclideanSpace ℝ (Fin p)) (i : Fin m) (j : Fin n) :
    designMatrix φ t α i j = φ j α (t i) :=
  rfl

/-- Evaluation of `Matrix.toEuclideanLin` via matrix-vector multiplication. -/
theorem toEuclideanLin_apply_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Action of a matrix product under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [toEuclideanLin_apply_eq, Matrix.mulVec_mulVec]

/-- Action of the identity matrix under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x = x := by
  ext i
  simp

/-- Action of the zero matrix under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_zero_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (0 : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin x = 0 := by
  ext i
  simp

/-- Equivalence between the Euclidean squared residual norm `‖y - Φ(α) β‖₂²` and the
coordinatewise sum of squared residuals (`eq:INnonlinearLeastSquaresProblem`,
`eq:INseparableFunctional`). -/
theorem separableObjective_eq_sum_sq {τ : Type*} {p m n : ℕ}
    (φ : Fin n → EuclideanSpace ℝ (Fin p) → τ → ℝ) (t : Fin m → τ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin n)) :
    ‖y - (designMatrix φ t α).toEuclideanLin β‖ ^ 2 =
      ∑ i : Fin m, (y.ofLp i - separableModel φ α β (t i)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, toEuclideanLin_apply_eq]
  simp only [Matrix.mulVec, dotProduct, designMatrix_apply, separableModel, mul_comm]

/-- Orthogonal projector `P_Φ = Φ Φ†` onto the column space of `Φ` (`subsec:VP`). -/
noncomputable def orthProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * A.pinv

theorem orthProj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProj A = A * A.pinv :=
  rfl

/-- Orthogonal complement projector `P_Φ^⊥ = I_m - Φ Φ†` (`subsec:VP`). -/
noncomputable def orthProjPerp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  1 - orthProj A

theorem orthProjPerp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProjPerp A = 1 - orthProj A :=
  rfl

/-- Symmetry `P_Φᵀ = P_Φ` (`eq:AP3`). -/
theorem orthProj_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (orthProj A)ᵀ = orthProj A := by
  simpa [orthProj, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    A.isHermitian_mul_pinv

/-- Absorption identity `P_Φ Φ = Φ` (`eq:AP4`). -/
theorem orthProj_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProj A * A = A :=
  A.mul_pinv_mul_self

/-- Idempotence `P_Φ² = P_Φ` (`eq:AP5`). -/
theorem orthProj_idempotent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProj A * orthProj A = orthProj A := by
  calc
    orthProj A * orthProj A = (A * A.pinv * A) * A.pinv := by
      simp [orthProj, Matrix.mul_assoc]
    _ = orthProj A := by rw [A.mul_pinv_mul_self, orthProj]

/-- Symmetry `(P_Φ^⊥)ᵀ = P_Φ^⊥`. -/
theorem orthProjPerp_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (orthProjPerp A)ᵀ = orthProjPerp A := by
  simp [orthProjPerp, orthProj_isSymm]

/-- Idempotence `(P_Φ^⊥)² = P_Φ^⊥`. -/
theorem orthProjPerp_idempotent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProjPerp A * orthProjPerp A = orthProjPerp A := by
  simp [orthProjPerp, sub_mul, mul_sub, orthProj_idempotent]

/-- Orthogonality `P_Φ P_Φ^⊥ = 0`. -/
theorem orthProj_mul_orthProjPerp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProj A * orthProjPerp A = 0 := by
  simp [orthProjPerp, mul_sub, orthProj_idempotent]

/-- Orthogonality `P_Φ^⊥ P_Φ = 0`. -/
theorem orthProjPerp_mul_orthProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProjPerp A * orthProj A = 0 := by
  simp [orthProjPerp, sub_mul, orthProj_idempotent]

/-- Annihilation `P_Φ^⊥ Φ = 0` (`eq:AP7`). -/
theorem orthProjPerp_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProjPerp A * A = 0 := by
  rw [orthProjPerp, Matrix.sub_mul, Matrix.one_mul, orthProj_mul_self, sub_self]

/-- Full-column-rank formula `Φ† = (Φᵀ Φ)⁻¹ Φᵀ` (`eq:INlinearleastsquaressolution`). -/
theorem pinv_eq_transpose_mul_inv {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) :
    A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
  rw [A.pinv_eq_of_mulVec_injective hA, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Left inverse property `Φ† Φ = I_n` under full column rank (`subsec:VP`). -/
theorem pinv_mul_self_of_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᵀ * A) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (A.isUnit_conjTranspose_mul_self_iff_mulVec_injective).2 hA
  rw [pinv_eq_transpose_mul_inv hA, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- Optimal linear parameter vector `β(α) = Φ(α)† y` for a fixed nonlinear parameter vector `α`
(`eq:INlinearleastsquaressolution`). -/
noncomputable def vpOptimalLinear {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  (Φ α).pinv.toEuclideanLin y

/-- Reduced variable projection functional `ℱ(α) = ‖P_{Φ(α)}^⊥ y‖₂²`
(`eq:INvariableprojectionfunctional2`). -/
noncomputable def vpFunctional {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖(orthProjPerp (Φ α)).toEuclideanLin y‖ ^ 2

/-- Identity `ℱ(α) = ‖y - Φ(α) β(α)‖₂²` (`eq:INvariableprojectionfunctional`). -/
theorem vpFunctional_eq_norm_sub_pinv {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p)) :
    vpFunctional Φ y α = ‖y - (Φ α).toEuclideanLin (vpOptimalLinear Φ y α)‖ ^ 2 := by
  simp only [vpFunctional, vpOptimalLinear, orthProjPerp, orthProj, map_sub,
    LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]

/-- Orthogonal decomposition of the separable residual norm squared (`eq:THtwoleastsquares`,
`eq:INvariableprojectionfunctional`). -/
theorem norm_sub_eq_vpFunctional_add {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin n)) :
    ‖y - (Φ α).toEuclideanLin β‖ ^ 2 =
      vpFunctional Φ y α + ‖(Φ α).toEuclideanLin (β - vpOptimalLinear Φ y α)‖ ^ 2 := by
  have h := (Φ α).norm_toEuclideanLin_sub_sq_eq_pinv y β
  rw [← vpOptimalLinear, ← orthProj, ← orthProjPerp, ← vpFunctional, norm_sub_rev] at h
  linarith

/-- Lower bound `ℱ(α) ≤ ‖y - Φ(α) β‖₂²` for all linear parameters `β`. -/
theorem vpFunctional_le {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin n)) :
    vpFunctional Φ y α ≤ ‖y - (Φ α).toEuclideanLin β‖ ^ 2 := by
  rw [norm_sub_eq_vpFunctional_add]
  linarith [sq_nonneg ‖(Φ α).toEuclideanLin (β - vpOptimalLinear Φ y α)‖]

/-- Uniqueness of the inner linear minimizer `β = Φ(α)† y` when `Φ(α)` has full column rank
(`eq:INlinearleastsquaressolution`). -/
theorem vpFunctional_eq_iff_of_injective {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p))
    (hΦ : Function.Injective (Φ α).mulVec) (β : EuclideanSpace ℝ (Fin n)) :
    vpFunctional Φ y α = ‖y - (Φ α).toEuclideanLin β‖ ^ 2 ↔ β = vpOptimalLinear Φ y α := by
  rw [norm_sub_eq_vpFunctional_add]
  constructor
  · intro h
    have hsq : ‖(Φ α).toEuclideanLin (β - vpOptimalLinear Φ y α)‖ ^ 2 = 0 := by linarith
    have hnorm : ‖(Φ α).toEuclideanLin (β - vpOptimalLinear Φ y α)‖ = 0 :=
      sq_eq_zero_iff.mp hsq
    have hzero : (Φ α).toEuclideanLin (β - vpOptimalLinear Φ y α) = 0 :=
      norm_eq_zero.mp hnorm
    have hvec : (Φ α) *ᵥ (β - vpOptimalLinear Φ y α).ofLp = 0 := by
      have := congrArg WithLp.ofLp hzero
      simpa [toEuclideanLin_apply_eq] using this
    have hsub : (β - vpOptimalLinear Φ y α).ofLp = 0 :=
      hΦ (by simpa using hvec)
    exact sub_eq_zero.mp (WithLp.ofLp_injective _ hsub)
  · rintro rfl
    simp

/-- Global optimality equivalence for the Golub–Pereyra variable projection method:
`α̂` globally minimizes the reduced functional `ℱ(α)` if and only if `(α̂, Φ(α̂)† y)` globally
minimizes the full separable objective `‖y - Φ(α) β‖₂²` (`subsec:VP`). -/
theorem vp_globalMinimizer_iff {p m n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α₀ : EuclideanSpace ℝ (Fin p)) :
    (∀ α : EuclideanSpace ℝ (Fin p), vpFunctional Φ y α₀ ≤ vpFunctional Φ y α) ↔
      (∀ (α : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin n)),
        ‖y - (Φ α₀).toEuclideanLin (vpOptimalLinear Φ y α₀)‖ ^ 2 ≤
          ‖y - (Φ α).toEuclideanLin β‖ ^ 2) := by
  rw [← vpFunctional_eq_norm_sub_pinv]
  constructor
  · intro hmin α β
    exact (hmin α).trans (vpFunctional_le Φ y α β)
  · intro hjoint α
    simpa [vpFunctional_eq_norm_sub_pinv] using hjoint α (vpOptimalLinear Φ y α)

/-- Partitioned thin QR factorization `A = Q₁ R₁` with `Q = (Q₁ Q₂)` orthogonal
(`Q₁ᵀ Q₁ = I_n`, `Q₂ᵀ Q₂ = I_k`, `Q₂ᵀ Q₁ = 0`, `Q₁ Q₁ᵀ + Q₂ Q₂ᵀ = I_m`) and `R₁` invertible
(`eq:INqrdecomposition`). -/
def IsThinQR {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q₁ : Matrix (Fin m) (Fin n) ℝ) (Q₂ : Matrix (Fin m) (Fin k) ℝ)
    (R₁ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A = Q₁ * R₁ ∧
    Q₁ᵀ * Q₁ = 1 ∧
    Q₂ᵀ * Q₂ = 1 ∧
    Q₂ᵀ * Q₁ = 0 ∧
    Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 ∧
    IsUnit R₁

namespace IsThinQR

theorem eq_mul {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    A = Q₁ * R₁ :=
  h.1

theorem transpose_mul_Q₁ {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₁ᵀ * Q₁ = 1 :=
  h.2.1

theorem transpose_mul_Q₂ {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₂ᵀ * Q₂ = 1 :=
  h.2.2.1

theorem Q₂_transpose_mul_Q₁ {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₂ᵀ * Q₁ = 0 :=
  h.2.2.2.1

theorem Q₁_transpose_mul_Q₂ {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₁ᵀ * Q₂ = 0 := by
  have ht := congrArg Matrix.transpose h.Q₂_transpose_mul_Q₁
  simpa [Matrix.transpose_mul] using ht

theorem completeness {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 :=
  h.2.2.2.2.1

theorem isUnit_R₁ {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    IsUnit R₁ :=
  h.2.2.2.2.2

/-- Annihilation `Q₂ᵀ A = 0` (`eq:AP12`). -/
theorem Q₂_transpose_mul_self {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₂ᵀ * A = 0 := by
  rw [h.eq_mul, ← Matrix.mul_assoc, h.Q₂_transpose_mul_Q₁, Matrix.zero_mul]

/-- Moore–Penrose characterization of `R₁⁻¹ Q₁ᵀ` (`eq:THpseudoinverseQR`). -/
theorem isMoorePenroseInverse {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    A.IsMoorePenroseInverse (R₁⁻¹ * Q₁ᵀ) := by
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp h.isUnit_R₁
  have hR : R₁ * R₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hR' : R₁⁻¹ * R₁ = 1 := Matrix.nonsing_inv_mul _ hdet
  have hprod : A * (R₁⁻¹ * Q₁ᵀ) = Q₁ * Q₁ᵀ := by
    calc
      A * (R₁⁻¹ * Q₁ᵀ) = Q₁ * (R₁ * R₁⁻¹) * Q₁ᵀ := by
        rw [h.eq_mul]
        simp [Matrix.mul_assoc]
      _ = Q₁ * Q₁ᵀ := by rw [hR, Matrix.mul_one]
  have hprod' : (R₁⁻¹ * Q₁ᵀ) * A = 1 := by
    calc
      (R₁⁻¹ * Q₁ᵀ) * A = R₁⁻¹ * (Q₁ᵀ * Q₁) * R₁ := by
        rw [h.eq_mul]
        simp [Matrix.mul_assoc]
      _ = 1 := by rw [h.transpose_mul_Q₁, Matrix.mul_one, hR']
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      A * (R₁⁻¹ * Q₁ᵀ) * A = Q₁ * Q₁ᵀ * (Q₁ * R₁) := by rw [hprod, h.eq_mul]
      _ = Q₁ * (Q₁ᵀ * Q₁) * R₁ := by simp [Matrix.mul_assoc]
      _ = A := by rw [h.transpose_mul_Q₁, Matrix.mul_one, ← h.eq_mul]
  · rw [hprod', Matrix.one_mul]
  · rw [hprod]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · rw [hprod']
    exact Matrix.isHermitian_one

/-- QR pseudoinverse formula `A† = R₁⁻¹ Q₁ᵀ` (`eq:THpseudoinverseQR`). -/
theorem pinv_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    A.pinv = R₁⁻¹ * Q₁ᵀ :=
  h.isMoorePenroseInverse.eq_pinv.symm

/-- Range projector formula `P_A = Q₁ Q₁ᵀ`. -/
theorem orthProj_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    orthProj A = Q₁ * Q₁ᵀ := by
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp h.isUnit_R₁
  have hR : R₁ * R₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  rw [orthProj, h.pinv_eq, h.eq_mul]
  calc
    (Q₁ * R₁) * (R₁⁻¹ * Q₁ᵀ) = Q₁ * (R₁ * R₁⁻¹) * Q₁ᵀ := by simp [Matrix.mul_assoc]
    _ = Q₁ * Q₁ᵀ := by rw [hR, Matrix.mul_one]

/-- Complementary projector formula `P_A^⊥ = Q₂ Q₂ᵀ`. -/
theorem orthProjPerp_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    orthProjPerp A = Q₂ * Q₂ᵀ := by
  rw [orthProjPerp, h.orthProj_eq, ← h.completeness, add_sub_cancel_left]

/-- Left annihilation by the orthogonal projector `Q₂ᵀ P_A = 0` (correcting `eq:AP15`). -/
theorem Q₂_transpose_mul_orthProj {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₂ᵀ * orthProj A = 0 := by
  rw [h.orthProj_eq, ← Matrix.mul_assoc, h.Q₂_transpose_mul_Q₁, Matrix.zero_mul]

/-- Right-projection invariance on the orthogonal complement `Q₂ᵀ P_A^⊥ = Q₂ᵀ`
(repaired form of `eq:AP15`). -/
theorem Q₂_transpose_mul_orthProjPerp {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁) :
    Q₂ᵀ * orthProjPerp A = Q₂ᵀ := by
  calc
    Q₂ᵀ * orthProjPerp A = Q₂ᵀ * (Q₂ * Q₂ᵀ) := by rw [h.orthProjPerp_eq]
    _ = (Q₂ᵀ * Q₂) * Q₂ᵀ := by rw [Matrix.mul_assoc]
    _ = Q₂ᵀ := by rw [h.transpose_mul_Q₂, Matrix.one_mul]

/-- Kaufman's orthogonal decomposition of the squared residual norm
`‖y - A β‖₂² = ‖Q₁ᵀ y - R₁ β‖₂² + ‖Q₂ᵀ y‖₂²` (`eq:INqrPrewritten`). -/
theorem norm_sub_sq_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (h : IsThinQR A Q₁ Q₂ R₁)
    (y : EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin n)) :
    ‖y - A.toEuclideanLin β‖ ^ 2 =
      ‖Q₁ᵀ.toEuclideanLin y - R₁.toEuclideanLin β‖ ^ 2 + ‖Q₂ᵀ.toEuclideanLin y‖ ^ 2 := by
  set r : EuclideanSpace ℝ (Fin m) := y - A.toEuclideanLin β
  have hnorm_r : ‖r‖ ^ 2 = ‖Q₁ᵀ.toEuclideanLin r‖ ^ 2 + ‖Q₂ᵀ.toEuclideanLin r‖ ^ 2 := by
    have hid : ‖r‖ ^ 2 = inner ℝ r r := by
      rw [real_inner_self_eq_norm_sq]
    have hsplit : inner ℝ r r =
        inner ℝ (Q₁ᵀ.toEuclideanLin r) (Q₁ᵀ.toEuclideanLin r) +
        inner ℝ (Q₂ᵀ.toEuclideanLin r) (Q₂ᵀ.toEuclideanLin r) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        toEuclideanLin_apply_eq]
      have hvec : (Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ) *ᵥ r.ofLp = r.ofLp := by
        rw [h.completeness, Matrix.one_mulVec]
      calc
        r.ofLp ⬝ᵥ r.ofLp = r.ofLp ⬝ᵥ ((Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ) *ᵥ r.ofLp) := by rw [hvec]
        _ = (r.ofLp ᵥ* Q₁) ⬝ᵥ (Q₁ᵀ *ᵥ r.ofLp) + (r.ofLp ᵥ* Q₂) ⬝ᵥ (Q₂ᵀ *ᵥ r.ofLp) := by
          rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
        _ = (Q₁ᵀ *ᵥ r.ofLp) ⬝ᵥ (Q₁ᵀ *ᵥ r.ofLp) + (Q₂ᵀ *ᵥ r.ofLp) ⬝ᵥ (Q₂ᵀ *ᵥ r.ofLp) := by
          rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]
    rw [hid, hsplit, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h1 : Q₁ᵀ.toEuclideanLin r = Q₁ᵀ.toEuclideanLin y - R₁.toEuclideanLin β := by
    simp only [r, map_sub, ← toEuclideanLin_mul_apply, h.eq_mul, ← Matrix.mul_assoc,
      h.transpose_mul_Q₁, Matrix.one_mul]
  have h2 : Q₂ᵀ.toEuclideanLin r = Q₂ᵀ.toEuclideanLin y := by
    simp only [r, map_sub, ← toEuclideanLin_mul_apply, h.Q₂_transpose_mul_self,
      toEuclideanLin_zero_apply, sub_zero]
  rw [hnorm_r, h1, h2]

/-- Kaufman's QR expression `ℱ(α) = ‖Q₂(α)ᵀ y‖₂²` for the variable projection functional
(`eq:INqrrewrittenfrom`). -/
theorem vpFunctional_eq {p m n k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin m) (Fin n) ℝ} {Q₂ : Matrix (Fin m) (Fin k) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ}
    (y : EuclideanSpace ℝ (Fin m)) (α : EuclideanSpace ℝ (Fin p))
    (h : IsThinQR (Φ α) Q₁ Q₂ R₁) :
    vpFunctional Φ y α = ‖Q₂ᵀ.toEuclideanLin y‖ ^ 2 := by
  have hβ : Q₁ᵀ.toEuclideanLin y - R₁.toEuclideanLin (vpOptimalLinear Φ y α) = 0 := by
    have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp h.isUnit_R₁
    have hR : R₁ * R₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    simp only [vpOptimalLinear, h.pinv_eq, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      hR, Matrix.one_mul, sub_self]
  rw [vpFunctional_eq_norm_sub_pinv, h.norm_sub_sq_eq y (vpOptimalLinear Φ y α), hβ]
  simp

end IsThinQR

end

end Papers.arxiv_2401_02301

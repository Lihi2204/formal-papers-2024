module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, "Useful Compact
   Representations for Data-Fitting", arXiv:2403.12206, https://arxiv.org/abs/2403.12206.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Core Notation, Quasi-Newton Recursions, and Compact Representation Carriers

Foundational matrix notation, unconstrained optimization step operators, triangular and diagonal
Gram decompositions, dense rank-two quasi-Newton recurrences (inverse BFGS,
Powell–Symmetric–Broyden, and the Dennis–Moré arbitrary-parameter rank-two families), and
block-partitioned compact representation carriers over finite-dimensional real Euclidean space under
standard Lean axioms.

## Main declarations

* **Optimization steps & column packing**: `lineSearchStep` (`lineSearchStep_one_eq_sgd`),
  `IsTrustRegionStep` (`trustRegion_step_unique`), `iterDiffSeq` (`sum_iterDiffSeq`), and
  `colMatrix` (`mul_colMatrix`, `colMatrix_mulVec_single`).
* **Triangular & diagonal Gram decompositions**: `diagPart`, `strictLowerPart`, `upperPart`
  (`strictLowerPart_add_upperPart`, `upperPart_transpose`,
  `upperPart_add_transpose_sub_diagPart_of_isSymm`, `det_upperPart`, `isUnit_upperPart_iff`), and
  `gramMatrix`, `gramDiag`, `gramStrictLower`, `gramUpper` (`gramStrictLower_add_gramUpper`,
  `isUnit_gramUpper_iff`, `gramDiag_swap`, `gramUpper_swap`,
  `gramUpper_swap_add_transpose_sub_diag`).
* **Recursive rank-two quasi-Newton updates**: `invBFGSUpdate` (`invBFGSUpdate_eq_bfgsInvUpdate`,
  `posDef_invBFGSUpdate`, `invBFGSUpdate_mulVec_secant`), `invBFGSRec` (`posDef_invBFGSRec`),
  `psbUpdate` (`psbUpdate_mulVec_secant`), `psbRec`, `rankTwoHUpdate`
  (`rankTwoHUpdate_mulVec_secant`, `rankTwoHUpdate_self_eq_invBFGSUpdate`), `rankTwoHRec`
  (`rankTwoHRec_self_eq_invBFGSRec`), `rankTwoBUpdate` (`rankTwoBUpdate_eq_rankTwoHUpdate`,
  `rankTwoBUpdate_mulVec_secant`, `rankTwoBUpdate_self_eq_psbUpdate`), and `rankTwoBRec`
  (`rankTwoBRec_eq_rankTwoHRec`, `rankTwoBRec_self_eq_psbRec`).
* **Compact representation matrix carriers**: `compactHOuter`, `compactHMidBlock22`,
  `compactHMiddle`, `compactHMiddleInv`, `compactHMatrix`, `compactIBFGSMiddle`,
  `compactIBFGSMatrix`, the direct-Hessian dual carriers `compactBOuter`, `compactBMidBlock22`,
  `compactBMiddle`, `compactBMiddleInv`, `compactBMatrix`, and the literal printed carriers
  `compactBMidBlock22Literal`, `compactBMiddleLiteral`, `compactBMatrixLiteral`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.12206v2`):
* `\label{sec:notation}`, `\label{eq:sy}`:
  `lineSearchStep`, `IsTrustRegionStep`, `iterDiffSeq`.
* `\label{eq:SYD}`, `\label{eq:VC}`: `colMatrix`.
* `\label{eq:LR}`, `\label{eq:notatdecomp}`: `diagPart`, `strictLowerPart`, `upperPart`,
  `gramMatrix`, `gramDiag`, `gramStrictLower`, `gramUpper`, `gramStrictLower_add_gramUpper`.
* `\label{eq:recIBFGS}`: `invBFGSUpdate`, `invBFGSRec`.
* `\label{eq:compactIBFGS}`: `compactIBFGSMiddle`, `compactIBFGSMatrix`.
* `\label{eq:recPSB}`: `psbUpdate`, `psbRec`.
* `\label{eq:recRk2H}`: `rankTwoHUpdate`, `rankTwoHRec`.
* `\label{eq:recRk2B}`: `rankTwoBUpdate`, `rankTwoBRec`.
* `\label{eq:compthrm1}`, `\label{eq:M}`: `compactHOuter`, `compactHMidBlock22`,
  `compactHMiddle`, `compactHMiddleInv`, `compactHMatrix`.
* `\label{eq:compthrm2}`: `compactBOuter`, `compactBMidBlock22`, `compactBMiddle`,
  `compactBMiddleInv`, `compactBMatrix`, and literal `compactBMidBlock22Literal`,
  `compactBMiddleLiteral`, `compactBMatrixLiteral`.

## Formalization Notes

In `\label{thm:compB}` (`\label{eq:compthrm2}` of `arXiv:2403.12206v2`, `main.tex` line 606), the
`(2, 2)` block of the middle matrix in the direct-Hessian compact representation is printed as
$R_k + R_k^T - (D_k + S_k^T B_0 S_k)$ with $R_k = R_k^{SY}$, whereas interchanging
$Y \leftrightarrow S$ and $H_0 \leftrightarrow B_0$ in `\label{eq:compthrm1}` produces
$R_k^{YS} + (R_k^{YS})^T - (D_k + S_k^T B_0 S_k) = L_k + L_k^T + D_k - S_k^T B_0 S_k$. Both the
duality-consistent carrier `compactBMatrix` and the literal printed expression
`compactBMatrixLiteral` are defined here for comparison in `CompactRepresentations.lean`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_12206

/-! ### Optimization Steps and Vector-Column Packing -/

/-- Unconstrained line-search or preconditioned stochastic update `w - α • (H *ᵥ h)`. -/
def lineSearchStep {d : ℕ} (w h : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    Fin d → ℝ :=
  w - α • (H *ᵥ h)

/-- Definitional unfolding of `lineSearchStep`. -/
theorem lineSearchStep_def {d : ℕ} (w h : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    lineSearchStep w h H α = w - α • (H *ᵥ h) := rfl

@[simp, grind =]
theorem lineSearchStep_apply {d : ℕ} (w h : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (i : Fin d) :
    lineSearchStep w h H α i = w i - α * (H *ᵥ h) i := rfl

/-- With identity inverse-Hessian estimate `H = 1`, `lineSearchStep` reduces to `w - α • h`. -/
theorem lineSearchStep_one_eq_sgd {d : ℕ} (w h : Fin d → ℝ) (α : ℝ) :
    lineSearchStep w h 1 α = w - α • h := by
  rw [lineSearchStep_def, Matrix.one_mulVec]

/-- Shifted trust-region subproblem condition on step `s` with shift `σ ≥ 0` and radius `δ`:
`0 ≤ σ`, `(B + σ • 1) *ᵥ s = -h`, Euclidean norm `‖s‖₂ ≤ δ`, and `(B + σ • 1).PosSemidef`. -/
def IsTrustRegionStep {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (h s : Fin d → ℝ) (σ δ : ℝ) : Prop :=
  0 ≤ σ ∧ (B + σ • 1) *ᵥ s = -h ∧ ‖WithLp.toLp 2 s‖ ≤ δ ∧ (B + σ • 1).PosSemidef

/-- Definitional unfolding of `IsTrustRegionStep`. -/
theorem isTrustRegionStep_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (h s : Fin d → ℝ)
    (σ δ : ℝ) :
    IsTrustRegionStep B h s σ δ =
      (0 ≤ σ ∧ (B + σ • 1) *ᵥ s = -h ∧ ‖WithLp.toLp 2 s‖ ≤ δ ∧ (B + σ • 1).PosSemidef) := rfl

@[simp, grind =]
theorem isTrustRegionStep_iff {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (h s : Fin d → ℝ)
    (σ δ : ℝ) :
    IsTrustRegionStep B h s σ δ ↔
      0 ≤ σ ∧ (B + σ • 1) *ᵥ s = -h ∧ ‖WithLp.toLp 2 s‖ ≤ δ ∧ (B + σ • 1).PosSemidef := Iff.rfl

/-- When the shifted Hessian `B + σ • 1` is strictly positive definite, the trust-region step `s`
at shift `σ` is uniquely determined. -/
theorem trustRegion_step_unique {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {h s₁ s₂ : Fin d → ℝ}
    {σ δ : ℝ} (hPos : (B + σ • 1).PosDef)
    (hs₁ : IsTrustRegionStep B h s₁ σ δ) (hs₂ : IsTrustRegionStep B h s₂ σ δ) :
    s₁ = s₂ := by
  by_contra hne
  have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul : (B + σ • 1) *ᵥ (s₁ - s₂) = 0 := by
    rw [Matrix.mulVec_sub, hs₁.2.1, hs₂.2.1, sub_self]
  have hq : 0 < star (s₁ - s₂) ⬝ᵥ ((B + σ • 1) *ᵥ (s₁ - s₂)) :=
    hPos.dotProduct_mulVec_pos hsub
  rw [hmul, dotProduct_zero] at hq
  exact lt_irrefl 0 hq

/-- Consecutive iterate or gradient difference sequence `i ↦ w (i + 1) - w i`. -/
def iterDiffSeq {d k : ℕ} (w : Fin (k + 1) → Fin d → ℝ) : Fin k → Fin d → ℝ :=
  fun i ↦ w i.succ - w i.castSucc

/-- Definitional unfolding of `iterDiffSeq`. -/
theorem iterDiffSeq_def {d k : ℕ} (w : Fin (k + 1) → Fin d → ℝ) :
    iterDiffSeq w = fun i ↦ w i.succ - w i.castSucc := rfl

@[simp, grind =]
theorem iterDiffSeq_apply {d k : ℕ} (w : Fin (k + 1) → Fin d → ℝ) (i : Fin k) :
    iterDiffSeq w i = w i.succ - w i.castSucc := rfl

/-- Telescoping sum of `iterDiffSeq` from `w 0` to `w (Fin.last k)`. -/
theorem sum_iterDiffSeq {d k : ℕ} (w : Fin (k + 1) → Fin d → ℝ) :
    ∑ i : Fin k, iterDiffSeq w i = w (Fin.last k) - w 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hfun : (∑ i : Fin k, iterDiffSeq w i.castSucc) =
        ∑ i : Fin k, iterDiffSeq (w ∘ Fin.castSucc) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hstep : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [iterDiffSeq_apply, iterDiffSeq_apply, Function.comp_apply, Function.comp_apply, hstep]
    have h0 : Fin.castSucc (0 : Fin (k + 1)) = 0 := by ext; simp
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hfun, ih (w ∘ Fin.castSucc), iterDiffSeq_apply]
    simp only [Function.comp_apply, h0, hlast]
    abel

/-- Column-packed `d × k` matrix `[x₀, …, x_{k - 1}]` whose `j`-th column is `x j`. -/
def colMatrix {d k : ℕ} (x : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun p j ↦ x j p

/-- Definitional unfolding of `colMatrix`. -/
theorem colMatrix_def {d k : ℕ} (x : Fin k → Fin d → ℝ) :
    colMatrix x = Matrix.of fun p j ↦ x j p := rfl

@[simp, grind =]
theorem colMatrix_apply {d k : ℕ} (x : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    colMatrix x p j = x j p := rfl

@[grind =]
theorem transpose_colMatrix_apply {d k : ℕ} (x : Fin k → Fin d → ℝ) (j : Fin k) (p : Fin d) :
    (colMatrix x)ᵀ j p = x j p := rfl

/-- Two column-packed matrices are equal if and only if their underlying vector sequences agree. -/
theorem colMatrix_ext_iff {d k : ℕ} {x y : Fin k → Fin d → ℝ} :
    colMatrix x = colMatrix y ↔ x = y := by
  constructor
  · intro h
    ext j p
    simpa using congr_fun (congr_fun h p) j
  · rintro rfl
    rfl

/-- `colMatrix` commutes with pointwise addition of vector sequences. -/
theorem colMatrix_add {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    colMatrix (x + y) = colMatrix x + colMatrix y := by
  ext p j; rfl

/-- `colMatrix` commutes with pointwise subtraction of vector sequences. -/
theorem colMatrix_sub {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    colMatrix (x - y) = colMatrix x - colMatrix y := by
  ext p j; rfl

/-- `colMatrix` commutes with scalar multiplication of vector sequences. -/
theorem colMatrix_smul {d k : ℕ} (c : ℝ) (x : Fin k → Fin d → ℝ) :
    colMatrix (c • x) = c • colMatrix x := by
  ext p j; rfl

/-- Left-multiplying `colMatrix x` by `A` applies `A *ᵥ ·` to each column `x j`. -/
theorem mul_colMatrix {m d k : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (x : Fin k → Fin d → ℝ) :
    A * colMatrix x = colMatrix (fun j ↦ A *ᵥ x j) := by
  ext p j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Applying `colMatrix x` to the `j`-th standard basis vector `Pi.single j 1` extracts `x j`. -/
theorem colMatrix_mulVec_single {d k : ℕ} (x : Fin k → Fin d → ℝ) (j : Fin k) :
    colMatrix x *ᵥ Pi.single j 1 = x j := by
  ext p
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-! ### Triangular and Diagonal Gram Decompositions -/

/-- Diagonal matrix `Matrix.diagonal (Matrix.diag A)` retaining only the diagonal of `A`. -/
def diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (Matrix.diag A)

/-- Definitional unfolding of `diagPart`. -/
theorem diagPart_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    diagPart A = Matrix.diagonal (Matrix.diag A) := rfl

@[simp, grind =]
theorem diagPart_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    diagPart A i j = if i = j then A i i else 0 := by
  simp [diagPart_def, Matrix.diagonal_apply]

/-- Diagonal entry of `diagPart A` when `i = j`. -/
theorem diagPart_apply_of_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {i j : Fin k} (h : i = j) :
    diagPart A i j = A i i := by
  simp [h]

/-- Off-diagonal entry of `diagPart A` when `i ≠ j`. -/
theorem diagPart_apply_of_ne {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {i j : Fin k} (h : i ≠ j) :
    diagPart A i j = 0 := by
  simp [h]

/-- `diagPart A` is invariant under transposition. -/
theorem transpose_diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (diagPart A)ᵀ = diagPart A := by
  rw [diagPart_def, Matrix.diagonal_transpose]

/-- `diagPart A` is symmetric for any square matrix `A`. -/
theorem isSymm_diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : (diagPart A).IsSymm :=
  transpose_diagPart A

/-- Strictly lower-triangular part of `A`, retaining entries `A i j` with `j < i`. -/
def strictLowerPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if j < i then A i j else 0

/-- Definitional unfolding of `strictLowerPart`. -/
theorem strictLowerPart_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    strictLowerPart A = Matrix.of fun i j ↦ if j < i then A i j else 0 := rfl

@[simp, grind =]
theorem strictLowerPart_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    strictLowerPart A i j = if j < i then A i j else 0 := rfl

/-- Entry of `strictLowerPart A` strictly below the diagonal (`j < i`). -/
theorem strictLowerPart_apply_of_gt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {i j : Fin k}
    (h : j < i) :
    strictLowerPart A i j = A i j := by
  simp [h]

/-- Entry of `strictLowerPart A` on or above the diagonal (`i ≤ j`). -/
theorem strictLowerPart_apply_of_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {i j : Fin k}
    (h : i ≤ j) :
    strictLowerPart A i j = 0 := by
  simp [not_lt.mpr h]

/-- Upper-triangular part of `A` (including the diagonal), retaining entries with `i ≤ j`. -/
def upperPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then A i j else 0

/-- Definitional unfolding of `upperPart`. -/
theorem upperPart_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    upperPart A = Matrix.of fun i j ↦ if i ≤ j then A i j else 0 := rfl

@[simp, grind =]
theorem upperPart_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    upperPart A i j = if i ≤ j then A i j else 0 := rfl

/-- Entry of `upperPart A` on or above the diagonal (`i ≤ j`). -/
theorem upperPart_apply_of_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {i j : Fin k} (h : i ≤ j) :
    upperPart A i j = A i j := by
  simp [h]

/-- Entry of `upperPart A` strictly below the diagonal (`j < i`). -/
theorem upperPart_apply_of_gt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {i j : Fin k} (h : j < i) :
    upperPart A i j = 0 := by
  simp [not_le.mpr h]

/-- Diagonal entry `upperPart A i i` equals `A i i`. -/
theorem upperPart_apply_diag {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    upperPart A i i = A i i := by
  simp

/-- `upperPart A` is upper triangular (`Matrix.IsUpperTriangular`). -/
theorem isUpperTriangular_upperPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (upperPart A).IsUpperTriangular :=
  fun _ _ hji ↦ upperPart_apply_of_gt A hji

/-- Additive decomposition `strictLowerPart A + upperPart A = A`. -/
theorem strictLowerPart_add_upperPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    strictLowerPart A + upperPart A = A := by
  ext i j
  simp only [Matrix.add_apply, strictLowerPart_apply, upperPart_apply]
  rcases lt_or_ge j i with h | h
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mpr h]

/-- Upper-triangular part of `Aᵀ` equals `(strictLowerPart A)ᵀ + diagPart A`. -/
theorem upperPart_transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    upperPart Aᵀ = (strictLowerPart A)ᵀ + diagPart A := by
  ext i j
  simp only [upperPart_apply, Matrix.transpose_apply, Matrix.add_apply,
    strictLowerPart_apply, diagPart_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.le, hij.ne]
  · simp
  · simp [not_le.mpr hji, not_lt.mpr hji.le, hji.ne']

/-- For a symmetric matrix `A`, `upperPart A + (upperPart A)ᵀ - diagPart A = A`. -/
theorem upperPart_add_transpose_sub_diagPart_of_isSymm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsSymm) :
    upperPart A + (upperPart A)ᵀ - diagPart A = A := by
  have htr : (upperPart Aᵀ)ᵀ = strictLowerPart A + diagPart A := by
    simpa [Matrix.transpose_add, transpose_diagPart] using
      congr_arg Matrix.transpose (upperPart_transpose A)
  rw [hA.eq] at htr
  calc
    upperPart A + (upperPart A)ᵀ - diagPart A
        = strictLowerPart A + upperPart A := by rw [htr]; abel
    _ = A := strictLowerPart_add_upperPart A

/-- Determinant of `upperPart A` is the product of the diagonal entries of `A`. -/
theorem det_upperPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (upperPart A).det = ∏ i : Fin k, A i i := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_upperPart A)]
  simp

/-- `upperPart A` is invertible as a matrix unit iff all diagonal entries `A i i` are nonzero. -/
theorem isUnit_upperPart_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    IsUnit (upperPart A) ↔ ∀ i : Fin k, A i i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_upperPart, Finset.prod_ne_zero_iff]
  simp

/-- Cross-Gram matrix `(colMatrix x)ᵀ * colMatrix y` with `(i, j)`-entry `x i ⬝ᵥ y j`. -/
def gramMatrix {d k : ℕ} (x y : Fin k → Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (colMatrix x)ᵀ * colMatrix y

/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramMatrix x y = (colMatrix x)ᵀ * colMatrix y := rfl

@[simp, grind =]
theorem gramMatrix_apply {d k : ℕ} (x y : Fin k → Fin d → ℝ) (i j : Fin k) :
    gramMatrix x y i j = x i ⬝ᵥ y j := by
  simp [gramMatrix_def, Matrix.mul_apply, dotProduct]

/-- Transposing `gramMatrix x y` swaps `x` and `y`. -/
theorem transpose_gramMatrix {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    (gramMatrix x y)ᵀ = gramMatrix y x := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Self-Gram matrix `gramMatrix x x` is symmetric. -/
theorem isSymm_gramMatrix_self {d k : ℕ} (x : Fin k → Fin d → ℝ) :
    (gramMatrix x x).IsSymm :=
  transpose_gramMatrix x x

/-- Diagonal part `D^{XY}` of `gramMatrix x y` with diagonal entries `x i ⬝ᵥ y i`. -/
def gramDiag {d k : ℕ} (x y : Fin k → Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  diagPart (gramMatrix x y)

/-- Definitional unfolding of `gramDiag`. -/
theorem gramDiag_def {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramDiag x y = diagPart (gramMatrix x y) := rfl

@[simp, grind =]
theorem gramDiag_apply {d k : ℕ} (x y : Fin k → Fin d → ℝ) (i j : Fin k) :
    gramDiag x y i j = if i = j then x i ⬝ᵥ y i else 0 := by
  simp [gramDiag_def]

/-- `gramDiag x y` is invariant under transposition. -/
theorem transpose_gramDiag {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    (gramDiag x y)ᵀ = gramDiag x y :=
  transpose_diagPart (gramMatrix x y)

/-- `gramDiag x y` is symmetric. -/
theorem isSymm_gramDiag {d k : ℕ} (x y : Fin k → Fin d → ℝ) : (gramDiag x y).IsSymm :=
  isSymm_diagPart (gramMatrix x y)

/-- Strictly lower-triangular part `L^{XY}` of `gramMatrix x y`. -/
def gramStrictLower {d k : ℕ} (x y : Fin k → Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  strictLowerPart (gramMatrix x y)

/-- Definitional unfolding of `gramStrictLower`. -/
theorem gramStrictLower_def {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramStrictLower x y = strictLowerPart (gramMatrix x y) := rfl

@[simp, grind =]
theorem gramStrictLower_apply {d k : ℕ} (x y : Fin k → Fin d → ℝ) (i j : Fin k) :
    gramStrictLower x y i j = if j < i then x i ⬝ᵥ y j else 0 := by
  simp [gramStrictLower_def]

/-- Upper-triangular part `R^{XY}` (including the diagonal) of `gramMatrix x y`. -/
def gramUpper {d k : ℕ} (x y : Fin k → Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  upperPart (gramMatrix x y)

/-- Definitional unfolding of `gramUpper`. -/
theorem gramUpper_def {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramUpper x y = upperPart (gramMatrix x y) := rfl

@[simp, grind =]
theorem gramUpper_apply {d k : ℕ} (x y : Fin k → Fin d → ℝ) (i j : Fin k) :
    gramUpper x y i j = if i ≤ j then x i ⬝ᵥ y j else 0 := by
  simp [gramUpper_def]

/-- Entry of `gramUpper x y` on or above the diagonal (`i ≤ j`). -/
theorem gramUpper_apply_of_le {d k : ℕ} (x y : Fin k → Fin d → ℝ) {i j : Fin k} (h : i ≤ j) :
    gramUpper x y i j = x i ⬝ᵥ y j := by
  simp [h]

/-- Entry of `gramUpper x y` strictly below the diagonal (`j < i`). -/
theorem gramUpper_apply_of_gt {d k : ℕ} (x y : Fin k → Fin d → ℝ) {i j : Fin k} (h : j < i) :
    gramUpper x y i j = 0 := by
  simp [not_le.mpr h]

/-- Diagonal entry `gramUpper x y i i` equals `x i ⬝ᵥ y i`. -/
theorem gramUpper_apply_diag {d k : ℕ} (x y : Fin k → Fin d → ℝ) (i : Fin k) :
    gramUpper x y i i = x i ⬝ᵥ y i := by
  simp

/-- Cross-Gram matrix decomposition `L^{XY} + R^{XY} = Xᵀ Y`. -/
theorem gramStrictLower_add_gramUpper {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramStrictLower x y + gramUpper x y = (colMatrix x)ᵀ * colMatrix y := by
  rw [gramStrictLower_def, gramUpper_def, strictLowerPart_add_upperPart, gramMatrix_def]

/-- `gramUpper x y` is upper triangular (`Matrix.IsUpperTriangular`). -/
theorem isUpperTriangular_gramUpper {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    (gramUpper x y).IsUpperTriangular :=
  isUpperTriangular_upperPart (gramMatrix x y)

/-- Determinant of `gramUpper x y` equals `∏ i, x i ⬝ᵥ y i`. -/
theorem det_gramUpper {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    (gramUpper x y).det = ∏ i : Fin k, x i ⬝ᵥ y i := by
  simpa [gramUpper_def] using det_upperPart (gramMatrix x y)

/-- `gramUpper x y` is invertible iff `x i ⬝ᵥ y i ≠ 0` for every `i : Fin k`. -/
theorem isUnit_gramUpper_iff {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    IsUnit (gramUpper x y) ↔ ∀ i : Fin k, x i ⬝ᵥ y i ≠ 0 := by
  simpa [gramUpper_def] using isUnit_upperPart_iff (gramMatrix x y)

/-- Swapping `x` and `y` leaves `gramDiag` unchanged (`D^{YX} = D^{XY}`). -/
theorem gramDiag_swap {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramDiag y x = gramDiag x y := by
  ext i j
  simp [dotProduct_comm]

/-- Duality relation `R^{YX} = (L^{XY})ᵀ + D^{XY}` between swapped upper and strict-lower parts. -/
theorem gramUpper_swap {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramUpper y x = (gramStrictLower x y)ᵀ + gramDiag x y := by
  rw [gramUpper_def, ← transpose_gramMatrix, upperPart_transpose, gramStrictLower_def, gramDiag_def]

/-- Symmetrized identity `R^{YX} + (R^{YX})ᵀ - D^{XY} = L^{XY} + (L^{XY})ᵀ + D^{XY}`. -/
theorem gramUpper_swap_add_transpose_sub_diag {d k : ℕ} (x y : Fin k → Fin d → ℝ) :
    gramUpper y x + (gramUpper y x)ᵀ - gramDiag x y =
      gramStrictLower x y + (gramStrictLower x y)ᵀ + gramDiag x y := by
  rw [gramUpper_swap, Matrix.transpose_add, Matrix.transpose_transpose, transpose_gramDiag]
  abel

/-! ### Recursive Rank-Two Quasi-Newton Updates -/

/-- Single-step inverse BFGS update
`(1 - ρ • s yᵀ) * H * (1 - ρ • y sᵀ) + ρ • s sᵀ` with `ρ = 1 / (s ⬝ᵥ y)`. -/
noncomputable def invBFGSUpdate {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec s y) * H *
    (1 - (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y s) + (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec s s

/-- Definitional unfolding of `invBFGSUpdate`. -/
theorem invBFGSUpdate_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) :
    invBFGSUpdate H s y =
      (1 - (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec s y) * H *
        (1 - (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y s) +
        (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec s s := rfl

/-- `invBFGSUpdate` agrees identically with `Optimization.bfgsInvUpdate`. -/
theorem invBFGSUpdate_eq_bfgsInvUpdate {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) :
    invBFGSUpdate H s y = Optimization.bfgsInvUpdate H s y := by
  rw [invBFGSUpdate_def, Optimization.bfgsInvUpdate_def, dotProduct_comm s y]

@[simp, grind =]
theorem invBFGSUpdate_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ)
    (i j : Fin d) :
    invBFGSUpdate H s y i j =
      H i j - (1 / (s ⬝ᵥ y)) * (s i * (y ᵥ* H) j) - (1 / (s ⬝ᵥ y)) * ((H *ᵥ y) i * s j) +
        (1 / (s ⬝ᵥ y)) * (1 + (1 / (s ⬝ᵥ y)) * (y ⬝ᵥ (H *ᵥ y))) * (s i * s j) := by
  rw [invBFGSUpdate_eq_bfgsInvUpdate, Optimization.bfgsInvUpdate_apply, dotProduct_comm y s]

/-- `invBFGSUpdate` preserves symmetry of `H`. -/
theorem isSymm_invBFGSUpdate {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (s y : Fin d → ℝ) :
    (invBFGSUpdate H s y).IsSymm := by
  rw [invBFGSUpdate_eq_bfgsInvUpdate]
  exact Optimization.isSymm_bfgsInvUpdate hH s y

/-- Hereditary positive definiteness of `invBFGSUpdate` when `0 < s ⬝ᵥ y`. -/
theorem posDef_invBFGSUpdate {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {s y : Fin d → ℝ}
    (hH : H.PosDef) (hsy : 0 < s ⬝ᵥ y) :
    (invBFGSUpdate H s y).PosDef := by
  rw [invBFGSUpdate_eq_bfgsInvUpdate]
  exact Optimization.posDef_bfgsInvUpdate hH (dotProduct_comm s y ▸ hsy)

/-- Inverse secant equation `invBFGSUpdate H s y *ᵥ y = s` when `s ⬝ᵥ y ≠ 0`. -/
theorem invBFGSUpdate_mulVec_secant {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) {s y : Fin d → ℝ}
    (hsy : s ⬝ᵥ y ≠ 0) :
    invBFGSUpdate H s y *ᵥ y = s := by
  rw [invBFGSUpdate_eq_bfgsInvUpdate]
  exact Optimization.bfgsInvUpdate_mulVec H (dotProduct_comm s y ▸ hsy)

/-- Multi-step inverse BFGS recursion starting from `H₀` over `k` pairs `(s i, y i)`. -/
noncomputable def invBFGSRec {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match k, s, y with
  | 0, _, _ => H₀
  | k + 1, s, y =>
      invBFGSUpdate (invBFGSRec H₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k))

@[simp, grind =]
theorem invBFGSRec_zero {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y : Fin 0 → Fin d → ℝ) :
    invBFGSRec H₀ s y = H₀ := rfl

@[simp, grind =]
theorem invBFGSRec_succ {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin (k + 1) → Fin d → ℝ) :
    invBFGSRec H₀ s y =
      invBFGSUpdate (invBFGSRec H₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k)) := rfl

/-- `invBFGSRec` preserves symmetry of `H₀` for all `k`. -/
theorem isSymm_invBFGSRec {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y : Fin k → Fin d → ℝ) :
    (invBFGSRec H₀ s y).IsSymm := by
  induction k with
  | zero => exact hH₀
  | succ k ih =>
    rw [invBFGSRec_succ]
    exact isSymm_invBFGSUpdate (ih (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)) _ _

/-- `invBFGSRec` preserves positive definiteness when `H₀.PosDef` and `0 < s i ⬝ᵥ y i` for
every `i`. -/
theorem posDef_invBFGSRec {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    {s y : Fin k → Fin d → ℝ} (hH₀ : H₀.PosDef) (hsy : ∀ i : Fin k, 0 < s i ⬝ᵥ y i) :
    (invBFGSRec H₀ s y).PosDef := by
  induction k with
  | zero => exact hH₀
  | succ k ih =>
    rw [invBFGSRec_succ]
    exact posDef_invBFGSUpdate (ih fun i ↦ hsy i.castSucc) (hsy (Fin.last k))

private lemma isSymm_add_symm_rankTwo {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (r v : Fin d → ℝ) (α β : ℝ) :
    (A + α • (Matrix.vecMulVec r v + Matrix.vecMulVec v r) - β • Matrix.vecMulVec v v).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      hA.apply, smul_eq_mul]
    ring

private lemma add_symm_rankTwo_mulVec_secant {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (p q v : Fin d → ℝ) (hvq : v ⬝ᵥ q ≠ 0) :
    (A + (1 / (v ⬝ᵥ q)) • (Matrix.vecMulVec (p - A *ᵥ q) v + Matrix.vecMulVec v (p - A *ᵥ q)) -
        (((p - A *ᵥ q) ⬝ᵥ q) / (v ⬝ᵥ q) ^ 2) • Matrix.vecMulVec v v) *ᵥ q = p := by
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul, op_smul_eq_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hvq]
  ring

/-- Single-step Powell–Symmetric–Broyden (PSB) direct-Hessian update. -/
noncomputable def psbUpdate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  B + (1 / (s ⬝ᵥ s)) • (Matrix.vecMulVec (y - B *ᵥ s) s + Matrix.vecMulVec s (y - B *ᵥ s)) -
    (((y - B *ᵥ s) ⬝ᵥ s) / (s ⬝ᵥ s) ^ 2) • Matrix.vecMulVec s s

/-- Definitional unfolding of `psbUpdate`. -/
theorem psbUpdate_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) :
    psbUpdate B s y =
      B + (1 / (s ⬝ᵥ s)) • (Matrix.vecMulVec (y - B *ᵥ s) s + Matrix.vecMulVec s (y - B *ᵥ s)) -
        (((y - B *ᵥ s) ⬝ᵥ s) / (s ⬝ᵥ s) ^ 2) • Matrix.vecMulVec s s := rfl

@[simp, grind =]
theorem psbUpdate_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s y : Fin d → ℝ) (i j : Fin d) :
    psbUpdate B s y i j =
      B i j + (1 / (s ⬝ᵥ s)) * ((y - B *ᵥ s) i * s j + s i * (y - B *ᵥ s) j) -
        (((y - B *ᵥ s) ⬝ᵥ s) / (s ⬝ᵥ s) ^ 2) * (s i * s j) := rfl

/-- `psbUpdate` preserves symmetry of `B`. -/
theorem isSymm_psbUpdate {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (s y : Fin d → ℝ) :
    (psbUpdate B s y).IsSymm :=
  isSymm_add_symm_rankTwo hB (y - B *ᵥ s) s _ _

/-- PSB secant equation `psbUpdate B s y *ᵥ s = y` when `s ⬝ᵥ s ≠ 0`. -/
theorem psbUpdate_mulVec_secant {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {s y : Fin d → ℝ}
    (hs : s ⬝ᵥ s ≠ 0) :
    psbUpdate B s y *ᵥ s = y :=
  add_symm_rankTwo_mulVec_secant B y s s hs

/-- PSB secant equation `psbUpdate B s y *ᵥ s = y` for any nonzero step `s ≠ 0`. -/
theorem psbUpdate_mulVec_secant_of_ne_zero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    {s y : Fin d → ℝ} (hs : s ≠ 0) :
    psbUpdate B s y *ᵥ s = y :=
  psbUpdate_mulVec_secant B (dotProduct_self_eq_zero.not.mpr hs)

/-- Multi-step PSB recursion starting from `B₀` over `k` pairs `(s i, y i)`. -/
noncomputable def psbRec {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match k, s, y with
  | 0, _, _ => B₀
  | k + 1, s, y =>
      psbUpdate (psbRec B₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k))

@[simp, grind =]
theorem psbRec_zero {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (s y : Fin 0 → Fin d → ℝ) :
    psbRec B₀ s y = B₀ := rfl

@[simp, grind =]
theorem psbRec_succ {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin (k + 1) → Fin d → ℝ) :
    psbRec B₀ s y =
      psbUpdate (psbRec B₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k)) := rfl

/-- `psbRec` preserves symmetry of `B₀` for all `k`. -/
theorem isSymm_psbRec {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm)
    (s y : Fin k → Fin d → ℝ) :
    (psbRec B₀ s y).IsSymm := by
  induction k with
  | zero => exact hB₀
  | succ k ih =>
    rw [psbRec_succ]
    exact isSymm_psbUpdate (ih (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)) _ _

/-- General Dennis–Moré rank-two inverse-Hessian update parametrized by vector `v`. -/
noncomputable def rankTwoHUpdate {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  H + (1 / (v ⬝ᵥ y)) • (Matrix.vecMulVec (s - H *ᵥ y) v + Matrix.vecMulVec v (s - H *ᵥ y)) -
    (((s - H *ᵥ y) ⬝ᵥ y) / (v ⬝ᵥ y) ^ 2) • Matrix.vecMulVec v v

/-- Definitional unfolding of `rankTwoHUpdate`. -/
theorem rankTwoHUpdate_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin d → ℝ) :
    rankTwoHUpdate H s y v =
      H + (1 / (v ⬝ᵥ y)) • (Matrix.vecMulVec (s - H *ᵥ y) v + Matrix.vecMulVec v (s - H *ᵥ y)) -
        (((s - H *ᵥ y) ⬝ᵥ y) / (v ⬝ᵥ y) ^ 2) • Matrix.vecMulVec v v := rfl

@[simp, grind =]
theorem rankTwoHUpdate_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin d → ℝ)
    (i j : Fin d) :
    rankTwoHUpdate H s y v i j =
      H i j + (1 / (v ⬝ᵥ y)) * ((s - H *ᵥ y) i * v j + v i * (s - H *ᵥ y) j) -
        (((s - H *ᵥ y) ⬝ᵥ y) / (v ⬝ᵥ y) ^ 2) * (v i * v j) := rfl

/-- `rankTwoHUpdate` preserves symmetry of `H`. -/
theorem isSymm_rankTwoHUpdate {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (s y v : Fin d → ℝ) :
    (rankTwoHUpdate H s y v).IsSymm :=
  isSymm_add_symm_rankTwo hH (s - H *ᵥ y) v _ _

/-- Inverse secant equation `rankTwoHUpdate H s y v *ᵥ y = s` when `v ⬝ᵥ y ≠ 0`. -/
theorem rankTwoHUpdate_mulVec_secant {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    {y v : Fin d → ℝ} (hvy : v ⬝ᵥ y ≠ 0) :
    rankTwoHUpdate H s y v *ᵥ y = s :=
  add_symm_rankTwo_mulVec_secant H s y v hvy

/-- Setting `v = s` in `rankTwoHUpdate` recovers `invBFGSUpdate` for symmetric `H`. -/
theorem rankTwoHUpdate_self_eq_invBFGSUpdate {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (s y : Fin d → ℝ) :
    rankTwoHUpdate H s y s = invBFGSUpdate H s y := by
  by_cases hsy : s ⬝ᵥ y = 0
  · ext i j
    simp [rankTwoHUpdate_apply, invBFGSUpdate_apply, hsy]
  · have hyH : y ᵥ* H = H *ᵥ y := by rw [← Matrix.mulVec_transpose, hH.eq]
    ext i j
    simp only [rankTwoHUpdate_apply, invBFGSUpdate_apply, hyH, Pi.sub_apply, sub_dotProduct,
      dotProduct_comm (H *ᵥ y) y]
    field_simp [hsy]
    ring

/-- Multi-step general rank-two inverse-Hessian recursion starting from `H₀`. -/
noncomputable def rankTwoHRec {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match k, s, y, v with
  | 0, _, _, _ => H₀
  | k + 1, s, y, v =>
      rankTwoHUpdate
        (rankTwoHRec H₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) (v ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k)) (v (Fin.last k))

@[simp, grind =]
theorem rankTwoHRec_zero {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin 0 → Fin d → ℝ) :
    rankTwoHRec H₀ s y v = H₀ := rfl

@[simp, grind =]
theorem rankTwoHRec_succ {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin (k + 1) → Fin d → ℝ) :
    rankTwoHRec H₀ s y v =
      rankTwoHUpdate
        (rankTwoHRec H₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) (v ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k)) (v (Fin.last k)) := rfl

/-- `rankTwoHRec` preserves symmetry of `H₀` for all `k`. -/
theorem isSymm_rankTwoHRec {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y v : Fin k → Fin d → ℝ) :
    (rankTwoHRec H₀ s y v).IsSymm := by
  induction k with
  | zero => exact hH₀
  | succ k ih =>
    rw [rankTwoHRec_succ]
    exact isSymm_rankTwoHUpdate
      (ih (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) (v ∘ Fin.castSucc)) _ _ _

/-- Choosing `v = s` in `rankTwoHRec` yields `invBFGSRec` when `H₀` is symmetric. -/
theorem rankTwoHRec_self_eq_invBFGSRec {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.IsSymm) (s y : Fin k → Fin d → ℝ) :
    rankTwoHRec H₀ s y s = invBFGSRec H₀ s y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rankTwoHRec_succ, invBFGSRec_succ, ih (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)]
    exact rankTwoHUpdate_self_eq_invBFGSUpdate
      (isSymm_invBFGSRec hH₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc)) _ _

/-- General Dennis–Moré rank-two direct-Hessian update parametrized by vector `c`. -/
noncomputable def rankTwoBUpdate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s y c : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  B + (1 / (c ⬝ᵥ s)) • (Matrix.vecMulVec (y - B *ᵥ s) c + Matrix.vecMulVec c (y - B *ᵥ s)) -
    (((y - B *ᵥ s) ⬝ᵥ s) / (c ⬝ᵥ s) ^ 2) • Matrix.vecMulVec c c

/-- Definitional unfolding of `rankTwoBUpdate`. -/
theorem rankTwoBUpdate_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s y c : Fin d → ℝ) :
    rankTwoBUpdate B s y c =
      B + (1 / (c ⬝ᵥ s)) • (Matrix.vecMulVec (y - B *ᵥ s) c + Matrix.vecMulVec c (y - B *ᵥ s)) -
        (((y - B *ᵥ s) ⬝ᵥ s) / (c ⬝ᵥ s) ^ 2) • Matrix.vecMulVec c c := rfl

@[simp, grind =]
theorem rankTwoBUpdate_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (s y c : Fin d → ℝ)
    (i j : Fin d) :
    rankTwoBUpdate B s y c i j =
      B i j + (1 / (c ⬝ᵥ s)) * ((y - B *ᵥ s) i * c j + c i * (y - B *ᵥ s) j) -
        (((y - B *ᵥ s) ⬝ᵥ s) / (c ⬝ᵥ s) ^ 2) * (c i * c j) := rfl

/-- Duality identity `rankTwoBUpdate B s y c = rankTwoHUpdate B y s c` under `s ↔ y`. -/
theorem rankTwoBUpdate_eq_rankTwoHUpdate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin d → ℝ) :
    rankTwoBUpdate B s y c = rankTwoHUpdate B y s c := rfl

/-- `rankTwoBUpdate` preserves symmetry of `B`. -/
theorem isSymm_rankTwoBUpdate {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (s y c : Fin d → ℝ) :
    (rankTwoBUpdate B s y c).IsSymm :=
  isSymm_rankTwoHUpdate hB y s c

/-- Direct secant equation `rankTwoBUpdate B s y c *ᵥ s = y` when `c ⬝ᵥ s ≠ 0`. -/
theorem rankTwoBUpdate_mulVec_secant {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) {s : Fin d → ℝ}
    (y : Fin d → ℝ) {c : Fin d → ℝ} (hcs : c ⬝ᵥ s ≠ 0) :
    rankTwoBUpdate B s y c *ᵥ s = y :=
  rankTwoHUpdate_mulVec_secant B y hcs

/-- Setting `c = s` in `rankTwoBUpdate` recovers `psbUpdate`. -/
theorem rankTwoBUpdate_self_eq_psbUpdate {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin d → ℝ) :
    rankTwoBUpdate B s y s = psbUpdate B s y := rfl

/-- Multi-step general rank-two direct-Hessian recursion starting from `B₀`. -/
noncomputable def rankTwoBRec {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match k, s, y, c with
  | 0, _, _, _ => B₀
  | k + 1, s, y, c =>
      rankTwoBUpdate
        (rankTwoBRec B₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) (c ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k)) (c (Fin.last k))

@[simp, grind =]
theorem rankTwoBRec_zero {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin 0 → Fin d → ℝ) :
    rankTwoBRec B₀ s y c = B₀ := rfl

@[simp, grind =]
theorem rankTwoBRec_succ {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin (k + 1) → Fin d → ℝ) :
    rankTwoBRec B₀ s y c =
      rankTwoBUpdate
        (rankTwoBRec B₀ (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) (c ∘ Fin.castSucc))
        (s (Fin.last k)) (y (Fin.last k)) (c (Fin.last k)) := rfl

/-- Multi-step duality `rankTwoBRec B₀ s y c = rankTwoHRec B₀ y s c` under `s ↔ y`. -/
theorem rankTwoBRec_eq_rankTwoHRec {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    rankTwoBRec B₀ s y c = rankTwoHRec B₀ y s c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rankTwoBRec_succ, rankTwoHRec_succ,
      ih (s ∘ Fin.castSucc) (y ∘ Fin.castSucc) (c ∘ Fin.castSucc),
      rankTwoBUpdate_eq_rankTwoHUpdate]

/-- `rankTwoBRec` preserves symmetry of `B₀` for all `k`. -/
theorem isSymm_rankTwoBRec {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm)
    (s y c : Fin k → Fin d → ℝ) :
    (rankTwoBRec B₀ s y c).IsSymm := by
  rw [rankTwoBRec_eq_rankTwoHRec]
  exact isSymm_rankTwoHRec hB₀ y s c

/-- Choosing `c = s` in `rankTwoBRec` yields `psbRec`. -/
theorem rankTwoBRec_self_eq_psbRec {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    rankTwoBRec B₀ s y s = psbRec B₀ s y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rankTwoBRec_succ, psbRec_succ, ih (s ∘ Fin.castSucc) (y ∘ Fin.castSucc),
      rankTwoBUpdate_self_eq_psbUpdate]

/-! ### Compact Representation Matrix Carriers -/

/-- Outer factor `U_k = [V_k, S_k - H₀ Y_k]` of the general inverse-Hessian compact formula. -/
def compactHOuter {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromCols (colMatrix v) (colMatrix s - H₀ * colMatrix y)

/-- Definitional unfolding of `compactHOuter`. -/
theorem compactHOuter_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    compactHOuter H₀ s y v = Matrix.fromCols (colMatrix v) (colMatrix s - H₀ * colMatrix y) := rfl

@[simp, grind =]
theorem compactHOuter_apply_inl {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    compactHOuter H₀ s y v p (Sum.inl j) = v j p := rfl

@[simp, grind =]
theorem compactHOuter_apply_inr {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    compactHOuter H₀ s y v p (Sum.inr j) = s j p - (H₀ *ᵥ y j) p := by
  simp [compactHOuter_def, mul_colMatrix]

/-- Bottom-right `k × k` block `R_k + R_kᵀ - (D_k + Y_kᵀ H₀ Y_k)` of `compactHMiddle`. -/
def compactHMidBlock22 {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y : Fin k → Fin d → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  gramUpper s y + (gramUpper s y)ᵀ - (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y)

/-- Definitional unfolding of `compactHMidBlock22`. -/
theorem compactHMidBlock22_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactHMidBlock22 H₀ s y =
      gramUpper s y + (gramUpper s y)ᵀ -
        (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y) := rfl

@[simp, grind =]
theorem compactHMidBlock22_apply {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) (i j : Fin k) :
    compactHMidBlock22 H₀ s y i j =
      (if i ≤ j then s i ⬝ᵥ y j else 0) + (if j ≤ i then s j ⬝ᵥ y i else 0) -
        ((if i = j then s i ⬝ᵥ y i else 0) + y i ⬝ᵥ (H₀ *ᵥ y j)) := by
  have hquad : ((colMatrix y)ᵀ * H₀ * colMatrix y) i j = y i ⬝ᵥ (H₀ *ᵥ y j) := by
    rw [Matrix.mul_assoc, mul_colMatrix, ← gramMatrix_def, gramMatrix_apply]
  simp [compactHMidBlock22_def, hquad]

/-- `compactHMidBlock22 H₀ s y` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_compactHMidBlock22 {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y : Fin k → Fin d → ℝ) :
    (compactHMidBlock22 H₀ s y).IsSymm := by
  rw [Matrix.IsSymm, compactHMidBlock22_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose,
    transpose_gramDiag, Matrix.transpose_mul, hH₀.eq, Matrix.mul_assoc]
  rw [add_comm (gramUpper s y)ᵀ (gramUpper s y)]

/-- Block-`2 × 2` middle matrix `M_k` of the general inverse-Hessian compact formula. -/
def compactHMiddle {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ) (s y v : Fin k → Fin d → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 0 (gramUpper v y) (gramUpper v y)ᵀ (compactHMidBlock22 H₀ s y)

/-- Definitional unfolding of `compactHMiddle`. -/
theorem compactHMiddle_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    compactHMiddle H₀ s y v =
      Matrix.fromBlocks 0 (gramUpper v y) (gramUpper v y)ᵀ (compactHMidBlock22 H₀ s y) := rfl

/-- `compactHMiddle H₀ s y v` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_compactHMiddle {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y v : Fin k → Fin d → ℝ) :
    (compactHMiddle H₀ s y v).IsSymm := by
  rw [Matrix.IsSymm, compactHMiddle_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_transpose, (isSymm_compactHMidBlock22 hH₀ s y).eq]

/-- Explicit block-inverse candidate `M_k⁻¹` expressed via `(gramUpper v y)⁻¹`. -/
noncomputable def compactHMiddleInv {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (-(gramUpper v y)⁻¹ᵀ * compactHMidBlock22 H₀ s y * (gramUpper v y)⁻¹)
    (gramUpper v y)⁻¹ᵀ
    (gramUpper v y)⁻¹
    0

/-- Definitional unfolding of `compactHMiddleInv`. -/
theorem compactHMiddleInv_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    compactHMiddleInv H₀ s y v =
      Matrix.fromBlocks
        (-(gramUpper v y)⁻¹ᵀ * compactHMidBlock22 H₀ s y * (gramUpper v y)⁻¹)
        (gramUpper v y)⁻¹ᵀ
        (gramUpper v y)⁻¹
        0 := rfl

/-- General rank-two inverse-Hessian compact matrix `H₀ + U_k M_k⁻¹ U_kᵀ`. -/
noncomputable def compactHMatrix {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  H₀ + compactHOuter H₀ s y v * (compactHMiddle H₀ s y v)⁻¹ * (compactHOuter H₀ s y v)ᵀ

/-- Definitional unfolding of `compactHMatrix`. -/
theorem compactHMatrix_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin k → Fin d → ℝ) :
    compactHMatrix H₀ s y v =
      H₀ + compactHOuter H₀ s y v * (compactHMiddle H₀ s y v)⁻¹ * (compactHOuter H₀ s y v)ᵀ := rfl

@[simp, grind =]
theorem compactHMatrix_zero {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y v : Fin 0 → Fin d → ℝ) :
    compactHMatrix H₀ s y v = H₀ := by
  ext p q
  simp [compactHMatrix_def, Matrix.mul_apply]

private lemma isSymm_add_outer_mul_middle_mul_transpose {d n : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm) (U : Matrix (Fin d) (Fin n ⊕ Fin n) ℝ) :
    (A + U * M * Uᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, hA.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]

/-- `compactHMatrix H₀ s y v` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_compactHMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y v : Fin k → Fin d → ℝ) :
    (compactHMatrix H₀ s y v).IsSymm := by
  have hMinv : (compactHMiddle H₀ s y v)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_compactHMiddle hH₀ s y v).eq]
  exact isSymm_add_outer_mul_middle_mul_transpose hH₀ hMinv (compactHOuter H₀ s y v)

/-- Byrd–Nocedal–Schnabel middle `2k × 2k` block matrix for inverse BFGS. -/
noncomputable def compactIBFGSMiddle {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    ((gramUpper s y)⁻¹ᵀ * (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y) * (gramUpper s y)⁻¹)
    (-(gramUpper s y)⁻¹ᵀ)
    (-(gramUpper s y)⁻¹)
    0

/-- Definitional unfolding of `compactIBFGSMiddle`. -/
theorem compactIBFGSMiddle_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactIBFGSMiddle H₀ s y =
      Matrix.fromBlocks
        ((gramUpper s y)⁻¹ᵀ * (gramDiag s y + (colMatrix y)ᵀ * H₀ * colMatrix y) *
          (gramUpper s y)⁻¹)
        (-(gramUpper s y)⁻¹ᵀ)
        (-(gramUpper s y)⁻¹)
        0 := rfl

/-- Byrd–Nocedal–Schnabel compact representation matrix for inverse BFGS. -/
noncomputable def compactIBFGSMatrix {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  H₀ + Matrix.fromCols (colMatrix s) (H₀ * colMatrix y) * compactIBFGSMiddle H₀ s y *
    Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀)

/-- Definitional unfolding of `compactIBFGSMatrix`. -/
theorem compactIBFGSMatrix_def {d k : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactIBFGSMatrix H₀ s y =
      H₀ + Matrix.fromCols (colMatrix s) (H₀ * colMatrix y) * compactIBFGSMiddle H₀ s y *
        Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀) := rfl

@[simp, grind =]
theorem compactIBFGSMatrix_zero {d : ℕ} (H₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin 0 → Fin d → ℝ) :
    compactIBFGSMatrix H₀ s y = H₀ := by
  ext p q
  simp [compactIBFGSMatrix_def, Matrix.mul_apply]

/-- `compactIBFGSMiddle H₀ s y` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_compactIBFGSMiddle {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y : Fin k → Fin d → ℝ) :
    (compactIBFGSMiddle H₀ s y).IsSymm := by
  rw [Matrix.IsSymm, compactIBFGSMiddle_def, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_neg,
    Matrix.transpose_zero, Matrix.transpose_transpose, transpose_gramDiag, hH₀.eq,
    Matrix.mul_assoc]

/-- `compactIBFGSMatrix H₀ s y` is symmetric whenever `H₀` is symmetric. -/
theorem isSymm_compactIBFGSMatrix {d k : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ} (hH₀ : H₀.IsSymm)
    (s y : Fin k → Fin d → ℝ) :
    (compactIBFGSMatrix H₀ s y).IsSymm := by
  have hU : (Matrix.fromCols (colMatrix s) (H₀ * colMatrix y))ᵀ =
      Matrix.fromRows (colMatrix s)ᵀ ((colMatrix y)ᵀ * H₀) := by
    rw [Matrix.transpose_fromCols, Matrix.transpose_mul, hH₀.eq]
  rw [compactIBFGSMatrix_def, ← hU]
  exact isSymm_add_outer_mul_middle_mul_transpose hH₀ (isSymm_compactIBFGSMiddle hH₀ s y) _

/-- Outer factor `[C_k, Y_k - B₀ S_k]` of the direct-Hessian compact representation. -/
def compactBOuter {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (s y c : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromCols (colMatrix c) (colMatrix y - B₀ * colMatrix s)

/-- Definitional unfolding of `compactBOuter`. -/
theorem compactBOuter_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBOuter B₀ s y c = Matrix.fromCols (colMatrix c) (colMatrix y - B₀ * colMatrix s) := rfl

/-- Duality identity `compactBOuter B₀ s y c = compactHOuter B₀ y s c` under `s ↔ y`. -/
theorem compactBOuter_eq_compactHOuter {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBOuter B₀ s y c = compactHOuter B₀ y s c := rfl

@[simp, grind =]
theorem compactBOuter_apply_inl {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    compactBOuter B₀ s y c p (Sum.inl j) = c j p := rfl

@[simp, grind =]
theorem compactBOuter_apply_inr {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) (p : Fin d) (j : Fin k) :
    compactBOuter B₀ s y c p (Sum.inr j) = y j p - (B₀ *ᵥ s j) p :=
  compactHOuter_apply_inr B₀ y s c p j

/-- Duality-consistent `(2, 2)` block `R_k^{YS} + (R_k^{YS})ᵀ - (D_k + S_kᵀ B₀ S_k)` for `B`. -/
def compactBMidBlock22 {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (s y : Fin k → Fin d → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  gramUpper y s + (gramUpper y s)ᵀ - (gramDiag s y + (colMatrix s)ᵀ * B₀ * colMatrix s)

/-- Definitional unfolding of `compactBMidBlock22`. -/
theorem compactBMidBlock22_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactBMidBlock22 B₀ s y =
      gramUpper y s + (gramUpper y s)ᵀ -
        (gramDiag s y + (colMatrix s)ᵀ * B₀ * colMatrix s) := rfl

/-- Duality identity `compactBMidBlock22 B₀ s y = compactHMidBlock22 B₀ y s`. -/
theorem compactBMidBlock22_eq_compactHMidBlock22 {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactBMidBlock22 B₀ s y = compactHMidBlock22 B₀ y s := by
  rw [compactBMidBlock22_def, compactHMidBlock22_def, gramDiag_swap]

/-- Strict-lower form `L_k + L_kᵀ + D_k - S_kᵀ B₀ S_k` of `compactBMidBlock22`. -/
theorem compactBMidBlock22_eq_strictLower {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactBMidBlock22 B₀ s y =
      gramStrictLower s y + (gramStrictLower s y)ᵀ + gramDiag s y -
        (colMatrix s)ᵀ * B₀ * colMatrix s := by
  have hswap := gramUpper_swap_add_transpose_sub_diag s y
  calc
    compactBMidBlock22 B₀ s y
        = (gramUpper y s + (gramUpper y s)ᵀ - gramDiag s y) -
            (colMatrix s)ᵀ * B₀ * colMatrix s := by rw [compactBMidBlock22_def]; abel
    _ = gramStrictLower s y + (gramStrictLower s y)ᵀ + gramDiag s y -
          (colMatrix s)ᵀ * B₀ * colMatrix s := by rw [hswap]

/-- `compactBMidBlock22 B₀ s y` is symmetric whenever `B₀` is symmetric. -/
theorem isSymm_compactBMidBlock22 {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm)
    (s y : Fin k → Fin d → ℝ) :
    (compactBMidBlock22 B₀ s y).IsSymm := by
  rw [compactBMidBlock22_eq_compactHMidBlock22]
  exact isSymm_compactHMidBlock22 hB₀ y s

/-- Duality-consistent middle `2k × 2k` block matrix for the direct-Hessian compact formula. -/
def compactBMiddle {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ) (s y c : Fin k → Fin d → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 0 (gramUpper c s) (gramUpper c s)ᵀ (compactBMidBlock22 B₀ s y)

/-- Definitional unfolding of `compactBMiddle`. -/
theorem compactBMiddle_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMiddle B₀ s y c =
      Matrix.fromBlocks 0 (gramUpper c s) (gramUpper c s)ᵀ (compactBMidBlock22 B₀ s y) := rfl

/-- Duality identity `compactBMiddle B₀ s y c = compactHMiddle B₀ y s c`. -/
theorem compactBMiddle_eq_compactHMiddle {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMiddle B₀ s y c = compactHMiddle B₀ y s c := by
  rw [compactBMiddle_def, compactHMiddle_def, compactBMidBlock22_eq_compactHMidBlock22]

/-- `compactBMiddle B₀ s y c` is symmetric whenever `B₀` is symmetric. -/
theorem isSymm_compactBMiddle {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm)
    (s y c : Fin k → Fin d → ℝ) :
    (compactBMiddle B₀ s y c).IsSymm := by
  rw [compactBMiddle_eq_compactHMiddle]
  exact isSymm_compactHMiddle hB₀ y s c

/-- Explicit block-inverse candidate for `compactBMiddle` via `(gramUpper c s)⁻¹`. -/
noncomputable def compactBMiddleInv {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks
    (-(gramUpper c s)⁻¹ᵀ * compactBMidBlock22 B₀ s y * (gramUpper c s)⁻¹)
    (gramUpper c s)⁻¹ᵀ
    (gramUpper c s)⁻¹
    0

/-- Definitional unfolding of `compactBMiddleInv`. -/
theorem compactBMiddleInv_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMiddleInv B₀ s y c =
      Matrix.fromBlocks
        (-(gramUpper c s)⁻¹ᵀ * compactBMidBlock22 B₀ s y * (gramUpper c s)⁻¹)
        (gramUpper c s)⁻¹ᵀ
        (gramUpper c s)⁻¹
        0 := rfl

/-- Duality identity `compactBMiddleInv B₀ s y c = compactHMiddleInv B₀ y s c`. -/
theorem compactBMiddleInv_eq_compactHMiddleInv {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMiddleInv B₀ s y c = compactHMiddleInv B₀ y s c := by
  rw [compactBMiddleInv_def, compactHMiddleInv_def, compactBMidBlock22_eq_compactHMidBlock22]

/-- Duality-consistent general rank-two direct-Hessian compact matrix. -/
noncomputable def compactBMatrix {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B₀ + compactBOuter B₀ s y c * (compactBMiddle B₀ s y c)⁻¹ * (compactBOuter B₀ s y c)ᵀ

/-- Definitional unfolding of `compactBMatrix`. -/
theorem compactBMatrix_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMatrix B₀ s y c =
      B₀ + compactBOuter B₀ s y c * (compactBMiddle B₀ s y c)⁻¹ * (compactBOuter B₀ s y c)ᵀ := rfl

/-- Duality identity `compactBMatrix B₀ s y c = compactHMatrix B₀ y s c` under `s ↔ y`. -/
theorem compactBMatrix_eq_compactHMatrix {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMatrix B₀ s y c = compactHMatrix B₀ y s c := by
  rw [compactBMatrix_def, compactHMatrix_def, compactBOuter_eq_compactHOuter,
    compactBMiddle_eq_compactHMiddle]

@[simp, grind =]
theorem compactBMatrix_zero {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin 0 → Fin d → ℝ) :
    compactBMatrix B₀ s y c = B₀ := by
  rw [compactBMatrix_eq_compactHMatrix, compactHMatrix_zero]

/-- `compactBMatrix B₀ s y c` is symmetric whenever `B₀` is symmetric. -/
theorem isSymm_compactBMatrix {d k : ℕ} {B₀ : Matrix (Fin d) (Fin d) ℝ} (hB₀ : B₀.IsSymm)
    (s y c : Fin k → Fin d → ℝ) :
    (compactBMatrix B₀ s y c).IsSymm := by
  rw [compactBMatrix_eq_compactHMatrix]
  exact isSymm_compactHMatrix hB₀ y s c

/-- Literal printed `(2, 2)` block `R_k + R_kᵀ - (D_k + S_kᵀ B₀ S_k)` using
`R_k = gramUpper s y`. -/
def compactBMidBlock22Literal {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  gramUpper s y + (gramUpper s y)ᵀ - (gramDiag s y + (colMatrix s)ᵀ * B₀ * colMatrix s)

/-- Definitional unfolding of `compactBMidBlock22Literal`. -/
theorem compactBMidBlock22Literal_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) :
    compactBMidBlock22Literal B₀ s y =
      gramUpper s y + (gramUpper s y)ᵀ -
        (gramDiag s y + (colMatrix s)ᵀ * B₀ * colMatrix s) := rfl

@[simp, grind =]
theorem compactBMidBlock22Literal_apply {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y : Fin k → Fin d → ℝ) (i j : Fin k) :
    compactBMidBlock22Literal B₀ s y i j =
      (if i ≤ j then s i ⬝ᵥ y j else 0) + (if j ≤ i then s j ⬝ᵥ y i else 0) -
        ((if i = j then s i ⬝ᵥ y i else 0) + s i ⬝ᵥ (B₀ *ᵥ s j)) := by
  have hquad : ((colMatrix s)ᵀ * B₀ * colMatrix s) i j = s i ⬝ᵥ (B₀ *ᵥ s j) := by
    rw [Matrix.mul_assoc, mul_colMatrix, ← gramMatrix_def, gramMatrix_apply]
  simp [compactBMidBlock22Literal_def, hquad]

/-- Literal printed middle `2k × 2k` block matrix for the direct-Hessian compact formula. -/
def compactBMiddleLiteral {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 0 (gramUpper c s) (gramUpper c s)ᵀ (compactBMidBlock22Literal B₀ s y)

/-- Definitional unfolding of `compactBMiddleLiteral`. -/
theorem compactBMiddleLiteral_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMiddleLiteral B₀ s y c =
      Matrix.fromBlocks 0 (gramUpper c s) (gramUpper c s)ᵀ
        (compactBMidBlock22Literal B₀ s y) := rfl

/-- Literal printed direct-Hessian compact matrix using `compactBMiddleLiteral`. -/
noncomputable def compactBMatrixLiteral {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B₀ + compactBOuter B₀ s y c * (compactBMiddleLiteral B₀ s y c)⁻¹ * (compactBOuter B₀ s y c)ᵀ

/-- Definitional unfolding of `compactBMatrixLiteral`. -/
theorem compactBMatrixLiteral_def {d k : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin k → Fin d → ℝ) :
    compactBMatrixLiteral B₀ s y c =
      B₀ + compactBOuter B₀ s y c * (compactBMiddleLiteral B₀ s y c)⁻¹ *
        (compactBOuter B₀ s y c)ᵀ := rfl

@[simp, grind =]
theorem compactBMatrixLiteral_zero {d : ℕ} (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (s y c : Fin 0 → Fin d → ℝ) :
    compactBMatrixLiteral B₀ s y c = B₀ := by
  ext p q
  simp [compactBMatrixLiteral_def, Matrix.mul_apply]

end Papers.arxiv_2403_12206

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.TubalTensor.Basic
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

/-!
# Core Definitions for Data-Driven Analysis of T-Product-Based Dynamical Systems

This module establishes the foundational definitions and `@[simp]`/`_def`/`_iff` APIs for
third-order T-product-based dynamical systems (TPDSs) on the canonical `TubalTensor.Tensor3`
and `Matrix.blockCirculant` carriers:

1. **Block circulant and unfolding operators**: `bcirc`, `unfold`, `fold`, `foldBcirc`, and
   `concatMode2`.
2. **T-inverses and T-eigenvalue decomposition**: `IsLeftTInverse`, `IsRightTInverse`,
   `IsTInverse`, and `TEigenDecomp`.
3. **Fourier-domain slices and singular tuples**: `fourierComplexSlice`, `fourierSlice`,
   `fourierComplexSingularValue`, and `fourierSingularValue`.
4. **TPDS trajectories and system-theoretic properties**: `IsAutonomousTPDSTrajectory`,
   `IsControlledTPDSTrajectory`, `IsStableTPDS`, `IsMarginalStableTPDS`, `IsControllableTPDS`,
   and `IsStabilizableTPDS`.
5. **Data consistency and data informativity**: `IsDataConsistentAutonomous`,
   `IsDataConsistentControlled`, `IsInformativeForSystemIdentification`,
   `IsInformativeForStability`, `IsInformativeForControllability`, and
   `IsInformativeForStabilizability`.

## Main declarations

- `Papers.arxiv_2410_20541.bcirc`, `Papers.arxiv_2410_20541.unfold`,
  `Papers.arxiv_2410_20541.fold`, `Papers.arxiv_2410_20541.foldBcirc`,
  `Papers.arxiv_2410_20541.concatMode2`.
- `Papers.arxiv_2410_20541.IsLeftTInverse`, `Papers.arxiv_2410_20541.IsRightTInverse`,
  `Papers.arxiv_2410_20541.IsTInverse`, `Papers.arxiv_2410_20541.TEigenDecomp`.
- `Papers.arxiv_2410_20541.fourierComplexSlice`, `Papers.arxiv_2410_20541.fourierSlice`,
  `Papers.arxiv_2410_20541.fourierComplexSingularValue`,
  `Papers.arxiv_2410_20541.fourierSingularValue`.
- `Papers.arxiv_2410_20541.IsAutonomousTPDSTrajectory`,
  `Papers.arxiv_2410_20541.IsControlledTPDSTrajectory`,
  `Papers.arxiv_2410_20541.IsStableTPDS`, `Papers.arxiv_2410_20541.IsMarginalStableTPDS`,
  `Papers.arxiv_2410_20541.IsControllableTPDS`,
  `Papers.arxiv_2410_20541.IsStabilizableTPDS`.
- `Papers.arxiv_2410_20541.IsDataConsistentAutonomous`,
  `Papers.arxiv_2410_20541.IsDataConsistentControlled`,
  `Papers.arxiv_2410_20541.IsInformativeForSystemIdentification`,
  `Papers.arxiv_2410_20541.IsInformativeForStability`,
  `Papers.arxiv_2410_20541.IsInformativeForControllability`,
  `Papers.arxiv_2410_20541.IsInformativeForStabilizability`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- `\label{sec:prelim}` (lines 96–183): T-product, `bcirc`, `unfold`, `fold`, T-inverse,
  T-eigenvalue decomposition, Fourier slices, and T-SVD singular tuples.
- `\label{sec:data-driven}` (lines 185–391): TPDS equations, mode-2 trajectory concatenation,
  and data informativity for system identification, stability, controllability, and
  stabilizability.

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes` for source notes.
-/

@[expose] public section

namespace Papers.arxiv_2410_20541

open TubalTensor

/-! ### 1. Block Circulant, Unfold, Fold, and Mode-2 Concatenation -/

section TensorMatricization

variable {R : Type*} {n m h l r : ℕ}

/-- Block circulant matricization `\texttt{bcirc}(T) : Matrix (Fin r × Fin n) (Fin r × Fin m) R`
of a third-order tensor `T : Tensor3 R n m r`, constructed from its frontal slices. -/
def bcirc (T : Tensor3 R n m r) : Matrix (Fin r × Fin n) (Fin r × Fin m) R :=
  Matrix.blockCirculant (frontalSlice T)

theorem bcirc_def (T : Tensor3 R n m r) :
    bcirc T = Matrix.blockCirculant (frontalSlice T) := rfl

@[simp, grind =]
theorem bcirc_apply (T : Tensor3 R n m r) (t u : Fin r) (i : Fin n) (j : Fin m) :
    bcirc T (t, i) (u, j) = T i j (t - u) := rfl

/-- Frontal-slice unfolding `\texttt{unfold}(S) : Matrix (Fin r × Fin m) (Fin h) R` stacking the
frontal slices of `S : Tensor3 R m h r` vertically. -/
def unfold (S : Tensor3 R m h r) : Matrix (Fin r × Fin m) (Fin h) R :=
  Matrix.of fun p j ↦ S p.2 j p.1

theorem unfold_def (S : Tensor3 R m h r) :
    unfold S = Matrix.of fun p j ↦ S p.2 j p.1 := rfl

@[simp, grind =]
theorem unfold_apply (S : Tensor3 R m h r) (t : Fin r) (i : Fin m) (j : Fin h) :
    unfold S (t, i) j = S i j t := rfl

/-- Inverse folding `\texttt{fold}(M) : Tensor3 R m h r` of a stacked frontal-slice matrix
`M : Matrix (Fin r × Fin m) (Fin h) R`. -/
def fold (M : Matrix (Fin r × Fin m) (Fin h) R) : Tensor3 R m h r :=
  fun i j t ↦ M (t, i) j

theorem fold_def (M : Matrix (Fin r × Fin m) (Fin h) R) :
    fold M = fun i j t ↦ M (t, i) j := rfl

@[simp, grind =]
theorem fold_apply (M : Matrix (Fin r × Fin m) (Fin h) R) (i : Fin m) (j : Fin h) (t : Fin r) :
    fold M i j t = M (t, i) j := rfl

@[simp, grind =]
theorem fold_unfold (S : Tensor3 R m h r) : fold (unfold S) = S := rfl

@[simp, grind =]
theorem unfold_fold (M : Matrix (Fin r × Fin m) (Fin h) R) : unfold (fold M) = M := by
  ext ⟨t, i⟩ j; rfl

/-- Inverse block-circulant extraction `\texttt{un-bcirc}(M)` taking the `0`-th block column of
`M : Matrix (Fin r × Fin n) (Fin r × Fin m) R` (for `[NeZero r]`). -/
def foldBcirc [NeZero r] (M : Matrix (Fin r × Fin n) (Fin r × Fin m) R) : Tensor3 R n m r :=
  fun i j t ↦ M (t, i) (0, j)

theorem foldBcirc_def [NeZero r] (M : Matrix (Fin r × Fin n) (Fin r × Fin m) R) :
    foldBcirc M = fun i j t ↦ M (t, i) (0, j) := rfl

@[simp, grind =]
theorem foldBcirc_apply [NeZero r] (M : Matrix (Fin r × Fin n) (Fin r × Fin m) R)
    (i : Fin n) (j : Fin m) (t : Fin r) :
    foldBcirc M i j t = M (t, i) (0, j) := rfl

@[simp, grind =]
theorem foldBcirc_bcirc [NeZero r] (T : Tensor3 R n m r) : foldBcirc (bcirc T) = T := by
  ext i j t; simp

/-- Horizontal mode-2 concatenation `[X(0) X(1) ⋯ X(l-1)] : Tensor3 R n (l * h) r` of a sequence
of `l` tensor snapshots `X : ℕ → Tensor3 R n h r` starting at offset `offset`. -/
def concatMode2 (X : ℕ → Tensor3 R n h r) (offset l : ℕ) : Tensor3 R n (l * h) r :=
  fun (i : Fin n) (col : Fin (l * h)) (k : Fin r) ↦
    if hh : h = 0 then
      False.elim (by subst hh; exact Fin.elim0 col)
    else
      X (offset + col.val / h) i ⟨col.val % h, Nat.mod_lt _ (Nat.pos_of_ne_zero hh)⟩ k

theorem concatMode2_def (X : ℕ → Tensor3 R n h r) (offset l : ℕ) :
    concatMode2 X offset l = fun (i : Fin n) (col : Fin (l * h)) (k : Fin r) ↦
      if hh : h = 0 then
        False.elim (by subst hh; exact Fin.elim0 col)
      else
        X (offset + col.val / h) i ⟨col.val % h, Nat.mod_lt _ (Nat.pos_of_ne_zero hh)⟩ k :=
  rfl

@[simp, grind =]
theorem concatMode2_apply_of_pos (X : ℕ → Tensor3 R n h r) (offset l : ℕ) (hh : 0 < h)
    (i : Fin n) (col : Fin (l * h)) (k : Fin r) :
    concatMode2 X offset l i col k =
      X (offset + col.val / h) i ⟨col.val % h, Nat.mod_lt _ hh⟩ k := by
  simp [concatMode2, hh.ne']

end TensorMatricization

/-! ### 2. T-Inverses and T-Eigenvalue Decomposition -/

section TInverseAndEigen

variable {R : Type*} [Semiring R] {n m r : ℕ} [NeZero r]

/-- `T_left : Tensor3 R m n r` is a left T-inverse of `T : Tensor3 R n m r` if
`T_left ⋆ T = I_m`. -/
def IsLeftTInverse (T : Tensor3 R n m r) (T_left : Tensor3 R m n r) : Prop :=
  tProd T_left T = tEye R m

theorem isLeftTInverse_def (T : Tensor3 R n m r) (T_left : Tensor3 R m n r) :
    IsLeftTInverse T T_left = (tProd T_left T = tEye R m) := rfl

@[simp, grind =]
theorem isLeftTInverse_iff {T : Tensor3 R n m r} {T_left : Tensor3 R m n r} :
    IsLeftTInverse T T_left ↔ tProd T_left T = tEye R m := Iff.rfl

/-- `T_right : Tensor3 R m n r` is a right T-inverse of `T : Tensor3 R n m r` if
`T ⋆ T_right = I_n`. -/
def IsRightTInverse (T : Tensor3 R n m r) (T_right : Tensor3 R m n r) : Prop :=
  tProd T T_right = tEye R n

theorem isRightTInverse_def (T : Tensor3 R n m r) (T_right : Tensor3 R m n r) :
    IsRightTInverse T T_right = (tProd T T_right = tEye R n) := rfl

@[simp, grind =]
theorem isRightTInverse_iff {T : Tensor3 R n m r} {T_right : Tensor3 R m n r} :
    IsRightTInverse T T_right ↔ tProd T T_right = tEye R n := Iff.rfl

/-- `T_inv : Tensor3 R n n r` is a two-sided T-inverse of `T : Tensor3 R n n r` if
`T ⋆ T_inv = I_n` and `T_inv ⋆ T = I_n`. -/
def IsTInverse (T T_inv : Tensor3 R n n r) : Prop :=
  tProd T T_inv = tEye R n ∧ tProd T_inv T = tEye R n

theorem isTInverse_def (T T_inv : Tensor3 R n n r) :
    IsTInverse T T_inv = (tProd T T_inv = tEye R n ∧ tProd T_inv T = tEye R n) := rfl

@[simp, grind =]
theorem isTInverse_iff {T T_inv : Tensor3 R n n r} :
    IsTInverse T T_inv ↔ tProd T T_inv = tEye R n ∧ tProd T_inv T = tEye R n := Iff.rfl

end TInverseAndEigen

/-- T-eigenvalue decomposition `T = U ⋆ D ⋆ U⁻¹` of a third-order tensor `T : Tensor3 ℝ n n r`,
where `U` is T-invertible with inverse `uInv` and `D` is T-diagonal (`IsFDiagonal D`) whose
diagonal tube fibers `tubeFiber D j j` are the eigentuples of `T`. -/
structure TEigenDecomp (n r : ℕ) [NeZero r] (T : Tensor3 ℝ n n r) where
  /-- T-invertible eigenvector tensor `U : Tensor3 ℝ n n r`. -/
  U : Tensor3 ℝ n n r
  /-- Two-sided T-inverse `U⁻¹ : Tensor3 ℝ n n r`. -/
  uInv : Tensor3 ℝ n n r
  /-- T-diagonal tensor `D : Tensor3 ℝ n n r` encoding the eigentuples along its diagonal. -/
  D : Tensor3 ℝ n n r
  isTInverse_U : IsTInverse U uInv
  fdiag_D : IsFDiagonal D
  eq_tProd : T = tProd U (tProd D uInv)

/-! ### 3. Fourier-Domain Slices and Singular Tuples -/

section FourierDomain

variable {n m r : ℕ}

/-- The `k`-th frontal slice `(mode3DFT T)(:, :, k)` in the Fourier domain for a complex
third-order tensor `T : Tensor3 ℂ n m r`. -/
noncomputable def fourierComplexSlice (T : Tensor3 ℂ n m r) (k : Fin r) :
    Matrix (Fin n) (Fin m) ℂ :=
  frontalSlice (mode3DFT T) k

theorem fourierComplexSlice_def (T : Tensor3 ℂ n m r) (k : Fin r) :
    fourierComplexSlice T k = frontalSlice (mode3DFT T) k := rfl

/-- The `k`-th frontal slice `(mode3DFT (ofRealTensor T))(:, :, k)` in the Fourier domain for a
real third-order tensor `T : Tensor3 ℝ n m r`. -/
noncomputable def fourierSlice (T : Tensor3 ℝ n m r) (k : Fin r) :
    Matrix (Fin n) (Fin m) ℂ :=
  fourierComplexSlice (ofRealTensor T) k

theorem fourierSlice_def (T : Tensor3 ℝ n m r) (k : Fin r) :
    fourierSlice T k = fourierComplexSlice (ofRealTensor T) k := rfl

/-- The `(j, k)` Fourier-domain singular value `σ_j((mode3DFT T)(:, :, k))` for a complex
third-order tensor `T : Tensor3 ℂ n m r`. -/
noncomputable def fourierComplexSingularValue (T : Tensor3 ℂ n m r) (j : ℕ) (k : Fin r) : ℝ :=
  (Matrix.toEuclideanLin (fourierComplexSlice T k)).singularValues j

theorem fourierComplexSingularValue_def (T : Tensor3 ℂ n m r) (j : ℕ) (k : Fin r) :
    fourierComplexSingularValue T j k =
      (Matrix.toEuclideanLin (fourierComplexSlice T k)).singularValues j := rfl

/-- The `(j, k)` Fourier-domain singular value `σ_j((mode3DFT (ofRealTensor T))(:, :, k))` for a
real third-order tensor `T : Tensor3 ℝ n m r`. -/
noncomputable def fourierSingularValue (T : Tensor3 ℝ n m r) (j : ℕ) (k : Fin r) : ℝ :=
  fourierComplexSingularValue (ofRealTensor T) j k

theorem fourierSingularValue_def (T : Tensor3 ℝ n m r) (j : ℕ) (k : Fin r) :
    fourierSingularValue T j k = fourierComplexSingularValue (ofRealTensor T) j k := rfl

end FourierDomain

/-! ### 4. TPDS Trajectories, Stability, Controllability, and Stabilizability -/

section TPDSTrajectories

variable {n m h r : ℕ} [NeZero r]

/-- A trajectory `X : ℕ → Tensor3 ℝ n h r` solves the autonomous TPDS `X(t+1) = A ⋆ X(t)`. -/
def IsAutonomousTPDSTrajectory (A : Tensor3 ℝ n n r) (X : ℕ → Tensor3 ℝ n h r) : Prop :=
  ∀ t : ℕ, X (t + 1) = tProd A (X t)

theorem isAutonomousTPDSTrajectory_def (A : Tensor3 ℝ n n r) (X : ℕ → Tensor3 ℝ n h r) :
    IsAutonomousTPDSTrajectory A X = ∀ t : ℕ, X (t + 1) = tProd A (X t) := rfl

@[simp, grind =]
theorem isAutonomousTPDSTrajectory_iff {A : Tensor3 ℝ n n r} {X : ℕ → Tensor3 ℝ n h r} :
    IsAutonomousTPDSTrajectory A X ↔ ∀ t : ℕ, X (t + 1) = tProd A (X t) := Iff.rfl

/-- A state-input trajectory `(X, U)` solves the controlled TPDS
`X(t+1) = A ⋆ X(t) + B ⋆ U(t)`. -/
def IsControlledTPDSTrajectory (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r)
    (X : ℕ → Tensor3 ℝ n h r) (U : ℕ → Tensor3 ℝ m h r) : Prop :=
  ∀ t : ℕ, X (t + 1) = tProd A (X t) + tProd B (U t)

theorem isControlledTPDSTrajectory_def (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r)
    (X : ℕ → Tensor3 ℝ n h r) (U : ℕ → Tensor3 ℝ m h r) :
    IsControlledTPDSTrajectory A B X U = ∀ t : ℕ, X (t + 1) = tProd A (X t) + tProd B (U t) :=
  rfl

@[simp, grind =]
theorem isControlledTPDSTrajectory_iff {A : Tensor3 ℝ n n r} {B : Tensor3 ℝ n m r}
    {X : ℕ → Tensor3 ℝ n h r} {U : ℕ → Tensor3 ℝ m h r} :
    IsControlledTPDSTrajectory A B X U ↔ ∀ t : ℕ, X (t + 1) = tProd A (X t) + tProd B (U t) :=
  Iff.rfl

end TPDSTrajectories

section TPDSSystemProperties

variable {n m r : ℕ}

/-- A third-order state transition tensor `A : Tensor3 ℝ n n r` is asymptotically (Schur) stable if
`bcirc A` is Schur stable (`Matrix.IsSchurStable (bcirc A)`). -/
def IsStableTPDS (A : Tensor3 ℝ n n r) : Prop :=
  (bcirc A).IsSchurStable

theorem isStableTPDS_def (A : Tensor3 ℝ n n r) :
    IsStableTPDS A = (bcirc A).IsSchurStable := rfl

@[simp, grind =]
theorem isStableTPDS_iff {A : Tensor3 ℝ n n r} :
    IsStableTPDS A ↔ (bcirc A).IsSchurStable := Iff.rfl

/-- Marginal stability of `A : Tensor3 ℝ n n r`: every complex eigenvalue of `bcirc A` has
modulus at most `1`. -/
def IsMarginalStableTPDS (A : Tensor3 ℝ n n r) : Prop :=
  ∀ μ ∈ spectrum ℂ ((bcirc A).map Complex.ofRealHom), ‖μ‖ ≤ 1

theorem isMarginalStableTPDS_def (A : Tensor3 ℝ n n r) :
    IsMarginalStableTPDS A =
      ∀ μ ∈ spectrum ℂ ((bcirc A).map Complex.ofRealHom), ‖μ‖ ≤ 1 := rfl

/-- A controlled TPDS pair `(A, B)` is controllable if `(bcirc A, bcirc B)` is Kalman
controllable (`Matrix.IsControllable (bcirc A) (bcirc B)`). -/
def IsControllableTPDS (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) : Prop :=
  Matrix.IsControllable (bcirc A) (bcirc B)

theorem isControllableTPDS_def (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) :
    IsControllableTPDS A B = Matrix.IsControllable (bcirc A) (bcirc B) := rfl

@[simp, grind =]
theorem isControllableTPDS_iff {A : Tensor3 ℝ n n r} {B : Tensor3 ℝ n m r} :
    IsControllableTPDS A B ↔ Matrix.IsControllable (bcirc A) (bcirc B) := Iff.rfl

/-- A controlled TPDS pair `(A, B)` is stabilizable if there exists a state-feedback gain tensor
`K : Tensor3 ℝ m n r` such that `A + B ⋆ K` is Schur stable (`IsStableTPDS (A + tProd B K)`). -/
def IsStabilizableTPDS [NeZero r] (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) : Prop :=
  ∃ K : Tensor3 ℝ m n r, IsStableTPDS (A + tProd B K)

theorem isStabilizableTPDS_def [NeZero r] (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) :
    IsStabilizableTPDS A B = ∃ K : Tensor3 ℝ m n r, IsStableTPDS (A + tProd B K) := rfl

@[simp, grind =]
theorem isStabilizableTPDS_iff [NeZero r] {A : Tensor3 ℝ n n r} {B : Tensor3 ℝ n m r} :
    IsStabilizableTPDS A B ↔ ∃ K : Tensor3 ℝ m n r, IsStableTPDS (A + tProd B K) := Iff.rfl

end TPDSSystemProperties

/-! ### 5. Data Consistency and Data Informativity -/

section DataInformativity

variable {n m lh r : ℕ} [NeZero r]

/-- Autonomous state data `(X₀, X₁)` are consistent with at least one TPDS `X₁ = A ⋆ X₀`. -/
def IsDataConsistentAutonomous (X₀ X₁ : Tensor3 ℝ n lh r) : Prop :=
  ∃ A : Tensor3 ℝ n n r, tProd A X₀ = X₁

theorem isDataConsistentAutonomous_def (X₀ X₁ : Tensor3 ℝ n lh r) :
    IsDataConsistentAutonomous X₀ X₁ = ∃ A : Tensor3 ℝ n n r, tProd A X₀ = X₁ := rfl

@[simp, grind =]
theorem isDataConsistentAutonomous_iff {X₀ X₁ : Tensor3 ℝ n lh r} :
    IsDataConsistentAutonomous X₀ X₁ ↔ ∃ A : Tensor3 ℝ n n r, tProd A X₀ = X₁ := Iff.rfl

/-- Input-state data `(U₀, X₀, X₁)` are consistent with at least one controlled TPDS
`X₁ = A ⋆ X₀ + B ⋆ U₀`. -/
def IsDataConsistentControlled (U₀ : Tensor3 ℝ m lh r) (X₀ X₁ : Tensor3 ℝ n lh r) : Prop :=
  ∃ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r), tProd A X₀ + tProd B U₀ = X₁

theorem isDataConsistentControlled_def (U₀ : Tensor3 ℝ m lh r) (X₀ X₁ : Tensor3 ℝ n lh r) :
    IsDataConsistentControlled U₀ X₀ X₁ =
      ∃ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r), tProd A X₀ + tProd B U₀ = X₁ := rfl

@[simp, grind =]
theorem isDataConsistentControlled_iff {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r} :
    IsDataConsistentControlled U₀ X₀ X₁ ↔
      ∃ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r), tProd A X₀ + tProd B U₀ = X₁ := Iff.rfl

/-- Data `(X₀, X₁)` are informative for system identification if there exists a unique state
transition tensor `A : Tensor3 ℝ n n r` satisfying `A ⋆ X₀ = X₁`. -/
def IsInformativeForSystemIdentification (X₀ X₁ : Tensor3 ℝ n lh r) : Prop :=
  ∃! A : Tensor3 ℝ n n r, tProd A X₀ = X₁

theorem isInformativeForSystemIdentification_def (X₀ X₁ : Tensor3 ℝ n lh r) :
    IsInformativeForSystemIdentification X₀ X₁ = ∃! A : Tensor3 ℝ n n r, tProd A X₀ = X₁ := rfl

@[simp, grind =]
theorem isInformativeForSystemIdentification_iff {X₀ X₁ : Tensor3 ℝ n lh r} :
    IsInformativeForSystemIdentification X₀ X₁ ↔ ∃! A : Tensor3 ℝ n n r, tProd A X₀ = X₁ := Iff.rfl

/-- Data `(X₀, X₁)` are informative for stability if every state transition tensor `A` consistent
with `A ⋆ X₀ = X₁` is Schur stable (`IsStableTPDS A`). -/
def IsInformativeForStability (X₀ X₁ : Tensor3 ℝ n lh r) : Prop :=
  ∀ A : Tensor3 ℝ n n r, tProd A X₀ = X₁ → IsStableTPDS A

theorem isInformativeForStability_def (X₀ X₁ : Tensor3 ℝ n lh r) :
    IsInformativeForStability X₀ X₁ = ∀ A : Tensor3 ℝ n n r, tProd A X₀ = X₁ → IsStableTPDS A :=
  rfl

@[simp, grind =]
theorem isInformativeForStability_iff {X₀ X₁ : Tensor3 ℝ n lh r} :
    IsInformativeForStability X₀ X₁ ↔ ∀ A : Tensor3 ℝ n n r, tProd A X₀ = X₁ → IsStableTPDS A :=
  Iff.rfl

/-- Data `(U₀, X₀, X₁)` are informative for controllability if every pair `(A, B)` consistent
with `A ⋆ X₀ + B ⋆ U₀ = X₁` is controllable (`IsControllableTPDS A B`). -/
def IsInformativeForControllability (U₀ : Tensor3 ℝ m lh r) (X₀ X₁ : Tensor3 ℝ n lh r) : Prop :=
  ∀ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r),
    tProd A X₀ + tProd B U₀ = X₁ → IsControllableTPDS A B

theorem isInformativeForControllability_def (U₀ : Tensor3 ℝ m lh r) (X₀ X₁ : Tensor3 ℝ n lh r) :
    IsInformativeForControllability U₀ X₀ X₁ =
      ∀ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r),
        tProd A X₀ + tProd B U₀ = X₁ → IsControllableTPDS A B := rfl

@[simp, grind =]
theorem isInformativeForControllability_iff {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r} :
    IsInformativeForControllability U₀ X₀ X₁ ↔
      ∀ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r),
        tProd A X₀ + tProd B U₀ = X₁ → IsControllableTPDS A B := Iff.rfl

/-- Data `(U₀, X₀, X₁)` are informative for stabilizability if every pair `(A, B)` consistent
with `A ⋆ X₀ + B ⋆ U₀ = X₁` is stabilizable (`IsStabilizableTPDS A B`). -/
def IsInformativeForStabilizability (U₀ : Tensor3 ℝ m lh r) (X₀ X₁ : Tensor3 ℝ n lh r) : Prop :=
  ∀ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r),
    tProd A X₀ + tProd B U₀ = X₁ → IsStabilizableTPDS A B

theorem isInformativeForStabilizability_def (U₀ : Tensor3 ℝ m lh r) (X₀ X₁ : Tensor3 ℝ n lh r) :
    IsInformativeForStabilizability U₀ X₀ X₁ =
      ∀ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r),
        tProd A X₀ + tProd B U₀ = X₁ → IsStabilizableTPDS A B := rfl

@[simp, grind =]
theorem isInformativeForStabilizability_iff {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r} :
    IsInformativeForStabilizability U₀ X₀ X₁ ↔
      ∀ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r),
        tProd A X₀ + tProd B U₀ = X₁ → IsStabilizableTPDS A B := Iff.rfl

end DataInformativity

end Papers.arxiv_2410_20541

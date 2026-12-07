module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delin Chu, Volker Mehrmann, "Asymptotic
   Stability and Strict Passivity of Port-Hamiltonian Descriptor Systems via State Feedback",
   arXiv:2406.08994 (v3), https://arxiv.org/abs/2406.08994v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Nilpotent.Defs

import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries on Dissipative Matrix Pencils, Weierstrass Index, and State Feedback

This module formalizes the preliminary notation, matrix-pencil theory, orthonormal subspace basis
matrices, and foundational stability and index-reduction lemmas under standard Lean axioms for
Delin Chu and Volker Mehrmann, *Asymptotic Stability and Strict Passivity of Port-Hamiltonian
Descriptor Systems via State Feedback* (`arXiv:2406.08994v3`).

## Main declarations

* `Papers.arxiv_2406_08994.openLHP`, `Papers.arxiv_2406_08994.openRHP`,
  `Papers.arxiv_2406_08994.imagAxis`, `Papers.arxiv_2406_08994.toComplexMatrix`
* `Papers.arxiv_2406_08994.pencilPoly`, `Papers.arxiv_2406_08994.pencilEval`,
  `Papers.arxiv_2406_08994.IsRegularPencil`, `Papers.arxiv_2406_08994.IsFiniteEigenvalue`,
  `Papers.arxiv_2406_08994.HasFiniteEigenvaluesInOpenLHP`
* `Papers.arxiv_2406_08994.HasPencilIndexAtMost`, `Papers.arxiv_2406_08994.IsIndexAtMostOne`,
  `Papers.arxiv_2406_08994.isRegularPencil_iff_exists_weierstrass`,
  `Papers.arxiv_2406_08994.isIndexAtMostOne_iff_natDegree_det`,
  `Papers.arxiv_2406_08994.isIndexAtMostOne_iff_sup_range_map_ker`
* `Papers.arxiv_2406_08994.IsColOrthonormal`, `Papers.arxiv_2406_08994.IsRightNullBasis`,
  `Papers.arxiv_2406_08994.IsRangeBasis`, `Papers.arxiv_2406_08994.subspaceBasisMatrix`,
  `Papers.arxiv_2406_08994.rightNullBasis`, `Papers.arxiv_2406_08994.rangeBasis`,
  `Papers.arxiv_2406_08994.isIndexAtMostOne_iff_rank_fromCols_rightNullBasis`,
  `Papers.arxiv_2406_08994.range_mulVecLin_mul_eq_of_range_eq`,
  `Papers.arxiv_2406_08994.rank_eq_of_range_eq`, `Papers.arxiv_2406_08994.rank_fromCols_congr`

## Source correspondence

* Section 1 (, lines 301–305 of `main.tex`): matrix pencil regularity, finite
  eigenvalues, and Weierstrass index at most one (`pencilPoly`, `pencilEval`, `IsRegularPencil`,
  `IsFiniteEigenvalue`, `HasFiniteEigenvaluesInOpenLHP`, `HasPencilIndexAtMost`, `IsIndexAtMostOne`,
  `isRegularPencil_iff_exists_weierstrass`, `isIndexAtMostOne_iff_natDegree_det`,
  `isIndexAtMostOne_iff_sup_range_map_ker`).
* Section 2 (, lines 349–350 of `main.tex`): complex regions $\mathbb{C}_-$,
  $\mathbb{C}_+$, $\mathbb{C}_0$ (`openLHP`, `openRHP`, `imagAxis`) and column-orthonormal basis
  matrices $\mathcal{S}_\infty(M)$ and $\mathcal{R}(M)$ (`rightNullBasis`, `rangeBasis`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_08994

open Matrix Polynomial

/-! ### 1. Complex half-planes, imaginary axis, and real-to-complex matrix lifting -/

/-- The open left half complex plane $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < 0\}$. -/
def openLHP : Set ℂ := {s : ℂ | s.re < 0}

/-- Definitional unfolding of `openLHP`. -/
theorem openLHP_def : openLHP = {s : ℂ | s.re < 0} := rfl

/-- Membership characterization for `openLHP`. -/
@[simp, grind =] theorem mem_openLHP_iff {s : ℂ} : s ∈ openLHP ↔ s.re < 0 := Iff.rfl

/-- The open right half complex plane $\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$. -/
def openRHP : Set ℂ := {s : ℂ | 0 < s.re}

/-- Definitional unfolding of `openRHP`. -/
theorem openRHP_def : openRHP = {s : ℂ | 0 < s.re} := rfl

/-- Membership characterization for `openRHP`. -/
@[simp, grind =] theorem mem_openRHP_iff {s : ℂ} : s ∈ openRHP ↔ 0 < s.re := Iff.rfl

/-- The imaginary axis $\{s \in \mathbb{C} \mid \mathrm{Re}(s) = 0\}$. -/
def imagAxis : Set ℂ := {s : ℂ | s.re = 0}

/-- Definitional unfolding of `imagAxis`. -/
theorem imagAxis_def : imagAxis = {s : ℂ | s.re = 0} := rfl

/-- Membership characterization for `imagAxis`. -/
@[simp, grind =] theorem mem_imagAxis_iff {s : ℂ} : s ∈ imagAxis ↔ s.re = 0 := Iff.rfl

/-- Zero lies on the imaginary axis. -/
theorem zero_mem_imagAxis : (0 : ℂ) ∈ imagAxis := Complex.zero_re

/-- Complex conjugation negates every point on the imaginary axis. -/
theorem star_eq_neg_of_mem_imagAxis {s : ℂ} (hs : s ∈ imagAxis) : star s = -s := by
  apply Complex.ext <;> simp [mem_imagAxis_iff.mp hs]

/-- Entrywise lifting of a real matrix `M : Matrix p q ℝ` to `Matrix p q ℂ`. -/
def toComplexMatrix {p q : Type*} (M : Matrix p q ℝ) : Matrix p q ℂ :=
  M.map Complex.ofReal

/-- Definitional unfolding of `toComplexMatrix`. -/
theorem toComplexMatrix_def {p q : Type*} (M : Matrix p q ℝ) :
    toComplexMatrix M = M.map Complex.ofReal := rfl

/-- Entrywise evaluation of `toComplexMatrix`. -/
@[simp, grind =] theorem toComplexMatrix_apply {p q : Type*} (M : Matrix p q ℝ) (i : p) (j : q) :
    toComplexMatrix M i j = (M i j : ℂ) := rfl

/-- `toComplexMatrix` is injective. -/
theorem toComplexMatrix_injective {p q : Type*} :
    Function.Injective (@toComplexMatrix p q) := fun _ _ h ↦
  Matrix.ext fun i j ↦ Complex.ofReal_injective (congrFun (congrFun h i) j)

/-- `toComplexMatrix` preserves the zero matrix. -/
@[simp, grind =] theorem toComplexMatrix_zero {p q : Type*} :
    toComplexMatrix (0 : Matrix p q ℝ) = 0 := by ext; simp

/-- `toComplexMatrix` preserves the identity matrix. -/
@[simp, grind =] theorem toComplexMatrix_one {n : Type*} [DecidableEq n] :
    toComplexMatrix (1 : Matrix n n ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `toComplexMatrix` preserves matrix addition. -/
@[simp, grind =] theorem toComplexMatrix_add {p q : Type*} (M N : Matrix p q ℝ) :
    toComplexMatrix (M + N) = toComplexMatrix M + toComplexMatrix N := by ext; simp

/-- `toComplexMatrix` preserves matrix negation. -/
@[simp, grind =] theorem toComplexMatrix_neg {p q : Type*} (M : Matrix p q ℝ) :
    toComplexMatrix (-M) = -toComplexMatrix M := by ext; simp

/-- `toComplexMatrix` preserves matrix subtraction. -/
@[simp, grind =] theorem toComplexMatrix_sub {p q : Type*} (M N : Matrix p q ℝ) :
    toComplexMatrix (M - N) = toComplexMatrix M - toComplexMatrix N := by ext; simp

/-- `toComplexMatrix` preserves scalar multiplication. -/
@[simp, grind =] theorem toComplexMatrix_smul {p q : Type*} (c : ℝ) (M : Matrix p q ℝ) :
    toComplexMatrix (c • M) = (c : ℂ) • toComplexMatrix M := by ext; simp

/-- `toComplexMatrix` preserves matrix multiplication. -/
@[simp, grind =] theorem toComplexMatrix_mul {p q r : Type*} [Fintype q]
    (M : Matrix p q ℝ) (N : Matrix q r ℝ) :
    toComplexMatrix (M * N) = toComplexMatrix M * toComplexMatrix N := by
  ext; simp [Matrix.mul_apply]

/-- `toComplexMatrix` commutes with matrix transposition. -/
@[simp, grind =] theorem toComplexMatrix_transpose {p q : Type*} (M : Matrix p q ℝ) :
    (toComplexMatrix M)ᵀ = toComplexMatrix Mᵀ := rfl

/-- The conjugate transpose of `toComplexMatrix M` is `toComplexMatrix Mᵀ`. -/
@[simp, grind =] theorem toComplexMatrix_conjTranspose {p q : Type*} (M : Matrix p q ℝ) :
    (toComplexMatrix M)ᴴ = toComplexMatrix Mᵀ := by ext; simp

/-- `toComplexMatrix` commutes with `Matrix.fromCols`. -/
@[simp, grind =] theorem toComplexMatrix_fromCols {p q₁ q₂ : Type*}
    (M₁ : Matrix p q₁ ℝ) (M₂ : Matrix p q₂ ℝ) :
    toComplexMatrix (Matrix.fromCols M₁ M₂) =
      Matrix.fromCols (toComplexMatrix M₁) (toComplexMatrix M₂) := by ext _ (_ | _) <;> simp

/-- `toComplexMatrix` commutes with `Matrix.fromRows`. -/
@[simp, grind =] theorem toComplexMatrix_fromRows {p₁ p₂ q : Type*}
    (M₁ : Matrix p₁ q ℝ) (M₂ : Matrix p₂ q ℝ) :
    toComplexMatrix (Matrix.fromRows M₁ M₂) =
      Matrix.fromRows (toComplexMatrix M₁) (toComplexMatrix M₂) := by ext (_ | _) _ <;> simp

/-- `toComplexMatrix` commutes with `Matrix.fromBlocks`. -/
@[simp, grind =] theorem toComplexMatrix_fromBlocks {p₁ p₂ q₁ q₂ : Type*}
    (A : Matrix p₁ q₁ ℝ) (B : Matrix p₁ q₂ ℝ) (C : Matrix p₂ q₁ ℝ) (D : Matrix p₂ q₂ ℝ) :
    toComplexMatrix (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (toComplexMatrix A) (toComplexMatrix B)
        (toComplexMatrix C) (toComplexMatrix D) := by ext (_ | _) (_ | _) <;> simp

/-- `toComplexMatrix` commutes with `Matrix.det`. -/
@[simp, grind =] theorem det_toComplexMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (toComplexMatrix M).det = (M.det : ℂ) := by
  have h : toComplexMatrix M = M.map Complex.ofRealHom := rfl
  rw [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- `toComplexMatrix M` is a unit if and only if `M` is a unit. -/
@[simp, grind =] theorem isUnit_toComplexMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} : IsUnit (toComplexMatrix M) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_toComplexMatrix,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]

/-- `toComplexMatrix` preserves matrix rank. -/
@[simp, grind =] theorem rank_toComplexMatrix {p q : Type*} [Finite p] [Fintype q]
    (M : Matrix p q ℝ) : (toComplexMatrix M).rank = M.rank :=
  Matrix.rank_map M Complex.ofRealHom

/-! ### 2. Matrix pencils, regularity, finite eigenvalues, and Weierstrass canonical form -/

/-- The polynomial matrix pencil $X E - A \in \mathbb{R}[X]^{n \times n}$ associated with real
matrices `E, A : Matrix n n ℝ`. -/
noncomputable def pencilPoly {n : Type*} (E A : Matrix n n ℝ) : Matrix n n ℝ[X] :=
  (Polynomial.X : ℝ[X]) • E.map (Polynomial.C : ℝ →+* ℝ[X]) -
    A.map (Polynomial.C : ℝ →+* ℝ[X])

/-- Definitional unfolding of `pencilPoly`. -/
theorem pencilPoly_def {n : Type*} (E A : Matrix n n ℝ) :
    pencilPoly E A =
      (Polynomial.X : ℝ[X]) • E.map (Polynomial.C : ℝ →+* ℝ[X]) -
        A.map (Polynomial.C : ℝ →+* ℝ[X]) := rfl

/-- Entrywise evaluation of `pencilPoly`. -/
@[simp, grind =] theorem pencilPoly_apply {n : Type*} (E A : Matrix n n ℝ) (i j : n) :
    pencilPoly E A i j =
      Polynomial.C (E i j) * (Polynomial.X : ℝ[X]) - Polynomial.C (A i j) := by
  simp [pencilPoly_def, Polynomial.X_mul_C]

/-- Evaluation $s E - A \in \mathbb{C}^{n \times n}$ of the matrix pencil at `s : ℂ`. -/
def pencilEval {n : Type*} (E A : Matrix n n ℝ) (s : ℂ) : Matrix n n ℂ :=
  s • toComplexMatrix E - toComplexMatrix A

/-- Definitional unfolding of `pencilEval`. -/
theorem pencilEval_def {n : Type*} (E A : Matrix n n ℝ) (s : ℂ) :
    pencilEval E A s = s • toComplexMatrix E - toComplexMatrix A := rfl

/-- Entrywise evaluation of `pencilEval`. -/
@[simp, grind =] theorem pencilEval_apply {n : Type*} (E A : Matrix n n ℝ) (s : ℂ) (i j : n) :
    pencilEval E A s i j = s * (E i j : ℂ) - (A i j : ℂ) := by
  simp [pencilEval_def]

/-- Evaluating `pencilEval E A` at `0` yields `-toComplexMatrix A`. -/
@[simp] theorem pencilEval_zero {n : Type*} (E A : Matrix n n ℝ) :
    pencilEval E A 0 = -toComplexMatrix A := by simp [pencilEval_def]

/-- Evaluating `pencilEval E A` at a real scalar `r : ℝ` lifts `r • E - A`. -/
theorem pencilEval_ofReal {n : Type*} (E A : Matrix n n ℝ) (r : ℝ) :
    pencilEval E A (r : ℂ) = toComplexMatrix (r • E - A) := by ext; simp

private lemma map_eval_pencilPoly {n : Type*} (E A : Matrix n n ℝ) (r : ℝ) :
    (pencilPoly E A).map (Polynomial.eval r) = r • E - A := by
  ext i j; simp [pencilPoly_apply]; ring

private lemma det_eval_pencilPoly {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) (r : ℝ) :
    ((pencilPoly E A).det).eval r = (r • E - A).det := by
  have h := RingHom.map_det (Polynomial.evalRingHom r) (pencilPoly E A)
  rwa [RingHom.mapMatrix_apply, coe_evalRingHom, map_eval_pencilPoly] at h

private lemma map_aeval_pencilPoly {n : Type*} (E A : Matrix n n ℝ) (s : ℂ) :
    (pencilPoly E A).map (Polynomial.aeval s) = pencilEval E A s := by
  ext i j
  simp [pencilPoly_apply, pencilEval_apply, Algebra.algebraMap_eq_smul_one]
  ring

/-- The determinant of `pencilEval E A s` equals `Polynomial.aeval s (pencilPoly E A).det`. -/
theorem det_pencilEval {n : Type*} [Fintype n] [DecidableEq n] (E A : Matrix n n ℝ) (s : ℂ) :
    (pencilEval E A s).det = Polynomial.aeval s (pencilPoly E A).det := by
  have h := (RingHom.map_det (Polynomial.aeval s).toRingHom (pencilPoly E A)).symm
  rwa [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    map_aeval_pencilPoly] at h

/-- A real matrix pencil $s E - A$ is **regular** if $\det(X E - A) \neq 0$ in $\mathbb{R}[X]$. -/
def IsRegularPencil {n : Type*} [Fintype n] [DecidableEq n] (E A : Matrix n n ℝ) : Prop :=
  (pencilPoly E A).det ≠ 0

/-- Definitional unfolding of `IsRegularPencil`. -/
theorem isRegularPencil_def {n : Type*} [Fintype n] [DecidableEq n] (E A : Matrix n n ℝ) :
    IsRegularPencil E A ↔ (pencilPoly E A).det ≠ 0 := Iff.rfl

/-- Characterization of `IsRegularPencil` by nonvanishing of the polynomial determinant. -/
@[simp, grind =] theorem isRegularPencil_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} : IsRegularPencil E A ↔ (pencilPoly E A).det ≠ 0 := Iff.rfl

/-- A real matrix pencil is regular if and only if `s • E - A` is invertible for some `s : ℝ`. -/
theorem isRegularPencil_iff_exists_real {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} : IsRegularPencil E A ↔ ∃ s : ℝ, IsUnit (s • E - A) := by
  rw [isRegularPencil_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨s, hs⟩ hp ↦ ?_⟩
  · obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (pencilPoly E A).det.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def,
      det_eval_pencilPoly] at hs
    exact ⟨s, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)⟩
  · have hdet : (s • E - A).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hs)
    rw [← det_eval_pencilPoly, hp, Polynomial.eval_zero] at hdet
    exact hdet rfl

/-- A real matrix pencil is regular if and only if `pencilEval E A s` is invertible for some
`s : ℂ`. -/
theorem isRegularPencil_iff_exists_complex {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} : IsRegularPencil E A ↔ ∃ s : ℂ, IsUnit (pencilEval E A s) := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := isRegularPencil_iff_exists_real.mp h
    exact ⟨(r : ℂ), by rwa [pencilEval_ofReal, isUnit_toComplexMatrix_iff]⟩
  · rw [isRegularPencil_iff]
    intro hp
    have hdet : (pencilEval E A s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hs)
    rw [det_pencilEval, hp, map_zero] at hdet
    exact hdet rfl

/-- A complex scalar `s : ℂ` is a **finite eigenvalue** of the pencil $s E - A$ if
`pencilEval E A s` is singular. -/
def IsFiniteEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) (s : ℂ) : Prop :=
  ¬ IsUnit (pencilEval E A s)

/-- Definitional unfolding of `IsFiniteEigenvalue`. -/
theorem isFiniteEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) (s : ℂ) :
    IsFiniteEigenvalue E A s ↔ ¬ IsUnit (pencilEval E A s) := Iff.rfl

/-- Simp characterization of `IsFiniteEigenvalue`. -/
@[simp, grind =] theorem isFiniteEigenvalue_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} {s : ℂ} :
    IsFiniteEigenvalue E A s ↔ ¬ IsUnit (pencilEval E A s) := Iff.rfl

/-- `s : ℂ` is a finite eigenvalue of $s E - A$ if and only if `(pencilEval E A s).det = 0`. -/
theorem isFiniteEigenvalue_iff_det_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} {s : ℂ} :
    IsFiniteEigenvalue E A s ↔ (pencilEval E A s).det = 0 := by
  rw [isFiniteEigenvalue_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- `s : ℂ` is a finite eigenvalue of $s E - A$ if and only if `pencilEval E A s` admits a nonzero
right nullvector `z : n → ℂ`. -/
theorem isFiniteEigenvalue_iff_exists_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} {s : ℂ} :
    IsFiniteEigenvalue E A s ↔ ∃ z : n → ℂ, z ≠ 0 ∧ pencilEval E A s *ᵥ z = 0 := by
  rw [isFiniteEigenvalue_iff_det_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]

/-- All finite eigenvalues of the matrix pencil $s E - A$ lie in the open left half complex plane
`openLHP`. -/
def HasFiniteEigenvaluesInOpenLHP {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) : Prop :=
  ∀ s : ℂ, IsFiniteEigenvalue E A s → s ∈ openLHP

/-- Definitional unfolding of `HasFiniteEigenvaluesInOpenLHP`. -/
theorem hasFiniteEigenvaluesInOpenLHP_def {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) :
    HasFiniteEigenvaluesInOpenLHP E A ↔ ∀ s : ℂ, IsFiniteEigenvalue E A s → s ∈ openLHP := Iff.rfl

/-- Simp characterization of `HasFiniteEigenvaluesInOpenLHP`. -/
@[simp, grind =] theorem hasFiniteEigenvaluesInOpenLHP_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} :
    HasFiniteEigenvaluesInOpenLHP E A ↔ ∀ s : ℂ, IsFiniteEigenvalue E A s → s ∈ openLHP := Iff.rfl

/-- If $s E - A$ has all finite eigenvalues in `openLHP`, then `pencilEval E A s` is invertible at
every point `s ∈ imagAxis`. -/
theorem HasFiniteEigenvaluesInOpenLHP.isUnit_pencilEval_of_mem_imagAxis
    {n : Type*} [Fintype n] [DecidableEq n] {E A : Matrix n n ℝ}
    (h : HasFiniteEigenvaluesInOpenLHP E A) {s : ℂ} (hs : s ∈ imagAxis) :
    IsUnit (pencilEval E A s) := by
  by_contra hnu
  have hlt : s.re < 0 := h s hnu
  rw [mem_imagAxis_iff.mp hs] at hlt
  exact lt_irrefl 0 hlt

/-- Any pencil $s E - A$ whose finite eigenvalues lie in `openLHP` is automatically regular. -/
theorem HasFiniteEigenvaluesInOpenLHP.isRegularPencil {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} (h : HasFiniteEigenvaluesInOpenLHP E A) : IsRegularPencil E A :=
  isRegularPencil_iff_exists_complex.mpr ⟨0, h.isUnit_pencilEval_of_mem_imagAxis zero_mem_imagAxis⟩

/-- If $s E - A$ has all finite eigenvalues in `openLHP`, then `A` is invertible. -/
theorem HasFiniteEigenvaluesInOpenLHP.isUnit_right {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} (h : HasFiniteEigenvaluesInOpenLHP E A) : IsUnit A := by
  have h0 := h.isUnit_pencilEval_of_mem_imagAxis zero_mem_imagAxis
  rwa [pencilEval_zero, IsUnit.neg_iff, isUnit_toComplexMatrix_iff] at h0

/-- A real matrix pencil $s E - A$ admits a **Weierstrass canonical form** of index at most `k` if
invertible matrices `P, Q` and a block reindexing `e : Fin r ⊕ Fin d ≃ n` bring `(E, A)` to
`fromBlocks 1 0 0 N` and `fromBlocks W 0 0 1` with `N ^ k = 0`. -/
def HasPencilIndexAtMost {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) (k : ℕ) : Prop :=
  ∃ (r d : ℕ) (e : Fin r ⊕ Fin d ≃ n) (P Q : (Matrix n n ℝ)ˣ)
    (W : Matrix (Fin r) (Fin r) ℝ) (N : Matrix (Fin d) (Fin d) ℝ),
    N ^ k = 0 ∧
    ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks 1 0 0 N ∧
    ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks W 0 0 1

/-- Definitional unfolding of `HasPencilIndexAtMost`. -/
theorem hasPencilIndexAtMost_def {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℝ) (k : ℕ) :
    HasPencilIndexAtMost E A k ↔
      ∃ (r d : ℕ) (e : Fin r ⊕ Fin d ≃ n) (P Q : (Matrix n n ℝ)ˣ)
        (W : Matrix (Fin r) (Fin r) ℝ) (N : Matrix (Fin d) (Fin d) ℝ),
        N ^ k = 0 ∧
        ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks 1 0 0 N ∧
        ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks W 0 0 1 :=
  Iff.rfl

/-- Simp characterization of `HasPencilIndexAtMost`. -/
@[simp, grind =] theorem hasPencilIndexAtMost_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} {k : ℕ} :
    HasPencilIndexAtMost E A k ↔
      ∃ (r d : ℕ) (e : Fin r ⊕ Fin d ≃ n) (P Q : (Matrix n n ℝ)ˣ)
        (W : Matrix (Fin r) (Fin r) ℝ) (N : Matrix (Fin d) (Fin d) ℝ),
        N ^ k = 0 ∧
        ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks 1 0 0 N ∧
        ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks W 0 0 1 :=
  Iff.rfl

/-- A real matrix pencil $s E - A$ has **index at most one** if it admits a Weierstrass canonical
form with nilpotent block satisfying $N^1 = 0$ (that is, $N = 0$). -/
def IsIndexAtMostOne {n : Type*} [Fintype n] [DecidableEq n] (E A : Matrix n n ℝ) : Prop :=
  HasPencilIndexAtMost E A 1

/-- Definitional unfolding of `IsIndexAtMostOne`. -/
theorem isIndexAtMostOne_def {n : Type*} [Fintype n] [DecidableEq n] (E A : Matrix n n ℝ) :
    IsIndexAtMostOne E A ↔ HasPencilIndexAtMost E A 1 := Iff.rfl

/-- Simp characterization of `IsIndexAtMostOne` via Weierstrass canonical form with zero nilpotent
block. -/
@[simp, grind =] theorem isIndexAtMostOne_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} :
    IsIndexAtMostOne E A ↔
      ∃ (r d : ℕ) (e : Fin r ⊕ Fin d ≃ n) (P Q : (Matrix n n ℝ)ˣ)
        (W : Matrix (Fin r) (Fin r) ℝ),
        ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks 1 0 0 0 ∧
        ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e =
          Matrix.fromBlocks W 0 0 1 := by
  rw [isIndexAtMostOne_def, hasPencilIndexAtMost_iff]
  refine ⟨fun ⟨r, d, e, P, Q, W, N, hN, hE, hA⟩ ↦ ?_, fun ⟨r, d, e, P, Q, W, hE, hA⟩ ↦
    ⟨r, d, e, P, Q, W, 0, pow_one 0, hE, hA⟩⟩
  rw [pow_one] at hN; subst hN; exact ⟨r, d, e, P, Q, W, hE, hA⟩

lemma isUnit_iff_mulVec_injective_field {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} : IsUnit M ↔ Function.Injective M.mulVec := by
  refine ⟨Matrix.mulVec_injective_of_isUnit, fun hinj ↦ ?_⟩
  by_contra hnu
  have hdet : M.det = 0 := by
    rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
  obtain ⟨z, hz_ne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hz_ne (hinj (by rw [hz, Matrix.mulVec_zero]))

lemma mulVec_bijective_of_isUnit_field {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (hM : IsUnit M) : Function.Bijective M.mulVec := by
  have hinj := Matrix.mulVec_injective_of_isUnit hM
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.mulVecLin) rfl).mp hinj⟩

private lemma pencilPoly_mul_mul {n : Type*} [Fintype n] (P E A Q : Matrix n n ℝ) :
    pencilPoly (P * E * Q) (P * A * Q) =
      P.map (C : ℝ →+* ℝ[X]) * pencilPoly E A * Q.map (C : ℝ →+* ℝ[X]) := by
  classical
  have hmul (M : Matrix n n ℝ) :
      (P * M * Q).map (C : ℝ →+* ℝ[X]) =
        P.map (C : ℝ →+* ℝ[X]) * M.map (C : ℝ →+* ℝ[X]) * Q.map (C : ℝ →+* ℝ[X]) := by
    have h1 := RingHom.map_mul (C : ℝ →+* ℝ[X]).mapMatrix (P * M) Q
    have h2 := RingHom.map_mul (C : ℝ →+* ℝ[X]).mapMatrix P M
    simp only [RingHom.mapMatrix_apply] at h1 h2
    rw [h1, h2]
  rw [pencilPoly_def, pencilPoly_def, hmul E, hmul A, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

private lemma pencilPoly_submatrix {m n : Type*} (e : m → n) (E A : Matrix n n ℝ) :
    pencilPoly (E.submatrix e e) (A.submatrix e e) = (pencilPoly E A).submatrix e e := by
  ext i j; simp [pencilPoly_def]

private lemma det_pencilPoly_weierstrass_blocks {r d k : ℕ}
    (W : Matrix (Fin r) (Fin r) ℝ) {N : Matrix (Fin d) (Fin d) ℝ} (hNk : N ^ k = 0) :
    (pencilPoly (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 N)
      (Matrix.fromBlocks W 0 0 (1 : Matrix (Fin d) (Fin d) ℝ))).det ≠ 0 ∧
    (pencilPoly (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 N)
      (Matrix.fromBlocks W 0 0 (1 : Matrix (Fin d) (Fin d) ℝ))).det.natDegree = r := by
  let Np : Matrix (Fin d) (Fin d) ℝ[X] := N.map (C : ℝ →+* ℝ[X])
  have hblk : pencilPoly (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 N)
      (Matrix.fromBlocks W 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Matrix.fromBlocks W.charmatrix 0 0 ((Polynomial.X : ℝ[X]) • Np - 1) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;>
        simp [pencilPoly_apply, Matrix.charmatrix, Matrix.scalar_apply, hij]
    · simp [pencilPoly_apply]
    · simp [pencilPoly_apply]
    · by_cases hij : i = j <;> simp [Np, pencilPoly_apply, hij]
  have hnilC : IsNilpotent Np := by
    refine ⟨k, ?_⟩
    simpa only [Np, RingHom.mapMatrix_apply] using
      (RingHom.map_pow (C : ℝ →+* ℝ[X]).mapMatrix N k).symm.trans (by simp [hNk])
  have huN : IsUnit ((Polynomial.X : ℝ[X]) • Np - 1) :=
    (hnilC.smul (Polynomial.X : ℝ[X])).isUnit_sub_one
  have huNdet : IsUnit ((Polynomial.X : ℝ[X]) • Np - 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp huN
  have hNne : ((Polynomial.X : ℝ[X]) • Np - 1).det ≠ 0 := huNdet.ne_zero
  have hNdeg : ((Polynomial.X : ℝ[X]) • Np - 1).det.natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit huNdet
  have hWne : W.charpoly ≠ 0 := W.charpoly_monic.ne_zero
  rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  change W.charpoly * ((Polynomial.X : ℝ[X]) • Np - 1).det ≠ 0 ∧
    (W.charpoly * ((Polynomial.X : ℝ[X]) • Np - 1).det).natDegree = r
  refine ⟨mul_ne_zero hWne hNne, ?_⟩
  rw [Polynomial.natDegree_mul hWne hNne, W.charpoly_natDegree_eq_dim, Fintype.card_fin, hNdeg,
    add_zero]

private lemma det_pencilPoly_of_weierstrass {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} {r d k : ℕ} (e : Fin r ⊕ Fin d ≃ n) (P Q : (Matrix n n ℝ)ˣ)
    (W : Matrix (Fin r) (Fin r) ℝ) {N : Matrix (Fin d) (Fin d) ℝ} (hNk : N ^ k = 0)
    (hE : ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e = Matrix.fromBlocks 1 0 0 N)
    (hA : ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e =
      Matrix.fromBlocks W 0 0 1) :
    (pencilPoly E A).det ≠ 0 ∧ (pencilPoly E A).det.natDegree = r := by
  obtain ⟨hBne, hBdeg⟩ := det_pencilPoly_weierstrass_blocks W hNk
  have hdet_eq :
      C (P : Matrix n n ℝ).det * (pencilPoly E A).det * C (Q : Matrix n n ℝ).det =
        (pencilPoly (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 N)
          (Matrix.fromBlocks W 0 0 (1 : Matrix (Fin d) (Fin d) ℝ))).det := by
    rw [← hE, ← hA, pencilPoly_submatrix, Matrix.det_submatrix_equiv_self, pencilPoly_mul_mul,
      Matrix.det_mul, Matrix.det_mul]
    have hdetC (M : Matrix n n ℝ) : (M.map (C : ℝ →+* ℝ[X])).det = C M.det := by
      simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det (C : ℝ →+* ℝ[X]) M).symm
    rw [hdetC, hdetC]
  have hPne : (C (P : Matrix n n ℝ).det : ℝ[X]) ≠ 0 :=
    C_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit))
  have hQne : (C (Q : Matrix n n ℝ).det : ℝ[X]) ≠ 0 :=
    C_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit))
  have hdet_ne : (pencilPoly E A).det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hdet_eq; exact hBne hdet_eq.symm
  refine ⟨hdet_ne, ?_⟩
  have hdeg := congrArg Polynomial.natDegree hdet_eq
  rw [Polynomial.natDegree_mul (mul_ne_zero hPne hdet_ne) hQne,
    Polynomial.natDegree_mul hPne hdet_ne, Polynomial.natDegree_C, Polynomial.natDegree_C,
    zero_add, add_zero, hBdeg] at hdeg
  exact hdeg

/-- Any pencil admitting a Weierstrass canonical form of index at most `k` is regular. -/
theorem HasPencilIndexAtMost.isRegularPencil {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} {k : ℕ} (h : HasPencilIndexAtMost E A k) : IsRegularPencil E A := by
  obtain ⟨r, d, e, P, Q, W, N, hNk, hE, hA⟩ := h
  exact (det_pencilPoly_of_weierstrass e P Q W hNk hE hA).1

/-- Any pencil of index at most one is regular. -/
theorem IsIndexAtMostOne.isRegularPencil {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} (h : IsIndexAtMostOne E A) : IsRegularPencil E A :=
  HasPencilIndexAtMost.isRegularPencil h

private lemma basisColsMatrix_mulVec {n k : Type*} [Fintype k]
    {U : Submodule ℝ (n → ℝ)} (b : Module.Basis k ℝ U) (v : k → ℝ) :
    (Matrix.of fun i j ↦ (b j : n → ℝ) i) *ᵥ v = (b.equivFun.symm v : n → ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Module.Basis.equivFun_symm_apply,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm]

private lemma isUnit_fromCols_basis_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Submodule ℝ (n → ℝ)} (hUV : IsCompl U V)
    {r d : ℕ} (bU : Module.Basis (Fin r) ℝ U) (bV : Module.Basis (Fin d) ℝ V)
    (e : Fin r ⊕ Fin d ≃ n) :
    IsUnit ((Matrix.fromCols (Matrix.of fun i j ↦ (bU j : n → ℝ) i)
      (Matrix.of fun i j ↦ (bV j : n → ℝ) i)).submatrix id e.symm) := by
  set BU : Matrix n (Fin r) ℝ := Matrix.of fun i j ↦ (bU j : n → ℝ) i
  set BV : Matrix n (Fin d) ℝ := Matrix.of fun i j ↦ (bV j : n → ℝ) i
  rw [isUnit_iff_mulVec_injective_field, ← Matrix.coe_mulVecLin,
    injective_iff_map_eq_zero]
  intro x hx
  rw [Matrix.mulVecLin_apply] at hx
  have hx' : Matrix.fromCols BU BV *ᵥ (x ∘ e) = 0 := by
    rw [← hx]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    simpa only [Equiv.apply_symm_apply] using
      (e.symm.sum_comp (fun j ↦ Matrix.fromCols BU BV i j * x (e j))).symm
  let u₁ : Fin r → ℝ := (x ∘ e) ∘ Sum.inl
  let u₂ : Fin d → ℝ := (x ∘ e) ∘ Sum.inr
  have hsum : x ∘ e = Sum.elim u₁ u₂ := by ext (_ | _) <;> rfl
  rw [hsum, Matrix.fromCols_mulVec_sumElim, basisColsMatrix_mulVec, basisColsMatrix_mulVec] at hx'
  have hmem : (bU.equivFun.symm u₁ : n → ℝ) ∈ U ⊓ V := by
    refine ⟨(bU.equivFun.symm u₁).2, ?_⟩
    rw [eq_neg_of_add_eq_zero_left hx']
    exact V.neg_mem (bV.equivFun.symm u₂).2
  rw [hUV.inf_eq_bot, Submodule.mem_bot] at hmem
  have hu0 : u₁ = 0 := bU.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hmem)
  rw [hmem, zero_add] at hx'
  have hv0 : u₂ = 0 := bV.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hx')
  have hxe : x ∘ e = 0 := by rw [hsum, hu0, hv0]; ext (_ | _) <;> rfl
  ext i
  simpa using congrFun hxe (e.symm i)

private lemma units_of_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (U : (Matrix m m ℝ)ˣ) :
    ∃ V : (Matrix n n ℝ)ˣ, (V : Matrix n n ℝ).submatrix e e = (U : Matrix m m ℝ) ∧
      (↑V⁻¹ : Matrix n n ℝ).submatrix e e = (↑U⁻¹ : Matrix m m ℝ) := by
  refine ⟨⟨(U : Matrix m m ℝ).submatrix e.symm e.symm,
    (↑U⁻¹ : Matrix m m ℝ).submatrix e.symm e.symm, ?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]
  · ext; simp
  · ext; simp

private lemma fitting_block_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ∃ (r d k : ℕ) (e : Fin r ⊕ Fin d ≃ n) (S : (Matrix n n ℝ)ˣ)
      (C_u : (Matrix (Fin r) (Fin r) ℝ)ˣ) (N₀ : Matrix (Fin d) (Fin d) ℝ),
      N₀ ^ k = 0 ∧
      ((↑S⁻¹ : Matrix n n ℝ) * M * (S : Matrix n n ℝ)).submatrix e e =
        Matrix.fromBlocks (C_u : Matrix (Fin r) (Fin r) ℝ) 0 0 N₀ := by
  let k := max (drazinIndex M) 1
  have hk_ge : drazinIndex M ≤ k := le_max_left _ _
  have hk_pos : 1 ≤ k := le_max_right _ _
  let U : Submodule ℝ (n → ℝ) := LinearMap.range (M ^ k).mulVecLin
  let V : Submodule ℝ (n → ℝ) := LinearMap.ker (M ^ k).mulVecLin
  have hUV : IsCompl U V := by
    simpa only [U, V, PaperLib.Matrix.range_pow_eq_of_drazinIndex_le hk_ge,
      PaperLib.Matrix.ker_pow_eq_of_drazinIndex_le hk_ge] using
      PaperLib.Matrix.isCompl_range_pow_drazinIndex_ker_pow_drazinIndex M
  let r := Module.finrank ℝ U
  let d := Module.finrank ℝ V
  let bU : Module.Basis (Fin r) ℝ U := Module.finBasis ℝ U
  let bV : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  have hcard : Fintype.card (Fin r ⊕ Fin d) = Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Submodule.finrank_add_eq_of_isCompl hUV, Module.finrank_fintype_fun_eq_card]
  let e : Fin r ⊕ Fin d ≃ n := Fintype.equivOfCardEq hcard
  let BU : Matrix n (Fin r) ℝ := Matrix.of fun i j ↦ (bU j : n → ℝ) i
  let BV : Matrix n (Fin d) ℝ := Matrix.of fun i j ↦ (bV j : n → ℝ) i
  have hS_unit : IsUnit ((Matrix.fromCols BU BV).submatrix id e.symm) :=
    isUnit_fromCols_basis_submatrix hUV bU bV e
  let S : (Matrix n n ℝ)ˣ := hS_unit.unit
  have hS_sub : (S : Matrix n n ℝ).submatrix id e = Matrix.fromCols BU BV := by
    change ((Matrix.fromCols BU BV).submatrix id e.symm).submatrix id e = _
    ext; simp
  have hMU (j : Fin r) : M *ᵥ (bU j : n → ℝ) ∈ U := by
    obtain ⟨w, hw⟩ := (bU j).2
    refine ⟨M *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply] at hw ⊢
    calc (M ^ k) *ᵥ (M *ᵥ w) = ((M ^ k) * M) *ᵥ w := Matrix.mulVec_mulVec w (M ^ k) M
      _ = (M * (M ^ k)) *ᵥ w := by rw [← pow_succ, pow_succ']
      _ = M *ᵥ ((M ^ k) *ᵥ w) := (Matrix.mulVec_mulVec w M (M ^ k)).symm
      _ = M *ᵥ (bU j : n → ℝ) := by rw [hw]
  have hMV (j : Fin d) : M *ᵥ (bV j : n → ℝ) ∈ V := by
    have hj : (M ^ k) *ᵥ (bV j : n → ℝ) = 0 := LinearMap.mem_ker.mp (bV j).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ, pow_succ',
      ← Matrix.mulVec_mulVec, hj, Matrix.mulVec_zero]
  let C_mat : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦ bU.equivFun ⟨M *ᵥ (bU j : n → ℝ), hMU j⟩ i
  let N₀ : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ bV.equivFun ⟨M *ᵥ (bV j : n → ℝ), hMV j⟩ i
  have hMBU : M * BU = BU * C_mat := by
    ext i j
    have hcol := congrFun (basisColsMatrix_mulVec bU
      (bU.equivFun ⟨M *ᵥ (bU j : n → ℝ), hMU j⟩)) i
    rw [LinearEquiv.symm_apply_apply] at hcol
    simpa [BU, C_mat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol.symm
  have hMBV : M * BV = BV * N₀ := by
    ext i j
    have hcol := congrFun (basisColsMatrix_mulVec bV
      (bV.equivFun ⟨M *ᵥ (bV j : n → ℝ), hMV j⟩)) i
    rw [LinearEquiv.symm_apply_apply] at hcol
    simpa [BV, N₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol.symm
  have hpowBV (m : ℕ) : (M ^ m) * BV = BV * (N₀ ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hMBV, Matrix.mul_assoc, ← pow_succ']
  have hBV_inj : Function.Injective BV.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro v hv
    rw [Matrix.mulVecLin_apply, basisColsMatrix_mulVec] at hv
    exact bV.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hv)
  have hN₀k : N₀ ^ k = 0 := by
    have h0 : (M ^ k) * BV = 0 := by
      ext i j
      have hj : (M ^ k) *ᵥ (bV j : n → ℝ) = 0 := LinearMap.mem_ker.mp (bV j).2
      simpa [BV, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hj i
    rw [hpowBV k] at h0
    exact Matrix.mul_left_cancel_of_mulVec_injective hBV_inj (by rw [h0, Matrix.mul_zero])
  have hC_unit : IsUnit C_mat := by
    rw [isUnit_iff_mulVec_injective_field, ← Matrix.coe_mulVecLin,
      injective_iff_map_eq_zero]
    intro u hu
    rw [Matrix.mulVecLin_apply] at hu
    have hMu : M *ᵥ (BU *ᵥ u) = 0 := by
      rw [Matrix.mulVec_mulVec, hMBU, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    obtain ⟨m, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk_pos)
    have hMku : (M ^ k) *ᵥ (BU *ᵥ u) = 0 := by
      rw [hk_eq, pow_succ, ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero]
    have hmem : BU *ᵥ u ∈ U ⊓ V := by
      rw [basisColsMatrix_mulVec]
      refine ⟨(bU.equivFun.symm u).2, ?_⟩
      rw [← basisColsMatrix_mulVec]
      exact LinearMap.mem_ker.mpr hMku
    rw [hUV.inf_eq_bot, Submodule.mem_bot, basisColsMatrix_mulVec] at hmem
    exact bU.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext hmem)
  have hMS : (M * (S : Matrix n n ℝ)).submatrix id e =
      (S : Matrix n n ℝ).submatrix id e * Matrix.fromBlocks C_mat 0 0 N₀ := by
    have hleft : (M * (S : Matrix n n ℝ)).submatrix id e = M * (S : Matrix n n ℝ).submatrix id e :=
      by ext; simp [Matrix.mul_apply]
    rw [hleft, hS_sub, Matrix.mul_fromCols, hMBU, hMBV]
    ext _ (_ | _) <;> simp [Matrix.fromCols_mul_fromBlocks]
  have hconj : ((↑S⁻¹ : Matrix n n ℝ) * M * (S : Matrix n n ℝ)).submatrix e e =
      Matrix.fromBlocks C_mat 0 0 N₀ := by
    have h1 : ((↑S⁻¹ : Matrix n n ℝ) * M * (S : Matrix n n ℝ)).submatrix e e =
        (↑S⁻¹ : Matrix n n ℝ).submatrix e id * (M * (S : Matrix n n ℝ)).submatrix id e := by
      rw [Matrix.mul_assoc]
      exact Matrix.submatrix_mul _ _ e id e Function.bijective_id
    have h2 : (↑S⁻¹ : Matrix n n ℝ).submatrix e id * (S : Matrix n n ℝ).submatrix id e = 1 := by
      rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, Units.inv_mul,
        Matrix.submatrix_one_equiv]
    rw [h1, hMS, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  exact ⟨r, d, k, e, S, hC_unit.unit, N₀, hN₀k, hconj⟩

/-- **Weierstrass canonical form theorem**: a real matrix pencil $s E - A$ is regular if and only
if it admits a Weierstrass canonical form of some finite nilpotency index `k`. -/
theorem isRegularPencil_iff_exists_weierstrass {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} :
    IsRegularPencil E A ↔ ∃ k : ℕ, HasPencilIndexAtMost E A k := by
  refine ⟨fun hreg ↦ ?_, fun ⟨k, hk⟩ ↦ hk.isRegularPencil⟩
  obtain ⟨s₀, hs₀⟩ := isRegularPencil_iff_exists_real.mp hreg
  let M₀ : (Matrix n n ℝ)ˣ := hs₀.unit
  have hM₀_val : (M₀ : Matrix n n ℝ) = s₀ • E - A := rfl
  obtain ⟨r, d, k, e, S, C_u, N₀, hN₀k, hfit⟩ :=
    fitting_block_decomposition ((↑M₀⁻¹ : Matrix n n ℝ) * E)
  have huL : IsUnit (s₀ • N₀ - 1) := (IsNilpotent.smul ⟨k, hN₀k⟩ s₀).isUnit_sub_one
  let U_N : (Matrix (Fin d) (Fin d) ℝ)ˣ := huL.unit
  let D_u : (Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ)ˣ :=
    ⟨Matrix.fromBlocks (↑C_u⁻¹ : Matrix (Fin r) (Fin r) ℝ) 0 0 (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ),
     Matrix.fromBlocks (C_u : Matrix (Fin r) (Fin r) ℝ) 0 0 (U_N : Matrix (Fin d) (Fin d) ℝ),
     by rw [Matrix.fromBlocks_multiply]; simp,
     by rw [Matrix.fromBlocks_multiply]; simp⟩
  obtain ⟨L_u, hL_sub, _⟩ := units_of_submatrix_equiv e D_u
  let P : (Matrix n n ℝ)ˣ := L_u * S⁻¹ * M₀⁻¹
  let Q : (Matrix n n ℝ)ˣ := S
  have hPEQ : ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e =
      (D_u : Matrix _ _ ℝ) * Matrix.fromBlocks (C_u : Matrix (Fin r) (Fin r) ℝ) 0 0 N₀ := by
    have hmul : (P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ) =
        (L_u : Matrix n n ℝ) * ((↑S⁻¹ : Matrix n n ℝ) * ((↑M₀⁻¹ : Matrix n n ℝ) * E) *
          (S : Matrix n n ℝ)) := by
      simp only [P, Q, Units.val_mul, Matrix.mul_assoc]
    rw [hmul, ← Matrix.submatrix_mul_equiv _ _ e e e, hL_sub, hfit]
  have hN_comm : Commute (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ) N₀ :=
    Commute.units_inv_left (((Commute.refl N₀).smul_left s₀).sub_left (Commute.one_left N₀))
  let N : Matrix (Fin d) (Fin d) ℝ := (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ) * N₀
  have hNk : N ^ k = 0 := by rw [hN_comm.mul_pow, hN₀k, Matrix.mul_zero]
  have hE_blk : ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e =
      Matrix.fromBlocks 1 0 0 N := by
    rw [hPEQ]; simp [D_u, N, Matrix.fromBlocks_multiply]
  have hPM₀Q : ((P : Matrix n n ℝ) * (M₀ : Matrix n n ℝ) * (Q : Matrix n n ℝ)).submatrix e e =
      (D_u : Matrix _ _ ℝ) := by
    have hsimp : (P : Matrix n n ℝ) * (M₀ : Matrix n n ℝ) * (Q : Matrix n n ℝ) =
        (L_u : Matrix n n ℝ) := by
      calc (L_u : Matrix n n ℝ) * (↑S⁻¹ : Matrix n n ℝ) * (↑M₀⁻¹ : Matrix n n ℝ) *
            (M₀ : Matrix n n ℝ) * (S : Matrix n n ℝ)
          = (L_u : Matrix n n ℝ) * (↑S⁻¹ : Matrix n n ℝ) *
              ((↑M₀⁻¹ : Matrix n n ℝ) * (M₀ : Matrix n n ℝ)) * (S : Matrix n n ℝ) := by
            simp only [Matrix.mul_assoc]
        _ = (L_u : Matrix n n ℝ) := by
            rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [hsimp, hL_sub]
  let W : Matrix (Fin r) (Fin r) ℝ := s₀ • 1 - (↑C_u⁻¹ : Matrix (Fin r) (Fin r) ℝ)
  have hA_blk : ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e =
      Matrix.fromBlocks W 0 0 1 := by
    have hPAQ : ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).submatrix e e =
        s₀ • ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e -
          ((P : Matrix n n ℝ) * (M₀ : Matrix n n ℝ) * (Q : Matrix n n ℝ)).submatrix e e := by
      have hA_eq : A = s₀ • E - (M₀ : Matrix n n ℝ) := by rw [hM₀_val, sub_sub_cancel]
      ext i j
      rw [hA_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [hPAQ, hE_blk, hPM₀Q]
    have hd_one : s₀ • N - (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      calc s₀ • ((↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ) * N₀) - (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ)
          = (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (s₀ • N₀ - 1) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = (↑U_N⁻¹ : Matrix (Fin d) (Fin d) ℝ) * (U_N : Matrix (Fin d) (Fin d) ℝ) := rfl
        _ = 1 := Units.inv_mul U_N
    ext (i | i) (j | j) <;> simp [W, D_u, ← hd_one]
  exact ⟨k, r, d, e, P, Q, W, N, hNk, hE_blk, hA_blk⟩

private lemma rank_fromBlocks_one_zero_zero {r d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 N).rank = r + N.rank := by
  let B : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 0 N
  let ι : (Fin d → ℝ) →ₗ[ℝ] (Fin r ⊕ Fin d → ℝ) :=
    { toFun := fun y ↦ Sum.elim 0 y
      map_add' := fun x y ↦ by ext (_ | _) <;> simp
      map_smul' := fun c x ↦ by ext (_ | _) <;> simp }
  have hker_eq : LinearMap.ker B.mulVecLin = Submodule.map ι (LinearMap.ker N.mulVecLin) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · have hsplit : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (_ | _) <;> rfl
      rw [hsplit] at hx
      simp only [B, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
        zero_add] at hx
      have h1 : x ∘ Sum.inl = 0 := by simpa using congrArg (· ∘ Sum.inl) hx
      have h2 : N *ᵥ (x ∘ Sum.inr) = 0 := by simpa using congrArg (· ∘ Sum.inr) hx
      refine ⟨x ∘ Sum.inr, h2, ?_⟩
      ext (i | _)
      · simpa [ι] using (congrFun h1 i).symm
      · rfl
    · subst hyx
      have hy' : N *ᵥ y = 0 := hy
      ext (i | j) <;> simp [ι, B, Matrix.fromBlocks_mulVec, hy']
  have hinj : Function.Injective ι := fun u v huv ↦ funext fun j ↦ congrFun huv (Sum.inr j)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker B.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
    rw [hker_eq, (Submodule.equivMapOfInjective ι hinj _).finrank_eq.symm]
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hN := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  change (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 N).rank +
      Module.finrank ℝ (LinearMap.ker B.mulVecLin) =
    Module.finrank ℝ (Fin r ⊕ Fin d → ℝ) at hB
  change N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) =
    Module.finrank ℝ (Fin d → ℝ) at hN
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, hfin_ker] at hB
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hN
  omega

private lemma rank_of_submatrix_mul_units {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (e : m ≃ n) (P Q : (Matrix n n ℝ)ˣ) (E : Matrix n n ℝ) :
    (((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).submatrix e e).rank = E.rank := by
  rw [Matrix.rank_submatrix _ e e,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)]

private lemma eq_zero_of_rank_eq_zero {K p q : Type*} [Field K] [Fintype q]
    {M : Matrix p q K} (h : M.rank = 0) : M = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  classical
  have hj := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hj

/-- **Determinant-degree characterization of index at most one**: $s E - A$ has index at most one
if and only if it is regular and $\deg \det(X E - A) = \mathrm{rank}(E)$. -/
theorem isIndexAtMostOne_iff_natDegree_det {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} :
    IsIndexAtMostOne E A ↔ IsRegularPencil E A ∧ (pencilPoly E A).det.natDegree = E.rank := by
  refine ⟨fun h ↦ ?_, fun ⟨hreg, hdeg⟩ ↦ ?_⟩
  · obtain ⟨r, d, e, P, Q, W, N, hN1, hE, hA⟩ := h
    obtain ⟨hdet_ne, hdeg⟩ := det_pencilPoly_of_weierstrass e P Q W hN1 hE hA
    refine ⟨hdet_ne, ?_⟩
    have hrk : E.rank = r := by
      have hN0 : N = 0 := by simpa using hN1
      rw [← rank_of_submatrix_mul_units e P Q E, hE, hN0, rank_fromBlocks_one_zero_zero,
        Matrix.rank_zero, add_zero]
    rw [hdeg, hrk]
  · obtain ⟨k, r, d, e, P, Q, W, N, hNk, hE, hA⟩ :=
      isRegularPencil_iff_exists_weierstrass.mp hreg
    obtain ⟨_, hdeg_r⟩ := det_pencilPoly_of_weierstrass e P Q W hNk hE hA
    have hrk : E.rank = r + N.rank := by
      rw [← rank_of_submatrix_mul_units e P Q E, hE, rank_fromBlocks_one_zero_zero]
    have hNrk : N.rank = 0 := by omega
    have hN0 : N = 0 := eq_zero_of_rank_eq_zero hNrk
    exact isIndexAtMostOne_iff.mpr ⟨r, d, e, P, Q, W, hN0 ▸ hE, hA⟩

private lemma sup_range_map_ker_mul_units {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : (Matrix n n ℝ)ˣ) (E A : Matrix n n ℝ) :
    LinearMap.range ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).mulVecLin ⊔
      Submodule.map ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).mulVecLin
        (LinearMap.ker ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).mulVecLin) =
    Submodule.map (P : Matrix n n ℝ).mulVecLin
      (LinearMap.range E.mulVecLin ⊔
        Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin)) := by
  have hP_bij := mulVec_bijective_of_isUnit_field P.isUnit
  have hQ_bij := mulVec_bijective_of_isUnit_field Q.isUnit
  have hrange : LinearMap.range ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).mulVecLin =
      Submodule.map (P : Matrix n n ℝ).mulVecLin (LinearMap.range E.mulVecLin) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨E *ᵥ ((Q : Matrix n n ℝ) *ᵥ x), ⟨(Q : Matrix n n ℝ) *ᵥ x, rfl⟩, ?_⟩,
      fun ⟨z, ⟨w, hw⟩, hz⟩ ↦ ?_⟩
    · rw [← hx, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · obtain ⟨x, hx⟩ := hQ_bij.2 w
      refine ⟨x, ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hw, hz]
  have hker : LinearMap.ker ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).mulVecLin =
      Submodule.comap (Q : Matrix n n ℝ).mulVecLin (LinearMap.ker E.mulVecLin) := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Matrix.mulVecLin_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hx
      exact hP_bij.1 (by rw [hx, Matrix.mulVec_zero])
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hmap : Submodule.map ((P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)).mulVecLin
        (LinearMap.ker ((P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)).mulVecLin) =
      Submodule.map (P : Matrix n n ℝ).mulVecLin
        (Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin)) := by
    rw [hker]
    ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨A *ᵥ ((Q : Matrix n n ℝ) *ᵥ x), ⟨(Q : Matrix n n ℝ) *ᵥ x, hx, rfl⟩,
      ?_⟩, fun ⟨z, ⟨w, hw, hwz⟩, hy⟩ ↦ ?_⟩
    · rw [← hy, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    · obtain ⟨x, hx⟩ := hQ_bij.2 w
      refine ⟨x, by rwa [hx], ?_⟩
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hwz, hy]
  rw [hrange, hmap, ← Submodule.map_sup]

/-- **Geometric subspace characterization of index at most one**: a real matrix pencil $s E - A$
has index at most one if and only if $\mathrm{range}(E) + A(\ker E) = \mathbb{R}^n$. -/
theorem isIndexAtMostOne_iff_sup_range_map_ker {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℝ} :
    IsIndexAtMostOne E A ↔
      LinearMap.range E.mulVecLin ⊔
        Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin) = ⊤ := by
  refine ⟨fun h ↦ ?_, fun hsup ↦ ?_⟩
  · obtain ⟨r, d, e, P, Q, W, hE, hA⟩ := isIndexAtMostOne_iff.mp h
    set E' := (P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ)
    set A' := (P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ)
    have htop' : LinearMap.range E'.mulVecLin ⊔
        Submodule.map A'.mulVecLin (LinearMap.ker E'.mulVecLin) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let y₀ : Fin r ⊕ Fin d → ℝ := y ∘ e
      let z₁ : Fin r ⊕ Fin d → ℝ := Sum.elim (y₀ ∘ Sum.inl) 0
      let z₂ : Fin r ⊕ Fin d → ℝ := Sum.elim 0 (y₀ ∘ Sum.inr)
      let x₁ : n → ℝ := z₁ ∘ e.symm
      let x₂ : n → ℝ := z₂ ∘ e.symm
      have hmul_sub (M : Matrix n n ℝ) (z : Fin r ⊕ Fin d → ℝ) :
          (M *ᵥ (z ∘ e.symm)) ∘ e = M.submatrix e e *ᵥ z :=
        (Matrix.submatrix_mulVec_equiv M z e e).symm
      have hx₁ : E' *ᵥ x₁ = z₁ ∘ e.symm := by
        have hc := hmul_sub E' z₁
        rw [hE] at hc
        simp only [z₁, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero] at hc
        ext i; simpa [x₁] using congrFun hc (e.symm i)
      have hx₂_ker : x₂ ∈ LinearMap.ker E'.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hc := hmul_sub E' z₂
        rw [hE] at hc
        simp only [z₂, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero] at hc
        ext i; simpa [x₂] using congrFun hc (e.symm i)
      have hx₂_A : A' *ᵥ x₂ = z₂ ∘ e.symm := by
        have hc := hmul_sub A' z₂
        rw [hA] at hc
        simp only [z₂, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero, zero_add] at hc
        ext i; simpa [x₂] using congrFun hc (e.symm i)
      have hy_eq : y = E' *ᵥ x₁ + A' *ᵥ x₂ := by
        rw [hx₁, hx₂_A]
        ext i
        rcases hcase : e.symm i with j | j
        · have hi : i = e (Sum.inl j) := e.symm_apply_eq.mp hcase
          simp [z₁, z₂, y₀, hi]
        · have hi : i = e (Sum.inr j) := e.symm_apply_eq.mp hcase
          simp [z₁, z₂, y₀, hi]
      rw [hy_eq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨x₁, rfl⟩)
        (Submodule.mem_sup_right ⟨x₂, hx₂_ker, rfl⟩)
    obtain ⟨hP_inj, hP_surj⟩ := mulVec_bijective_of_isUnit_field P.isUnit
    have hmap_top : Submodule.map (P : Matrix n n ℝ).mulVecLin
        (LinearMap.range E.mulVecLin ⊔
          Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin)) =
        Submodule.map (P : Matrix n n ℝ).mulVecLin ⊤ := by
      rw [← sup_range_map_ker_mul_units P Q E A, htop', Submodule.map_top,
        LinearMap.range_eq_top.mpr hP_surj]
    exact Submodule.map_injective_of_injective hP_inj hmap_top
  · let K : Submodule ℝ (n → ℝ) := LinearMap.ker E.mulVecLin
    let R_E : Submodule ℝ (n → ℝ) := LinearMap.range E.mulVecLin
    let AK : Submodule ℝ (n → ℝ) := Submodule.map A.mulVecLin K
    have hrk_null : Module.finrank ℝ R_E + Module.finrank ℝ K = Fintype.card n := by
      simpa only [R_E, K, Module.finrank_fintype_fun_eq_card] using
        LinearMap.finrank_range_add_finrank_ker E.mulVecLin
    have hsup_inf : Fintype.card n + Module.finrank ℝ ↥(R_E ⊓ AK) =
        Module.finrank ℝ R_E + Module.finrank ℝ AK := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq R_E AK
      rwa [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hs
    have hle_AK : Module.finrank ℝ AK ≤ Module.finrank ℝ K :=
      Submodule.finrank_map_le A.mulVecLin K
    have hfin_AK : Module.finrank ℝ AK = Module.finrank ℝ K := by omega
    have hfin_inf : Module.finrank ℝ ↥(R_E ⊓ AK) = 0 := by omega
    have hinf_bot : R_E ⊓ AK = ⊥ := Submodule.finrank_eq_zero.mp hfin_inf
    have hCompl_out : IsCompl R_E AK :=
      isCompl_iff.mpr ⟨disjoint_iff.mpr hinf_bot, codisjoint_iff.mpr hsup⟩
    obtain ⟨U, hUK⟩ := K.exists_isCompl
    have hUK' : IsCompl U K := hUK.symm
    let r := Module.finrank ℝ U
    let d := Module.finrank ℝ K
    let bU : Module.Basis (Fin r) ℝ U := Module.finBasis ℝ U
    let bK : Module.Basis (Fin d) ℝ K := Module.finBasis ℝ K
    have hcard : Fintype.card (Fin r ⊕ Fin d) = Fintype.card n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Submodule.finrank_add_eq_of_isCompl hUK', Module.finrank_fintype_fun_eq_card]
    let e : Fin r ⊕ Fin d ≃ n := Fintype.equivOfCardEq hcard
    let BU : Matrix n (Fin r) ℝ := Matrix.of fun i j ↦ (bU j : n → ℝ) i
    let BK : Matrix n (Fin d) ℝ := Matrix.of fun i j ↦ (bK j : n → ℝ) i
    have hQ₁_unit : IsUnit ((Matrix.fromCols BU BK).submatrix id e.symm) :=
      isUnit_fromCols_basis_submatrix hUK' bU bK e
    let Q₁ : (Matrix n n ℝ)ˣ := hQ₁_unit.unit
    have hQ₁_sub : (Q₁ : Matrix n n ℝ).submatrix id e = Matrix.fromCols BU BK := by
      change ((Matrix.fromCols BU BK).submatrix id e.symm).submatrix id e = _
      ext; simp
    let fE : U →ₗ[ℝ] R_E := E.mulVecLin.restrict (p := U) (q := R_E) fun x _ ↦ ⟨x, rfl⟩
    have hfE_bij : Function.Bijective fE := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨y, x, hx⟩ ↦ ?_⟩
      · have hsub : (x - y : U).1 ∈ U ⊓ K := by
          refine ⟨(x - y).2, LinearMap.mem_ker.mpr ?_⟩
          rw [Submodule.coe_sub, map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        rw [hUK'.inf_eq_bot, Submodule.mem_bot] at hsub
        exact Subtype.ext (sub_eq_zero.mp hsub)
      · obtain ⟨u, hu, k, hk, rfl⟩ :=
          Submodule.mem_sup.mp (hUK'.sup_eq_top ▸ Submodule.mem_top : x ∈ U ⊔ K)
        refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
        change E.mulVecLin u = y
        rw [← hx, map_add, LinearMap.mem_ker.mp hk, add_zero]
    let bRE : Module.Basis (Fin r) ℝ R_E := bU.map (LinearEquiv.ofBijective fE hfE_bij)
    let fA : K →ₗ[ℝ] AK := A.mulVecLin.restrict (p := K) (q := AK) fun x hx ↦ ⟨x, hx, rfl⟩
    have hfA_surj : Function.Surjective fA := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    have hfA_bij : Function.Bijective fA :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_AK.symm).mpr hfA_surj,
        hfA_surj⟩
    let bAK : Module.Basis (Fin d) ℝ AK := bK.map (LinearEquiv.ofBijective fA hfA_bij)
    let BRE : Matrix n (Fin r) ℝ := Matrix.of fun i j ↦ (bRE j : n → ℝ) i
    let BAK : Matrix n (Fin d) ℝ := Matrix.of fun i j ↦ (bAK j : n → ℝ) i
    have hBRE_eq : BRE = E * BU := by
      ext i j
      change (E *ᵥ (bU j : n → ℝ)) i = (E * BU) i j
      simp [BU, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hBAK_eq : BAK = A * BK := by
      ext i j
      change (A *ᵥ (bK j : n → ℝ)) i = (A * BK) i j
      simp [BK, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hEBK_zero : E * BK = 0 := by
      ext i j
      have hj : E *ᵥ (bK j : n → ℝ) = 0 := LinearMap.mem_ker.mp (bK j).2
      simpa [BK, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hj i
    have hS_out_unit : IsUnit ((Matrix.fromCols BRE BAK).submatrix id e.symm) :=
      isUnit_fromCols_basis_submatrix hCompl_out bRE bAK e
    let S_out : (Matrix n n ℝ)ˣ := hS_out_unit.unit
    have hS_out_sub : (S_out : Matrix n n ℝ).submatrix id e = Matrix.fromCols BRE BAK := by
      change ((Matrix.fromCols BRE BAK).submatrix id e.symm).submatrix id e = _
      ext; simp
    let P : (Matrix n n ℝ)ˣ := S_out⁻¹
    have hPS_id : (P : Matrix n n ℝ).submatrix e id * (S_out : Matrix n n ℝ).submatrix id e = 1 :=
      by
      rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, Units.inv_mul,
        Matrix.submatrix_one_equiv]
    have hPEQ₁ : ((P : Matrix n n ℝ) * E * (Q₁ : Matrix n n ℝ)).submatrix e e =
        Matrix.fromBlocks 1 0 0 0 := by
      have h1 : ((P : Matrix n n ℝ) * E * (Q₁ : Matrix n n ℝ)).submatrix e e =
          (P : Matrix n n ℝ).submatrix e id * (E * (Q₁ : Matrix n n ℝ).submatrix id e) := by
        have hsub : (E * (Q₁ : Matrix n n ℝ)).submatrix id e =
            E * (Q₁ : Matrix n n ℝ).submatrix id e := by ext; simp [Matrix.mul_apply]
        rw [Matrix.mul_assoc, Matrix.submatrix_mul _ _ e id e Function.bijective_id, hsub]
      have h2 : E * (Q₁ : Matrix n n ℝ).submatrix id e =
          (S_out : Matrix n n ℝ).submatrix id e *
            Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 (0 : Matrix (Fin d) (Fin d) ℝ) :=
        by
        rw [hQ₁_sub, hS_out_sub, Matrix.mul_fromCols, ← hBRE_eq, hEBK_zero]
        ext _ (_ | _) <;> simp [Matrix.fromCols_mul_fromBlocks]
      rw [h1, h2, ← Matrix.mul_assoc, hPS_id, Matrix.one_mul]
    let M_PAQ₁ : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ :=
      ((P : Matrix n n ℝ) * A * (Q₁ : Matrix n n ℝ)).submatrix e e
    have hmul_inr : M_PAQ₁ * Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 1 =
        Matrix.fromBlocks 0 0 0 1 := by
      have h1 : M_PAQ₁ =
          (P : Matrix n n ℝ).submatrix e id * (A * (Q₁ : Matrix n n ℝ).submatrix id e) := by
        have hsub : (A * (Q₁ : Matrix n n ℝ)).submatrix id e =
            A * (Q₁ : Matrix n n ℝ).submatrix id e := by ext; simp [Matrix.mul_apply]
        dsimp only [M_PAQ₁]
        rw [Matrix.mul_assoc, Matrix.submatrix_mul _ _ e id e Function.bijective_id, hsub]
      have hcol : (S_out : Matrix n n ℝ).submatrix id e *
          Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) (0 : Matrix (Fin r) (Fin d) ℝ)
            (0 : Matrix (Fin d) (Fin r) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.fromCols (0 : Matrix n (Fin r) ℝ) BAK := by
        rw [hS_out_sub]; ext _ (_ | _) <;> simp [Matrix.fromCols_mul_fromBlocks]
      rw [h1, hQ₁_sub, Matrix.mul_fromCols]
      have hAB : Matrix.fromCols (A * BU) (A * BK) *
          Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.fromCols 0 BAK := by
        rw [← hBAK_eq]; ext _ (_ | _) <;> simp [Matrix.fromCols_mul_fromBlocks]
      rw [Matrix.mul_assoc, hAB, ← hcol, ← Matrix.mul_assoc, hPS_id, Matrix.one_mul]
    have hPAQ₁_right (i : Fin r ⊕ Fin d) (j : Fin d) :
        M_PAQ₁ i (Sum.inr j) = (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ)
          (0 : Matrix (Fin r) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin r) ℝ)
          (1 : Matrix (Fin d) (Fin d) ℝ)) i (Sum.inr j) := by
      have hentry := congrFun (congrFun hmul_inr i) (Sum.inr j)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hentry
    let W : Matrix (Fin r) (Fin r) ℝ := M_PAQ₁.toBlocks₁₁
    let A₂₁ : Matrix (Fin d) (Fin r) ℝ := M_PAQ₁.toBlocks₂₁
    have hM_PAQ₁_eq : M_PAQ₁ = Matrix.fromBlocks W 0 A₂₁ 1 := by
      ext (i | i) (j | j)
      · rfl
      · simpa using hPAQ₁_right (Sum.inl i) j
      · rfl
      · simpa using hPAQ₁_right (Sum.inr i) j
    let T_u : (Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℝ)ˣ :=
      ⟨Matrix.fromBlocks 1 0 (-A₂₁) 1, Matrix.fromBlocks 1 0 A₂₁ 1,
       by simp [Matrix.fromBlocks_multiply],
       by simp [Matrix.fromBlocks_multiply]⟩
    obtain ⟨Q₂, hQ₂_sub, _⟩ := units_of_submatrix_equiv e T_u
    let Q : (Matrix n n ℝ)ˣ := Q₁ * Q₂
    refine isIndexAtMostOne_iff.mpr ⟨r, d, e, P, Q, W, ?_, ?_⟩
    · have hmul : (P : Matrix n n ℝ) * E * (Q : Matrix n n ℝ) =
          ((P : Matrix n n ℝ) * E * (Q₁ : Matrix n n ℝ)) * (Q₂ : Matrix n n ℝ) := by
        simp only [Q, Units.val_mul, Matrix.mul_assoc]
      rw [hmul, ← Matrix.submatrix_mul_equiv _ _ e e e, hPEQ₁, hQ₂_sub]
      simp [T_u, Matrix.fromBlocks_multiply]
    · have hmul : (P : Matrix n n ℝ) * A * (Q : Matrix n n ℝ) =
          ((P : Matrix n n ℝ) * A * (Q₁ : Matrix n n ℝ)) * (Q₂ : Matrix n n ℝ) := by
        simp only [Q, Units.val_mul, Matrix.mul_assoc]
      rw [hmul, ← Matrix.submatrix_mul_equiv _ _ e e e]
      change M_PAQ₁ * (Q₂ : Matrix n n ℝ).submatrix e e = _
      rw [hM_PAQ₁_eq, hQ₂_sub]
      simp [T_u, Matrix.fromBlocks_multiply]

/-! ### 3. Column-orthonormal basis matrices $\mathcal{S}_\infty(M)$, $\mathcal{R}(M)$ and
column-range invariance -/

/-- A real matrix `U : Matrix p k ℝ` is **column-orthonormal** if $U^\top U = I_k$. -/
def IsColOrthonormal {p k : Type*} [Fintype p] [DecidableEq k] (U : Matrix p k ℝ) : Prop :=
  Uᵀ * U = 1

/-- Definitional unfolding of `IsColOrthonormal`. -/
theorem isColOrthonormal_def {p k : Type*} [Fintype p] [DecidableEq k] (U : Matrix p k ℝ) :
    IsColOrthonormal U ↔ Uᵀ * U = 1 := Iff.rfl

/-- Simp characterization of `IsColOrthonormal`. -/
@[simp, grind =] theorem isColOrthonormal_iff {p k : Type*} [Fintype p] [DecidableEq k]
    {U : Matrix p k ℝ} : IsColOrthonormal U ↔ Uᵀ * U = 1 := Iff.rfl

/-- A column-orthonormal matrix has injective matrix-vector multiplication. -/
theorem IsColOrthonormal.mulVec_injective {p k : Type*} [Fintype p] [Fintype k] [DecidableEq k]
    {U : Matrix p k ℝ} (hU : IsColOrthonormal U) : Function.Injective U.mulVec := by
  intro x y hxy
  have hU1 : Uᵀ * U = 1 := hU
  calc x = (1 : Matrix k k ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (Uᵀ * U) *ᵥ x := by rw [hU1]
    _ = Uᵀ *ᵥ (U *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = (Uᵀ * U) *ᵥ y := Matrix.mulVec_mulVec y Uᵀ U
    _ = (1 : Matrix k k ℝ) *ᵥ y := by rw [hU1]
    _ = y := Matrix.one_mulVec y

/-- A column-orthonormal matrix `U : Matrix p k ℝ` has full column rank `Fintype.card k`. -/
theorem IsColOrthonormal.rank_eq_card {p k : Type*} [Fintype p] [Fintype k] [DecidableEq k]
    {U : Matrix p k ℝ} (hU : IsColOrthonormal U) : U.rank = Fintype.card k :=
  (Matrix.rank_eq_card_iff_mulVec_injective U).mpr hU.mulVec_injective

/-- `K : Matrix q k ℝ` is a **column-orthonormal right-nullspace basis** ($\mathcal{S}_\infty(M)$)
of `M : Matrix p q ℝ` if `K` is column-orthonormal and its column space equals $\ker M$. -/
def IsRightNullBasis {p q k : Type*} [Fintype q] [Fintype k] [DecidableEq k]
    (M : Matrix p q ℝ) (K : Matrix q k ℝ) : Prop :=
  IsColOrthonormal K ∧ LinearMap.range K.mulVecLin = LinearMap.ker M.mulVecLin

/-- Definitional unfolding of `IsRightNullBasis`. -/
theorem isRightNullBasis_def {p q k : Type*} [Fintype q] [Fintype k] [DecidableEq k]
    (M : Matrix p q ℝ) (K : Matrix q k ℝ) :
    IsRightNullBasis M K ↔
      IsColOrthonormal K ∧ LinearMap.range K.mulVecLin = LinearMap.ker M.mulVecLin := Iff.rfl

/-- Simp characterization of `IsRightNullBasis`. -/
@[simp, grind =] theorem isRightNullBasis_iff {p q k : Type*} [Fintype q] [Fintype k]
    [DecidableEq k] {M : Matrix p q ℝ} {K : Matrix q k ℝ} :
    IsRightNullBasis M K ↔
      Kᵀ * K = 1 ∧ LinearMap.range K.mulVecLin = LinearMap.ker M.mulVecLin := by
  rw [isRightNullBasis_def, isColOrthonormal_iff]

/-- If `K` is a right-nullspace basis of `M`, then `M * K = 0`. -/
theorem IsRightNullBasis.mul_eq_zero {p q k : Type*} [Fintype q] [Fintype k]
    [DecidableEq k] {M : Matrix p q ℝ} {K : Matrix q k ℝ} (hK : IsRightNullBasis M K) :
    M * K = 0 := by
  ext i j
  have hmem : K.col j ∈ LinearMap.ker M.mulVecLin := by
    rw [← hK.2]
    exact Matrix.col_mem_range_mulVecLin K j
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hmem i

/-- `R_M : Matrix p k ℝ` is a **column-orthonormal range basis** ($\mathcal{R}(M)$) of
`M : Matrix p q ℝ` if `R_M` is column-orthonormal and its column space equals $\mathrm{range}(M)$.
-/
def IsRangeBasis {p q k : Type*} [Fintype p] [Fintype q] [Fintype k] [DecidableEq k]
    (M : Matrix p q ℝ) (R_M : Matrix p k ℝ) : Prop :=
  IsColOrthonormal R_M ∧ LinearMap.range R_M.mulVecLin = LinearMap.range M.mulVecLin

/-- Definitional unfolding of `IsRangeBasis`. -/
theorem isRangeBasis_def {p q k : Type*} [Fintype p] [Fintype q] [Fintype k] [DecidableEq k]
    (M : Matrix p q ℝ) (R_M : Matrix p k ℝ) :
    IsRangeBasis M R_M ↔
      IsColOrthonormal R_M ∧ LinearMap.range R_M.mulVecLin = LinearMap.range M.mulVecLin :=
  Iff.rfl

/-- Simp characterization of `IsRangeBasis`. -/
@[simp, grind =] theorem isRangeBasis_iff {p q k : Type*} [Fintype p] [Fintype q] [Fintype k]
    [DecidableEq k] {M : Matrix p q ℝ} {R_M : Matrix p k ℝ} :
    IsRangeBasis M R_M ↔
      R_Mᵀ * R_M = 1 ∧ LinearMap.range R_M.mulVecLin = LinearMap.range M.mulVecLin := by
  rw [isRangeBasis_def, isColOrthonormal_iff]

lemma finrank_comap_euclideanSpace {q : Type*} (S : Submodule ℝ (q → ℝ)) :
    Module.finrank ℝ (S.comap (WithLp.linearEquiv 2 ℝ (q → ℝ)).toLinearMap) =
      Module.finrank ℝ S := by
  rw [Submodule.comap_equiv_eq_map_symm (WithLp.linearEquiv 2 ℝ (q → ℝ)) S,
    LinearEquiv.finrank_map_eq]

/-- Canonical column-orthonormal basis matrix for any submodule `S : Submodule ℝ (q → ℝ)`,
obtained by pulling `S` back to `EuclideanSpace ℝ q` and extracting `stdOrthonormalBasis`. -/
noncomputable def subspaceBasisMatrix {q : Type*} [Fintype q] (S : Submodule ℝ (q → ℝ)) :
    Matrix q (Fin (Module.finrank ℝ S)) ℝ :=
  Matrix.of fun i j ↦
    (WithLp.linearEquiv 2 ℝ (q → ℝ))
      ((stdOrthonormalBasis ℝ (S.comap (WithLp.linearEquiv 2 ℝ (q → ℝ)).toLinearMap))
        (Fin.cast (finrank_comap_euclideanSpace S).symm j)).1 i

/-- Definitional unfolding of `subspaceBasisMatrix`. -/
theorem subspaceBasisMatrix_def {q : Type*} [Fintype q] (S : Submodule ℝ (q → ℝ)) :
    subspaceBasisMatrix S =
      Matrix.of fun i j ↦
        (WithLp.linearEquiv 2 ℝ (q → ℝ))
          ((stdOrthonormalBasis ℝ (S.comap (WithLp.linearEquiv 2 ℝ (q → ℝ)).toLinearMap))
            (Fin.cast (finrank_comap_euclideanSpace S).symm j)).1 i := rfl

/-- Entrywise evaluation of `subspaceBasisMatrix`. -/
@[simp, grind =] theorem subspaceBasisMatrix_apply {q : Type*} [Fintype q]
    (S : Submodule ℝ (q → ℝ)) (i : q) (j : Fin (Module.finrank ℝ S)) :
    subspaceBasisMatrix S i j =
      (WithLp.linearEquiv 2 ℝ (q → ℝ))
        ((stdOrthonormalBasis ℝ (S.comap (WithLp.linearEquiv 2 ℝ (q → ℝ)).toLinearMap))
          (Fin.cast (finrank_comap_euclideanSpace S).symm j)).1 i := rfl

/-- `subspaceBasisMatrix S` is column-orthonormal and spans `S`. -/
theorem isColOrthonormal_and_range_subspaceBasisMatrix {q : Type*} [Fintype q]
    (S : Submodule ℝ (q → ℝ)) :
    IsColOrthonormal (subspaceBasisMatrix S) ∧
      LinearMap.range (subspaceBasisMatrix S).mulVecLin = S := by
  let eL : EuclideanSpace ℝ q ≃ₗ[ℝ] (q → ℝ) := WithLp.linearEquiv 2 ℝ (q → ℝ)
  let SE : Submodule ℝ (EuclideanSpace ℝ q) := S.comap eL.toLinearMap
  let b : OrthonormalBasis (Fin (Module.finrank ℝ SE)) ℝ SE := stdOrthonormalBasis ℝ SE
  have hfin : Module.finrank ℝ SE = Module.finrank ℝ S := finrank_comap_euclideanSpace S
  have hon : Orthonormal ℝ b := b.orthonormal
  refine ⟨?_, ?_⟩
  · rw [isColOrthonormal_iff]
    ext j₁ j₂
    have hinner := orthonormal_iff_ite.mp hon (Fin.cast hfin.symm j₁) (Fin.cast hfin.symm j₂)
    have hsum : inner ℝ (b (Fin.cast hfin.symm j₁)) (b (Fin.cast hfin.symm j₂)) =
        ∑ i : q, subspaceBasisMatrix S i j₁ * subspaceBasisMatrix S i j₂ := by
      change inner ℝ (b (Fin.cast hfin.symm j₁)).1 (b (Fin.cast hfin.symm j₂)).1 = _
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((b (Fin.cast hfin.symm j₂)).1 i) * ((b (Fin.cast hfin.symm j₁)).1 i) =
        subspaceBasisMatrix S i j₁ * subspaceBasisMatrix S i j₂
      rw [mul_comm]; rfl
    have hite : (if Fin.cast hfin.symm j₁ = Fin.cast hfin.symm j₂ then (1 : ℝ) else 0) =
        (1 : Matrix (Fin (Module.finrank ℝ S)) (Fin (Module.finrank ℝ S)) ℝ) j₁ j₂ := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hsum] at hinner
    simpa [Matrix.mul_apply] using hinner.trans hite
  · refine le_antisymm ?_ ?_
    · rw [Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
      intro j
      exact (b (Fin.cast hfin.symm j)).2
    · intro x hx
      have hxE : eL.symm x ∈ SE := by
        change eL (eL.symm x) ∈ S
        simpa using hx
      let c := b.toBasis.equivFun ⟨eL.symm x, hxE⟩
      refine ⟨fun j ↦ c (Fin.cast hfin.symm j), ?_⟩
      have hrepr := b.toBasis.sum_equivFun ⟨eL.symm x, hxE⟩
      have hval := congrArg (fun u : SE ↦ eL u.1) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
        LinearEquiv.apply_symm_apply] at hval
      ext i
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← hval, Finset.sum_apply]
      refine ((Fin.castOrderIso hfin.symm).toEquiv.sum_comp
        (fun k ↦ eL (b k).1 i * c k)).trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c, mul_comm]

/-- Canonical column-orthonormal right-nullspace basis matrix $\mathcal{S}_\infty(M)$ of
`M : Matrix p q ℝ`. -/
noncomputable def rightNullBasis {p q : Type*} [Fintype q] (M : Matrix p q ℝ) :
    Matrix q (Fin (Module.finrank ℝ (LinearMap.ker M.mulVecLin))) ℝ :=
  subspaceBasisMatrix (LinearMap.ker M.mulVecLin)

/-- Definitional unfolding of `rightNullBasis`. -/
theorem rightNullBasis_def {p q : Type*} [Fintype q] (M : Matrix p q ℝ) :
    rightNullBasis M = subspaceBasisMatrix (LinearMap.ker M.mulVecLin) := rfl

/-- Entrywise evaluation of `rightNullBasis`. -/
@[simp, grind =] theorem rightNullBasis_apply {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) (i : q) (j : Fin (Module.finrank ℝ (LinearMap.ker M.mulVecLin))) :
    rightNullBasis M i j = subspaceBasisMatrix (LinearMap.ker M.mulVecLin) i j := rfl

/-- `rightNullBasis M` satisfies `IsRightNullBasis M (rightNullBasis M)`. -/
theorem isRightNullBasis_rightNullBasis {p q : Type*} [Fintype q] (M : Matrix p q ℝ) :
    IsRightNullBasis M (rightNullBasis M) :=
  isColOrthonormal_and_range_subspaceBasisMatrix (LinearMap.ker M.mulVecLin)

/-- `rightNullBasis M` is column-orthonormal. -/
@[simp, grind =] theorem transpose_mul_rightNullBasis {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) : (rightNullBasis M)ᵀ * rightNullBasis M = 1 :=
  (isRightNullBasis_rightNullBasis M).1

/-- The column space of `rightNullBasis M` equals `LinearMap.ker M.mulVecLin`. -/
@[simp, grind =] theorem range_rightNullBasis {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) :
    LinearMap.range (rightNullBasis M).mulVecLin = LinearMap.ker M.mulVecLin :=
  (isRightNullBasis_rightNullBasis M).2

/-- Multiplying `M` on the right by `rightNullBasis M` yields zero. -/
@[simp, grind =] theorem mul_rightNullBasis {p q : Type*} [Fintype q]
    (M : Matrix p q ℝ) : M * rightNullBasis M = 0 :=
  (isRightNullBasis_rightNullBasis M).mul_eq_zero

/-- Canonical column-orthonormal range basis matrix $\mathcal{R}(M)$ of `M : Matrix p q ℝ`. -/
noncomputable def rangeBasis {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) :
    Matrix p (Fin (Module.finrank ℝ (LinearMap.range M.mulVecLin))) ℝ :=
  subspaceBasisMatrix (LinearMap.range M.mulVecLin)

/-- Definitional unfolding of `rangeBasis`. -/
theorem rangeBasis_def {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) :
    rangeBasis M = subspaceBasisMatrix (LinearMap.range M.mulVecLin) := rfl

/-- Entrywise evaluation of `rangeBasis`. -/
@[simp, grind =] theorem rangeBasis_apply {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (i : p) (j : Fin (Module.finrank ℝ (LinearMap.range M.mulVecLin))) :
    rangeBasis M i j = subspaceBasisMatrix (LinearMap.range M.mulVecLin) i j := rfl

/-- `rangeBasis M` satisfies `IsRangeBasis M (rangeBasis M)`. -/
theorem isRangeBasis_rangeBasis {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℝ) :
    IsRangeBasis M (rangeBasis M) :=
  isColOrthonormal_and_range_subspaceBasisMatrix (LinearMap.range M.mulVecLin)

/-- `rangeBasis M` is column-orthonormal. -/
@[simp, grind =] theorem transpose_mul_rangeBasis {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : (rangeBasis M)ᵀ * rangeBasis M = 1 :=
  (isRangeBasis_rangeBasis M).1

/-- The column space of `rangeBasis M` equals `LinearMap.range M.mulVecLin`. -/
@[simp, grind =] theorem range_rangeBasis {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    LinearMap.range (rangeBasis M).mulVecLin = LinearMap.range M.mulVecLin :=
  (isRangeBasis_rangeBasis M).2

/-- The column space of `Matrix.fromCols A B` is the supremum of the column spaces of `A` and `B`.
-/
theorem range_mulVecLin_fromCols {K p q₁ q₂ : Type*} [Field K] [Fintype q₁] [Fintype q₂]
    (A : Matrix p q₁ K) (B : Matrix p q₂ K) :
    LinearMap.range (Matrix.fromCols A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (_ | _) <;> rfl
    rw [Matrix.mulVecLin_apply, hx, Matrix.fromCols_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨x ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right ⟨x ∘ Sum.inr, rfl⟩)
  · rintro _ ⟨u, rfl⟩
    exact ⟨Sum.elim u 0, by simp [Matrix.fromCols_mulVec]⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨Sum.elim 0 v, by simp [Matrix.fromCols_mulVec]⟩

/-- Left multiplication preserves equality of column spaces. -/
theorem range_mulVecLin_mul_eq_of_range_eq {K p q k₁ k₂ : Type*} [Field K] [Fintype q]
    [Fintype k₁] [Fintype k₂] (Y : Matrix p q K) {M₁ : Matrix q k₁ K} {M₂ : Matrix q k₂ K}
    (h : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) :
    LinearMap.range (Y * M₁).mulVecLin = LinearMap.range (Y * M₂).mulVecLin := by
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp, h]

/-- Two matrices over a field with equal column spaces have equal rank. -/
theorem rank_eq_of_range_eq {K p q₁ q₂ : Type*} [Field K] [Fintype q₁] [Fintype q₂]
    {M₁ : Matrix p q₁ K} {M₂ : Matrix p q₂ K}
    (h : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) :
    M₁.rank = M₂.rank := by
  rw [Matrix.rank, Matrix.rank, h]

/-- Replacing either block of `Matrix.fromCols` by a matrix with the same column space preserves
the column space and rank. -/
theorem rank_fromCols_congr {K p q₁ q₁' q₂ q₂' : Type*} [Field K]
    [Fintype q₁] [Fintype q₁'] [Fintype q₂] [Fintype q₂']
    {A : Matrix p q₁ K} {A' : Matrix p q₁' K} {B : Matrix p q₂ K} {B' : Matrix p q₂' K}
    (hA : LinearMap.range A.mulVecLin = LinearMap.range A'.mulVecLin)
    (hB : LinearMap.range B.mulVecLin = LinearMap.range B'.mulVecLin) :
    (Matrix.fromCols A B).rank = (Matrix.fromCols A' B').rank := by
  apply rank_eq_of_range_eq
  rw [range_mulVecLin_fromCols, range_mulVecLin_fromCols, hA, hB]

/-- Replacing `K` by `K'` with the same column space preserves `(Matrix.fromCols X (Y * K)).rank`.
-/
theorem rank_fromCols_mul_congr_right {F p q r k₁ k₂ : Type*} [Field F]
    [Fintype q] [Fintype r] [Fintype k₁] [Fintype k₂]
    (X : Matrix p q F) (Y : Matrix p r F) {K₁ : Matrix r k₁ F} {K₂ : Matrix r k₂ F}
    (hK : LinearMap.range K₁.mulVecLin = LinearMap.range K₂.mulVecLin) :
    (Matrix.fromCols X (Y * K₁)).rank = (Matrix.fromCols X (Y * K₂)).rank :=
  rank_fromCols_congr rfl (range_mulVecLin_mul_eq_of_range_eq Y hK)

/-- **Rank characterization of index at most one** for any right-nullspace basis `K` of `E`. -/
theorem IsRightNullBasis.isIndexAtMostOne_iff_rank_fromCols
    {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {E A : Matrix n n ℝ} {K : Matrix n k ℝ} (hK : IsRightNullBasis E K) :
    IsIndexAtMostOne E A ↔ (Matrix.fromCols E (A * K)).rank = Fintype.card n := by
  rw [isIndexAtMostOne_iff_sup_range_map_ker]
  have hAK : LinearMap.range (A * K).mulVecLin =
      Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin) := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hK.2]
  have hrange : LinearMap.range (Matrix.fromCols E (A * K)).mulVecLin =
      LinearMap.range E.mulVecLin ⊔ Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin) := by
    rw [range_mulVecLin_fromCols, hAK]
  rw [← hrange, Matrix.rank]
  refine ⟨fun htop ↦ ?_, fun hcard ↦ ?_⟩
  · rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
  · exact Submodule.eq_top_of_finrank_eq
      (hcard.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)

/-- **Rank characterization of index at most one** via the canonical right-nullspace basis
`rightNullBasis E`. -/
theorem isIndexAtMostOne_iff_rank_fromCols_rightNullBasis
    {n : Type*} [Fintype n] [DecidableEq n] {E A : Matrix n n ℝ} :
    IsIndexAtMostOne E A ↔
      (Matrix.fromCols E (A * rightNullBasis E)).rank = Fintype.card n :=
  (isRightNullBasis_rightNullBasis E).isIndexAtMostOne_iff_rank_fromCols

end Papers.arxiv_2406_08994

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mircea Neagu and Elena Ovsiyuk, "A note on the Jacobi stability of dynamical systems via
Lagrange geometry and KCC theory", arXiv:2401.06695v1,
https://arxiv.org/abs/2401.06695. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2401_06695.LeastSquaresKCC

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Jacobi Stability and Instability Criteria for Dynamical Systems

Formalization of the KCC Jacobi stability criterion and Theorem 1 of Mircea Neagu and Elena
Ovsiyuk, *A note on the Jacobi stability of dynamical systems via Lagrange geometry and KCC theory*
(`arXiv:2401.06695v1`, `main.tex:164-186`).

A real matrix `P` is Jacobi stable (`IsMatrixJacobiStable P`) when every complex eigenvalue `μ` of
`P` satisfies `μ.re < 0`. A dynamical system `dx / dt = X(x)` is Jacobi stable (`IsJacobiStable X`)
when the canonical KCC deviation curvature tensor `deviationTensor X x y` is Jacobi stable for all
`(x, y)`.

We formalize both:
1. The paper's skew-symmetry/odd-dimension argument applied to `paperDeviationTensor`
   (`main.tex:178-186`): when `Odd n` and `\mathcal{E}` is skew-symmetric,
   `paperDeviationTensor` is skew-symmetric and therefore has determinant `0` and eigenvalue `0`,
   hence is not Jacobi stable (`not_isPaperDeviationJacobiStable_of_odd_of_skew`).
2. The true unconditional theorem for the canonical KCC `deviationTensor`
   (`not_isJacobiStableAt_of_skew`, `not_isJacobiStable_of_skew`,
   `jacobi_unstable_of_odd_dim_of_skew`): whenever `n ≥ 1` (`NeZero n`), `X` is `C^2` at `x`, and
   `firstInvariantMatrix X x y` is skew-symmetric, `deviationTensor X x y` fails Jacobi stability
   (even though `deviationTensor X x y` is symmetric and may have nonzero determinant, as shown in
   `Counterexamples.lean`).

## Main declarations

- `Papers.arxiv_2401_06695.IsMatrixJacobiStable`, `Papers.arxiv_2401_06695.IsJacobiStableAt`,
  `Papers.arxiv_2401_06695.IsJacobiStable`,
  `Papers.arxiv_2401_06695.IsJacobiStableAlongSolutions`,
  `Papers.arxiv_2401_06695.IsPaperDeviationJacobiStable`.
- `Papers.arxiv_2401_06695.hasEigenvalue_zero_of_det_eq_zero`,
  `Papers.arxiv_2401_06695.not_isMatrixJacobiStable_of_det_eq_zero`,
  `Papers.arxiv_2401_06695.not_isMatrixJacobiStable_of_skew_of_odd`,
  `Papers.arxiv_2401_06695.isMatrixJacobiStable_diagonal_iff`.
- `Papers.arxiv_2401_06695.dotProduct_mulVec_neg_of_isSymm_of_isMatrixJacobiStable`.
- `Papers.arxiv_2401_06695.paperDeviationTensor_isSkew_of_skew`,
  `Papers.arxiv_2401_06695.det_paperDeviationTensor_eq_zero_of_odd_of_skew`,
  `Papers.arxiv_2401_06695.not_isPaperDeviationJacobiStable_of_odd_of_skew`.
- `Papers.arxiv_2401_06695.not_isJacobiStableAt_of_skew`,
  `Papers.arxiv_2401_06695.not_isJacobiStable_of_skew`,
  `Papers.arxiv_2401_06695.not_isJacobiStableAlongSolutions_of_skew`,
  `Papers.arxiv_2401_06695.jacobi_unstable_of_odd_dim_of_skew`.

## Source correspondence

From `main.tex` (`arXiv:2401.06695v1`):
- Jacobi stability definition (`main.tex:164-170`): `Papers.arxiv_2401_06695.IsMatrixJacobiStable`,
  `Papers.arxiv_2401_06695.IsJacobiStable`,
  `Papers.arxiv_2401_06695.IsJacobiStableAlongSolutions`,
  `Papers.arxiv_2401_06695.IsPaperDeviationJacobiStable`.
- Theorem 1 (`main.tex:172-175`): `Papers.arxiv_2401_06695.jacobi_unstable_of_odd_dim_of_skew`,
  generalized by `Papers.arxiv_2401_06695.not_isJacobiStableAt_of_skew` and
  `Papers.arxiv_2401_06695.not_isJacobiStable_of_skew` to all dimensions `n ≥ 1`.
- Paper's proof mechanism (`main.tex:177-186`):
  `Papers.arxiv_2401_06695.paperDeviationTensor_isSkew_of_skew`,
  `Papers.arxiv_2401_06695.det_paperDeviationTensor_eq_zero_of_odd_of_skew`,
  `Papers.arxiv_2401_06695.not_isPaperDeviationJacobiStable_of_odd_of_skew`.
  See `README.md#formalization-notes` and `Papers/arxiv_2401_06695/Counterexamples.lean` for
  formalization notes on the proof of Theorem 1.
-/

@[expose] public section

open Filter Matrix Module
open scoped ContDiff

namespace Papers.arxiv_2401_06695

section MatrixJacobiStability

variable {n : ℕ}

/-- A real `n × n` matrix `P` is **Jacobi stable** if every complex eigenvalue `μ` of `P` has
strictly negative real part `μ.re < 0`. -/
def IsMatrixJacobiStable (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) μ → μ.re < 0

/-- Definitional formula for `Papers.arxiv_2401_06695.IsMatrixJacobiStable`. -/
theorem isMatrixJacobiStable_def (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixJacobiStable P =
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) μ →
        μ.re < 0) := rfl

/-- Characterization of `Papers.arxiv_2401_06695.IsMatrixJacobiStable`. -/
@[simp, grind =]
theorem isMatrixJacobiStable_iff (P : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixJacobiStable P ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) μ →
        μ.re < 0 := Iff.rfl

private lemma hasEigenvalue_iff_isRoot_charpoly (P : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) μ ↔
      (P.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

/-- If `P.det = 0`, then `0 : ℂ` is an eigenvalue of `P.map (algebraMap ℝ ℂ)`. -/
theorem hasEigenvalue_zero_of_det_eq_zero {P : Matrix (Fin n) (Fin n) ℝ} (hdet : P.det = 0) :
    Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) 0 := by
  rw [hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin n) (0 : ℂ) - P.map (algebraMap ℝ ℂ) =
      -(P.map (algebraMap ℝ ℂ)) := by
    simp
  rw [hmat, Matrix.det_neg]
  change (-1) ^ Fintype.card (Fin n) * ((algebraMap ℝ ℂ).mapMatrix P).det = 0
  rw [← RingHom.map_det, hdet, map_zero, mul_zero]

/-- A matrix with zero determinant is not Jacobi stable. -/
theorem not_isMatrixJacobiStable_of_det_eq_zero {P : Matrix (Fin n) (Fin n) ℝ}
    (hdet : P.det = 0) : ¬ IsMatrixJacobiStable P := by
  intro h
  have hlt := h 0 (hasEigenvalue_zero_of_det_eq_zero hdet)
  simp at hlt

/-- Any odd-dimensional real skew-symmetric matrix (`Pᵀ = -P`) is not Jacobi stable. -/
theorem not_isMatrixJacobiStable_of_skew_of_odd {P : Matrix (Fin n) (Fin n) ℝ}
    (hodd : Odd n) (hskew : Pᵀ = -P) : ¬ IsMatrixJacobiStable P := by
  have h2 : ∀ r : ℝ, r + r = 0 → r = 0 := fun r hr ↦ by linarith
  have hcard : Odd (Fintype.card (Fin n)) := by simpa using hodd
  exact not_isMatrixJacobiStable_of_det_eq_zero
    (Matrix.det_eq_zero_of_transpose_eq_neg_of_odd h2 hskew hcard)

/-- Real symmetric matrices whose complex eigenvalues all have strictly negative real part are
negative definite (`(-P).PosDef`), so `vᵀ P v < 0` for all `v ≠ 0`. -/
theorem isMatrixJacobiStable_neg_posDef {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hstab : IsMatrixJacobiStable P) : (-P).PosDef := by
  have hHerm : P.IsHermitian := by simpa [Matrix.IsHermitian] using hP.eq
  have hnegHerm : (-P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hHerm.eq]
  rw [hnegHerm.posDef_iff_eigenvalues_pos]
  intro i
  have hev_neg : Module.End.HasEigenvalue (Matrix.toLin' ((-P).map (algebraMap ℝ ℂ)))
      (hnegHerm.eigenvalues i : ℂ) := by
    let v : Fin n → ℂ := fun j ↦ ((hnegHerm.eigenvectorBasis i) j : ℂ)
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv_real : hnegHerm.eigenvectorBasis i = 0 := by
        ext j
        have hj := congrFun h0 j
        exact Complex.ofReal_eq_zero.mp hj
      exact (hnegHerm.eigenvectorBasis.orthonormal.ne_zero i) hv_real
    have hmul : ((-P).map (algebraMap ℝ ℂ)) *ᵥ v = (hnegHerm.eigenvalues i : ℂ) • v := by
      have hreal := hnegHerm.mulVec_eigenvectorBasis i
      ext j
      have hj := congrFun hreal j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, v]
      have hcast : ∑ x : Fin n, (-P) j x * hnegHerm.eigenvectorBasis i x =
          hnegHerm.eigenvalues i * hnegHerm.eigenvectorBasis i j := by
        simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hj
      have hcastC := congrArg (fun r : ℝ ↦ (r : ℂ)) hcast
      push_cast at hcastC
      simpa using hcastC
    have hmem : v ∈ Module.End.eigenspace (Matrix.toLin' ((-P).map (algebraMap ℝ ℂ)))
        (hnegHerm.eigenvalues i : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]
      change ((-P).map (algebraMap ℝ ℂ)) *ᵥ v = (hnegHerm.eigenvalues i : ℂ) • v
      exact hmul
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    rw [hbot] at hmem
    exact hv_ne hmem
  have hev_P : Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ)))
      (-(hnegHerm.eigenvalues i : ℂ)) := by
    rw [hasEigenvalue_iff_isRoot_charpoly] at hev_neg ⊢
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hev_neg ⊢
    have hmat : Matrix.scalar (Fin n) (-(hnegHerm.eigenvalues i : ℂ)) -
          P.map (algebraMap ℝ ℂ) =
        -(Matrix.scalar (Fin n) (hnegHerm.eigenvalues i : ℂ) -
          (-P).map (algebraMap ℝ ℂ)) := by
      ext a b
      by_cases hab : a = b
      · simp [Matrix.scalar_apply, hab]
        ring
      · simp [Matrix.scalar_apply, hab]
    rw [hmat, Matrix.det_neg, hev_neg, mul_zero]
  have hlt := hstab (-(hnegHerm.eigenvalues i : ℂ)) hev_P
  simpa using hlt

/-- For a real symmetric Jacobi-stable matrix `P`, the quadratic form `v ⬝ᵥ (P *ᵥ v)` is
strictly negative for every nonzero `v : Fin n → ℝ`. -/
theorem dotProduct_mulVec_neg_of_isSymm_of_isMatrixJacobiStable {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (hstab : IsMatrixJacobiStable P) {v : Fin n → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (P *ᵥ v) < 0 := by
  have hneg := (isMatrixJacobiStable_neg_posDef hP hstab).dotProduct_mulVec_pos hv
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hneg
  linarith

/-- Characterization of Jacobi stability for diagonal matrices: `Matrix.diagonal d` is Jacobi
stable if and only if every diagonal entry satisfies `d i < 0`. -/
theorem isMatrixJacobiStable_diagonal_iff (d : Fin n → ℝ) :
    IsMatrixJacobiStable (Matrix.diagonal d) ↔ ∀ i : Fin n, d i < 0 := by
  rw [isMatrixJacobiStable_iff]
  have hmap : (Matrix.diagonal d).map (algebraMap ℝ ℂ) = Matrix.diagonal fun i ↦ (d i : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hmap, hasEigenvalue_toLin'_diagonal_iff]
  constructor
  · intro h i
    have hlt := h (d i : ℂ) ⟨i, rfl⟩
    simpa using hlt
  · rintro h μ ⟨i, rfl⟩
    simpa using h i

end MatrixJacobiStability

section SystemJacobiStability

variable {n : ℕ}

/-- Pointwise Jacobi stability at `(x, y)` for the canonical KCC deviation curvature tensor. -/
def IsJacobiStableAt (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMatrixJacobiStable (deviationTensor X x y)

/-- Definitional formula for `Papers.arxiv_2401_06695.IsJacobiStableAt`. -/
theorem isJacobiStableAt_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsJacobiStableAt X x y = IsMatrixJacobiStable (deviationTensor X x y) := rfl

/-- Characterization of `Papers.arxiv_2401_06695.IsJacobiStableAt`. -/
@[simp, grind =]
theorem isJacobiStableAt_iff (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsJacobiStableAt X x y ↔ IsMatrixJacobiStable (deviationTensor X x y) := Iff.rfl

/-- Global **Jacobi stability** of the dynamical system `dx/dt = X(x)`: the real parts of all
complex eigenvalues of the canonical deviation tensor `P(x, y)` are strictly negative everywhere. -/
def IsJacobiStable (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (deviationTensor X x y)

/-- Definitional formula for `Papers.arxiv_2401_06695.IsJacobiStable`. -/
theorem isJacobiStable_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsJacobiStable X =
      (∀ x y : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (deviationTensor X x y)) := rfl

/-- Characterization of `Papers.arxiv_2401_06695.IsJacobiStable`. -/
@[simp, grind =]
theorem isJacobiStable_iff (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsJacobiStable X ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (deviationTensor X x y) := Iff.rfl

/-- **Jacobi stability along solutions** of `dx/dt = X(x)`: the canonical deviation curvature
tensor `P(x, X(x))` is Jacobi stable for all `x`. -/
def IsJacobiStableAlongSolutions (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (deviationTensor X x (X x))

/-- Definitional formula for `Papers.arxiv_2401_06695.IsJacobiStableAlongSolutions`. -/
theorem isJacobiStableAlongSolutions_def
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsJacobiStableAlongSolutions X =
      (∀ x : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (deviationTensor X x (X x))) := rfl

/-- Characterization of `Papers.arxiv_2401_06695.IsJacobiStableAlongSolutions`. -/
@[simp, grind =]
theorem isJacobiStableAlongSolutions_iff
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsJacobiStableAlongSolutions X ↔
      ∀ x : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (deviationTensor X x (X x)) := Iff.rfl

/-- Jacobi stability predicate evaluated on the alternative deviation matrix
`paperDeviationTensor`. -/
def IsPaperDeviationJacobiStable (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (paperDeviationTensor X x y)

/-- Definitional formula for `Papers.arxiv_2401_06695.IsPaperDeviationJacobiStable`. -/
theorem isPaperDeviationJacobiStable_def
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPaperDeviationJacobiStable X =
      (∀ x y : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (paperDeviationTensor X x y)) := rfl

/-- Characterization of `Papers.arxiv_2401_06695.IsPaperDeviationJacobiStable`. -/
@[simp, grind =]
theorem isPaperDeviationJacobiStable_iff
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPaperDeviationJacobiStable X ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), IsMatrixJacobiStable (paperDeviationTensor X x y) :=
  Iff.rfl

/-! ### 1. Skew-Symmetry Criterion for `paperDeviationTensor` -/

/-- If `firstInvariantMatrix X x y` is skew-symmetric and `X` is `C^2` at `x`, then
`paperDeviationTensor X x y` is skew-symmetric. -/
theorem paperDeviationTensor_isSkew_of_skew
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x y : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x)
    (hskew : (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y) :
    (paperDeviationTensor X x y)ᵀ = -paperDeviationTensor X x y := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, paperDeviationTensor_apply,
    paperDeviationTensor_apply]
  have hE : firstInvariantMatrix X x y j i = -firstInvariantMatrix X x y i j := by
    have hij := congrFun (congrFun hskew i) j
    exact hij
  have hN (k : Fin n) :
      partialNonlinearConnection X x k j i = -partialNonlinearConnection X x k i j := by
    have hsk := partialNonlinearConnection_isSkew hX k
    exact congrFun (congrFun hsk i) j
  simp only [hE, hN, mul_neg, Finset.sum_neg_distrib]
  ring

/-- If `n` is odd, `X` is `C^2` at `x`, and `firstInvariantMatrix X x y` is skew-symmetric, then
`(paperDeviationTensor X x y).det = 0`. -/
theorem det_paperDeviationTensor_eq_zero_of_odd_of_skew
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x y : EuclideanSpace ℝ (Fin n)}
    (hodd : Odd n) (hX : ContDiffAt ℝ 2 X x)
    (hskew : (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y) :
    (paperDeviationTensor X x y).det = 0 := by
  have h2 : ∀ r : ℝ, r + r = 0 → r = 0 := fun r hr ↦ by linarith
  have hcard : Odd (Fintype.card (Fin n)) := by simpa using hodd
  exact Matrix.det_eq_zero_of_transpose_eq_neg_of_odd h2
    (paperDeviationTensor_isSkew_of_skew hX hskew) hcard

/-- If `n` is odd, `X` is `C^2`, and `firstInvariantMatrix X x y` is skew-symmetric at some
`(x, y)`, then `X` fails `IsPaperDeviationJacobiStable`. -/
theorem not_isPaperDeviationJacobiStable_of_odd_of_skew
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hodd : Odd n) (hX : ContDiff ℝ 2 X)
    (hex : ∃ x y : EuclideanSpace ℝ (Fin n),
      (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y) :
    ¬ IsPaperDeviationJacobiStable X := by
  obtain ⟨x, y, hskew⟩ := hex
  intro hstab
  exact not_isMatrixJacobiStable_of_skew_of_odd hodd
    (paperDeviationTensor_isSkew_of_skew (hX.contDiffAt) hskew)
    (hstab x y)

/-! ### 2. Main Theorem for the Canonical KCC Deviation Curvature Tensor -/

/-- **Pointwise KCC Jacobi Instability (All Dimensions `n ≥ 1`).** For any `n ≥ 1`, if `X` is `C^2`
at `x` and `firstInvariantMatrix X x y` is skew-symmetric, then `deviationTensor X x y` is not
Jacobi stable. -/
theorem not_isJacobiStableAt_of_skew [NeZero n]
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x y : EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffAt ℝ 2 X x)
    (hskew : (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y) :
    ¬ IsJacobiStableAt X x y := by
  intro hstab
  rw [isJacobiStableAt_iff] at hstab
  by_cases hy : y = 0
  · subst hy
    have hE0 := firstInvariantMatrix_zero_vel hX
    rw [hE0] at hskew
    have hMsym := baseSymmetricPart_isSymm hX
    have hM0 : baseSymmetricPart X x = 0 := by
      ext i j
      have h1 : baseSymmetricPart X x j i = baseSymmetricPart X x i j :=
        congrFun (congrFun hMsym i) j
      have h2 : baseSymmetricPart X x j i = -baseSymmetricPart X x i j :=
        congrFun (congrFun hskew i) j
      change baseSymmetricPart X x i j = 0
      linarith
    have hP0 : deviationTensor X x 0 = 0 := by
      rw [deviationTensor_zero_vel hX, hM0, neg_zero]
    have hdet0 : (deviationTensor X x 0).det = 0 := by
      rw [hP0, Matrix.det_zero]
    exact not_isMatrixJacobiStable_of_det_eq_zero hdet0 hstab
  · have hy_ofLp : y.ofLp ≠ 0 := fun h0 ↦ hy (WithLp.ofLp_injective 2 h0)
    have hneg := dotProduct_mulVec_neg_of_isSymm_of_isMatrixJacobiStable
      (deviationTensor_isSymm hX y) hstab hy_ofLp
    have hray := dotProduct_mulVec_deviationTensor_self hX y
    have hE_quad : y.ofLp ⬝ᵥ (firstInvariantMatrix X x y *ᵥ y.ofLp) = 0 := by
      have h1 : y.ofLp ⬝ᵥ (firstInvariantMatrix X x y *ᵥ y.ofLp) =
          y.ofLp ⬝ᵥ ((firstInvariantMatrix X x y)ᵀ *ᵥ y.ofLp) := by
        calc y.ofLp ⬝ᵥ (firstInvariantMatrix X x y *ᵥ y.ofLp)
            = (y.ofLp ᵥ* firstInvariantMatrix X x y) ⬝ᵥ y.ofLp :=
              Matrix.dotProduct_mulVec _ _ _
          _ = y.ofLp ⬝ᵥ (y.ofLp ᵥ* firstInvariantMatrix X x y) := dotProduct_comm _ _
          _ = y.ofLp ⬝ᵥ ((firstInvariantMatrix X x y)ᵀ *ᵥ y.ofLp) := by
              rw [Matrix.mulVec_transpose]
      rw [hskew, Matrix.neg_mulVec, dotProduct_neg] at h1
      linarith
    rw [hE_quad, neg_zero] at hray
    linarith

/-- Global Jacobi instability whenever `firstInvariantMatrix X x y` is skew-symmetric at some
`(x, y)` (for any `n ≥ 1`). -/
theorem not_isJacobiStable_of_skew [NeZero n]
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiff ℝ 2 X)
    (hex : ∃ x y : EuclideanSpace ℝ (Fin n),
      (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y) :
    ¬ IsJacobiStable X := by
  obtain ⟨x, y, hskew⟩ := hex
  intro hstab
  exact not_isJacobiStableAt_of_skew hX.contDiffAt hskew (hstab x y)

/-- Jacobi instability along solutions whenever `firstInvariantMatrix X x (X x)` is skew-symmetric
at some `x` (for any `n ≥ 1`). -/
theorem not_isJacobiStableAlongSolutions_of_skew [NeZero n]
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiff ℝ 2 X)
    (hex : ∃ x : EuclideanSpace ℝ (Fin n),
      (firstInvariantMatrix X x (X x))ᵀ = -firstInvariantMatrix X x (X x)) :
    ¬ IsJacobiStableAlongSolutions X := by
  obtain ⟨x, hskew⟩ := hex
  intro hstab
  exact not_isJacobiStableAt_of_skew hX.contDiffAt hskew (hstab x)

/-- **Odd-Dimensional Jacobi Instability.** If `n ≥ 2` is odd, `X` is `C^2`, and the matrix
`\mathcal{E}(x, y)` is skew-symmetric for all `(x, y)`, then the dynamical system `dx/dt = X(x)` is
Jacobi unstable globally, along its solution locus `y = X(x)`, and under `paperDeviationTensor`.
(See `not_isJacobiStable_of_skew` for the generalization to every `n ≥ 1` without oddness.) -/
theorem jacobi_unstable_of_odd_dim_of_skew {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 2 X)
    (hskew : ∀ x y : EuclideanSpace ℝ (Fin n),
      (firstInvariantMatrix X x y)ᵀ = -firstInvariantMatrix X x y) :
    ¬ IsJacobiStable X ∧ ¬ IsJacobiStableAlongSolutions X ∧
      ¬ IsPaperDeviationJacobiStable X :=
  have : NeZero n := ⟨by omega⟩
  ⟨not_isJacobiStable_of_skew hX ⟨0, 0, hskew 0 0⟩,
    not_isJacobiStableAlongSolutions_of_skew hX ⟨0, hskew 0 (X 0)⟩,
    not_isPaperDeviationJacobiStable_of_odd_of_skew hodd hX ⟨0, 0, hskew 0 0⟩⟩

end SystemJacobiStability

end Papers.arxiv_2401_06695

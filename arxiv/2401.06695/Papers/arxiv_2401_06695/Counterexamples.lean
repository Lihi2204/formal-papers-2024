module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mircea Neagu and Elena Ovsiyuk, "A note on the Jacobi stability of dynamical systems via
Lagrange geometry and KCC theory", arXiv:2401.06695v1,
https://arxiv.org/abs/2401.06695. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_06695.JacobiStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexamples and Non-Vacuity Witnesses for `arXiv:2401.06695v1`

Concrete smooth polynomial vector fields on `EuclideanSpace ℝ (Fin 3)` (`n = 3 ≥ 2`, `Odd 3`)
providing:

1. **Counterexample `erratumField` on the solution locus `(0, erratumField 0)`** (`main.tex:120-136,
   178-183`):
   - `firstInvariantMatrix erratumField 0 (erratumField 0)` is nonzero and skew-symmetric;
   - **Discrepancy 1**: `kccTorsion erratumField 0 (erratumField 0) 2 ≠ partialNonlinearConnection
     erratumField 0 2`, and `kccTorsion erratumField 0 (erratumField 0) 2` is NOT skew-symmetric;
   - **Discrepancy 2**: `deviationTensor erratumField 0 (erratumField 0) ≠ (∑ k, ...) +
     firstInvariantMatrix ...` and `deviationTensor ≠ paperDeviationTensor`;
   - **Discrepancy 3**: `deviationTensor erratumField 0 (erratumField 0)` is NOT skew-symmetric, has
     determinant `-16 ≠ 0`, and does NOT have `0` as an eigenvalue (while still failing Jacobi
     stability by `not_isJacobiStableAt_of_skew`).
2. **Global non-vacuity witness `rotationField`** (`X(x₀, x₁, x₂) = (-x₁, x₀, 0)`): `C^∞`,
   nonzero, nontrivial connection `N ≠ 0`, satisfying `firstInvariantMatrix rotationField x y = 0`
   (hence skew-symmetric everywhere on `ℝ³ × ℝ³`) and both `¬ IsJacobiStable rotationField` and
   `¬ IsPaperDeviationJacobiStable rotationField`.
3. **Positive Jacobi-stability witness `stableField`**: `C^∞` vector field whose canonical
   deviation tensor at `(0, stableField 0)` equals `Matrix.diagonal ![-4, -4, -1]`, hence is
   Jacobi stable (`IsJacobiStableAt stableField 0 (stableField 0)`).

## Main declarations

- `Papers.arxiv_2401_06695.erratumField`, `Papers.arxiv_2401_06695.contDiff_erratumField`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_erratumField_isSkew`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_erratumField_ne_zero`,
  `Papers.arxiv_2401_06695.kccTorsion_erratumField_ne_partialNonlinearConnection`,
  `Papers.arxiv_2401_06695.kccTorsion_erratumField_not_skew`,
  `Papers.arxiv_2401_06695.deviationTensor_erratumField_ne_add`,
  `Papers.arxiv_2401_06695.deviationTensor_erratumField_ne_paperDeviationTensor`,
  `Papers.arxiv_2401_06695.deviationTensor_erratumField_not_skew`,
  `Papers.arxiv_2401_06695.det_deviationTensor_erratumField_eq`,
  `Papers.arxiv_2401_06695.not_hasEigenvalue_zero_deviationTensor_erratumField`,
  `Papers.arxiv_2401_06695.not_isJacobiStableAt_erratumField`.
- `Papers.arxiv_2401_06695.rotationField`, `Papers.arxiv_2401_06695.contDiff_rotationField`,
  `Papers.arxiv_2401_06695.rotationField_ne_zero`,
  `Papers.arxiv_2401_06695.nonlinearConnection_rotationField_ne_zero`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_rotationField_eq_zero`,
  `Papers.arxiv_2401_06695.firstInvariantMatrix_rotationField_isSkew`,
  `Papers.arxiv_2401_06695.not_isJacobiStable_rotationField`.
- `Papers.arxiv_2401_06695.stableField`, `Papers.arxiv_2401_06695.contDiff_stableField`,
  `Papers.arxiv_2401_06695.deviationTensor_stableField_zero`,
  `Papers.arxiv_2401_06695.isJacobiStableAt_stableField`.

## Source correspondence

- `main.tex` (`arXiv:2401.06695v1`):
  - `main.tex:120-127`: refuted by `kccTorsion_erratumField_ne_partialNonlinearConnection` and
    `kccTorsion_erratumField_not_skew`.
  - `main.tex:129-136`: refuted by `deviationTensor_erratumField_ne_add` and
    `deviationTensor_erratumField_ne_paperDeviationTensor`.
  - `main.tex:172-186`: `rotationField` witnesses all hypotheses of Theorem 1 simultaneously;
    `erratumField` refutes the proof claims `Pᵀ = -P`, `det P = 0`, and `0 ∈ spec(P)` while
    confirming `not_isJacobiStableAt_erratumField`.
  See `README.md#formalization-notes` for full discussion of all three discrepancies.
-/

@[expose] public section

open Filter Matrix
open scoped ContDiff

namespace Papers.arxiv_2401_06695

section SmoothHelpers

private noncomputable def proj3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def basisVec3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

private lemma proj3_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : proj3 i x = x i := rfl

private lemma basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then (1 : ℝ) else 0 := by
  change (EuclideanSpace.single i (1 : ℝ)) j = _
  simp [PiLp.single_apply]

private lemma contDiff_euclidean3_of_coords {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) =
      fun x ↦ f₀ x • basisVec3 0 + f₁ x • basisVec3 1 + f₂ x • basisVec3 2 := by
    ext x i
    fin_cases i <;> simp [basisVec3_apply]
  rw [heq]
  exact ((h₀.smul (contDiff_const (c := basisVec3 0))).add
    (h₁.smul (contDiff_const (c := basisVec3 1)))).add
    (h₂.smul (contDiff_const (c := basisVec3 2)))

private lemma hasFDerivAt_proj3_mul (a b : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ proj3 a z * proj3 b z)
      (proj3 a x • proj3 b + proj3 b x • proj3 a) x := by
  have h := ((proj3 a).hasFDerivAt (x := x)).mul ((proj3 b).hasFDerivAt (x := x))
  refine h.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma hasFDerivAt_proj3_sq (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ proj3 a z ^ 2)
      ((2 * proj3 a x) • proj3 a) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ proj3 a z ^ 2) =
      fun z ↦ proj3 a z * proj3 a z := funext fun z ↦ sq (proj3 a z)
  rw [heq]
  refine (hasFDerivAt_proj3_mul a a x).congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma fderiv_coord_comp {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX : Differentiable ℝ X) (k : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ X y k) z = (proj3 k).comp (fderiv ℝ X z) :=
  ((proj3 k).hasFDerivAt.comp z (hX z).hasFDerivAt).fderiv

end SmoothHelpers

/-! ### 1. Counterexample Field `erratumField` -/

section ErratumCounterexample

/-- Concrete `C^∞` polynomial vector field on `ℝ³` (`n = 3 ≥ 2`, `Odd 3`):
`X(x₀, x₁, x₂) = (2 x₀ + x₂ - 4 x₂², 2 x₁, 1 - x₀ - 4 x₀² - 4 x₁²)`.
At `(x, y) = (0, X(0)) = (0, (0, 0, 1))`, its first invariant matrix `\mathcal{E}` is nonzero and
skew-symmetric, while `kccTorsion`, `deviationTensor`, and `paperDeviationTensor` separate the
canonical KCC formulas from the skew-symmetric matrix assumptions. -/
noncomputable def erratumField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * x 0 + x 2 - 4 * x 2 ^ 2, 2 * x 1, 1 - x 0 - 4 * x 0 ^ 2 - 4 * x 1 ^ 2]

/-- Definitional formula for `Papers.arxiv_2401_06695.erratumField`. -/
theorem erratumField_def (x : EuclideanSpace ℝ (Fin 3)) :
    erratumField x =
      WithLp.toLp 2 ![2 * x 0 + x 2 - 4 * x 2 ^ 2, 2 * x 1,
        1 - x 0 - 4 * x 0 ^ 2 - 4 * x 1 ^ 2] := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2401_06695.erratumField`. -/
@[simp, grind =]
theorem erratumField_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    erratumField x i = match i with
      | ⟨0, _⟩ => 2 * x 0 + x 2 - 4 * x 2 ^ 2
      | ⟨1, _⟩ => 2 * x 1
      | ⟨2, _⟩ => 1 - x 0 - 4 * x 0 ^ 2 - 4 * x 1 ^ 2 := by
  fin_cases i <;> simp [erratumField_def]

/-- Solution-locus velocity `erratumField 0 = (0, 0, 1)` at `x = 0`. -/
noncomputable def erratumVel : EuclideanSpace ℝ (Fin 3) := erratumField 0

/-- Definitional formula for `Papers.arxiv_2401_06695.erratumVel`. -/
theorem erratumVel_def : erratumVel = erratumField 0 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2401_06695.erratumVel`. -/
@[simp, grind =]
theorem erratumVel_apply (i : Fin 3) :
    erratumVel i = if i = 2 then (1 : ℝ) else 0 := by
  fin_cases i <;> simp [erratumVel_def]

/-- `erratumField` is `C^∞` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_erratumField : ContDiff ℝ ∞ erratumField := by
  have hp (k : Fin 3) : ContDiff ℝ ∞ (proj3 k) := (proj3 k).contDiff
  have h0 : ContDiff ℝ ∞ (fun x ↦ 2 * proj3 0 x + proj3 2 x - 4 * proj3 2 x ^ 2) :=
    ((contDiff_const.mul (hp 0)).add (hp 2)).sub (contDiff_const.mul ((hp 2).pow 2))
  have h1 : ContDiff ℝ ∞ (fun x ↦ 2 * proj3 1 x) := contDiff_const.mul (hp 1)
  have h2 : ContDiff ℝ ∞ (fun x ↦ 1 - proj3 0 x - 4 * proj3 0 x ^ 2 - 4 * proj3 1 x ^ 2) :=
    (((contDiff_const.sub (hp 0)).sub (contDiff_const.mul ((hp 0).pow 2))).sub
      (contDiff_const.mul ((hp 1).pow 2)))
  exact contDiff_euclidean3_of_coords h0 h1 h2

private lemma erratumField_eq_linComb :
    erratumField = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (2 * proj3 0 x + proj3 2 x - 4 * proj3 2 x ^ 2) • basisVec3 0 +
        (2 * proj3 1 x) • basisVec3 1 +
        (1 - proj3 0 x - 4 * proj3 0 x ^ 2 - 4 * proj3 1 x ^ 2) • basisVec3 2 := by
  ext x i
  fin_cases i <;> simp [proj3_apply, basisVec3_apply]

private lemma erratumField_fderiv (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ erratumField x =
      ((2 : ℝ) • proj3 0 + ((1 : ℝ) - 8 * proj3 2 x) • proj3 2).smulRight (basisVec3 0) +
        ((2 : ℝ) • proj3 1).smulRight (basisVec3 1) +
        ((-1 : ℝ) • proj3 0 + (-8 * proj3 0 x) • proj3 0 +
          (-8 * proj3 1 x) • proj3 1).smulRight (basisVec3 2) := by
  have hd0 : HasFDerivAt (fun z ↦ 2 * proj3 0 z + proj3 2 z - 4 * proj3 2 z ^ 2)
      ((2 : ℝ) • proj3 0 + ((1 : ℝ) - 8 * proj3 2 x) • proj3 2) x := by
    have h := (((proj3 0).hasFDerivAt.const_mul 2).add (proj3 2).hasFDerivAt).sub
      ((hasFDerivAt_proj3_sq 2 x).const_mul 4)
    refine h.congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
    ring
  have hd1 : HasFDerivAt (fun z ↦ 2 * proj3 1 z) ((2 : ℝ) • proj3 1) x := by
    refine ((proj3 1).hasFDerivAt.const_mul 2).congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
  have hd2 : HasFDerivAt (fun z ↦ 1 - proj3 0 z - 4 * proj3 0 z ^ 2 - 4 * proj3 1 z ^ 2)
      ((-1 : ℝ) • proj3 0 + (-8 * proj3 0 x) • proj3 0 + (-8 * proj3 1 x) • proj3 1) x := by
    have h := (((hasFDerivAt_const (1 : ℝ) x).sub (proj3 0).hasFDerivAt).sub
      ((hasFDerivAt_proj3_sq 0 x).const_mul 4)).sub ((hasFDerivAt_proj3_sq 1 x).const_mul 4)
    refine h.congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
    ring
  have htot := ((hd0.smul_const (basisVec3 0)).add (hd1.smul_const (basisVec3 1))).add
    (hd2.smul_const (basisVec3 2))
  rw [erratumField_eq_linComb]
  exact htot.fderiv

private lemma jacobianMatrix_erratumField_zero (i j : Fin 3) :
    FinslerGeometry.jacobianMatrix erratumField 0 i j =
      if i = 0 ∧ j = 0 then 2
      else if i = 0 ∧ j = 2 then 1
      else if i = 1 ∧ j = 1 then 2
      else if i = 2 ∧ j = 0 then -1
      else 0 := by
  rw [FinslerGeometry.jacobianMatrix_apply, erratumField_fderiv 0]
  fin_cases i <;> fin_cases j <;>
    simp [proj3_apply, basisVec3_apply, ContinuousLinearMap.smulRight_apply]

private lemma partialDeriv2_erratumField_zero (k i j : Fin 3) :
    FinslerGeometry.partialDeriv2 erratumField 0 k i j =
      if k = 0 ∧ i = 2 ∧ j = 2 then -8
      else if k = 2 ∧ i = 0 ∧ j = 0 then -8
      else if k = 2 ∧ i = 1 ∧ j = 1 then -8
      else 0 := by
  have hdiff : Differentiable ℝ erratumField := contDiff_erratumField.differentiable (by simp)
  rw [FinslerGeometry.partialDeriv2_apply]
  fin_cases k
  · have hfun : fderiv ℝ (fun y ↦ erratumField y 0) =
        fun z ↦ (2 : ℝ) • proj3 0 + ((1 : ℝ) - 8 * proj3 2 z) • proj3 2 := by
      ext z u
      rw [fderiv_coord_comp hdiff 0 z]
      change (fderiv ℝ erratumField z u) 0 = _
      rw [erratumField_fderiv z]
      simp [proj3_apply, basisVec3_apply]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      ((-8 : ℝ) • proj3 2).smulRight (proj3 2)
    have hd : HasFDerivAt
        (fun z ↦ (2 : ℝ) • proj3 0 + ((1 : ℝ) - 8 * proj3 2 z) • proj3 2) L 0 := by
      have h1 : HasFDerivAt (fun z ↦ (1 : ℝ) - 8 * proj3 2 z) ((-8 : ℝ) • proj3 2) 0 := by
        have hs := (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).sub
          ((proj3 2).hasFDerivAt.const_mul 8)
        refine hs.congr_fderiv ?_
        ext u
        simp [smul_eq_mul]
      exact (h1.smul_const (proj3 2)).const_add ((2 : ℝ) • proj3 0)
    have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ erratumField y 0)) 0 = L := by
      rw [hfun, hd.fderiv]
    change (fderiv ℝ (fderiv ℝ (fun y ↦ erratumField y 0)) 0)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hstep]
    fin_cases i <;> fin_cases j <;> simp [L, proj3_apply]
  · have hfun : fderiv ℝ (fun y ↦ erratumField y 1) = fun _ ↦ (2 : ℝ) • proj3 1 := by
      ext z u
      rw [fderiv_coord_comp hdiff 1 z]
      change (fderiv ℝ erratumField z u) 1 = _
      rw [erratumField_fderiv z]
      simp [proj3_apply, basisVec3_apply]
    have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ erratumField y 1)) 0 = 0 := by
      rw [hfun, fderiv_const_apply]
    change (fderiv ℝ (fderiv ℝ (fun y ↦ erratumField y 1)) 0)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hstep]
    fin_cases i <;> fin_cases j <;> simp
  · have hfun : fderiv ℝ (fun y ↦ erratumField y 2) =
        fun z ↦ (-1 : ℝ) • proj3 0 + (-8 * proj3 0 z) • proj3 0 +
          (-8 * proj3 1 z) • proj3 1 := by
      ext z u
      rw [fderiv_coord_comp hdiff 2 z]
      change (fderiv ℝ erratumField z u) 2 = _
      rw [erratumField_fderiv z]
      simp [proj3_apply, basisVec3_apply]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      ((-8 : ℝ) • proj3 0).smulRight (proj3 0) + ((-8 : ℝ) • proj3 1).smulRight (proj3 1)
    have hd : HasFDerivAt
        (fun z ↦ (-1 : ℝ) • proj3 0 + (-8 * proj3 0 z) • proj3 0 +
          (-8 * proj3 1 z) • proj3 1) L 0 := by
      have ha : HasFDerivAt (fun z ↦ -8 * proj3 0 z) ((-8 : ℝ) • proj3 0) 0 :=
        ((proj3 0).hasFDerivAt.const_mul (-8)).congr_fderiv (by ext u; simp [smul_eq_mul])
      have hb : HasFDerivAt (fun z ↦ -8 * proj3 1 z) ((-8 : ℝ) • proj3 1) 0 :=
        ((proj3 1).hasFDerivAt.const_mul (-8)).congr_fderiv (by ext u; simp [smul_eq_mul])
      exact (((ha.smul_const (proj3 0)).const_add ((-1 : ℝ) • proj3 0)).add
        (hb.smul_const (proj3 1))).congr_fderiv (by ext u v; simp [L])
    have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ erratumField y 2)) 0 = L := by
      rw [hfun, hd.fderiv]
    change (fderiv ℝ (fderiv ℝ (fun y ↦ erratumField y 2)) 0)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hstep]
    fin_cases i <;> fin_cases j <;> simp [L, proj3_apply]

private lemma contDiffAt2_erratumField (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ 2 erratumField x :=
  (contDiff_erratumField.contDiffAt).of_le (by simp)

/-- Explicit entries of `partialNonlinearConnection erratumField 0 2`. -/
theorem partialNonlinearConnection_erratumField_two (i j : Fin 3) :
    partialNonlinearConnection erratumField 0 2 i j =
      if i = 0 ∧ j = 2 then 4
      else if i = 2 ∧ j = 0 then -4
      else 0 := by
  have h := partialNonlinearConnection_apply_eq (contDiffAt2_erratumField 0) 2 i j
  rw [h, partialDeriv2_erratumField_zero, partialDeriv2_erratumField_zero]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit entries of `kccTorsion erratumField 0 erratumVel 2`. -/
theorem kccTorsion_erratumField_two (i j : Fin 3) :
    kccTorsion erratumField 0 erratumVel 2 i j =
      if i = 0 ∧ j = 0 then 4
      else if i = 1 ∧ j = 1 then 4
      else if i = 2 ∧ j = 0 then -4
      else 0 := by
  have h := kccTorsion_apply_eq (contDiffAt2_erratumField 0) erratumVel 2 i j
  rw [h, partialDeriv2_erratumField_zero, partialDeriv2_erratumField_zero]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `kccTorsion` differs from `partialNonlinearConnection` on `erratumField` at
`(0, erratumVel)` for `k = 2`. -/
theorem kccTorsion_erratumField_ne_partialNonlinearConnection :
    kccTorsion erratumField 0 erratumVel 2 ≠ partialNonlinearConnection erratumField 0 2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [kccTorsion_erratumField_two, partialNonlinearConnection_erratumField_two] at h00
  norm_num at h00

/-- `kccTorsion erratumField 0 erratumVel 2` is not skew-symmetric (its `(0, 0)` diagonal entry
is `4 ≠ 0`). -/
theorem kccTorsion_erratumField_not_skew :
    (kccTorsion erratumField 0 erratumVel 2)ᵀ ≠ -kccTorsion erratumField 0 erratumVel 2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.transpose_apply, Matrix.neg_apply, kccTorsion_erratumField_two] at h00
  norm_num at h00

/-- Explicit entries of `firstInvariantMatrix erratumField 0 erratumVel`: it equals the nonzero
skew-symmetric matrix `[[0, 0, 2], [0, 0, 0], [-2, 0, 0]]`. -/
theorem firstInvariantMatrix_erratumField_apply (i j : Fin 3) :
    firstInvariantMatrix erratumField 0 erratumVel i j =
      if i = 0 ∧ j = 2 then 2
      else if i = 2 ∧ j = 0 then -2
      else 0 := by
  have h := firstInvariantMatrix_apply_eq (contDiffAt2_erratumField 0) erratumVel i j
  rw [h, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp_rw [partialDeriv2_erratumField_zero, jacobianMatrix_erratumField_zero, erratumField_apply,
    erratumVel_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `firstInvariantMatrix erratumField 0 erratumVel` is skew-symmetric. -/
theorem firstInvariantMatrix_erratumField_isSkew :
    (firstInvariantMatrix erratumField 0 erratumVel)ᵀ =
      -firstInvariantMatrix erratumField 0 erratumVel := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply,
    firstInvariantMatrix_erratumField_apply, firstInvariantMatrix_erratumField_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `firstInvariantMatrix erratumField 0 erratumVel` is nonzero. -/
theorem firstInvariantMatrix_erratumField_ne_zero :
    firstInvariantMatrix erratumField 0 erratumVel ≠ 0 := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  rw [firstInvariantMatrix_erratumField_apply] at h02
  norm_num at h02

/-- Explicit entries of `deviationTensor erratumField 0 erratumVel`: it equals the symmetric
matrix `[[4, 0, -2], [0, 4, 0], [-2, 0, 0]]`. -/
theorem deviationTensor_erratumField_apply (i j : Fin 3) :
    deviationTensor erratumField 0 erratumVel i j =
      if i = 0 ∧ j = 0 then 4
      else if i = 0 ∧ j = 2 then -2
      else if i = 1 ∧ j = 1 then 4
      else if i = 2 ∧ j = 0 then -2
      else 0 := by
  have h := deviationTensor_apply_eq (contDiffAt2_erratumField 0) erratumVel i j
  rw [h, Fin.sum_univ_three, baseSymmetricPart_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp_rw [partialNonlinearConnection_apply_eq (contDiffAt2_erratumField 0),
    partialDeriv2_erratumField_zero, jacobianMatrix_erratumField_zero, erratumField_apply,
    erratumVel_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `deviationTensor` differs from `\sum_k y^k R_k + \mathcal{E}` on `erratumField` at
`(0, erratumVel)`, witnessing the minus sign in
`deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix`. -/
theorem deviationTensor_erratumField_ne_add :
    deviationTensor erratumField 0 erratumVel ≠
      (∑ k : Fin 3, erratumVel k • kccTorsion erratumField 0 erratumVel k) +
        firstInvariantMatrix erratumField 0 erratumVel := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  change deviationTensor erratumField 0 erratumVel 0 2 =
    ((∑ k : Fin 3, erratumVel k • kccTorsion erratumField 0 erratumVel k) +
      firstInvariantMatrix erratumField 0 erratumVel) 0 2 at h02
  rw [Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_three] at h02
  simp only [Matrix.smul_apply, smul_eq_mul, erratumVel_apply,
    kccTorsion_erratumField_two, firstInvariantMatrix_erratumField_apply,
    deviationTensor_erratumField_apply] at h02
  norm_num at h02

/-- `deviationTensor` differs from `paperDeviationTensor` on `erratumField` at `(0, erratumVel)`.
-/
theorem deviationTensor_erratumField_ne_paperDeviationTensor :
    deviationTensor erratumField 0 erratumVel ≠
      paperDeviationTensor erratumField 0 erratumVel := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  change deviationTensor erratumField 0 erratumVel 0 0 =
    paperDeviationTensor erratumField 0 erratumVel 0 0 at h00
  rw [paperDeviationTensor_apply, Fin.sum_univ_three] at h00
  have hp0 : partialNonlinearConnection erratumField 0 0 0 0 = 0 := by
    rw [partialNonlinearConnection_apply_eq (contDiffAt2_erratumField 0) 0 0 0,
      partialDeriv2_erratumField_zero]
    norm_num
  have hp1 : partialNonlinearConnection erratumField 0 1 0 0 = 0 := by
    rw [partialNonlinearConnection_apply_eq (contDiffAt2_erratumField 0) 1 0 0,
      partialDeriv2_erratumField_zero]
    norm_num
  rw [deviationTensor_erratumField_apply, firstInvariantMatrix_erratumField_apply, hp0, hp1,
    partialNonlinearConnection_erratumField_two, erratumVel_apply] at h00
  norm_num at h00

/-- Even though `n = 3` is odd and `\mathcal{E}` is skew-symmetric at `(0, erratumVel)`, the
canonical KCC deviation tensor `deviationTensor` is not skew-symmetric. -/
theorem deviationTensor_erratumField_not_skew :
    (deviationTensor erratumField 0 erratumVel)ᵀ ≠ -deviationTensor erratumField 0 erratumVel := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.transpose_apply, Matrix.neg_apply, deviationTensor_erratumField_apply] at h00
  norm_num at h00

/-- `(deviationTensor erratumField 0 erratumVel).det = -16 ≠ 0`, witnessing that skew-symmetry of
`\mathcal{E}` at a point in odd dimension does not imply `det P = 0`. -/
theorem det_deviationTensor_erratumField_eq :
    (deviationTensor erratumField 0 erratumVel).det = -16 := by
  rw [Matrix.det_fin_three]
  simp only [deviationTensor_erratumField_apply]
  norm_num

/-- `0` is not an eigenvalue of `deviationTensor erratumField 0 erratumVel`. -/
theorem not_hasEigenvalue_zero_deviationTensor_erratumField :
    ¬ Module.End.HasEigenvalue
      (Matrix.toLin' ((deviationTensor erratumField 0 erratumVel).map (algebraMap ℝ ℂ))) 0 := by
  intro h0
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero] at h0
  have hdet : ((deviationTensor erratumField 0 erratumVel).map (algebraMap ℝ ℂ)).det ≠ 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix (deviationTensor erratumField 0 erratumVel)).det ≠ 0
    rw [← RingHom.map_det, det_deviationTensor_erratumField_eq]
    norm_num
  have h_ker : LinearMap.ker
      (Matrix.toLin' ((deviationTensor erratumField 0 erratumVel).map (algebraMap ℝ ℂ))) = ⊥ := by
    rw [Matrix.ker_toLin'_eq_bot_iff]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  exact h0 h_ker

/-- Despite `det P = -16 ≠ 0`, `erratumField` is Jacobi unstable at `(0, erratumVel)` by
`not_isJacobiStableAt_of_skew`. -/
theorem not_isJacobiStableAt_erratumField :
    ¬ IsJacobiStableAt erratumField 0 erratumVel :=
  not_isJacobiStableAt_of_skew (contDiffAt2_erratumField 0)
    firstInvariantMatrix_erratumField_isSkew

end ErratumCounterexample

/-! ### 2. Global Non-Vacuity Witness `rotationField` for Theorem 1 -/

section RotationWitness

/-- Nonzero `C^∞` rotational vector field `X(x₀, x₁, x₂) = (-x₁, x₀, 0)` on `ℝ³` (`n = 3 ≥ 2`,
`Odd 3`). Its nonlinear connection is nonzero while `\mathcal{E}(x, y) = 0` everywhere, witnessing
all hypotheses of `jacobi_unstable_of_odd_dim_of_skew` simultaneously on a nontrivial system. -/
noncomputable def rotationField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 1, x 0, 0]

/-- Definitional formula for `Papers.arxiv_2401_06695.rotationField`. -/
theorem rotationField_def (x : EuclideanSpace ℝ (Fin 3)) :
    rotationField x = WithLp.toLp 2 ![-x 1, x 0, 0] := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2401_06695.rotationField`. -/
@[simp, grind =]
theorem rotationField_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotationField x i = match i with
      | ⟨0, _⟩ => -x 1
      | ⟨1, _⟩ => x 0
      | ⟨2, _⟩ => 0 := by
  fin_cases i <;> simp [rotationField_def]

/-- `rotationField` is `C^∞` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_rotationField : ContDiff ℝ ∞ rotationField := by
  have hp (k : Fin 3) : ContDiff ℝ ∞ (proj3 k) := (proj3 k).contDiff
  exact contDiff_euclidean3_of_coords (hp 1).neg (hp 0) contDiff_const

/-- `rotationField` is a nontrivial (nonzero) vector field. -/
theorem rotationField_ne_zero : rotationField ≠ 0 := by
  intro h
  have hv := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
    f (basisVec3 0) 1) h
  simp [basisVec3_apply] at hv

private lemma rotationField_fderiv (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ rotationField x =
      (-proj3 1).smulRight (basisVec3 0) + (proj3 0).smulRight (basisVec3 1) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (-proj3 1).smulRight (basisVec3 0) + (proj3 0).smulRight (basisVec3 1)
  have hrot : rotationField = L := by
    ext z i
    fin_cases i <;> simp [L, proj3_apply, basisVec3_apply]
  rw [hrot, L.fderiv]

private lemma jacobianMatrix_rotationField (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    FinslerGeometry.jacobianMatrix rotationField x i j =
      if i = 0 ∧ j = 1 then -1
      else if i = 1 ∧ j = 0 then 1
      else 0 := by
  rw [FinslerGeometry.jacobianMatrix_apply, rotationField_fderiv x]
  fin_cases i <;> fin_cases j <;> simp [proj3_apply, basisVec3_apply]

private lemma partialDeriv2_rotationField (x : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    FinslerGeometry.partialDeriv2 rotationField x k i j = 0 := by
  have hdiff : Differentiable ℝ rotationField := contDiff_rotationField.differentiable (by simp)
  rw [FinslerGeometry.partialDeriv2_apply]
  have hfun (z : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun w ↦ rotationField w k) z =
        (proj3 k).comp
          ((-proj3 1).smulRight (basisVec3 0) + (proj3 0).smulRight (basisVec3 1)) := by
    rw [fderiv_coord_comp hdiff k z, rotationField_fderiv z]
  have hfun' : fderiv ℝ (fun w ↦ rotationField w k) = fun _ ↦
      (proj3 k).comp ((-proj3 1).smulRight (basisVec3 0) + (proj3 0).smulRight (basisVec3 1)) :=
    funext hfun
  have hstep : fderiv ℝ (fderiv ℝ (fun w ↦ rotationField w k)) x = 0 := by
    rw [hfun', fderiv_const_apply]
  change (fderiv ℝ (fderiv ℝ (fun w ↦ rotationField w k)) x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0
  rw [hstep]
  simp

private lemma contDiffAt2_rotationField (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ 2 rotationField x :=
  (contDiff_rotationField.contDiffAt).of_le (by simp)

/-- The nonlinear connection of `rotationField` is nonzero everywhere. -/
theorem nonlinearConnection_rotationField_ne_zero (x y : EuclideanSpace ℝ (Fin 3)) :
    nonlinearConnection rotationField x y ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [nonlinearConnection_apply_eq
    (contDiff_rotationField.contDiffAt.differentiableAt (by simp)) y 0 1,
    jacobianMatrix_rotationField, jacobianMatrix_rotationField] at h01
  norm_num at h01

/-- `firstInvariantMatrix rotationField x y = 0` everywhere on `ℝ³ × ℝ³`. -/
theorem firstInvariantMatrix_rotationField_eq_zero (x y : EuclideanSpace ℝ (Fin 3)) :
    firstInvariantMatrix rotationField x y = 0 := by
  ext i j
  have h := firstInvariantMatrix_apply_eq (contDiffAt2_rotationField x) y i j
  rw [h, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp_rw [partialDeriv2_rotationField, jacobianMatrix_rotationField]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `firstInvariantMatrix rotationField x y` is skew-symmetric everywhere on `ℝ³ × ℝ³`. -/
theorem firstInvariantMatrix_rotationField_isSkew (x y : EuclideanSpace ℝ (Fin 3)) :
    (firstInvariantMatrix rotationField x y)ᵀ = -firstInvariantMatrix rotationField x y := by
  simp [firstInvariantMatrix_rotationField_eq_zero]

/-- `rotationField` is Jacobi unstable globally, along solutions, and under `paperDeviationTensor`,
witnessed directly by `jacobi_unstable_of_odd_dim_of_skew`. -/
theorem not_isJacobiStable_rotationField :
    ¬ IsJacobiStable rotationField ∧ ¬ IsJacobiStableAlongSolutions rotationField ∧
      ¬ IsPaperDeviationJacobiStable rotationField :=
  jacobi_unstable_of_odd_dim_of_skew (by decide) (by decide)
    (contDiff_rotationField.of_le (by simp)) firstInvariantMatrix_rotationField_isSkew

end RotationWitness

/-! ### 3. Jacobi-Stable Witness `stableField` -/

section StableWitness

/-- Concrete `C^∞` polynomial vector field on `ℝ³`:
`X(x₀, x₁, x₂) = (-4 x₀ x₂, -4 x₁ x₂, 1 - (1/2)(x₀² + x₁² + x₂²))`.
Along the solution tangent `(0, stableField 0) = (0, (0, 0, 1))`, its canonical deviation curvature
tensor equals `Matrix.diagonal ![-4, -4, -1]`, witnessing `IsJacobiStableAt`. -/
noncomputable def stableField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-4 * x 0 * x 2, -4 * x 1 * x 2, 1 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)]

/-- Definitional formula for `Papers.arxiv_2401_06695.stableField`. -/
theorem stableField_def (x : EuclideanSpace ℝ (Fin 3)) :
    stableField x =
      WithLp.toLp 2
        ![-4 * x 0 * x 2, -4 * x 1 * x 2, 1 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)] :=
  rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2401_06695.stableField`. -/
@[simp, grind =]
theorem stableField_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stableField x i = match i with
      | ⟨0, _⟩ => -4 * x 0 * x 2
      | ⟨1, _⟩ => -4 * x 1 * x 2
      | ⟨2, _⟩ => 1 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  fin_cases i <;> simp [stableField_def]

/-- `stableField` is `C^∞` everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_stableField : ContDiff ℝ ∞ stableField := by
  have hp (k : Fin 3) : ContDiff ℝ ∞ (proj3 k) := (proj3 k).contDiff
  have h0 : ContDiff ℝ ∞ (fun x ↦ -4 * proj3 0 x * proj3 2 x) :=
    (contDiff_const.mul (hp 0)).mul (hp 2)
  have h1 : ContDiff ℝ ∞ (fun x ↦ -4 * proj3 1 x * proj3 2 x) :=
    (contDiff_const.mul (hp 1)).mul (hp 2)
  have h2 : ContDiff ℝ ∞
      (fun x ↦ 1 - (1 / 2 : ℝ) * (proj3 0 x ^ 2 + proj3 1 x ^ 2 + proj3 2 x ^ 2)) :=
    contDiff_const.sub
      (contDiff_const.mul (((hp 0).pow 2).add ((hp 1).pow 2) |>.add ((hp 2).pow 2)))
  exact contDiff_euclidean3_of_coords h0 h1 h2

private lemma stableField_eq_linComb :
    stableField = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (-4 * proj3 0 x * proj3 2 x) • basisVec3 0 +
        (-4 * proj3 1 x * proj3 2 x) • basisVec3 1 +
        (1 - (1 / 2 : ℝ) * (proj3 0 x ^ 2 + proj3 1 x ^ 2 + proj3 2 x ^ 2)) • basisVec3 2 := by
  ext x i
  fin_cases i <;> simp [proj3_apply, basisVec3_apply]

private lemma stableField_fderiv (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ stableField x =
      ((-4 * proj3 2 x) • proj3 0 + (-4 * proj3 0 x) • proj3 2).smulRight (basisVec3 0) +
        ((-4 * proj3 2 x) • proj3 1 + (-4 * proj3 1 x) • proj3 2).smulRight (basisVec3 1) +
        ((-proj3 0 x) • proj3 0 + (-proj3 1 x) • proj3 1 +
          (-proj3 2 x) • proj3 2).smulRight (basisVec3 2) := by
  have hd0 : HasFDerivAt (fun z ↦ -4 * (proj3 0 z * proj3 2 z))
      ((-4 * proj3 2 x) • proj3 0 + (-4 * proj3 0 x) • proj3 2) x := by
    have h := (hasFDerivAt_proj3_mul 0 2 x).const_mul (-4 : ℝ)
    refine h.congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
    ring
  have hd1 : HasFDerivAt (fun z ↦ -4 * (proj3 1 z * proj3 2 z))
      ((-4 * proj3 2 x) • proj3 1 + (-4 * proj3 1 x) • proj3 2) x := by
    have h := (hasFDerivAt_proj3_mul 1 2 x).const_mul (-4 : ℝ)
    refine h.congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
    ring
  have hd2 : HasFDerivAt
      (fun z ↦ 1 - (1 / 2 : ℝ) * (proj3 0 z ^ 2 + proj3 1 z ^ 2 + proj3 2 z ^ 2))
      ((-proj3 0 x) • proj3 0 + (-proj3 1 x) • proj3 1 + (-proj3 2 x) • proj3 2) x := by
    have h := (hasFDerivAt_const (1 : ℝ) x).sub
      ((((hasFDerivAt_proj3_sq 0 x).add (hasFDerivAt_proj3_sq 1 x)).add
        (hasFDerivAt_proj3_sq 2 x)).const_mul (1 / 2 : ℝ))
    refine h.congr_fderiv ?_
    ext u
    simp [smul_eq_mul]
    ring
  have hd0' : HasFDerivAt (fun z ↦ -4 * proj3 0 z * proj3 2 z)
      ((-4 * proj3 2 x) • proj3 0 + (-4 * proj3 0 x) • proj3 2) x := by
    simpa [mul_assoc] using hd0
  have hd1' : HasFDerivAt (fun z ↦ -4 * proj3 1 z * proj3 2 z)
      ((-4 * proj3 2 x) • proj3 1 + (-4 * proj3 1 x) • proj3 2) x := by
    simpa [mul_assoc] using hd1
  have htot := ((hd0'.smul_const (basisVec3 0)).add (hd1'.smul_const (basisVec3 1))).add
    (hd2.smul_const (basisVec3 2))
  rw [stableField_eq_linComb]
  exact htot.fderiv

private lemma jacobianMatrix_stableField_zero (i j : Fin 3) :
    FinslerGeometry.jacobianMatrix stableField 0 i j = 0 := by
  rw [FinslerGeometry.jacobianMatrix_apply, stableField_fderiv 0]
  fin_cases i <;> fin_cases j <;> simp [proj3_apply]

private lemma partialDeriv2_stableField_zero (k i j : Fin 3) :
    FinslerGeometry.partialDeriv2 stableField 0 k i j =
      if k = 0 ∧ (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) then -4
      else if k = 1 ∧ (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) then -4
      else if k = 2 ∧ i = j then -1
      else 0 := by
  have hdiff : Differentiable ℝ stableField := contDiff_stableField.differentiable (by simp)
  rw [FinslerGeometry.partialDeriv2_apply]
  fin_cases k
  · have hfun : fderiv ℝ (fun y ↦ stableField y 0) =
        fun z ↦ (-4 * proj3 2 z) • proj3 0 + (-4 * proj3 0 z) • proj3 2 := by
      ext z u
      rw [fderiv_coord_comp hdiff 0 z]
      change (fderiv ℝ stableField z u) 0 = _
      rw [stableField_fderiv z]
      simp [proj3_apply, basisVec3_apply]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      ((-4 : ℝ) • proj3 2).smulRight (proj3 0) + ((-4 : ℝ) • proj3 0).smulRight (proj3 2)
    have hd : HasFDerivAt
        (fun z ↦ (-4 * proj3 2 z) • proj3 0 + (-4 * proj3 0 z) • proj3 2) L 0 := by
      have ha : HasFDerivAt (fun z ↦ -4 * proj3 2 z) ((-4 : ℝ) • proj3 2) 0 :=
        ((proj3 2).hasFDerivAt.const_mul (-4)).congr_fderiv (by ext u; simp [smul_eq_mul])
      have hb : HasFDerivAt (fun z ↦ -4 * proj3 0 z) ((-4 : ℝ) • proj3 0) 0 :=
        ((proj3 0).hasFDerivAt.const_mul (-4)).congr_fderiv (by ext u; simp [smul_eq_mul])
      exact (ha.smul_const (proj3 0)).add (hb.smul_const (proj3 2))
    have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ stableField y 0)) 0 = L := by
      rw [hfun, hd.fderiv]
    change (fderiv ℝ (fderiv ℝ (fun y ↦ stableField y 0)) 0)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hstep]
    fin_cases i <;> fin_cases j <;> simp [L, proj3_apply]
  · have hfun : fderiv ℝ (fun y ↦ stableField y 1) =
        fun z ↦ (-4 * proj3 2 z) • proj3 1 + (-4 * proj3 1 z) • proj3 2 := by
      ext z u
      rw [fderiv_coord_comp hdiff 1 z]
      change (fderiv ℝ stableField z u) 1 = _
      rw [stableField_fderiv z]
      simp [proj3_apply, basisVec3_apply]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      ((-4 : ℝ) • proj3 2).smulRight (proj3 1) + ((-4 : ℝ) • proj3 1).smulRight (proj3 2)
    have hd : HasFDerivAt
        (fun z ↦ (-4 * proj3 2 z) • proj3 1 + (-4 * proj3 1 z) • proj3 2) L 0 := by
      have ha : HasFDerivAt (fun z ↦ -4 * proj3 2 z) ((-4 : ℝ) • proj3 2) 0 :=
        ((proj3 2).hasFDerivAt.const_mul (-4)).congr_fderiv (by ext u; simp [smul_eq_mul])
      have hb : HasFDerivAt (fun z ↦ -4 * proj3 1 z) ((-4 : ℝ) • proj3 1) 0 :=
        ((proj3 1).hasFDerivAt.const_mul (-4)).congr_fderiv (by ext u; simp [smul_eq_mul])
      exact (ha.smul_const (proj3 1)).add (hb.smul_const (proj3 2))
    have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ stableField y 1)) 0 = L := by
      rw [hfun, hd.fderiv]
    change (fderiv ℝ (fderiv ℝ (fun y ↦ stableField y 1)) 0)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hstep]
    fin_cases i <;> fin_cases j <;> simp [L, proj3_apply]
  · have hfun : fderiv ℝ (fun y ↦ stableField y 2) =
        fun z ↦ (-proj3 0 z) • proj3 0 + (-proj3 1 z) • proj3 1 +
          (-proj3 2 z) • proj3 2 := by
      ext z u
      rw [fderiv_coord_comp hdiff 2 z]
      change (fderiv ℝ stableField z u) 2 = _
      rw [stableField_fderiv z]
      simp [proj3_apply, basisVec3_apply]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      (-proj3 0).smulRight (proj3 0) + (-proj3 1).smulRight (proj3 1) +
        (-proj3 2).smulRight (proj3 2)
    have hd : HasFDerivAt
        (fun z ↦ (-proj3 0 z) • proj3 0 + (-proj3 1 z) • proj3 1 +
          (-proj3 2 z) • proj3 2) L 0 :=
      (((proj3 0).hasFDerivAt.neg.smul_const (proj3 0)).add
        ((proj3 1).hasFDerivAt.neg.smul_const (proj3 1))).add
        ((proj3 2).hasFDerivAt.neg.smul_const (proj3 2))
    have hstep : fderiv ℝ (fderiv ℝ (fun y ↦ stableField y 2)) 0 = L := by
      rw [hfun, hd.fderiv]
    change (fderiv ℝ (fderiv ℝ (fun y ↦ stableField y 2)) 0)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
    rw [hstep]
    fin_cases i <;> fin_cases j <;> simp [L, proj3_apply]

private lemma contDiffAt2_stableField (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ 2 stableField x :=
  (contDiff_stableField.contDiffAt).of_le (by simp)

/-- At `(0, stableField 0)`, `deviationTensor stableField 0 (stableField 0)` equals the negative
diagonal matrix `Matrix.diagonal ![-4, -4, -1]`. -/
theorem deviationTensor_stableField_zero :
    deviationTensor stableField 0 (stableField 0) = Matrix.diagonal ![-4, -4, -1] := by
  ext i j
  have h := deviationTensor_apply_eq (contDiffAt2_stableField 0) (stableField 0) i j
  rw [h, Fin.sum_univ_three, baseSymmetricPart_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp_rw [partialNonlinearConnection_apply_eq (contDiffAt2_stableField 0),
    partialDeriv2_stableField_zero, jacobianMatrix_stableField_zero, stableField_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Positive Non-Vacuity Witness.** `stableField` is Jacobi stable at `(0, stableField 0)` with
eigenvalues `-4, -4, -1`. -/
theorem isJacobiStableAt_stableField :
    IsJacobiStableAt stableField 0 (stableField 0) := by
  rw [isJacobiStableAt_iff, deviationTensor_stableField_zero, isMatrixJacobiStable_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

end StableWitness

end Papers.arxiv_2401_06695

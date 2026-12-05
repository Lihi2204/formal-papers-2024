module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Sherman–Morrison–Woodbury Rank-One Updates, the Vogt–Voigt Bijection, and Lexically First Bases

This module formalizes the rank-one linear-algebraic machinery from Section 3 (and the
arbitrary-field extension in the Section 3 remark) of Jonathan D. Farley and Murali K. Srinivasan,
*"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`), valid over an arbitrary field `F`:

1. **Sherman–Morrison–Woodbury rank-one matrices (`smMatrix`, `smInv`)**: the rank-one update
   `I + bᵀ c` (`smMatrix b c := 1 + Matrix.vecMulVec b c`), its determinant
   `det (smMatrix b c) = 1 + dotProduct b c`, explicit inverse `smInv b c` whenever
   `dotProduct b c ≠ -1`, left/right multiplication identities (`smMatrix_vecMul`, `smInv_vecMul`,
   `smMatrix_mul_apply_row`, `smInv_mul_apply_row`), and rank preservation.
2. **Vogt–Voigt bijection (`vvMu`, `vvMuInv`, `vvPhi`)**: the explicit recursive bijection
   `vvPhi n : (Fin n → F) ≃ (Fin n → F)` satisfying `dotProduct b (vvPhi n b) ≠ -1` for all
   `b : Fin n → F`, ensuring `smMatrix b (vvPhi n b)` and `smMatrix ((vvPhi n).symm c) c` are
   always invertible.
3. **Lexically first basis of a matrix (`lexBasisIndices`, `lexBasisRowIdx`, `lexBasisSubmatrix`,
   `lexBasisCoord`)**: the greedy lexically first independent row indices of
   `N : Matrix (Fin m) (Fin c) F`, linear independence and spanning proofs, rank equality, unique
   coordinate representation, column-space correspondence, and invariance under row-relation
   equivalence (`∀ α, α ᵥ* N = 0 ↔ α ᵥ* N' = 0`), injective linear maps on row spaces, and
   column-space column adjunction.

## Main declarations

- `smMatrix`, `smMatrix_def`, `smMatrix_apply`, `smInv`, `smInv_def`, `smInv_apply`,
  `det_smMatrix`, `smMatrix_mul_smInv`, `smInv_mul_smMatrix`, `smMatrix_vecMul`, `smInv_vecMul`,
  `smMatrix_mul_apply_row`, `smInv_mul_apply_row`.
- `vvMu`, `vvMuInv`, `vvMu_equiv`, `mul_vvMu_ne`, `vvPhi`, `vvPhi_one_apply`,
  `dotProduct_vvPhi_ne_neg_one`, `dotProduct_vvPhi_symm_ne_neg_one`.
- `lexBasisIndices`, `mem_lexBasisIndices_iff`, `linearIndependent_lexBasis`, `span_lexBasis_eq`,
  `card_lexBasisIndices_eq_rank`, `lexBasisRowIdx`, `strictMono_lexBasisRowIdx`,
  `mem_lexBasisIndices_iff_mem_range`, `lexBasisSubmatrix`, `linearIndependent_lexBasisSubmatrix`,
  `span_lexBasisSubmatrix_eq`, `lexBasisCoord`, `vecMul_lexBasisSubmatrix_lexBasisCoord`,
  `eq_lexBasisCoord_of_vecMul_eq`, `lexBasisCoord_add`, `lexBasisCoord_smul`,
  `lexBasisCoordLinear`.
- `lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff`, `rank_eq_of_forall_vecMul_eq_zero_iff`,
  `lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff`,
  `lexBasisCoord_eq_of_forall_vecMul_eq_zero_iff`,
  `linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff`,
  `linearIndependent_rows_set_iff_of_forall_vecMul_eq_zero_iff`,
  `forall_vecMul_eq_zero_iff_of_injective_map`, `forall_vecMul_eq_zero_iff_of_append_colSpace`.

## Source correspondence (`bp.tex`, Section 3)

- Lines 1222–1230: `smMatrix`, `smInv`, `det_smMatrix`, `smMatrix_mul_smInv`,
  `smInv_mul_smMatrix`, `smMatrix_vecMul`, `smInv_vecMul`, `smMatrix_mul_apply_row`,
  `smInv_mul_apply_row`.
- Lines 1235–1252: `vvMu`, `vvMuInv`, `vvMu_equiv`, `mul_vvMu_ne`, `vvPhi`,
  `vvPhi_one_apply`, `dotProduct_vvPhi_ne_neg_one`.
- Lines 1278–1298 & 1329–1505: `lexBasisIndices`, `lexBasisRowIdx`, `lexBasisSubmatrix`,
  `lexBasisCoord`, row-relation invariance, `forall_vecMul_eq_zero_iff_of_injective_map`, and
  `forall_vecMul_eq_zero_iff_of_append_colSpace`.
- Lines 1656–1669 (Remark): full generality over an arbitrary field `F`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06559

open scoped Matrix

/-! ### Sherman–Morrison–Woodbury Rank-One Matrix Updates -/

section ShermanMorrison

/-- Rank-one matrix update `Γ(b, c) = I + bᵀ c` for row vectors `b c : Fin s → F`. -/
def smMatrix {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) : Matrix (Fin s) (Fin s) F :=
  1 + Matrix.vecMulVec b c

/-- Definitional equation for `smMatrix`. -/
theorem smMatrix_def {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) :
    smMatrix b c = 1 + Matrix.vecMulVec b c := rfl

/-- Entrywise formula for `smMatrix b c`. -/
@[simp] theorem smMatrix_apply {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) (i j : Fin s) :
    smMatrix b c i j = (if i = j then 1 else 0) + b i * c j := by
  simp [smMatrix, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Explicit Sherman–Morrison–Woodbury inverse candidate `I - (1 + b ⬝ᵥ c)⁻¹ • (bᵀ c)`. -/
noncomputable def smInv {F : Type*} [Field F] {s : ℕ} (b c : Fin s → F) :
    Matrix (Fin s) (Fin s) F :=
  1 - (1 + dotProduct b c)⁻¹ • Matrix.vecMulVec b c

/-- Definitional equation for `smInv`. -/
theorem smInv_def {F : Type*} [Field F] {s : ℕ} (b c : Fin s → F) :
    smInv b c = 1 - (1 + dotProduct b c)⁻¹ • Matrix.vecMulVec b c := rfl

/-- Entrywise formula for `smInv b c`. -/
@[simp] theorem smInv_apply {F : Type*} [Field F] {s : ℕ} (b c : Fin s → F) (i j : Fin s) :
    smInv b c i j = (if i = j then 1 else 0) - (1 + dotProduct b c)⁻¹ * (b i * c j) := by
  simp [smInv, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- `smMatrix 0 c` is the identity matrix. -/
@[simp] theorem smMatrix_zero_left {F : Type*} [CommRing F] {s : ℕ} (c : Fin s → F) :
    smMatrix (0 : Fin s → F) c = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- `smMatrix b 0` is the identity matrix. -/
@[simp] theorem smMatrix_zero_right {F : Type*} [CommRing F] {s : ℕ} (b : Fin s → F) :
    smMatrix b (0 : Fin s → F) = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- Transpose of `smMatrix b c` equals `smMatrix c b`. -/
@[simp] theorem smMatrix_transpose {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) :
    (smMatrix b c)ᵀ = smMatrix c b := by
  ext i j; simp [mul_comm, eq_comm]

/-- Determinant of the rank-one update: `det (smMatrix b c) = 1 + dotProduct b c`. -/
theorem det_smMatrix {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) :
    (smMatrix b c).det = 1 + dotProduct b c := by
  rw [smMatrix, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_comm]

/-- `det (smMatrix b c) ≠ 0` if and only if `dotProduct b c ≠ -1`. -/
theorem smMatrix_det_ne_zero_iff {F : Type*} [CommRing F] {s : ℕ}
    (b c : Fin s → F) : (smMatrix b c).det ≠ 0 ↔ dotProduct b c ≠ -1 := by
  rw [det_smMatrix, ne_eq, ne_eq, add_eq_zero_iff_eq_neg']

/-- Over a field, `smMatrix b c` is a unit if and only if `dotProduct b c ≠ -1`. -/
theorem isUnit_smMatrix_iff {F : Type*} [Field F] {s : ℕ} (b c : Fin s → F) :
    IsUnit (smMatrix b c) ↔ dotProduct b c ≠ -1 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, smMatrix_det_ne_zero_iff]

private theorem vecMulVec_sq {F : Type*} [CommRing F] {s : ℕ} (b c : Fin s → F) :
    Matrix.vecMulVec b c * Matrix.vecMulVec b c = dotProduct b c • Matrix.vecMulVec b c := by
  rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm c b, Matrix.vecMulVec_smul]

/-- Right inverse identity `smMatrix b c * smInv b c = 1` when `dotProduct b c ≠ -1`. -/
theorem smMatrix_mul_smInv {F : Type*} [Field F] {s : ℕ} {b c : Fin s → F}
    (h : dotProduct b c ≠ -1) : smMatrix b c * smInv b c = 1 := by
  have h1 : 1 + dotProduct b c ≠ 0 := fun h0 ↦ h (eq_neg_of_add_eq_zero_right h0)
  have hmul : (1 + dotProduct b c)⁻¹ * (1 + dotProduct b c) = 1 := inv_mul_cancel₀ h1
  ext i j
  simp only [smMatrix, smInv, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, vecMulVec_sq, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  calc (1 : Matrix (Fin s) (Fin s) F) i j + Matrix.vecMulVec b c i j -
        (1 + dotProduct b c)⁻¹ *
          (Matrix.vecMulVec b c i j + dotProduct b c * Matrix.vecMulVec b c i j)
      = (1 : Matrix (Fin s) (Fin s) F) i j +
          (1 - (1 + dotProduct b c)⁻¹ * (1 + dotProduct b c)) * Matrix.vecMulVec b c i j := by
        ring
    _ = (1 : Matrix (Fin s) (Fin s) F) i j := by rw [hmul, sub_self, zero_mul, add_zero]

/-- Left inverse identity `smInv b c * smMatrix b c = 1` when `dotProduct b c ≠ -1`. -/
theorem smInv_mul_smMatrix {F : Type*} [Field F] {s : ℕ} {b c : Fin s → F}
    (h : dotProduct b c ≠ -1) : smInv b c * smMatrix b c = 1 := by
  have h1 : 1 + dotProduct b c ≠ 0 := fun h0 ↦ h (eq_neg_of_add_eq_zero_right h0)
  have hmul : (1 + dotProduct b c)⁻¹ * (1 + dotProduct b c) = 1 := inv_mul_cancel₀ h1
  ext i j
  simp only [smMatrix, smInv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, vecMulVec_sq, smul_smul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  calc (1 : Matrix (Fin s) (Fin s) F) i j - (1 + dotProduct b c)⁻¹ * Matrix.vecMulVec b c i j +
        (Matrix.vecMulVec b c i j -
          (1 + dotProduct b c)⁻¹ * dotProduct b c * Matrix.vecMulVec b c i j)
      = (1 : Matrix (Fin s) (Fin s) F) i j +
          (1 - (1 + dotProduct b c)⁻¹ * (1 + dotProduct b c)) * Matrix.vecMulVec b c i j := by
        ring
    _ = (1 : Matrix (Fin s) (Fin s) F) i j := by rw [hmul, sub_self, zero_mul, add_zero]

/-- When `dotProduct b c ≠ -1`, the matrix inverse `(smMatrix b c)⁻¹` equals `smInv b c`. -/
theorem smMatrix_inv_eq_smInv {F : Type*} [Field F] {s : ℕ} {b c : Fin s → F}
    (h : dotProduct b c ≠ -1) : (smMatrix b c)⁻¹ = smInv b c :=
  Matrix.inv_eq_right_inv (smMatrix_mul_smInv h)

/-- Left row-vector multiplication by `smMatrix b c`. -/
theorem smMatrix_vecMul {F : Type*} [CommRing F] {s : ℕ} (v b c : Fin s → F) :
    v ᵥ* smMatrix b c = v + dotProduct v b • c := by
  rw [smMatrix, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec]

/-- Right column-vector multiplication by `smMatrix b c`. -/
theorem smMatrix_mulVec {F : Type*} [CommRing F] {s : ℕ} (b c v : Fin s → F) :
    smMatrix b c *ᵥ v = v + dotProduct c v • b := by
  rw [smMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  simp

/-- Left row-vector multiplication by `smInv b c`. -/
theorem smInv_vecMul {F : Type*} [Field F] {s : ℕ} (v b c : Fin s → F) :
    v ᵥ* smInv b c = v - ((1 + dotProduct b c)⁻¹ * dotProduct v b) • c := by
  rw [smInv, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
    smul_smul]

/-- Right column-vector multiplication by `smInv b c`. -/
theorem smInv_mulVec {F : Type*} [Field F] {s : ℕ} (b c v : Fin s → F) :
    smInv b c *ᵥ v = v - ((1 + dotProduct b c)⁻¹ * dotProduct c v) • b := by
  rw [smInv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp [smul_smul]

/-- Action of `smInv b c` on the right row vector `c` when `dotProduct b c ≠ -1`. -/
theorem vecMul_smInv_right {F : Type*} [Field F] {s : ℕ} {b c : Fin s → F}
    (h : dotProduct b c ≠ -1) : c ᵥ* smInv b c = (1 + dotProduct b c)⁻¹ • c := by
  have h1 : 1 + dotProduct b c ≠ 0 := fun h0 ↦ h (eq_neg_of_add_eq_zero_right h0)
  rw [smInv_vecMul, dotProduct_comm c b]
  have hcoeff : 1 - (1 + dotProduct b c)⁻¹ * dotProduct b c = (1 + dotProduct b c)⁻¹ := by
    calc 1 - (1 + dotProduct b c)⁻¹ * dotProduct b c
        = (1 + dotProduct b c)⁻¹ * (1 + dotProduct b c) -
            (1 + dotProduct b c)⁻¹ * dotProduct b c := by rw [inv_mul_cancel₀ h1]
      _ = (1 + dotProduct b c)⁻¹ := by ring
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc c i - (1 + dotProduct b c)⁻¹ * dotProduct b c * c i
      = (1 - (1 + dotProduct b c)⁻¹ * dotProduct b c) * c i := by ring
    _ = (1 + dotProduct b c)⁻¹ * c i := by rw [hcoeff]

/-- Row-by-row action of left multiplication by `smMatrix b c`. -/
theorem smMatrix_mul_apply_row {F : Type*} [CommRing F] {s : ℕ} {ι : Type*}
    (b c : Fin s → F) (M : Matrix (Fin s) ι F) (l : Fin s) :
    (smMatrix b c * M) l = M l + b l • (c ᵥ* M) := by
  rw [smMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul]
  ext j; simp [Matrix.vecMulVec_apply]

/-- Row-by-row action of left multiplication by `smInv b c`. -/
theorem smInv_mul_apply_row {F : Type*} [Field F] {s : ℕ} {ι : Type*}
    (b c : Fin s → F) (M : Matrix (Fin s) ι F) (l : Fin s) :
    (smInv b c * M) l = M l - ((1 + dotProduct b c)⁻¹ * b l) • (c ᵥ* M) := by
  rw [smInv, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
  ext j; simp [Matrix.vecMulVec_apply, mul_assoc]

/-- Alternate row-by-row formula for `smInv b c * M` when `dotProduct b c ≠ -1`, matching the
row operations `M l - b l • (c ᵥ* (smInv b c * M))`. -/
theorem smInv_mul_apply_row_of_ne {F : Type*} [Field F] {s : ℕ} {ι : Type*}
    {b c : Fin s → F} (h : dotProduct b c ≠ -1) (M : Matrix (Fin s) ι F) (l : Fin s) :
    (smInv b c * M) l = M l - b l • (c ᵥ* (smInv b c * M)) := by
  have hM : smMatrix b c * (smInv b c * M) = M := by
    rw [← Matrix.mul_assoc, smMatrix_mul_smInv h, Matrix.one_mul]
  have hrow := congrArg (fun A : Matrix (Fin s) ι F ↦ A l) hM
  rw [smMatrix_mul_apply_row] at hrow
  exact eq_sub_of_add_eq hrow

/-- Left multiplication by `smMatrix b c` preserves matrix rank when `dotProduct b c ≠ -1`. -/
theorem rank_smMatrix_mul {F : Type*} [Field F] {s c' : ℕ} {b c : Fin s → F}
    (h : dotProduct b c ≠ -1) (M : Matrix (Fin s) (Fin c') F) :
    (smMatrix b c * M).rank = M.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det _ M
    ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_smMatrix_iff b c).mpr h))

/-- Left multiplication by `smInv b c` preserves matrix rank when `dotProduct b c ≠ -1`. -/
theorem rank_smInv_mul {F : Type*} [Field F] {s c' : ℕ} {b c : Fin s → F}
    (h : dotProduct b c ≠ -1) (M : Matrix (Fin s) (Fin c') F) :
    (smInv b c * M).rank = M.rank := by
  have hunit : IsUnit (smInv b c) :=
    ⟨⟨smInv b c, smMatrix b c, smInv_mul_smMatrix h, smMatrix_mul_smInv h⟩, rfl⟩
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ M ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

end ShermanMorrison

/-! ### The Vogt–Voigt Bijection -/

section VogtVoigtBijection

/-- Scalar bijection `μ_d : F → F` sending `0 ↦ 1` and `x ↦ 1 + d * x⁻¹` for `x ≠ 0`. -/
noncomputable def vvMu {F : Type*} [Field F] (d x : F) : F :=
  let _ := Classical.propDecidable
  if x = 0 then 1 else 1 + d * x⁻¹

/-- Inverse of `vvMu d`: sends `1 ↦ 0` and `y ↦ d * (y - 1)⁻¹` for `y ≠ 1`. -/
noncomputable def vvMuInv {F : Type*} [Field F] (d y : F) : F :=
  let _ := Classical.propDecidable
  if y = 1 then 0 else d * (y - 1)⁻¹

/-- Definitional formula for `vvMu`. -/
theorem vvMu_def {F : Type*} [Field F] (d x : F) :
    vvMu d x = let _ := Classical.propDecidable; if x = 0 then 1 else 1 + d * x⁻¹ := rfl

/-- Definitional formula for `vvMuInv`. -/
theorem vvMuInv_def {F : Type*} [Field F] (d y : F) :
    vvMuInv d y = let _ := Classical.propDecidable; if y = 1 then 0 else d * (y - 1)⁻¹ := rfl

/-- Value of `vvMu d` at `0`. -/
@[simp] theorem vvMu_zero {F : Type*} [Field F] (d : F) : vvMu d 0 = 1 := by
  classical
  simp [vvMu]

/-- Value of `vvMu d` away from `0`. -/
theorem vvMu_of_ne_zero {F : Type*} [Field F] (d : F) {x : F} (hx : x ≠ 0) :
    vvMu d x = 1 + d * x⁻¹ := by
  classical
  simp [vvMu, hx]

/-- Value of `vvMuInv d` at `1`. -/
@[simp] theorem vvMuInv_one {F : Type*} [Field F] (d : F) : vvMuInv d 1 = 0 := by
  classical
  simp [vvMuInv]

/-- Value of `vvMuInv d` away from `1`. -/
theorem vvMuInv_of_ne_one {F : Type*} [Field F] (d : F) {y : F} (hy : y ≠ 1) :
    vvMuInv d y = d * (y - 1)⁻¹ := by
  classical
  simp [vvMuInv, hy]

/-- When `d ≠ 0` and `x ≠ 0`, `vvMu d x ≠ 1`. -/
theorem vvMu_ne_one_of_ne_zero {F : Type*} [Field F] {d x : F} (hd : d ≠ 0) (hx : x ≠ 0) :
    vvMu d x ≠ 1 := by
  rw [vvMu_of_ne_zero d hx]
  intro h
  have hmul : d * x⁻¹ = 0 := add_eq_left.mp h
  rcases mul_eq_zero.mp hmul with rfl | hinv
  · exact hd rfl
  · exact hx (inv_eq_zero.mp hinv)

/-- When `d ≠ 0` and `y ≠ 1`, `vvMuInv d y ≠ 0`. -/
theorem vvMuInv_ne_zero_of_ne_one {F : Type*} [Field F] {d y : F} (hd : d ≠ 0) (hy : y ≠ 1) :
    vvMuInv d y ≠ 0 := by
  rw [vvMuInv_of_ne_one d hy]
  exact mul_ne_zero hd (inv_ne_zero (sub_ne_zero.mpr hy))

/-- Left inverse property of `vvMuInv d` for `vvMu d` when `d ≠ 0`. -/
theorem vvMuInv_vvMu {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (x : F) :
    vvMuInv d (vvMu d x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hne1 : vvMu d x ≠ 1 := vvMu_ne_one_of_ne_zero hd hx
    rw [vvMuInv_of_ne_one d hne1, vvMu_of_ne_zero d hx, add_sub_cancel_left,
      mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel₀ hd, mul_one]

/-- Right inverse property of `vvMuInv d` for `vvMu d` when `d ≠ 0`. -/
theorem vvMu_vvMuInv {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (y : F) :
    vvMu d (vvMuInv d y) = y := by
  by_cases hy : y = 1
  · subst hy; simp
  · have hne0 : vvMuInv d y ≠ 0 := vvMuInv_ne_zero_of_ne_one hd hy
    rw [vvMu_of_ne_zero d hne0, vvMuInv_of_ne_one d hy, mul_inv_rev, inv_inv,
      mul_left_comm d (y - 1) d⁻¹, mul_inv_cancel₀ hd, mul_one, add_sub_cancel]

/-- Equivalence `F ≃ F` induced by `vvMu d` whenever `d ≠ 0`. -/
noncomputable def vvMu_equiv {F : Type*} [Field F] {d : F} (hd : d ≠ 0) : F ≃ F where
  toFun := vvMu d
  invFun := vvMuInv d
  left_inv := vvMuInv_vvMu hd
  right_inv := vvMu_vvMuInv hd

@[simp] theorem vvMu_equiv_apply {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (x : F) :
    vvMu_equiv hd x = vvMu d x := rfl

@[simp] theorem vvMu_equiv_symm_apply {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (y : F) :
    (vvMu_equiv hd).symm y = vvMuInv d y := rfl

/-- Key non-avoidance property: `x * vvMu d x ≠ d` for all `x` whenever `d ≠ 0`. -/
theorem mul_vvMu_ne {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (x : F) :
    x * vvMu d x ≠ d := by
  by_cases hx : x = 0
  · subst hx; simp [hd.symm]
  · rw [vvMu_of_ne_zero d hx, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hx, mul_one]
    exact fun h ↦ hx (add_eq_right.mp h)

/-- Dual non-avoidance property for `vvMuInv`: `vvMuInv d y * y ≠ d` whenever `d ≠ 0`. -/
theorem vvMuInv_mul_ne {F : Type*} [Field F] {d : F} (hd : d ≠ 0) (y : F) :
    vvMuInv d y * y ≠ d := by
  have h := mul_vvMu_ne hd (vvMuInv d y)
  rwa [vvMu_vvMuInv hd] at h

private theorem dotProduct_snoc_eq {F : Type*} [Semiring F] {n : ℕ}
    (u v : Fin (n + 1) → F) :
    dotProduct u v = dotProduct (Fin.init u) (Fin.init v) + u (Fin.last n) * v (Fin.last n) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.init_def]

/-- Recursive helper pairing the Vogt–Voigt bijection `vvPhi n` with the invariant
`dotProduct b (vvPhi n b) ≠ -1`. -/
noncomputable def vvPhiAux {F : Type*} [Field F] :
    ∀ n : ℕ, { e : (Fin n → F) ≃ (Fin n → F) // ∀ b, dotProduct b (e b) ≠ -1 }
  | 0 =>
    ⟨Equiv.refl _, fun b ↦ by
      simp only [Equiv.refl_apply, dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
      exact fun h ↦ one_ne_zero (neg_eq_zero.mp h.symm)⟩
  | n + 1 =>
    let ih := vvPhiAux n
    have hne : ∀ b : Fin (n + 1) → F,
        dotProduct b (Fin.snoc (ih.1 (Fin.init b))
          (vvMu (-1 - dotProduct (Fin.init b) (ih.1 (Fin.init b))) (b (Fin.last n)))) ≠ -1 := by
      intro b
      let b₀ := Fin.init b
      let c₀ := ih.1 b₀
      let d := -1 - dotProduct b₀ c₀
      have hd : d ≠ 0 := sub_ne_zero.mpr (ih.2 b₀).symm
      rw [dotProduct_snoc_eq]
      simp only [Fin.init_snoc, Fin.snoc_last]
      intro hneg
      apply mul_vvMu_ne hd (b (Fin.last n))
      calc b (Fin.last n) * vvMu d (b (Fin.last n))
          = (dotProduct b₀ c₀ + b (Fin.last n) * vvMu d (b (Fin.last n))) -
              dotProduct b₀ c₀ := by ring
        _ = -1 - dotProduct b₀ c₀ := by rw [hneg]
        _ = d := rfl
    ⟨{ toFun := fun b ↦ Fin.snoc (ih.1 (Fin.init b))
          (vvMu (-1 - dotProduct (Fin.init b) (ih.1 (Fin.init b))) (b (Fin.last n)))
       invFun := fun c ↦
          let b₀ := ih.1.symm (Fin.init c)
          Fin.snoc b₀ (vvMuInv (-1 - dotProduct b₀ (Fin.init c)) (c (Fin.last n)))
       left_inv := fun b ↦ by
         dsimp only
         rw [Fin.init_snoc, ih.1.symm_apply_apply, Fin.snoc_last]
         have hd : -1 - dotProduct (Fin.init b) (ih.1 (Fin.init b)) ≠ 0 :=
           sub_ne_zero.mpr (ih.2 (Fin.init b)).symm
         rw [vvMuInv_vvMu hd, Fin.snoc_init_self]
       right_inv := fun c ↦ by
         dsimp only
         let b₀ := ih.1.symm (Fin.init c)
         have hih : ih.1 b₀ = Fin.init c := ih.1.apply_symm_apply (Fin.init c)
         have hd : -1 - dotProduct b₀ (Fin.init c) ≠ 0 := by
           rw [← hih]; exact sub_ne_zero.mpr (ih.2 b₀).symm
         rw [Fin.init_snoc, hih, Fin.snoc_last, vvMu_vvMuInv hd, Fin.snoc_init_self] },
     hne⟩

/-- The Vogt–Voigt bijection `φ_n : (Fin n → F) ≃ (Fin n → F)` over an arbitrary field `F`. -/
noncomputable def vvPhi {F : Type*} [Field F] (n : ℕ) : (Fin n → F) ≃ (Fin n → F) :=
  (vvPhiAux n).1

/-- Base case `n = 0`: `vvPhi 0` is the identity equivalence. -/
@[simp] theorem vvPhi_zero {F : Type*} [Field F] (b : Fin 0 → F) : vvPhi 0 b = b := rfl

/-- Recursive formula for `vvPhi (n + 1)`. -/
theorem vvPhi_succ {F : Type*} [Field F] (n : ℕ) (b : Fin (n + 1) → F) :
    vvPhi (n + 1) b = Fin.snoc (vvPhi n (Fin.init b))
      (vvMu (-1 - dotProduct (Fin.init b) (vvPhi n (Fin.init b))) (b (Fin.last n))) := rfl

/-- Recursive formula for `(vvPhi (n + 1)).symm`. -/
theorem vvPhi_symm_succ {F : Type*} [Field F] (n : ℕ) (c : Fin (n + 1) → F) :
    (vvPhi (n + 1)).symm c =
      let b₀ := (vvPhi n).symm (Fin.init c)
      Fin.snoc b₀ (vvMuInv (-1 - dotProduct b₀ (Fin.init c)) (c (Fin.last n))) := rfl

/-- On `Fin 1 → F`, `vvPhi 1` applies `vvMu (-1)` coordinatewise. -/
theorem vvPhi_one_apply {F : Type*} [Field F] (b : Fin 1 → F) :
    vvPhi 1 b = fun _ ↦ vvMu (-1) (b 0) := by
  ext i
  rw [Subsingleton.elim i 0, vvPhi_succ]
  have hdot : dotProduct (Fin.init b) (vvPhi 0 (Fin.init b)) = 0 := by
    simp [dotProduct]
  rw [hdot, sub_zero, Fin.last_zero, Fin.snoc_zero]

/-- Entrywise evaluation of `vvPhi 1` at index `0`. -/
@[simp] theorem vvPhi_one_apply_zero {F : Type*} [Field F] (b : Fin 1 → F) :
    vvPhi 1 b 0 = vvMu (-1) (b 0) :=
  congrFun (vvPhi_one_apply b) 0

/-- For all `b : Fin n → F`, `dotProduct b (vvPhi n b) ≠ -1`. -/
theorem dotProduct_vvPhi_ne_neg_one {F : Type*} [Field F] (n : ℕ) (b : Fin n → F) :
    dotProduct b (vvPhi n b) ≠ -1 :=
  (vvPhiAux n).2 b

/-- Dual dot-product property: `dotProduct ((vvPhi n).symm c) c ≠ -1` for all `c : Fin n → F`. -/
theorem dotProduct_vvPhi_symm_ne_neg_one {F : Type*} [Field F] (n : ℕ) (c : Fin n → F) :
    dotProduct ((vvPhi n).symm c) c ≠ -1 := by
  simpa using dotProduct_vvPhi_ne_neg_one n ((vvPhi n).symm c)

/-- The matrix `smMatrix b (vvPhi n b)` is invertible for every `b : Fin n → F`. -/
theorem isUnit_smMatrix_vvPhi {F : Type*} [Field F] (n : ℕ) (b : Fin n → F) :
    IsUnit (smMatrix b (vvPhi n b)) :=
  (isUnit_smMatrix_iff b (vvPhi n b)).mpr (dotProduct_vvPhi_ne_neg_one n b)

/-- `smMatrix b (vvPhi n b) * smInv b (vvPhi n b) = 1`. -/
theorem smMatrix_mul_smInv_vvPhi {F : Type*} [Field F] (n : ℕ) (b : Fin n → F) :
    smMatrix b (vvPhi n b) * smInv b (vvPhi n b) = 1 :=
  smMatrix_mul_smInv (dotProduct_vvPhi_ne_neg_one n b)

/-- `smInv b (vvPhi n b) * smMatrix b (vvPhi n b) = 1`. -/
theorem smInv_mul_smMatrix_vvPhi {F : Type*} [Field F] (n : ℕ) (b : Fin n → F) :
    smInv b (vvPhi n b) * smMatrix b (vvPhi n b) = 1 :=
  smInv_mul_smMatrix (dotProduct_vvPhi_ne_neg_one n b)

end VogtVoigtBijection

/-! ### Lexically First Basis and Row-Relation Invariance -/

section LexicallyFirstBasis

/-- Indices of the lexically first row basis of `N : Matrix (Fin m) (Fin c) F`: those `i` whose
row `N i` does not lie in the span of strictly earlier rows `{N r | r < i}`. -/
noncomputable def lexBasisIndices {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : Finset (Fin m) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i : Fin m ↦ N i ∉ Submodule.span F {N r | r < i}

/-- Characterization of membership in `lexBasisIndices N` using `{N r | r < i}`. -/
theorem mem_lexBasisIndices_iff {F : Type*} [Field F] {m c : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {i : Fin m} :
    i ∈ lexBasisIndices N ↔ N i ∉ Submodule.span F {N r | r < i} := by
  classical
  simp [lexBasisIndices]

/-- Characterization of membership in `lexBasisIndices N` using `Set.range`. -/
theorem mem_lexBasisIndices_iff_range {F : Type*} [Field F] {m c : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {i : Fin m} :
    i ∈ lexBasisIndices N ↔
      N i ∉ Submodule.span F (Set.range fun r : {r : Fin m // r < i} ↦ N r.1) := by
  have hset : {N r | r < i} = Set.range (fun r : {r : Fin m // r < i} ↦ N r.1) := by
    ext x; simp
  rw [mem_lexBasisIndices_iff, hset]

/-- Rows indexed by `lexBasisIndices N` are linearly independent over `F`. -/
theorem linearIndependent_lexBasis {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) :
    LinearIndependent F (fun i : lexBasisIndices N ↦ N i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let S : Finset (lexBasisIndices N) := Finset.univ.filter fun i ↦ g i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S (fun i ↦ i.1) hS
  have hg₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hsplit := Finset.add_sum_erase Finset.univ (fun i : lexBasisIndices N ↦ g i • N i.1)
    (Finset.mem_univ i₀)
  rw [hg] at hsplit
  have hrest_mem : (∑ i ∈ Finset.univ.erase i₀, g i • N i.1) ∈
      Submodule.span F {N r | r < i₀.1} := by
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    by_cases hgi : g i = 0
    · rw [hgi, zero_smul]; exact Submodule.zero_mem _
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩
      have hle : i.1 ≤ i₀.1 := hi₀max i hiS
      have hne_val : i.1 ≠ i₀.1 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext hval)
      have hlt : i.1 < i₀.1 := lt_of_le_of_ne hle hne_val
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, hlt, rfl⟩)
  have hgi₀_mem : g i₀ • N i₀.1 ∈ Submodule.span F {N r | r < i₀.1} := by
    have heq : g i₀ • N i₀.1 = - ∑ i ∈ Finset.univ.erase i₀, g i • N i.1 :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    exact Submodule.neg_mem _ hrest_mem
  have hmem : N i₀.1 ∈ Submodule.span F {N r | r < i₀.1} := by
    have hsmul := Submodule.smul_mem _ (g i₀)⁻¹ hgi₀_mem
    rwa [smul_smul, inv_mul_cancel₀ hg₀, one_smul] at hsmul
  exact mem_lexBasisIndices_iff.mp i₀.2 hmem

/-- Rows indexed by `lexBasisIndices N` span the full row space of `N`. -/
theorem span_lexBasis_eq {F : Type*} [Field F] {m c : ℕ} (N : Matrix (Fin m) (Fin c) F) :
    Submodule.span F (Set.range (fun i : lexBasisIndices N ↦ N i.1)) =
      Submodule.span F (Set.range N) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.1, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    induction hk : i.val using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      by_cases hi : i ∈ lexBasisIndices N
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · have hmem : N i ∈ Submodule.span F {N r | r < i} := by
          simpa [mem_lexBasisIndices_iff] using hi
        refine Submodule.span_le.mpr ?_ hmem
        rintro _ ⟨r, hr, rfl⟩
        exact ih r.val (hk ▸ Fin.lt_def.mp hr) r rfl

/-- The number of lexically first basis indices equals `N.rank`. -/
theorem card_lexBasisIndices_eq_rank {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : (lexBasisIndices N).card = N.rank := by
  rw [N.rank_eq_finrank_span_row]
  change (lexBasisIndices N).card = Module.finrank F (Submodule.span F (Set.range N))
  rw [← span_lexBasis_eq N, finrank_span_eq_card (linearIndependent_lexBasis N),
    Fintype.card_coe]

/-- Strictly increasing enumeration `Fin N.rank → Fin m` of `lexBasisIndices N`. -/
noncomputable def lexBasisRowIdx {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : Fin N.rank → Fin m :=
  (lexBasisIndices N).orderEmbOfFin (card_lexBasisIndices_eq_rank N)

/-- `lexBasisRowIdx N` is strictly increasing. -/
theorem strictMono_lexBasisRowIdx {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : StrictMono (lexBasisRowIdx N) :=
  ((lexBasisIndices N).orderEmbOfFin (card_lexBasisIndices_eq_rank N)).strictMono

/-- `lexBasisRowIdx N` is injective. -/
theorem lexBasisRowIdx_injective {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : Function.Injective (lexBasisRowIdx N) :=
  (strictMono_lexBasisRowIdx N).injective

/-- Every index in the range of `lexBasisRowIdx N` belongs to `lexBasisIndices N`. -/
theorem lexBasisRowIdx_mem {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (k : Fin N.rank) :
    lexBasisRowIdx N k ∈ lexBasisIndices N :=
  Finset.orderEmbOfFin_mem (lexBasisIndices N) (card_lexBasisIndices_eq_rank N) k

/-- An index `i` belongs to `lexBasisIndices N` if and only if it lies in the range of
`lexBasisRowIdx N`. -/
theorem mem_lexBasisIndices_iff_mem_range {F : Type*} [Field F] {m c : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {i : Fin m} :
    i ∈ lexBasisIndices N ↔ i ∈ Set.range (lexBasisRowIdx N) := by
  change i ∈ lexBasisIndices N ↔
    i ∈ Set.range ((lexBasisIndices N).orderEmbOfFin (card_lexBasisIndices_eq_rank N))
  rw [Finset.range_orderEmbOfFin]
  rfl

/-- Submatrix `N_L` of `N` formed by the lexically first basis rows. -/
noncomputable def lexBasisSubmatrix {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : Matrix (Fin N.rank) (Fin c) F :=
  N.submatrix (lexBasisRowIdx N) id

/-- Entrywise formula for `lexBasisSubmatrix N`. -/
@[simp] theorem lexBasisSubmatrix_apply {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (k : Fin N.rank) (j : Fin c) :
    lexBasisSubmatrix N k j = N (lexBasisRowIdx N k) j := rfl

/-- Row-wise formula for `lexBasisSubmatrix N`. -/
theorem lexBasisSubmatrix_row {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (k : Fin N.rank) :
    lexBasisSubmatrix N k = N (lexBasisRowIdx N k) := rfl

/-- The rows of `lexBasisSubmatrix N` are linearly independent. -/
theorem linearIndependent_lexBasisSubmatrix {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : LinearIndependent F (lexBasisSubmatrix N) := by
  let f : Fin N.rank → lexBasisIndices N := fun k ↦ ⟨lexBasisRowIdx N k, lexBasisRowIdx_mem N k⟩
  have hf : Function.Injective f := fun k₁ k₂ h ↦
    lexBasisRowIdx_injective N (congrArg Subtype.val h)
  exact (linearIndependent_lexBasis N).comp f hf

/-- The rows of `lexBasisSubmatrix N` span the row space of `N`. -/
theorem span_lexBasisSubmatrix_eq {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) :
    Submodule.span F (Set.range (lexBasisSubmatrix N)) = Submodule.span F (Set.range N) := by
  have hrange : Set.range (lexBasisSubmatrix N) =
      Set.range (fun i : lexBasisIndices N ↦ N i.1) := by
    ext v; constructor
    · rintro ⟨k, rfl⟩; exact ⟨⟨lexBasisRowIdx N k, lexBasisRowIdx_mem N k⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨k, hk⟩ := mem_lexBasisIndices_iff_mem_range.mp hi
      exact ⟨k, congrArg N hk⟩
  rw [hrange, span_lexBasis_eq N]

/-- `lexBasisSubmatrix N` has rank equal to `N.rank`. -/
theorem rank_lexBasisSubmatrix {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) : (lexBasisSubmatrix N).rank = N.rank := by
  unfold lexBasisSubmatrix
  rw [(linearIndependent_lexBasisSubmatrix N).rank_matrix, Fintype.card_fin]

/-- Unique coordinate vector `c : Fin N.rank → F` expressing `v ∈ span (range N)` as `c ᵥ* N_L`. -/
noncomputable def lexBasisCoord {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) {v : Fin c → F}
    (hv : v ∈ Submodule.span F (Set.range N)) : Fin N.rank → F :=
  ((Submodule.mem_span_range_iff_exists_fun F).mp
    (span_lexBasisSubmatrix_eq N ▸ hv)).choose

/-- Reconstructing `v` from its lexically first basis coordinates via `vecMul`. -/
theorem vecMul_lexBasisSubmatrix_lexBasisCoord {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) {v : Fin c → F}
    (hv : v ∈ Submodule.span F (Set.range N)) :
    lexBasisCoord N hv ᵥ* lexBasisSubmatrix N = v := by
  rw [Matrix.vecMul_eq_sum]
  exact ((Submodule.mem_span_range_iff_exists_fun F).mp
    (span_lexBasisSubmatrix_eq N ▸ hv)).choose_spec

/-- Uniqueness of coordinates with respect to `lexBasisSubmatrix N`. -/
theorem eq_lexBasisCoord_of_vecMul_eq {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) {v : Fin c → F}
    (hv : v ∈ Submodule.span F (Set.range N)) {α : Fin N.rank → F}
    (hα : α ᵥ* lexBasisSubmatrix N = v) : α = lexBasisCoord N hv := by
  have hsub : (α - lexBasisCoord N hv) ᵥ* lexBasisSubmatrix N = 0 := by
    rw [Matrix.sub_vecMul, hα, vecMul_lexBasisSubmatrix_lexBasisCoord, sub_self]
  rw [Matrix.vecMul_eq_sum] at hsub
  have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_lexBasisSubmatrix N))
    (α - lexBasisCoord N hv) hsub
  ext k
  exact sub_eq_zero.mp (hli k)

/-- `lexBasisCoord` of `0` is `0`. -/
@[simp] theorem lexBasisCoord_zero {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) :
    lexBasisCoord N (Submodule.zero_mem _) = 0 :=
  (eq_lexBasisCoord_of_vecMul_eq N (Submodule.zero_mem _) (Matrix.zero_vecMul _)).symm

/-- Additivity of `lexBasisCoord`. -/
theorem lexBasisCoord_add {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) {u v : Fin c → F}
    (hu : u ∈ Submodule.span F (Set.range N))
    (hv : v ∈ Submodule.span F (Set.range N)) :
    lexBasisCoord N (Submodule.add_mem _ hu hv) =
      lexBasisCoord N hu + lexBasisCoord N hv := by
  symm
  refine eq_lexBasisCoord_of_vecMul_eq N (Submodule.add_mem _ hu hv) ?_
  rw [Matrix.add_vecMul, vecMul_lexBasisSubmatrix_lexBasisCoord,
    vecMul_lexBasisSubmatrix_lexBasisCoord]

/-- Scalar homogeneity of `lexBasisCoord`. -/
theorem lexBasisCoord_smul {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (a : F) {v : Fin c → F}
    (hv : v ∈ Submodule.span F (Set.range N)) :
    lexBasisCoord N (Submodule.smul_mem _ a hv) = a • lexBasisCoord N hv := by
  symm
  refine eq_lexBasisCoord_of_vecMul_eq N (Submodule.smul_mem _ a hv) ?_
  rw [Matrix.smul_vecMul, vecMul_lexBasisSubmatrix_lexBasisCoord]

/-- Negation property of `lexBasisCoord`. -/
theorem lexBasisCoord_neg {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) {v : Fin c → F}
    (hv : v ∈ Submodule.span F (Set.range N)) :
    lexBasisCoord N (Submodule.neg_mem _ hv) = -lexBasisCoord N hv := by
  symm
  refine eq_lexBasisCoord_of_vecMul_eq N (Submodule.neg_mem _ hv) ?_
  rw [Matrix.neg_vecMul, vecMul_lexBasisSubmatrix_lexBasisCoord]

/-- Subtractivity of `lexBasisCoord`. -/
theorem lexBasisCoord_sub {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) {u v : Fin c → F}
    (hu : u ∈ Submodule.span F (Set.range N))
    (hv : v ∈ Submodule.span F (Set.range N)) :
    lexBasisCoord N (Submodule.sub_mem _ hu hv) =
      lexBasisCoord N hu - lexBasisCoord N hv := by
  symm
  refine eq_lexBasisCoord_of_vecMul_eq N (Submodule.sub_mem _ hu hv) ?_
  rw [Matrix.sub_vecMul, vecMul_lexBasisSubmatrix_lexBasisCoord,
    vecMul_lexBasisSubmatrix_lexBasisCoord]

/-- Coordinates of a basis row `N (lexBasisRowIdx N k)` form the standard unit vector. -/
theorem lexBasisCoord_row_lexBasisRowIdx {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (k : Fin N.rank) :
    lexBasisCoord N (Submodule.subset_span ⟨lexBasisRowIdx N k, rfl⟩) = Pi.single k 1 := by
  symm
  refine eq_lexBasisCoord_of_vecMul_eq N (Submodule.subset_span ⟨lexBasisRowIdx N k, rfl⟩) ?_
  rw [Matrix.single_one_vecMul]
  rfl

/-- `lexBasisCoord` bundled as an `F`-linear map from the row space of `N` to `Fin N.rank → F`. -/
noncomputable def lexBasisCoordLinear {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) :
    Submodule.span F (Set.range N) →ₗ[F] (Fin N.rank → F) where
  toFun x := lexBasisCoord N x.2
  map_add' x y := lexBasisCoord_add N x.2 y.2
  map_smul' a x := lexBasisCoord_smul N a x.2

@[simp] theorem lexBasisCoordLinear_apply {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (x : Submodule.span F (Set.range N)) :
    lexBasisCoordLinear N x = lexBasisCoord N x.2 := rfl

/-- Any column vector `d = N *ᵥ x` has entry `d u` given by pairing `lexBasisCoord` of row `u`
with `lexBasisSubmatrix N *ᵥ x`. -/
theorem dotProduct_lexBasisCoord_of_mulVec {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (x : Fin c → F) (u : Fin m) :
    (N *ᵥ x) u = dotProduct (lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩))
      (lexBasisSubmatrix N *ᵥ x) := by
  have hrow := vecMul_lexBasisSubmatrix_lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)
  calc (N *ᵥ x) u
      = dotProduct (N u) x := rfl
    _ = dotProduct (lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩) ᵥ* lexBasisSubmatrix N) x := by
          rw [hrow]
    _ = dotProduct (lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩))
          (lexBasisSubmatrix N *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm

/-- Given `b : Fin N.rank → F`, the column vector defined on row `u` by pairing `lexBasisCoord` of
row `u` with `b` lies in the column space `LinearMap.range N.mulVecLin`. -/
theorem mem_range_mulVecLin_of_dotProduct_lexBasisCoord {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (b : Fin N.rank → F) :
    (fun u ↦ dotProduct (lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)) b) ∈
      LinearMap.range N.mulVecLin := by
  obtain ⟨x, hx⟩ := (linearIndependent_lexBasisSubmatrix N).mulVec_surjective b
  refine ⟨x, funext fun u ↦ ?_⟩
  change (N *ᵥ x) u = _
  change lexBasisSubmatrix N *ᵥ x = b at hx
  rw [dotProduct_lexBasisCoord_of_mulVec, hx]

/-! #### Row-Relation Invariance and Column-Space Adjunction -/

private theorem mem_span_lt_iff_exists_vecMul_eq_zero {F : Type*} [Field F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (i : Fin m) :
    N i ∈ Submodule.span F {N r | r < i} ↔
      ∃ α : Fin m → F, α i = 1 ∧ (∀ r, i < r → α r = 0) ∧ α ᵥ* N = 0 := by
  constructor
  · intro hi
    have hset : {N r | r < i} = Set.range (fun r : {r : Fin m // r < i} ↦ N r.1) := by
      ext x; simp
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hi
    obtain ⟨β, hβ⟩ := hi
    let α : Fin m → F := fun r ↦ if hr : r < i then -β ⟨r, hr⟩ else if r = i then 1 else 0
    refine ⟨α, ?_, ?_, ?_⟩
    · simp [α]
    · intro r hr
      simp [α, not_lt_of_gt hr, ne_of_gt hr]
    · rw [Matrix.vecMul_eq_sum]
      have hsplit : (∑ r : Fin m, α r • N r) =
          N i - ∑ r : {r : Fin m // r < i}, β r • N r.1 := by
        have hlt_eq : ∑ r : Fin m, (if r < i then α r • N r else 0) =
            - ∑ r : {r : Fin m // r < i}, β r • N r.1 := by
          rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun r _ ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
            (fun r hr ↦ by
              have hlt : r < i := (Finset.mem_filter.mp hr).2
              simp [α, hlt])
        have hge_eq : ∑ r : Fin m, (if ¬ r < i then α r • N r else 0) = N i := by
          rw [Finset.sum_eq_single i]
          · simp [α]
          · intro r _ hr
            by_cases hlt : r < i
            · simp [hlt]
            · simp [α, hlt, hr]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        calc (∑ r : Fin m, α r • N r)
            = (∑ r : Fin m, if r < i then α r • N r else 0) +
                (∑ r : Fin m, if ¬ r < i then α r • N r else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              split_ifs <;> simp
          _ = - (∑ r : {r : Fin m // r < i}, β r • N r.1) + N i := by rw [hlt_eq, hge_eq]
          _ = N i - ∑ r : {r : Fin m // r < i}, β r • N r.1 := sub_eq_neg_add _ _ |>.symm
      rw [hsplit, hβ, sub_self]
  · rintro ⟨α, hαi, hαgt, hvec⟩
    rw [Matrix.vecMul_eq_sum] at hvec
    have hsplit : N i + ∑ r ∈ Finset.univ.filter (· < i), α r • N r = 0 := by
      rw [← hvec]
      have hsub : ∑ r : Fin m, α r • N r =
          α i • N i + ∑ r ∈ Finset.univ.erase i, α r • N r :=
        (Finset.add_sum_erase Finset.univ (fun r ↦ α r • N r) (Finset.mem_univ i)).symm
      rw [hsub, hαi, one_smul]
      congr 1
      refine Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)
      · exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hr).2, Finset.mem_univ r⟩
      · have hne : r ≠ i := (Finset.mem_erase.mp hr).1
        have hnlt : ¬ r < i := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
        have hgt : i < r := lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
        rw [hαgt r hgt, zero_smul]
    have hNi : N i = - ∑ r ∈ Finset.univ.filter (· < i), α r • N r :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [hNi]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩))

/-- Matrices with the same left-kernel row relations have identical lexically first basis
index sets. -/
theorem lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff {F : Type*} [Field F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) :
    lexBasisIndices N' = lexBasisIndices N := by
  ext i
  rw [mem_lexBasisIndices_iff, mem_lexBasisIndices_iff,
    mem_span_lt_iff_exists_vecMul_eq_zero N' i, mem_span_lt_iff_exists_vecMul_eq_zero N i]
  simp_rw [hrel]

/-- Matrices with the same left-kernel row relations have equal rank. -/
theorem rank_eq_of_forall_vecMul_eq_zero_iff {F : Type*} [Field F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) :
    N'.rank = N.rank := by
  rw [← card_lexBasisIndices_eq_rank N', ← card_lexBasisIndices_eq_rank N,
    lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff hrel]

/-- Matrices with the same left-kernel row relations have the same `lexBasisRowIdx` up to
`Fin.cast`. -/
theorem lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff {F : Type*} [Field F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) (k : Fin N'.rank) :
    lexBasisRowIdx N' k =
      lexBasisRowIdx N (k.cast (rank_eq_of_forall_vecMul_eq_zero_iff hrel)) := by
  have hidx := lexBasisIndices_eq_of_forall_vecMul_eq_zero_iff hrel
  have hmono : StrictMono
      (fun k : Fin N'.rank ↦
        lexBasisRowIdx N (k.cast (rank_eq_of_forall_vecMul_eq_zero_iff hrel))) :=
    fun _ _ hlt ↦ strictMono_lexBasisRowIdx N hlt
  have hmem : ∀ k : Fin N'.rank,
      lexBasisRowIdx N (k.cast (rank_eq_of_forall_vecMul_eq_zero_iff hrel)) ∈
        lexBasisIndices N' :=
    fun k ↦ hidx ▸ lexBasisRowIdx_mem N _
  have heq := Finset.orderEmbOfFin_unique (card_lexBasisIndices_eq_rank N') hmem hmono
  exact (congrFun heq k).symm

/-- Matrices with the same left-kernel row relations assign the same `lexBasisCoord` to every
row `u : Fin m` (up to `Fin.cast`). -/
theorem lexBasisCoord_eq_of_forall_vecMul_eq_zero_iff {F : Type*} [Field F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) (u : Fin m) (k : Fin N'.rank) :
    lexBasisCoord N' (Submodule.subset_span ⟨u, rfl⟩) k =
      lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)
        (k.cast (rank_eq_of_forall_vecMul_eq_zero_iff hrel)) := by
  let α := lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)
  let hrank := rank_eq_of_forall_vecMul_eq_zero_iff hrel
  let β : Fin m → F :=
    Pi.single u (-1 : F) + ∑ j : Fin N.rank, Pi.single (lexBasisRowIdx N j) (α j)
  have hβN : β ᵥ* N = 0 := by
    rw [Matrix.add_vecMul, Matrix.single_vecMul, Matrix.sum_vecMul]
    simp only [Matrix.single_vecMul, neg_smul, one_smul]
    change -(N u) + ∑ j : Fin N.rank, α j • N (lexBasisRowIdx N j) = 0
    have hsum : (∑ j : Fin N.rank, α j • N (lexBasisRowIdx N j)) = N u := by
      have hvec := vecMul_lexBasisSubmatrix_lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩)
      rwa [Matrix.vecMul_eq_sum] at hvec
    rw [hsum, neg_add_cancel]
  have hβN' : β ᵥ* N' = 0 := (hrel β).mp hβN
  rw [Matrix.add_vecMul, Matrix.single_vecMul, Matrix.sum_vecMul] at hβN'
  simp only [Matrix.single_vecMul, neg_smul, one_smul] at hβN'
  change -(N' u) + ∑ j : Fin N.rank, α j • N' (lexBasisRowIdx N j) = 0 at hβN'
  have hsum' : (∑ j : Fin N.rank, α j • N' (lexBasisRowIdx N j)) = N' u :=
    (eq_of_neg_add_eq_zero hβN').symm
  have hreidx : (α ∘ Fin.cast hrank) ᵥ* lexBasisSubmatrix N' = N' u := by
    rw [Matrix.vecMul_eq_sum]
    have hcast : (∑ j' : Fin N'.rank, (α ∘ Fin.cast hrank) j' • lexBasisSubmatrix N' j') =
        ∑ j : Fin N.rank, α j • N' (lexBasisRowIdx N j) := by
      refine Fintype.sum_equiv (Fin.castOrderIso hrank).toEquiv _ _ fun j' ↦ ?_
      simp [lexBasisSubmatrix_row, lexBasisRowIdx_eq_of_forall_vecMul_eq_zero_iff hrel]
    rw [hcast, hsum']
  have hcoord := (eq_lexBasisCoord_of_vecMul_eq N' (Submodule.subset_span ⟨u, rfl⟩) hreidx).symm
  exact congrFun hcoord k

/-- Function-level version of `lexBasisCoord_eq_of_forall_vecMul_eq_zero_iff`. -/
theorem lexBasisCoord_comp_eq_of_forall_vecMul_eq_zero_iff {F : Type*} [Field F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) (u : Fin m) :
    lexBasisCoord N' (Submodule.subset_span ⟨u, rfl⟩) =
      lexBasisCoord N (Submodule.subset_span ⟨u, rfl⟩) ∘
        Fin.cast (rank_eq_of_forall_vecMul_eq_zero_iff hrel) :=
  funext (lexBasisCoord_eq_of_forall_vecMul_eq_zero_iff hrel u)

/-- An injective linear map on the row space of `N` preserves all left-kernel row relations. -/
theorem forall_vecMul_eq_zero_iff_of_injective_map {F : Type*} [CommRing F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (Λ : Submodule.span F (Set.range N) →ₗ[F] (Fin c' → F))
    (hΛ : Function.Injective Λ)
    (hN' : ∀ r : Fin m, N' r = Λ ⟨N r, Submodule.subset_span ⟨r, rfl⟩⟩) :
    ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0 := by
  intro α
  let x : Submodule.span F (Set.range N) :=
    ∑ r : Fin m, α r • ⟨N r, Submodule.subset_span ⟨r, rfl⟩⟩
  have hxval : (x : Fin c → F) = α ᵥ* N := by
    rw [Matrix.vecMul_eq_sum]
    simp [x]
  have hΛx : Λ x = α ᵥ* N' := by
    rw [Matrix.vecMul_eq_sum]
    dsimp only [x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [LinearMap.map_smul, ← hN' r]
  rw [← hΛx, map_eq_zero_iff Λ hΛ, ← Subtype.coe_inj, Submodule.coe_zero, hxval]

/-- `α ᵥ* N = 0` if and only if `α` is orthogonal to every vector in the column space of `N`. -/
theorem vecMul_eq_zero_iff_forall_mem_range_mulVecLin {F : Type*} [CommSemiring F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (α : Fin m → F) :
    α ᵥ* N = 0 ↔ ∀ d ∈ LinearMap.range N.mulVecLin, dotProduct α d = 0 := by
  constructor
  · rintro h d ⟨x, rfl⟩
    change dotProduct α (N *ᵥ x) = 0
    rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    ext j
    have hj : N.col j ∈ LinearMap.range N.mulVecLin := by
      classical
      exact ⟨Pi.single j 1, Matrix.mulVec_single_one N j⟩
    exact h (N.col j) hj

/-- Two matrices with the same column space have the same left-kernel row relations. -/
theorem forall_vecMul_eq_zero_iff_of_range_mulVecLin_eq {F : Type*} [CommSemiring F] {m c c' : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {N' : Matrix (Fin m) (Fin c') F}
    (hrng : LinearMap.range N.mulVecLin = LinearMap.range N'.mulVecLin) :
    ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0 := by
  intro α
  rw [vecMul_eq_zero_iff_forall_mem_range_mulVecLin,
    vecMul_eq_zero_iff_forall_mem_range_mulVecLin, hrng]

/-- Adjoining a column `d` from the column space of `N₁` preserves left-kernel row relations. -/
theorem forall_vecMul_eq_zero_iff_snoc_colSpace {F : Type*} [CommSemiring F] {m c₁ : ℕ}
    {N₁ : Matrix (Fin m) (Fin c₁) F} {d : Fin m → F}
    (hd : d ∈ LinearMap.range N₁.mulVecLin) :
    ∀ α : Fin m → F, α ᵥ* (Matrix.of fun r ↦ Fin.snoc (N₁ r) (d r)) = 0 ↔ α ᵥ* N₁ = 0 := by
  intro α
  constructor
  · intro h
    ext j
    have hj := congrFun h j.castSucc
    simpa [Matrix.vecMul, dotProduct, Fin.snoc_castSucc] using hj
  · intro h
    ext j
    cases j using Fin.lastCases with
    | last =>
      have hd0 : dotProduct α d = 0 :=
        (vecMul_eq_zero_iff_forall_mem_range_mulVecLin N₁ α).mp h d hd
      simpa [Matrix.vecMul, dotProduct, Fin.snoc_last] using hd0
    | cast k =>
      have hk := congrFun h k
      simpa [Matrix.vecMul, dotProduct, Fin.snoc_castSucc] using hk

/-- Adjoining a column `d` from the column space of `N₁` while replacing/transforming `N₁` by `N'`
preserves left-kernel row relations. -/
theorem forall_vecMul_eq_zero_iff_of_append_colSpace {F : Type*} [CommSemiring F] {m c₁ c' : ℕ}
    {N₁ : Matrix (Fin m) (Fin c₁) F} {N' : Matrix (Fin m) (Fin c') F} {d : Fin m → F}
    (hd : d ∈ LinearMap.range N₁.mulVecLin)
    (hrel : ∀ α : Fin m → F, α ᵥ* N₁ = 0 ↔ α ᵥ* N' = 0) :
    ∀ α : Fin m → F, α ᵥ* (Matrix.of fun r ↦ Fin.snoc (N₁ r) (d r)) = 0 ↔ α ᵥ* N' = 0 :=
  fun α ↦ (forall_vecMul_eq_zero_iff_snoc_colSpace hd α).trans (hrel α)

/-- Appending a zero column preserves left-kernel row relations. -/
theorem forall_vecMul_eq_zero_iff_snoc_zero {F : Type*} [CommSemiring F] {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) :
    ∀ α : Fin m → F, α ᵥ* (Matrix.of fun r ↦ Fin.snoc (N r) 0) = 0 ↔ α ᵥ* N = 0 :=
  forall_vecMul_eq_zero_iff_snoc_colSpace (Submodule.zero_mem _)

/-- Left-kernel row relations of a horizontal block matrix `[A | B]` split into those of `A`
and `B`. -/
theorem forall_vecMul_eq_zero_iff_fromCols {F : Type*} [Semiring F] {m c₁ c₂ : ℕ}
    (A : Matrix (Fin m) (Fin c₁) F) (B : Matrix (Fin m) (Fin c₂) F) (α : Fin m → F) :
    α ᵥ* Matrix.fromCols A B = 0 ↔ α ᵥ* A = 0 ∧ α ᵥ* B = 0 := by
  constructor
  · intro h
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · simpa [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl] using congrFun h (Sum.inl j)
    · simpa [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr] using congrFun h (Sum.inr j)
  · rintro ⟨hA, hB⟩
    ext j
    cases j with
    | inl j₁ => simpa [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inl] using congrFun hA j₁
    | inr j₂ => simpa [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr] using congrFun hB j₂

/-- Reindexing columns by an equivalence preserves left-kernel row relations. -/
theorem forall_vecMul_eq_zero_iff_submatrix_equiv {F : Type*} [Semiring F] {m : ℕ}
    {ι₁ ι₂ : Type*} (N : Matrix (Fin m) ι₁ F) (e : ι₂ ≃ ι₁) :
    ∀ α : Fin m → F, α ᵥ* N.submatrix id e = 0 ↔ α ᵥ* N = 0 := by
  intro α
  constructor
  · intro h
    ext j
    have hj := congrFun h (e.symm j)
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using hj
  · intro h
    ext j
    have hj := congrFun h (e j)
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using hj

private lemma sum_coe_eq_vecMul {F : Type*} [Semiring F] {m : ℕ} {ι : Type*}
    (N : Matrix (Fin m) ι F) (S : Finset (Fin m)) (g : S → F) :
    (∑ u : S, g u • N u.1) = (fun r ↦ if hr : r ∈ S then g ⟨r, hr⟩ else 0) ᵥ* N := by
  let α : Fin m → F := fun r ↦ if hr : r ∈ S then g ⟨r, hr⟩ else 0
  calc (∑ u : S, g u • N u.1)
      = ∑ u : S, α u.1 • N u.1 := Finset.sum_congr rfl fun u _ ↦ by simp [α, u.2]
    _ = ∑ r ∈ S, α r • N r := Finset.sum_coe_sort S (fun r ↦ α r • N r)
    _ = ∑ r : Fin m, α r • N r :=
        Finset.sum_subset (Finset.subset_univ S) fun r _ hr ↦ by simp [α, hr]
    _ = α ᵥ* N := (Matrix.vecMul_eq_sum α N).symm

private lemma linearIndependent_rows_of_forall_vecMul_eq_zero_imp {F : Type*} [Ring F]
    {m : ℕ} {ι₁ ι₂ : Type*} {N : Matrix (Fin m) ι₁ F} {N' : Matrix (Fin m) ι₂ F}
    (himp : ∀ α : Fin m → F, α ᵥ* N' = 0 → α ᵥ* N = 0) (S : Finset (Fin m))
    (hli : LinearIndependent F (fun u : S ↦ N u.1)) :
    LinearIndependent F (fun u : S ↦ N' u.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  rw [sum_coe_eq_vecMul] at hg
  have hN : (fun r ↦ if hr : r ∈ S then g ⟨r, hr⟩ else 0) ᵥ* N = 0 := himp _ hg
  rw [← sum_coe_eq_vecMul] at hN
  exact hli g hN

/-- Matrices with identical left-kernel row relations have identical index sets of linearly
independent rows. -/
theorem linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff {F : Type*} [Ring F]
    {m : ℕ} {ι₁ ι₂ : Type*} {N : Matrix (Fin m) ι₁ F} {N' : Matrix (Fin m) ι₂ F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) (S : Finset (Fin m)) :
    LinearIndependent F (fun u : S ↦ N u.1) ↔ LinearIndependent F (fun u : S ↦ N' u.1) :=
  ⟨linearIndependent_rows_of_forall_vecMul_eq_zero_imp (fun α ↦ (hrel α).mpr) S,
   linearIndependent_rows_of_forall_vecMul_eq_zero_imp (fun α ↦ (hrel α).mp) S⟩

/-- `Set` version of `linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff`. -/
theorem linearIndependent_rows_set_iff_of_forall_vecMul_eq_zero_iff {F : Type*} [Ring F]
    {m : ℕ} {ι₁ ι₂ : Type*} {N : Matrix (Fin m) ι₁ F} {N' : Matrix (Fin m) ι₂ F}
    (hrel : ∀ α : Fin m → F, α ᵥ* N = 0 ↔ α ᵥ* N' = 0) (S : Set (Fin m)) :
    LinearIndependent F (fun u : S ↦ N u.1) ↔ LinearIndependent F (fun u : S ↦ N' u.1) := by
  classical
  let e : S.toFinset ≃ S :=
    { toFun := fun u ↦ ⟨u.1, Set.mem_toFinset.mp u.2⟩
      invFun := fun u ↦ ⟨u.1, Set.mem_toFinset.mpr u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hN : LinearIndependent F (fun u : S ↦ N u.1) ↔
      LinearIndependent F (fun u : S.toFinset ↦ N u.1) :=
    (linearIndependent_equiv' e rfl).symm
  have hN' : LinearIndependent F (fun u : S ↦ N' u.1) ↔
      LinearIndependent F (fun u : S.toFinset ↦ N' u.1) :=
    (linearIndependent_equiv' e rfl).symm
  exact hN.trans
    ((linearIndependent_rows_iff_of_forall_vecMul_eq_zero_iff hrel S.toFinset).trans hN'.symm)

end LexicallyFirstBasis

/-! ### Benchmark Examples Over Arbitrary Fields -/

section BenchmarkExamples

/-- Determinant and inverse sanity check for `smMatrix` and `vvPhi 2` over any field `F`. -/
theorem benchmark_smMatrix_vvPhi_two {F : Type*} [Field F] (b₀ b₁ : F) :
    let b : Fin 2 → F := ![b₀, b₁]
    let c := vvPhi 2 b
    (smMatrix b c).det ≠ 0 ∧ smMatrix b c * smInv b c = 1 := by
  intro b c
  have hne : dotProduct b c ≠ -1 := dotProduct_vvPhi_ne_neg_one 2 b
  exact ⟨(smMatrix_det_ne_zero_iff b c).mpr hne, smMatrix_mul_smInv hne⟩

/-- Benchmark 3×3 matrix over an arbitrary field `F` whose middle row is a scalar multiple of the
first row and whose last row is independent, verifying `lexBasisIndices = {0, 2}` and rank `2`. -/
theorem benchmark_lexBasis_three_by_three {F : Type*} [Field F] (a b c : F) :
    let N : Matrix (Fin 3) (Fin 3) F := ![![1, 0, a], ![b, 0, b * a], ![0, 1, c]]
    ∃ (hr : N.rank = 2), lexBasisIndices N = {0, 2} ∧
      lexBasisCoord N (Submodule.subset_span ⟨1, rfl⟩) ∘ Fin.cast hr.symm = ![b, 0] := by
  intro N
  have h0 : (0 : Fin 3) ∈ lexBasisIndices N := by
    rw [mem_lexBasisIndices_iff]
    have hlt : ({N r | r < (0 : Fin 3)} : Set (Fin 3 → F)) = ∅ := by
      ext v; simp
    rw [hlt, Submodule.span_empty]
    intro hmem
    have h00 := congrFun ((Submodule.mem_bot F).mp hmem) 0
    simp [N] at h00
  have h1 : (1 : Fin 3) ∉ lexBasisIndices N := by
    rw [mem_lexBasisIndices_iff, not_not]
    have heq : N 1 = b • N 0 := by
      ext j
      fin_cases j <;> simp [N]
    rw [heq]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨0, by decide, rfl⟩)
  have h2 : (2 : Fin 3) ∈ lexBasisIndices N := by
    rw [mem_lexBasisIndices_iff]
    intro hmem
    have hset : ({N r | r < (2 : Fin 3)} : Set (Fin 3 → F)) =
        Set.range (fun r : {r : Fin 3 // r < 2} ↦ N r.1) := by
      ext v; simp
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨γ, hγ⟩ := hmem
    have hzero : ∀ r : {r : Fin 3 // r < 2}, N r.1 1 = 0 := by
      rintro ⟨r, hr⟩
      fin_cases r
      · simp [N]
      · simp [N]
      · exact absurd hr (by decide)
    have hcoord1 := congrFun hγ 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord1
    have hsum0 : (∑ x : {r : Fin 3 // r < 2}, γ x * N x.1 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hzero x, mul_zero]
    rw [hsum0] at hcoord1
    simp [N] at hcoord1
  have hidx : lexBasisIndices N = {0, 2} := by
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2]
  have hrank : N.rank = 2 := by
    rw [← card_lexBasisIndices_eq_rank N, hidx]
    decide
  let i0 : Fin N.rank := ⟨0, by omega⟩
  let i1 : Fin N.rank := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (by decide)
  have hrow0 : lexBasisRowIdx N i0 = 0 := by
    have hmem0 := lexBasisRowIdx_mem N i0
    have hmem1 := lexBasisRowIdx_mem N i1
    have hlt := strictMono_lexBasisRowIdx N hi01
    rw [hidx] at hmem0 hmem1
    rcases Finset.mem_insert.mp hmem0 with h00 | h02
    · exact h00
    · rw [Finset.mem_singleton.mp h02] at hlt
      rcases Finset.mem_insert.mp hmem1 with h10 | h12
      · rw [h10] at hlt; exact absurd hlt (by decide)
      · rw [Finset.mem_singleton.mp h12] at hlt; exact absurd hlt (by decide)
  have hrow1 : lexBasisRowIdx N i1 = 2 := by
    have hmem1 := lexBasisRowIdx_mem N i1
    have hlt := strictMono_lexBasisRowIdx N hi01
    rw [hrow0] at hlt
    rw [hidx] at hmem1
    rcases Finset.mem_insert.mp hmem1 with h10 | h12
    · rw [h10] at hlt; exact absurd hlt (by decide)
    · exact Finset.mem_singleton.mp h12
  have hvec : ((![b, 0] : Fin 2 → F) ∘ Fin.cast hrank) ᵥ* lexBasisSubmatrix N = N 1 := by
    rw [Matrix.vecMul_eq_sum]
    simp_rw [lexBasisSubmatrix_row]
    have hsum : (∑ i : Fin N.rank, (![b, 0] ∘ Fin.cast hrank) i • N (lexBasisRowIdx N i)) =
        ∑ k : Fin 2, (![b, 0] : Fin 2 → F) k • N (lexBasisRowIdx N (k.cast hrank.symm)) :=
      Fintype.sum_equiv (Fin.castOrderIso hrank).toEquiv _ _ fun j ↦ by simp
    rw [hsum, Fin.sum_univ_two]
    have hcast0 : (0 : Fin 2).cast hrank.symm = i0 := rfl
    have hcast1 : (1 : Fin 2).cast hrank.symm = i1 := rfl
    rw [hcast0, hcast1, hrow0, hrow1]
    ext j
    fin_cases j <;> simp [N]
  have hcoord := eq_lexBasisCoord_of_vecMul_eq N (Submodule.subset_span ⟨1, rfl⟩) hvec
  refine ⟨hrank, hidx, ?_⟩
  ext k
  simpa using congrFun hcoord.symm (k.cast hrank.symm)

end BenchmarkExamples

end Papers.arxiv_2407_06559

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Dovod Khojasteh Slakuyeh, "A
   modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of
   linear equations", arXiv:2402.11184 (v1), https://arxiv.org/abs/2402.11184v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_11184/README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.LinearAlgebra.Matrix.OfReal

import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import PaperLib.NumericalAnalysis.SaddlePoint.Spectral

/-!
# Block Linear System, PRESB/MPRESB Preconditioners, Factorizations, and Spectral Enclosure

Formalization of the definitions, block factorizations, invertibility results, and PRESB
spectral inclusion from Section 1 and Section 2 setup of Axelsson and Salkuyeh
(`arXiv:2402.11184v1`).

## Main declarations

- Quadratic-form bridges:
  `isStrictlyAccretive_iff_re_star_dotProduct_pos`,
  `re_star_dotProduct_pos_iff_posDef_add_conjTranspose`,
  `isAccretive_iff_re_star_dotProduct_nonneg`,
  `re_star_dotProduct_nonneg_iff_posSemidef_add_conjTranspose`,
  `posDef_iff_isHermitian_and_isStrictlyAccretive`,
  `posSemidef_iff_isHermitian_and_isAccretive`.
- Block system matrix and real-complex equivalence:
  `blockSystemMatrix`, `blockSystemMatrix_def`, `blockSystemMatrix_apply_inl_inl`,
  `blockSystemMatrix_apply_inl_inr`, `blockSystemMatrix_apply_inr_inl`,
  `blockSystemMatrix_apply_inr_inr`, `blockSystemMatrix_mulVec`,
  `realBlockMatrix`, `realBlockMatrix_def`, `realBlockMatrix_mulVec`,
  `complex_mulVec_eq_iff_realBlockMatrix`,
  `realBlockMatrix_map_ofReal_eq_blockSystemMatrix`,
  `blockSystemMatrix_add_conjTranspose`,
  `isStrictlyAccretive_blockSystemMatrix`, `isUnit_blockSystemMatrix`.
- PRESB and MPRESB preconditioners and factorizations:
  `presbRealMatrix`, `presbRealMatrix_def`, `presbMatrix`, `presbMatrix_def`,
  `presbMatrix_mulVec`, `presbMatrix_sub_blockSystemMatrix`,
  `presbRealMatrix_map_ofReal_eq_presbMatrix`,
  `presbFactorMatrix`, `presbFactorMatrix_def`,
  `unitUpperBlock`, `unitUpperBlock_def`, `invUnitUpperBlock`, `invUnitUpperBlock_def`,
  `invUnitUpperBlock_mul_unitUpperBlock`, `unitUpperBlock_mul_invUnitUpperBlock`,
  `isUnit_unitUpperBlock`, `isUnit_invUnitUpperBlock`, `inv_unitUpperBlock`,
  `inv_invUnitUpperBlock`, `presbMatrix_eq_factorization`,
  `mpresbMatrix`, `mpresbMatrix_def`, `mpresbMatrix_mulVec`,
  `mpresbMatrix_eq_presbMatrix_half_add_conjTranspose`,
  `mpresbFactorMatrix`, `mpresbFactorMatrix_def`, `mpresbMatrix_eq_factorization`.
- Invertibility and `Q⁻¹ * A` spectral enclosure in `[1 / 2, 1]`:
  `fromBlocks_lowerTriangular_inv`, `posDef_add_half_add_conjTranspose`,
  `isUnit_add_half_add_conjTranspose`,
  `isStrictlyAccretive_add_of_posDef_of_isAccretive`, `isUnit_add_of_posDef_of_isAccretive`,
  `isStrictlyAccretive_add_conjTranspose_of_posDef_of_isAccretive`,
  `isUnit_add_conjTranspose_of_posDef_of_isAccretive`,
  `isUnit_presbFactorMatrix`, `isUnit_presbMatrix`, `isUnit_mpresbFactorMatrix`,
  `isUnit_mpresbMatrix`, `isUnit_presbRealMatrix`,
  `presb_inv_mul_eigenvalue_mem_Icc_of_mulVec_eq_smul`,
  `presb_inv_mul_eigenvalue_mem_Icc`, `presbReal_inv_mul_eigenvalue_mem_Icc`.

## Source correspondence

- `DKS-OA-Mod.tex`, Section 1 (line 135): quadratic-form PD/PSD and HPD/HPSD bridges.
- `DKS-OA-Mod.tex`, `\label{Eq02New}`:
  `blockSystemMatrix`, `realBlockMatrix`, `complex_mulVec_eq_iff_realBlockMatrix`,
  `isUnit_blockSystemMatrix`.
- `DKS-OA-Mod.tex`, `\label{Eq07a}`:
  `presbRealMatrix`, `presbMatrix`, `presbFactorMatrix`, `unitUpperBlock`,
  `invUnitUpperBlock`, `presbMatrix_eq_factorization`, `presb_inv_mul_eigenvalue_mem_Icc`.
- `DKS-OA-Mod.tex`, Section `\label{Sec2}`, `\label{Eq08}`:
  `mpresbMatrix`, `mpresbFactorMatrix`, `mpresbMatrix_eq_factorization`,
  `posDef_add_half_add_conjTranspose`, `isUnit_mpresbMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2402_11184

/-! ### 1. Complex PD/PSD quadratic-form bridges -/

section QuadraticFormBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex square matrix `A` is strictly accretive (PD in the paper's terminology) if and only
if `0 < (star x ⬝ᵥ A *ᵥ x).re` for every nonzero `x : n → ℂ`. -/
theorem isStrictlyAccretive_iff_re_star_dotProduct_pos {A : Matrix n n ℂ} :
    A.IsStrictlyAccretive ↔ ∀ x : n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re :=
  Matrix.isStrictlyAccretive_iff_dotProduct

omit [DecidableEq n] in
/-- Strict positivity of `(star x ⬝ᵥ A *ᵥ x).re` on nonzero vectors holds if and only if
`A + Aᴴ` is Hermitian positive definite. -/
theorem re_star_dotProduct_pos_iff_posDef_add_conjTranspose {A : Matrix n n ℂ} :
    (∀ x : n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re) ↔ (A + Aᴴ).PosDef := by
  classical
  exact isStrictlyAccretive_iff_re_star_dotProduct_pos.symm.trans
    Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose

/-- A complex square matrix `A` is accretive (PSD in the paper's terminology) if and only if
`0 ≤ (star x ⬝ᵥ A *ᵥ x).re` for every `x : n → ℂ`. -/
theorem isAccretive_iff_re_star_dotProduct_nonneg {A : Matrix n n ℂ} :
    A.IsAccretive ↔ ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ A *ᵥ x).re :=
  Matrix.isAccretive_iff_dotProduct

omit [DecidableEq n] in
/-- Nonnegativity of `(star x ⬝ᵥ A *ᵥ x).re` for all vectors holds if and only if `A + Aᴴ` is
Hermitian positive semidefinite. -/
theorem re_star_dotProduct_nonneg_iff_posSemidef_add_conjTranspose {A : Matrix n n ℂ} :
    (∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ A *ᵥ x).re) ↔ (A + Aᴴ).PosSemidef := by
  classical
  exact isAccretive_iff_re_star_dotProduct_nonneg.symm.trans
    Matrix.isAccretive_iff_posSemidef_add_conjTranspose

/-- A complex square matrix `F` is Hermitian positive definite if and only if `F` is Hermitian
and strictly accretive. -/
theorem posDef_iff_isHermitian_and_isStrictlyAccretive {F : Matrix n n ℂ} :
    F.PosDef ↔ F.IsHermitian ∧ F.IsStrictlyAccretive := by
  refine ⟨fun hF ↦ ⟨hF.isHermitian, isStrictlyAccretive_iff_re_star_dotProduct_pos.mpr
    fun x hx ↦ hF.re_dotProduct_pos hx⟩, fun ⟨hH, hAcc⟩ ↦ ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hre : 0 < (star x ⬝ᵥ F *ᵥ x).re :=
    isStrictlyAccretive_iff_re_star_dotProduct_pos.mp hAcc x hx
  have him : (star x ⬝ᵥ F *ᵥ x).im = 0 := by
    have hconj := hH.star_dotProduct_mulVec_comm x x
    rw [Complex.star_def] at hconj
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.pos_iff.mpr ⟨hre, him.symm⟩

/-- A complex square matrix `F` is Hermitian positive semidefinite if and only if `F` is Hermitian
and accretive. -/
theorem posSemidef_iff_isHermitian_and_isAccretive {F : Matrix n n ℂ} :
    F.PosSemidef ↔ F.IsHermitian ∧ F.IsAccretive := by
  refine ⟨fun hF ↦ ⟨hF.isHermitian, isAccretive_iff_re_star_dotProduct_nonneg.mpr
    fun x ↦ hF.re_dotProduct_nonneg x⟩, fun ⟨hH, hAcc⟩ ↦ ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have hre : 0 ≤ (star x ⬝ᵥ F *ᵥ x).re :=
    isAccretive_iff_re_star_dotProduct_nonneg.mp hAcc x
  have him : (star x ⬝ᵥ F *ᵥ x).im = 0 := by
    have hconj := hH.star_dotProduct_mulVec_comm x x
    rw [Complex.star_def] at hconj
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

end QuadraticFormBridges

/-! ### 2. Two-by-two block system matrix and real-complex equivalence -/

section BlockSystemDefs

variable {n : Type*}

/-- The `2 × 2` complex block system matrix `fromBlocks F (-Gᴴ) G F` of the linear system. -/
def blockSystemMatrix (F G : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks F (-Gᴴ) G F

/-- Definitional expansion of `blockSystemMatrix`. -/
theorem blockSystemMatrix_def (F G : Matrix n n ℂ) :
    blockSystemMatrix F G = fromBlocks F (-Gᴴ) G F :=
  rfl

@[simp]
theorem blockSystemMatrix_apply_inl_inl (F G : Matrix n n ℂ) (i j : n) :
    blockSystemMatrix F G (Sum.inl i) (Sum.inl j) = F i j :=
  rfl

@[simp]
theorem blockSystemMatrix_apply_inl_inr (F G : Matrix n n ℂ) (i j : n) :
    blockSystemMatrix F G (Sum.inl i) (Sum.inr j) = -star (G j i) :=
  rfl

@[simp]
theorem blockSystemMatrix_apply_inr_inl (F G : Matrix n n ℂ) (i j : n) :
    blockSystemMatrix F G (Sum.inr i) (Sum.inl j) = G i j :=
  rfl

@[simp]
theorem blockSystemMatrix_apply_inr_inr (F G : Matrix n n ℂ) (i j : n) :
    blockSystemMatrix F G (Sum.inr i) (Sum.inr j) = F i j :=
  rfl

/-- The `2 × 2` real block matrix `fromBlocks F (-G) G F` equivalent to `(F + i G)`. -/
def realBlockMatrix (F G : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks F (-G) G F

/-- Definitional expansion of `realBlockMatrix`. -/
theorem realBlockMatrix_def (F G : Matrix n n ℝ) :
    realBlockMatrix F G = fromBlocks F (-G) G F :=
  rfl

@[simp]
theorem realBlockMatrix_apply_inl_inl (F G : Matrix n n ℝ) (i j : n) :
    realBlockMatrix F G (Sum.inl i) (Sum.inl j) = F i j :=
  rfl

@[simp]
theorem realBlockMatrix_apply_inl_inr (F G : Matrix n n ℝ) (i j : n) :
    realBlockMatrix F G (Sum.inl i) (Sum.inr j) = -G i j :=
  rfl

@[simp]
theorem realBlockMatrix_apply_inr_inl (F G : Matrix n n ℝ) (i j : n) :
    realBlockMatrix F G (Sum.inr i) (Sum.inl j) = G i j :=
  rfl

@[simp]
theorem realBlockMatrix_apply_inr_inr (F G : Matrix n n ℝ) (i j : n) :
    realBlockMatrix F G (Sum.inr i) (Sum.inr j) = F i j :=
  rfl

/-- When `G` is real symmetric, complexifying `realBlockMatrix F G` yields
`blockSystemMatrix (F.map Complex.ofReal) (G.map Complex.ofReal)`. -/
theorem realBlockMatrix_map_ofReal_eq_blockSystemMatrix (F : Matrix n n ℝ) {G : Matrix n n ℝ}
    (hG : G.IsSymm) :
    (realBlockMatrix F G).map Complex.ofReal =
      blockSystemMatrix (F.map Complex.ofReal) (G.map Complex.ofReal) := by
  rw [realBlockMatrix_def, blockSystemMatrix_def, fromBlocks_map]
  have hGc : (G.map Complex.ofReal)ᴴ = G.map Complex.ofReal :=
    (Matrix.isHermitian_iff_isSymm.mpr hG).map_ofReal.eq
  have hneg : (-G).map Complex.ofReal = -(G.map Complex.ofReal) := by
    ext i j
    simp
  rw [hneg, hGc]

/-- When `F` is Hermitian, the Hermitian part `A + Aᴴ` of `blockSystemMatrix F G` is
block-diagonal `fromBlocks (2 • F) 0 0 (2 • F)`. -/
theorem blockSystemMatrix_add_conjTranspose {F : Matrix n n ℂ} (hF : F.IsHermitian)
    (G : Matrix n n ℂ) :
    blockSystemMatrix F G + (blockSystemMatrix F G)ᴴ = fromBlocks (2 • F) 0 0 (2 • F) := by
  rw [blockSystemMatrix_def, fromBlocks_conjTranspose, fromBlocks_add, hF.eq, conjTranspose_neg,
    conjTranspose_conjTranspose, neg_add_cancel, add_neg_cancel, ← two_smul ℕ F]

end BlockSystemDefs

section BlockSystemMulVec

variable {n : Type*} [Fintype n]

/-- Block matrix-vector product formula for `blockSystemMatrix F G`. -/
theorem blockSystemMatrix_mulVec (F G : Matrix n n ℂ) (x : n ⊕ n → ℂ) :
    blockSystemMatrix F G *ᵥ x =
      Sum.elim (F *ᵥ (x ∘ Sum.inl) - Gᴴ *ᵥ (x ∘ Sum.inr))
        (G *ᵥ (x ∘ Sum.inl) + F *ᵥ (x ∘ Sum.inr)) := by
  rw [blockSystemMatrix_def, fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg]

/-- Block matrix-vector product formula for `realBlockMatrix F G`. -/
theorem realBlockMatrix_mulVec (F G : Matrix n n ℝ) (x : n ⊕ n → ℝ) :
    realBlockMatrix F G *ᵥ x =
      Sum.elim (F *ᵥ (x ∘ Sum.inl) - G *ᵥ (x ∘ Sum.inr))
        (G *ᵥ (x ∘ Sum.inl) + F *ᵥ (x ∘ Sum.inr)) := by
  rw [realBlockMatrix_def, fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg]

private lemma map_ofReal_mulVec (A : Matrix n n ℝ) (x : n → ℝ) :
    (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (A *ᵥ x) := by
  ext i
  exact (Complex.ofRealHom.map_mulVec A x i).symm

/-- Equivalence between the complex linear equation `(F + i G)(x + i y) = p + i q` and the
real `2 × 2` block linear equation `realBlockMatrix F G *ᵥ Sum.elim x y = Sum.elim p q`. -/
theorem complex_mulVec_eq_iff_realBlockMatrix (F G : Matrix n n ℝ) (x y p q : n → ℝ) :
    (F.map Complex.ofReal + Complex.I • G.map Complex.ofReal) *ᵥ
        (Complex.ofReal ∘ x + Complex.I • (Complex.ofReal ∘ y)) =
      Complex.ofReal ∘ p + Complex.I • (Complex.ofReal ∘ q) ↔
      realBlockMatrix F G *ᵥ Sum.elim x y = Sum.elim p q := by
  have hL :
      (F.map Complex.ofReal + Complex.I • G.map Complex.ofReal) *ᵥ
          (Complex.ofReal ∘ x + Complex.I • (Complex.ofReal ∘ y)) =
        Complex.ofReal ∘ (F *ᵥ x - G *ᵥ y) +
          Complex.I • (Complex.ofReal ∘ (G *ᵥ x + F *ᵥ y)) := by
    rw [add_mulVec, mulVec_add, mulVec_add, mulVec_smul, smul_mulVec, smul_mulVec, mulVec_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul, map_ofReal_mulVec, map_ofReal_mulVec,
      map_ofReal_mulVec, map_ofReal_mulVec]
    ext i
    apply Complex.ext
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_def,
        smul_eq_mul, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_def,
        smul_eq_mul, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  rw [hL, realBlockMatrix_mulVec, funext_iff, funext_iff, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, Function.comp_def,
    smul_eq_mul, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, add_zero, one_mul, zero_add]
  exact forall_and

end BlockSystemMulVec

section BlockSystemUnit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `F` is Hermitian positive definite, `blockSystemMatrix F G` is strictly accretive. -/
theorem isStrictlyAccretive_blockSystemMatrix {F : Matrix n n ℂ} (hF : F.PosDef)
    (G : Matrix n n ℂ) : (blockSystemMatrix F G).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose,
    blockSystemMatrix_add_conjTranspose hF.isHermitian]
  have h2F : (2 • F).PosDef := by
    rw [two_smul]
    exact hF.add hF
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks h2F.isHermitian (by simp) h2F.isHermitian) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ fromBlocks (2 • F) 0 0 (2 • F) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ (2 • F) *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ (2 • F) *ᵥ (x ∘ Sum.inr) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, dotProduct_block]
    simp only [Function.comp_def, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    rfl
  rw [hquad]
  have h1 : 0 ≤ (star (x ∘ Sum.inl) ⬝ᵥ (2 • F) *ᵥ (x ∘ Sum.inl)).re :=
    h2F.posSemidef.re_dotProduct_nonneg _
  have h1_im : (star (x ∘ Sum.inl) ⬝ᵥ (2 • F) *ᵥ (x ∘ Sum.inl)).im = 0 :=
    (Complex.nonneg_iff.mp (h2F.posSemidef.dotProduct_mulVec_nonneg _)).2.symm
  have h2 : 0 ≤ (star (x ∘ Sum.inr) ⬝ᵥ (2 • F) *ᵥ (x ∘ Sum.inr)).re :=
    h2F.posSemidef.re_dotProduct_nonneg _
  have h2_im : (star (x ∘ Sum.inr) ⬝ᵥ (2 • F) *ᵥ (x ∘ Sum.inr)).im = 0 :=
    (Complex.nonneg_iff.mp (h2F.posSemidef.dotProduct_mulVec_nonneg _)).2.symm
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hx
    ext i
    cases i with
    | inl i => exact congrFun hboth.1 i
    | inr i => exact congrFun hboth.2 i
  refine Complex.pos_iff.mpr ⟨?_, by simp only [Complex.add_im, h1_im, h2_im, add_zero]⟩
  rcases hne with hl | hr
  · exact add_pos_of_pos_of_nonneg (h2F.re_dotProduct_pos hl) h2
  · exact add_pos_of_nonneg_of_pos h1 (h2F.re_dotProduct_pos hr)

/-- When `F` is Hermitian positive definite, `blockSystemMatrix F G` is invertible (`IsUnit`). -/
theorem isUnit_blockSystemMatrix {F : Matrix n n ℂ} (hF : F.PosDef) (G : Matrix n n ℂ) :
    IsUnit (blockSystemMatrix F G) :=
  (isStrictlyAccretive_blockSystemMatrix hF G).isUnit

end BlockSystemUnit

/-! ### 3. PRESB and MPRESB preconditioners and block factorizations -/

section PreconditionerDefs

variable {n : Type*}

/-- The real PRESB preconditioner `P = fromBlocks F (-G) G (F + 2 • G)`. -/
def presbRealMatrix (F G : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks F (-G) G (F + 2 • G)

/-- Definitional expansion of `presbRealMatrix`. -/
theorem presbRealMatrix_def (F G : Matrix n n ℝ) :
    presbRealMatrix F G = fromBlocks F (-G) G (F + 2 • G) :=
  rfl

@[simp]
theorem presbRealMatrix_apply_inl_inl (F G : Matrix n n ℝ) (i j : n) :
    presbRealMatrix F G (Sum.inl i) (Sum.inl j) = F i j :=
  rfl

@[simp]
theorem presbRealMatrix_apply_inl_inr (F G : Matrix n n ℝ) (i j : n) :
    presbRealMatrix F G (Sum.inl i) (Sum.inr j) = -G i j :=
  rfl

@[simp]
theorem presbRealMatrix_apply_inr_inl (F G : Matrix n n ℝ) (i j : n) :
    presbRealMatrix F G (Sum.inr i) (Sum.inl j) = G i j :=
  rfl

@[simp]
theorem presbRealMatrix_apply_inr_inr (F G : Matrix n n ℝ) (i j : n) :
    presbRealMatrix F G (Sum.inr i) (Sum.inr j) = F i j + 2 * G i j := by
  change (F + 2 • G) i j = F i j + 2 * G i j
  simp [two_smul, two_mul]

/-- The complex PRESB preconditioner `Q = fromBlocks F (-Gᴴ) G (F + G + Gᴴ)`. -/
def presbMatrix (F G : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks F (-Gᴴ) G (F + G + Gᴴ)

/-- Definitional expansion of `presbMatrix`. -/
theorem presbMatrix_def (F G : Matrix n n ℂ) :
    presbMatrix F G = fromBlocks F (-Gᴴ) G (F + G + Gᴴ) :=
  rfl

@[simp]
theorem presbMatrix_apply_inl_inl (F G : Matrix n n ℂ) (i j : n) :
    presbMatrix F G (Sum.inl i) (Sum.inl j) = F i j :=
  rfl

@[simp]
theorem presbMatrix_apply_inl_inr (F G : Matrix n n ℂ) (i j : n) :
    presbMatrix F G (Sum.inl i) (Sum.inr j) = -star (G j i) :=
  rfl

@[simp]
theorem presbMatrix_apply_inr_inl (F G : Matrix n n ℂ) (i j : n) :
    presbMatrix F G (Sum.inr i) (Sum.inl j) = G i j :=
  rfl

@[simp]
theorem presbMatrix_apply_inr_inr (F G : Matrix n n ℂ) (i j : n) :
    presbMatrix F G (Sum.inr i) (Sum.inr j) = F i j + G i j + star (G j i) :=
  rfl

/-- Difference between the PRESB preconditioner `Q` and the system matrix `A`:
`presbMatrix F G - blockSystemMatrix F G = fromBlocks 0 0 0 (G + Gᴴ)`. -/
theorem presbMatrix_sub_blockSystemMatrix (F G : Matrix n n ℂ) :
    presbMatrix F G - blockSystemMatrix F G = fromBlocks 0 0 0 (G + Gᴴ) := by
  ext (i | i) (j | j) <;> simp [add_assoc]

/-- When `G` is real symmetric, complexifying `presbRealMatrix F G` yields
`presbMatrix (F.map Complex.ofReal) (G.map Complex.ofReal)`. -/
theorem presbRealMatrix_map_ofReal_eq_presbMatrix (F : Matrix n n ℝ) {G : Matrix n n ℝ}
    (hG : G.IsSymm) :
    (presbRealMatrix F G).map Complex.ofReal =
      presbMatrix (F.map Complex.ofReal) (G.map Complex.ofReal) := by
  rw [presbRealMatrix_def, presbMatrix_def, fromBlocks_map]
  have hGc : (G.map Complex.ofReal)ᴴ = G.map Complex.ofReal :=
    (Matrix.isHermitian_iff_isSymm.mpr hG).map_ofReal.eq
  have hneg : (-G).map Complex.ofReal = -(G.map Complex.ofReal) := by
    ext i j
    simp
  have h22 : (F + 2 • G).map Complex.ofReal =
      F.map Complex.ofReal + G.map Complex.ofReal + (G.map Complex.ofReal)ᴴ := by
    ext i j
    simp [two_smul, hGc, add_assoc]
  rw [hneg, h22, hGc]

/-- The lower block-triangular factor `Q̃ = fromBlocks (F + G) 0 G (F + Gᴴ)` of `Q`. -/
def presbFactorMatrix (F G : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (F + G) 0 G (F + Gᴴ)

/-- Definitional expansion of `presbFactorMatrix`. -/
theorem presbFactorMatrix_def (F G : Matrix n n ℂ) :
    presbFactorMatrix F G = fromBlocks (F + G) 0 G (F + Gᴴ) :=
  rfl

/-- The MPRESB preconditioner `R = fromBlocks F (-(1 / 2 : ℂ) • (G + Gᴴ)) ((1 / 2 : ℂ) • (G + Gᴴ))
(F + (G + Gᴴ))`. -/
def mpresbMatrix (F G : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks F (-(1 / 2 : ℂ) • (G + Gᴴ)) ((1 / 2 : ℂ) • (G + Gᴴ)) (F + (G + Gᴴ))

/-- Definitional expansion of `mpresbMatrix`. -/
theorem mpresbMatrix_def (F G : Matrix n n ℂ) :
    mpresbMatrix F G =
      fromBlocks F (-(1 / 2 : ℂ) • (G + Gᴴ)) ((1 / 2 : ℂ) • (G + Gᴴ)) (F + (G + Gᴴ)) :=
  rfl

private lemma isHermitian_half_add_conjTranspose (G : Matrix n n ℂ) :
    ((1 / 2 : ℂ) • (G + Gᴴ)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    RCLike.star_def, map_mul, map_add, map_div₀, map_one, map_ofNat, starRingEnd_self_apply,
    add_comm (starRingEnd ℂ (G j i))]

/-- The MPRESB preconditioner `R` equals `presbMatrix F ((1 / 2 : ℂ) • (G + Gᴴ))`. -/
theorem mpresbMatrix_eq_presbMatrix_half_add_conjTranspose (F G : Matrix n n ℂ) :
    mpresbMatrix F G = presbMatrix F ((1 / 2 : ℂ) • (G + Gᴴ)) := by
  have hH := isHermitian_half_add_conjTranspose G
  have hsum : (1 / 2 : ℂ) • (G + Gᴴ) + (1 / 2 : ℂ) • (G + Gᴴ) = G + Gᴴ := by
    rw [← add_smul]
    norm_num
  rw [mpresbMatrix_def, presbMatrix_def, hH.eq, add_assoc, hsum, neg_smul]

/-- The lower block-triangular factor
`R̃ = fromBlocks (F + (1 / 2 : ℂ) • (G + Gᴴ)) 0 ((1 / 2 : ℂ) • (G + Gᴴ))
(F + (1 / 2 : ℂ) • (G + Gᴴ))` of `R`. -/
def mpresbFactorMatrix (F G : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (F + (1 / 2 : ℂ) • (G + Gᴴ)) 0 ((1 / 2 : ℂ) • (G + Gᴴ))
    (F + (1 / 2 : ℂ) • (G + Gᴴ))

/-- Definitional expansion of `mpresbFactorMatrix`. -/
theorem mpresbFactorMatrix_def (F G : Matrix n n ℂ) :
    mpresbFactorMatrix F G =
      fromBlocks (F + (1 / 2 : ℂ) • (G + Gᴴ)) 0 ((1 / 2 : ℂ) • (G + Gᴴ))
        (F + (1 / 2 : ℂ) • (G + Gᴴ)) :=
  rfl

end PreconditionerDefs

section UnitUpperShears

/-- The unit upper-triangular `2 × 2` block shear `fromBlocks 1 1 0 1`. -/
def unitUpperBlock (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 1 0 1

/-- Definitional expansion of `unitUpperBlock`. -/
theorem unitUpperBlock_def (n : Type*) [DecidableEq n] :
    unitUpperBlock n = fromBlocks 1 1 0 1 :=
  rfl

/-- The inverse unit upper-triangular `2 × 2` block shear `fromBlocks 1 (-1) 0 1`. -/
def invUnitUpperBlock (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 (-1) 0 1

/-- Definitional expansion of `invUnitUpperBlock`. -/
theorem invUnitUpperBlock_def (n : Type*) [DecidableEq n] :
    invUnitUpperBlock n = fromBlocks 1 (-1) 0 1 :=
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Product identity `invUnitUpperBlock n * unitUpperBlock n = 1`. -/
@[simp]
theorem invUnitUpperBlock_mul_unitUpperBlock :
    invUnitUpperBlock n * unitUpperBlock n = 1 := by
  rw [invUnitUpperBlock_def, unitUpperBlock_def, fromBlocks_multiply]
  simp [fromBlocks_one]

/-- Product identity `unitUpperBlock n * invUnitUpperBlock n = 1`. -/
@[simp]
theorem unitUpperBlock_mul_invUnitUpperBlock :
    unitUpperBlock n * invUnitUpperBlock n = 1 := by
  rw [unitUpperBlock_def, invUnitUpperBlock_def, fromBlocks_multiply]
  simp [fromBlocks_one]

/-- `unitUpperBlock n` is invertible (`IsUnit`). -/
theorem isUnit_unitUpperBlock : IsUnit (unitUpperBlock n) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

/-- `invUnitUpperBlock n` is invertible (`IsUnit`). -/
theorem isUnit_invUnitUpperBlock : IsUnit (invUnitUpperBlock n) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

/-- The matrix inverse of `unitUpperBlock n` is `invUnitUpperBlock n`. -/
@[simp]
theorem inv_unitUpperBlock : (unitUpperBlock n)⁻¹ = invUnitUpperBlock n :=
  Matrix.inv_eq_right_inv unitUpperBlock_mul_invUnitUpperBlock

/-- The matrix inverse of `invUnitUpperBlock n` is `unitUpperBlock n`. -/
@[simp]
theorem inv_invUnitUpperBlock : (invUnitUpperBlock n)⁻¹ = unitUpperBlock n :=
  Matrix.inv_eq_right_inv invUnitUpperBlock_mul_unitUpperBlock

end UnitUpperShears

section PreconditionerFactorizations

variable {n : Type*} [Fintype n]

/-- Block matrix-vector product formula for `presbMatrix F G`. -/
theorem presbMatrix_mulVec (F G : Matrix n n ℂ) (x : n ⊕ n → ℂ) :
    presbMatrix F G *ᵥ x =
      Sum.elim (F *ᵥ (x ∘ Sum.inl) - Gᴴ *ᵥ (x ∘ Sum.inr))
        (G *ᵥ (x ∘ Sum.inl) + (F + G + Gᴴ) *ᵥ (x ∘ Sum.inr)) := by
  rw [presbMatrix_def, fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg]

/-- Block matrix-vector product formula for `mpresbMatrix F G`. -/
theorem mpresbMatrix_mulVec (F G : Matrix n n ℂ) (x : n ⊕ n → ℂ) :
    mpresbMatrix F G *ᵥ x =
      Sum.elim (F *ᵥ (x ∘ Sum.inl) - ((1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ (x ∘ Sum.inr))
        (((1 / 2 : ℂ) • (G + Gᴴ)) *ᵥ (x ∘ Sum.inl) + (F + (G + Gᴴ)) *ᵥ (x ∘ Sum.inr)) := by
  rw [mpresbMatrix_def, fromBlocks_mulVec, neg_smul, neg_mulVec, sub_eq_add_neg]

variable [DecidableEq n]

/-- Factorization of `presbMatrix F G` around the lower block-triangular factor
`presbFactorMatrix F G`. -/
theorem presbMatrix_eq_factorization (F G : Matrix n n ℂ) :
    presbMatrix F G = invUnitUpperBlock n * presbFactorMatrix F G * unitUpperBlock n := by
  rw [presbMatrix_def, invUnitUpperBlock_def, presbFactorMatrix_def, unitUpperBlock_def,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [add_assoc, add_comm F G]

/-- Factorization of `mpresbMatrix F G` around the lower block-triangular factor
`mpresbFactorMatrix F G`. -/
theorem mpresbMatrix_eq_factorization (F G : Matrix n n ℂ) :
    mpresbMatrix F G = invUnitUpperBlock n * mpresbFactorMatrix F G * unitUpperBlock n := by
  have hH := isHermitian_half_add_conjTranspose G
  have hfac : mpresbFactorMatrix F G = presbFactorMatrix F ((1 / 2 : ℂ) • (G + Gᴴ)) := by
    rw [mpresbFactorMatrix_def, presbFactorMatrix_def, hH.eq]
  rw [mpresbMatrix_eq_presbMatrix_half_add_conjTranspose, hfac, presbMatrix_eq_factorization]

end PreconditionerFactorizations

/-! ### 4. Lower-triangular inverse, invertibility, and `Q⁻¹ * A` spectral enclosure -/

section LowerTriangularAndUnits

/-- A `2 × 2` lower block-triangular matrix `fromBlocks A 0 C D` with invertible diagonal blocks
`A` and `D` is invertible, with explicit inverse `fromBlocks A⁻¹ 0 (-D⁻¹ * C * A⁻¹) D⁻¹`. -/
theorem fromBlocks_lowerTriangular_inv {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m R} {C : Matrix n m R} {D : Matrix n n R}
    (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (fromBlocks A 0 C D) ∧
      (fromBlocks A 0 C D)⁻¹ = fromBlocks A⁻¹ 0 (-D⁻¹ * C * A⁻¹) D⁻¹ := by
  refine ⟨isUnit_fromBlocks_zero₁₂.mpr ⟨hA, hD⟩, ?_⟩
  rw [inv_fromBlocks_zero₁₂_of_isUnit_iff A C D (iff_of_true hA hD), Matrix.neg_mul,
    Matrix.neg_mul, Matrix.mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `F` is Hermitian positive definite and `G` is accretive,
`F + (1 / 2 : ℂ) • (G + Gᴴ)` is Hermitian positive definite. -/
theorem posDef_add_half_add_conjTranspose {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) : (F + (1 / 2 : ℂ) • (G + Gᴴ)).PosDef := by
  have hpsd : (G + Gᴴ).PosSemidef := Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hG
  have hhalf : ((1 / 2 : ℂ) • (G + Gᴴ)).PosSemidef := by
    convert hpsd.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num) using 1
    ext i j
    simp [Complex.real_smul, mul_add]
  exact hF.add_posSemidef hhalf

/-- When `F` is Hermitian positive definite and `G` is accretive,
`F + (1 / 2 : ℂ) • (G + Gᴴ)` is invertible (`IsUnit`). -/
theorem isUnit_add_half_add_conjTranspose {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) : IsUnit (F + (1 / 2 : ℂ) • (G + Gᴴ)) :=
  (posDef_add_half_add_conjTranspose hF hG).isUnit

/-- When `F` is Hermitian positive definite and `G` is accretive, `F + G` is strictly accretive. -/
theorem isStrictlyAccretive_add_of_posDef_of_isAccretive {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) : (F + G).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_re_star_dotProduct_pos]
  intro x hx
  have h1 : 0 < (star x ⬝ᵥ F *ᵥ x).re := hF.re_dotProduct_pos hx
  have h2 : 0 ≤ (star x ⬝ᵥ G *ᵥ x).re :=
    isAccretive_iff_re_star_dotProduct_nonneg.mp hG x
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  exact add_pos_of_pos_of_nonneg h1 h2

/-- When `F` is Hermitian positive definite and `G` is accretive, `F + G` is invertible (`IsUnit`).
-/
theorem isUnit_add_of_posDef_of_isAccretive {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) : IsUnit (F + G) :=
  (isStrictlyAccretive_add_of_posDef_of_isAccretive hF hG).isUnit

/-- When `F` is Hermitian positive definite and `G` is accretive, `F + Gᴴ` is strictly accretive.
-/
theorem isStrictlyAccretive_add_conjTranspose_of_posDef_of_isAccretive {F G : Matrix n n ℂ}
    (hF : F.PosDef) (hG : G.IsAccretive) : (F + Gᴴ).IsStrictlyAccretive := by
  have hGc : Gᴴ.IsAccretive := by
    rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, conjTranspose_conjTranspose, add_comm]
    exact Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hG
  exact isStrictlyAccretive_add_of_posDef_of_isAccretive hF hGc

/-- When `F` is Hermitian positive definite and `G` is accretive, `F + Gᴴ` is invertible
(`IsUnit`). -/
theorem isUnit_add_conjTranspose_of_posDef_of_isAccretive {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) : IsUnit (F + Gᴴ) :=
  (isStrictlyAccretive_add_conjTranspose_of_posDef_of_isAccretive hF hG).isUnit

/-- Invertibility of `presbFactorMatrix F G` when `F` is HPD and `G` is accretive. -/
theorem isUnit_presbFactorMatrix {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) :
    IsUnit (presbFactorMatrix F G) := by
  rw [presbFactorMatrix_def]
  exact isUnit_fromBlocks_zero₁₂.mpr
    ⟨isUnit_add_of_posDef_of_isAccretive hF hG,
      isUnit_add_conjTranspose_of_posDef_of_isAccretive hF hG⟩

/-- Invertibility of `presbMatrix F G` when `F` is HPD and `G` is accretive. -/
theorem isUnit_presbMatrix {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) :
    IsUnit (presbMatrix F G) := by
  rw [presbMatrix_eq_factorization]
  exact (isUnit_invUnitUpperBlock.mul (isUnit_presbFactorMatrix hF hG)).mul isUnit_unitUpperBlock

/-- Invertibility of `mpresbFactorMatrix F G` when `F` is HPD and `G` is accretive. -/
theorem isUnit_mpresbFactorMatrix {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) :
    IsUnit (mpresbFactorMatrix F G) := by
  rw [mpresbFactorMatrix_def]
  exact isUnit_fromBlocks_zero₁₂.mpr
    ⟨isUnit_add_half_add_conjTranspose hF hG, isUnit_add_half_add_conjTranspose hF hG⟩

/-- Invertibility of `mpresbMatrix F G` when `F` is HPD and `G` is accretive. -/
theorem isUnit_mpresbMatrix {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) :
    IsUnit (mpresbMatrix F G) := by
  rw [mpresbMatrix_eq_factorization]
  exact (isUnit_invUnitUpperBlock.mul (isUnit_mpresbFactorMatrix hF hG)).mul isUnit_unitUpperBlock

/-- Invertibility of `presbRealMatrix F G` when `F` is SPD and `G` is symmetric positive
semidefinite. -/
theorem isUnit_presbRealMatrix {F G : Matrix n n ℝ} (hF : F.PosDef) (hG : G.PosSemidef) :
    IsUnit (presbRealMatrix F G) := by
  have hGc : (G.map Complex.ofReal).IsAccretive :=
    (posSemidef_iff_isHermitian_and_isAccretive.mp hG.map_ofReal).2
  have hC : IsUnit ((presbRealMatrix F G).map Complex.ofReal) := by
    rw [presbRealMatrix_map_ofReal_eq_presbMatrix F hG.isHermitian.isSymm]
    exact isUnit_presbMatrix hF.map_ofReal hGc
  exact Matrix.isUnit_map_ofReal_iff.mp hC

end LowerTriangularAndUnits

section SpectralEnclosure

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **PRESB spectral inclusion (eigenvector form)**: when `F` is HPD and `G` is accretive, every
eigenvalue `lam` of `(presbMatrix F G)⁻¹ * blockSystemMatrix F G` is real and lies in `[1 / 2, 1]`.
-/
theorem presb_inv_mul_eigenvalue_mem_Icc_of_mulVec_eq_smul {F G : Matrix n n ℂ} (hF : F.PosDef)
    (hG : G.IsAccretive) {v : n ⊕ n → ℂ} (hv : v ≠ 0) {lam : ℂ}
    (heig : ((presbMatrix F G)⁻¹ * blockSystemMatrix F G) *ᵥ v = lam • v) :
    lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  by_cases hlam : lam = 1
  · subst hlam
    refine ⟨rfl, by norm_num⟩
  have hQ : IsUnit (presbMatrix F G) := isUnit_presbMatrix hF hG
  have hQdet : IsUnit (presbMatrix F G).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hAQ : blockSystemMatrix F G *ᵥ v = lam • (presbMatrix F G *ᵥ v) := by
    have hmul := congrArg ((presbMatrix F G) *ᵥ ·) heig
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQdet, Matrix.one_mul,
      mulVec_smul] at hmul
  let w : n → ℂ := v ∘ Sum.inl
  let z : n → ℂ := v ∘ Sum.inr
  have hrow1 : F *ᵥ w - Gᴴ *ᵥ z = lam • (F *ᵥ w - Gᴴ *ᵥ z) := by
    ext i
    have h1 := congrFun hAQ (Sum.inl i)
    simpa [blockSystemMatrix_mulVec, presbMatrix_mulVec, w, z] using h1
  have hFw : F *ᵥ w = Gᴴ *ᵥ z := by
    have h1m : (1 - lam) • (F *ᵥ w - Gᴴ *ᵥ z) = 0 := by
      rw [sub_smul, one_smul]
      conv_lhs => arg 1; rw [hrow1]
      exact sub_self _
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1m).resolve_left (sub_ne_zero.mpr (Ne.symm hlam)))
  have hrow2 : G *ᵥ w + F *ᵥ z = lam • (G *ᵥ w + F *ᵥ z + (G + Gᴴ) *ᵥ z) := by
    ext i
    have h2 := congrFun hAQ (Sum.inr i)
    have h2' : (G *ᵥ w + F *ᵥ z) i = lam * (G *ᵥ w + (F + G + Gᴴ) *ᵥ z) i := by
      simpa [blockSystemMatrix_mulVec, presbMatrix_mulVec, w, z] using h2
    simpa [add_assoc, add_mulVec] using h2'
  have hzGw : star z ⬝ᵥ G *ᵥ w = star w ⬝ᵥ F *ᵥ w := by
    rw [dotProduct_mulVec, ← conjTranspose_conjTranspose G, ← star_mulVec, ← hFw,
      star_mulVec, hF.isHermitian.eq, ← dotProduct_mulVec]
  have hwFz : star w ⬝ᵥ F *ᵥ z = star z ⬝ᵥ G *ᵥ z := by
    rw [dotProduct_mulVec, ← hF.isHermitian.eq, ← star_mulVec, hFw,
      star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hzFw : star z ⬝ᵥ F *ᵥ w = star z ⬝ᵥ Gᴴ *ᵥ z := by
    rw [hFw]
  have hdot2 := congrArg (star z ⬝ᵥ ·) hrow2
  rw [dotProduct_smul, dotProduct_add, dotProduct_add, dotProduct_add, hzGw,
    add_comm (star w ⬝ᵥ F *ᵥ w) _] at hdot2
  set a : ℂ := star w ⬝ᵥ F *ᵥ w + star z ⬝ᵥ F *ᵥ z
  set b : ℂ := star z ⬝ᵥ (G + Gᴴ) *ᵥ z
  have ha_eq : a = lam * (a + b) := by
    have hdot2' : star w ⬝ᵥ F *ᵥ w + star z ⬝ᵥ F *ᵥ z =
        lam • (star w ⬝ᵥ F *ᵥ w + star z ⬝ᵥ F *ᵥ z + b) := by
      simpa only [add_comm (star z ⬝ᵥ F *ᵥ z) (star w ⬝ᵥ F *ᵥ w)] using hdot2
    simpa only [a, b, smul_eq_mul] using hdot2'
  have hw_nn : 0 ≤ (star w ⬝ᵥ F *ᵥ w).re := hF.posSemidef.re_dotProduct_nonneg w
  have hw_im : (star w ⬝ᵥ F *ᵥ w).im = 0 :=
    (Complex.nonneg_iff.mp (hF.posSemidef.dotProduct_mulVec_nonneg w)).2.symm
  have hz_nn : 0 ≤ (star z ⬝ᵥ F *ᵥ z).re := hF.posSemidef.re_dotProduct_nonneg z
  have hz_im : (star z ⬝ᵥ F *ᵥ z).im = 0 :=
    (Complex.nonneg_iff.mp (hF.posSemidef.dotProduct_mulVec_nonneg z)).2.symm
  have ha_pos : 0 < a.re := by
    have hne : w ≠ 0 ∨ z ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext i
      cases i with
      | inl i => exact congrFun hboth.1 i
      | inr i => exact congrFun hboth.2 i
    dsimp only [a]
    rw [Complex.add_re]
    rcases hne with hw0 | hz0
    · exact add_pos_of_pos_of_nonneg (hF.re_dotProduct_pos hw0) hz_nn
    · exact add_pos_of_nonneg_of_pos hw_nn (hF.re_dotProduct_pos hz0)
  have ha_im : a.im = 0 := by
    dsimp only [a]
    rw [Complex.add_im, hw_im, hz_im, add_zero]
  have hG_psd : (G + Gᴴ).PosSemidef := Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hG
  have hb_nn : 0 ≤ b.re := hG_psd.re_dotProduct_nonneg z
  have hb_im : b.im = 0 := (Complex.nonneg_iff.mp (hG_psd.dotProduct_mulVec_nonneg z)).2.symm
  have hdiff_quad : star (z - w) ⬝ᵥ F *ᵥ (z - w) = a - b := by
    rw [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hzFw, hwFz]
    dsimp only [a, b]
    rw [add_mulVec, dotProduct_add]
    ring
  have hba : b.re ≤ a.re := by
    have hnn : 0 ≤ (star (z - w) ⬝ᵥ F *ᵥ (z - w)).re := hF.posSemidef.re_dotProduct_nonneg (z - w)
    rw [hdiff_quad, Complex.sub_re] at hnn
    linarith
  have hab_pos : 0 < a.re + b.re := add_pos_of_pos_of_nonneg ha_pos hb_nn
  have hre_eq : a.re = lam.re * (a.re + b.re) := by
    have h := congrArg Complex.re ha_eq
    simpa [ha_im, hb_im] using h
  have him_eq : 0 = lam.im * (a.re + b.re) := by
    have h := congrArg Complex.im ha_eq
    simpa [ha_im, hb_im] using h
  have him : lam.im = 0 := (mul_eq_zero.mp him_eq.symm).resolve_right hab_pos.ne'
  have hlam_eq : lam.re = a.re / (a.re + b.re) := (eq_div_iff hab_pos.ne').mpr hre_eq.symm
  refine ⟨him, ?_, ?_⟩
  · rw [hlam_eq, le_div_iff₀ hab_pos]
    linarith
  · rw [hlam_eq]
    exact (div_le_one hab_pos).mpr (by linarith)

/-- **PRESB spectral inclusion**: when `F` is HPD and `G` is accretive, every eigenvalue
`lam ∈ spectrum ℂ ((presbMatrix F G)⁻¹ * blockSystemMatrix F G)` is real and lies in `[1 / 2, 1]`.
-/
theorem presb_inv_mul_eigenvalue_mem_Icc {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ ((presbMatrix F G)⁻¹ * blockSystemMatrix F G)) :
    lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  exact presb_inv_mul_eigenvalue_mem_Icc_of_mulVec_eq_smul hF hG hv heig

/-- **Real PRESB spectral inclusion**: when `F` is SPD and `G` is symmetric positive semidefinite,
every complex eigenvalue of `(presbRealMatrix F G)⁻¹ * realBlockMatrix F G` is real and lies in
`[1 / 2, 1]`. -/
theorem presbReal_inv_mul_eigenvalue_mem_Icc {F G : Matrix n n ℝ} (hF : F.PosDef)
    (hG : G.PosSemidef) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (((presbRealMatrix F G)⁻¹ * realBlockMatrix F G).map Complex.ofReal)) :
    lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hQ : IsUnit (presbRealMatrix F G) := isUnit_presbRealMatrix hF hG
  have hGc : (G.map Complex.ofReal).IsAccretive :=
    (posSemidef_iff_isHermitian_and_isAccretive.mp hG.map_ofReal).2
  have hmap :
      ((presbRealMatrix F G)⁻¹ * realBlockMatrix F G).map Complex.ofReal =
        (presbMatrix (F.map Complex.ofReal) (G.map Complex.ofReal))⁻¹ *
          blockSystemMatrix (F.map Complex.ofReal) (G.map Complex.ofReal) := by
    rw [show ((presbRealMatrix F G)⁻¹ * realBlockMatrix F G).map Complex.ofReal =
        (Complex.ofRealHom.mapMatrix ((presbRealMatrix F G)⁻¹ * realBlockMatrix F G)) from rfl,
      map_mul]
    change (presbRealMatrix F G)⁻¹.map Complex.ofReal *
        (realBlockMatrix F G).map Complex.ofReal = _
    rw [← Matrix.inv_map_ofReal hQ,
      presbRealMatrix_map_ofReal_eq_presbMatrix F hG.isHermitian.isSymm,
      realBlockMatrix_map_ofReal_eq_blockSystemMatrix F hG.isHermitian.isSymm]
  rw [hmap] at hlam
  exact presb_inv_mul_eigenvalue_mem_Icc hF.map_ofReal hGc hlam

end SpectralEnclosure

end Papers.arxiv_2402_11184

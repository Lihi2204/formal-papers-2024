module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Chebyshev centers and radii for sets induced by quadratic matrix inequalities",
   arXiv:2403.05315v4, https://arxiv.org/abs/2403.05315v4, DOI:
   https://doi.org/10.1007/s00498-025-00424-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Analysis.Matrix.UnitarilyInvariantNorm
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quadratic Matrix Inequality Sets and Block Schur Complements

Formalizes the quadratic matrix inequality (QMI) block matrix classes `\pmb{\Pi}_{q,p}` and
`\pmb{\Pi}_{q,p}^-`, the generalized Schur complement `\Pi|\Pi_{22}`, the QMI-induced set
`\mathcal{Z}_p(\Pi)`, its Chebyshev center `\hat{Z} = -\Pi_{22}^{-1}\Pi_{21}`, and the three
foundational structural properties (nonemptiness and convexity, boundedness characterization and
compactness, and contraction parametrization) from Section 2.3 of `arXiv:2403.05315`.

## Main declarations

- **Pseudoinverse bridges**: `Matrix.pinv_eq_hermitianPseudoInverse`, `Matrix.pinv_transpose`,
  `Matrix.isSymm_pinv`.
- **Generalized Schur complement and block QMI classes**: `schurComplement₂₂`,
  `schurComplement₂₂_def`, `schurComplement₂₂_fromBlocks`,
  `schurComplement₂₂_isSymm`, `schurComplement₂₂_eq_inv_of_isUnit`,
  `schurComplement₂₂_eq_inv`, `Matrix.PiSet`, `Matrix.piSet_def`, `Matrix.mem_piSet_iff`,
  `Matrix.PiSet.isSymm`, `Matrix.PiSet.toBlocks₂₂_le_zero`,
  `Matrix.PiSet.neg_toBlocks₂₂_posSemidef`, `Matrix.PiSet.schurComplement₂₂_posSemidef`,
  `Matrix.PiSet.ker_toBlocks₂₂_le_ker_toBlocks₁₂`,
  `Matrix.PiSet.toBlocks₁₂_mul_pinv_mul_toBlocks₂₂`,
  `Matrix.PiSet.toBlocks₂₂_mul_pinv_mul_toBlocks₂₁`, `Matrix.PiSetStrict`,
  `Matrix.piSetStrict_def`, `Matrix.mem_piSetStrict_iff`, `Matrix.PiSetStrict_subset_PiSet`,
  `Matrix.mem_piSetStrict_of_posDef`.
- **QMI evaluation, induced sets, congruence, and center**: `Matrix.qmiEval`,
  `Matrix.qmiEval_def`, `Matrix.qmiEval_apply`, `Matrix.isSymm_qmiEval`,
  `Matrix.qmiEval_eq_schurComplement_sub`, `Matrix.qmiEval_eq_schurComplement_sub_of_posDef`,
  `Matrix.qmiSet`, `Matrix.qmiSet_def`, `Matrix.mem_qmiSet_iff`,
  `Matrix.mem_qmiSet_iff_le_schurComplement₂₂`,
  `Matrix.mem_qmiSet_iff_le_schurComplement₂₂_of_strict`, `Matrix.qmiCenter`,
  `Matrix.qmiCenter_def`, `Matrix.qmiCenter_eq_pinv`, `Matrix.qmiEval_congr_mul`,
  `Matrix.qmiSet_congr_mul`, `Matrix.mem_piSet_of_nonempty`.
- **Structural properties of QMI-induced sets**: `Matrix.neg_pinv_mul_mem_qmiSet`,
  `Matrix.qmiCenter_mem_qmiSet`, `Matrix.prop_qmi_a`, `Matrix.isClosed_qmiSet`,
  `Matrix.isCompact_qmiSet`, `Matrix.isCompact_qmiSet_iff`, `Matrix.prop_qmi_b`,
  `Matrix.prop_qmi_c`, `Matrix.qmiSet_eq_vadd_contraction_image`.
- **Concrete witnesses**: `Matrix.ellipsoidPi`, `Matrix.ellipsoidPi_def`,
  `Matrix.ellipsoidPi_mem_piSetStrict`, `Matrix.mem_qmiSet_ellipsoidPi_iff`,
  `Matrix.ellipsoidPi_nontrivial_witness`, `Matrix.coupledPi`, `Matrix.coupledPi_def`,
  `Matrix.coupledPi_toBlocks₁₂_ne_zero`, `Matrix.coupledPi_mem_piSetStrict`,
  `Matrix.coupledPi_qmiSet_nontrivial`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 2.3 (lines 332–409):
- `\pmb{\Pi}_{q,p}`, `\Pi|\Pi_{22}`, `\pmb{\Pi}_{q,p}^-`: `Matrix.PiSet`,
  `schurComplement₂₂ Matrix`, `Matrix.PiSetStrict`.
- Equation (14) (`\mathcal{Z}_p(\Pi)`): `Matrix.qmiEval`, `Matrix.qmiSet`.
- Proposition 2(a): `Matrix.prop_qmi_a`.
- Proposition 2(b): `Matrix.prop_qmi_b` (with `Matrix.isCompact_qmiSet`).
- Proposition 2(c) (Equation (15)): `Matrix.prop_qmi_c`,
  `Matrix.qmiSet_eq_vadd_contraction_image`.
- Figure 2 ellipsoid example (lines 384–387): `Matrix.ellipsoidPi`,
  `Matrix.ellipsoidPi_mem_piSetStrict`, `Matrix.mem_qmiSet_ellipsoidPi_iff`.
-/

public section

noncomputable section

open Set
open scoped MatrixOrder InnerProductSpace

namespace Papers.arxiv_2403_05315

open Metric TauCeti.UnitarilyInvariantSeminorm Matrix

/-! ### Pseudoinverse Bridges -/

section PinvHelpers

/-- For a real Hermitian matrix, the algebraic Moore–Penrose pseudoinverse `Matrix.pinv` coincides
with the spectral pseudoinverse `Matrix.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.pinv = A.hermitianPseudoInverse := by
  have hmp := isMoorePenroseInverse_pinv A
  exact eq_hermitianPseudoInverse_of_penrose hA hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2

/-- Transposing a real matrix commutes with taking its Moore–Penrose pseudoinverse. -/
@[simp, grind =]
theorem pinv_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Aᵀ.pinv = A.pinvᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A

/-- The Moore–Penrose pseudoinverse of a square real symmetric matrix is symmetric. -/
theorem isSymm_pinv {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.pinv.IsSymm := by
  rw [IsSymm, ← pinv_transpose, hA.eq]

end PinvHelpers

/-! ### Generalized Schur Complement and Block QMI Classes -/

section BlockClasses

/-- The generalized Schur complement `M₁₁ - M₁₂ M₂₂† M₂₁` of a `(q + p) × (q + p)` block matrix
with respect to its lower-right `p × p` block. -/
@[expose]
def schurComplement₂₂ {q p : ℕ} (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₁

/-- Definitional expansion of `schurComplement₂₂ Matrix`. -/
theorem schurComplement₂₂_def {q p : ℕ} (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    schurComplement₂₂ M = M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₁ :=
  rfl

/-- Block formula for `schurComplement₂₂ Matrix` on `Matrix.fromBlocks`. -/
@[simp, grind =]
theorem schurComplement₂₂_fromBlocks {q p : ℕ} (A : Matrix (Fin q) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
    (D : Matrix (Fin p) (Fin p) ℝ) :
    schurComplement₂₂ (fromBlocks A B C D) = A - B * D.pinv * C := by
  rw [schurComplement₂₂_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]

private lemma isSymm_toBlocks₁₁ {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M.IsSymm) : M.toBlocks₁₁.IsSymm := by
  rw [← fromBlocks_toBlocks M, isSymm_fromBlocks_iff] at hM; exact hM.1

private lemma isSymm_toBlocks₂₂ {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M.IsSymm) : M.toBlocks₂₂.IsSymm := by
  rw [← fromBlocks_toBlocks M, isSymm_fromBlocks_iff] at hM; exact hM.2.2.2

private lemma toBlocks₁₂_transpose_of_isSymm {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M.IsSymm) :
    M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
  rw [← fromBlocks_toBlocks M, isSymm_fromBlocks_iff] at hM; exact hM.2.1

/-- The generalized Schur complement `schurComplement₂₂ Matrix M` is symmetric whenever `M` is
symmetric. -/
theorem schurComplement₂₂_isSymm {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M.IsSymm) : (schurComplement₂₂ M).IsSymm := by
  have h11 := isSymm_toBlocks₁₁ hM
  have h22 := isSymm_toBlocks₂₂ hM
  have h12 := toBlocks₁₂_transpose_of_isSymm hM
  have h21 : M.toBlocks₂₁ᵀ = M.toBlocks₁₂ := by rw [← h12, transpose_transpose]
  rw [schurComplement₂₂_def]
  refine h11.sub ?_
  rw [IsSymm, transpose_mul, transpose_mul, h21, (isSymm_pinv h22).eq, h12, Matrix.mul_assoc]

/-- When `M.toBlocks₂₂` is invertible, `schurComplement₂₂ Matrix M` uses the ordinary inverse
`M.toBlocks₂₂⁻¹`. -/
theorem schurComplement₂₂_eq_inv_of_isUnit {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (h₂₂ : IsUnit M.toBlocks₂₂) :
    schurComplement₂₂ M = M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ := by
  rw [schurComplement₂₂_def, Matrix.IsUnit.pinv_eq_inv h₂₂]

/-- When `-M.toBlocks₂₂` is positive definite, `schurComplement₂₂ Matrix M` uses the ordinary
inverse `M.toBlocks₂₂⁻¹`. -/
theorem schurComplement₂₂_eq_inv {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (h₂₂ : (-M.toBlocks₂₂).PosDef) :
    schurComplement₂₂ M = M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ :=
  schurComplement₂₂_eq_inv_of_isUnit (by simpa only [neg_neg] using h₂₂.isUnit.neg)

/-- The set `\pmb{\Pi}_{q,p}` of symmetric `(q + p) × (q + p)` matrices `M` satisfying
`M₂₂ ≤ 0`, `(M|M₂₂).PosSemidef`, and `ker M₂₂ ≤ ker M₁₂`. -/
@[expose]
def PiSet (q p : ℕ) : Set (Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :=
  {M | M.IsSymm ∧ M.toBlocks₂₂ ≤ 0 ∧ (schurComplement₂₂ M).PosSemidef ∧
    LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin}

/-- Definitional expansion of `Matrix.PiSet`. -/
theorem piSet_def (q p : ℕ) :
    PiSet q p = {M | M.IsSymm ∧ M.toBlocks₂₂ ≤ 0 ∧ (schurComplement₂₂ M).PosSemidef ∧
      LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin} :=
  rfl

/-- Membership characterization for `Matrix.PiSet`. -/
@[simp, grind =]
theorem mem_piSet_iff {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} :
    M ∈ PiSet q p ↔ M.IsSymm ∧ M.toBlocks₂₂ ≤ 0 ∧ (schurComplement₂₂ M).PosSemidef ∧
      LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin :=
  Iff.rfl

private lemma toBlocks₁₂_mul_pinv_mul_toBlocks₂₂_of_ker {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hker : LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    M.toBlocks₁₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₂ = M.toBlocks₁₂ := by
  ext i j
  have hv : M.toBlocks₂₂.pinv *ᵥ (M.toBlocks₂₂ *ᵥ Pi.single j (1 : ℝ)) - Pi.single j 1 ∈
      LinearMap.ker M.toBlocks₂₂.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
      mul_pinv_mul_self, sub_self]
  have h12 := hker hv
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
    sub_eq_zero] at h12
  simpa only [mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] using congrFun h12 i

namespace PiSet

/-- Symmetry projection from `M ∈ Matrix.PiSet q p`. -/
theorem isSymm {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSet q p) : M.IsSymm := hM.1

/-- Negative semidefiniteness `M.toBlocks₂₂ ≤ 0` projection from `M ∈ Matrix.PiSet q p`. -/
theorem toBlocks₂₂_le_zero {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSet q p) : M.toBlocks₂₂ ≤ 0 := hM.2.1

/-- Positive semidefiniteness of `-M.toBlocks₂₂` for `M ∈ Matrix.PiSet q p`. -/
theorem neg_toBlocks₂₂_posSemidef {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSet q p) : (-M.toBlocks₂₂).PosSemidef := by
  simpa only [zero_sub] using Matrix.le_iff.mp hM.2.1

/-- Positive semidefiniteness of `schurComplement₂₂ M` for `M ∈ Matrix.PiSet q p`. -/
theorem schurComplement₂₂_posSemidef {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p) :
    (schurComplement₂₂ M).PosSemidef := hM.2.2.1

/-- Kernel inclusion `ker M₂₂ ≤ ker M₁₂` projection from `M ∈ Matrix.PiSet q p`. -/
theorem ker_toBlocks₂₂_le_ker_toBlocks₁₂ {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p) :
    LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin := hM.2.2.2

/-- Pseudoinverse absorption identity `M₁₂ * M₂₂.pinv * M₂₂ = M₁₂` for `M ∈ Matrix.PiSet q p`. -/
theorem toBlocks₁₂_mul_pinv_mul_toBlocks₂₂ {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p) :
    M.toBlocks₁₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₂ = M.toBlocks₁₂ :=
  toBlocks₁₂_mul_pinv_mul_toBlocks₂₂_of_ker hM.2.2.2

/-- Transposed pseudoinverse absorption `M₂₂ * M₂₂.pinv * M₂₁ = M₂₁` for
`M ∈ Matrix.PiSet q p`. -/
theorem toBlocks₂₂_mul_pinv_mul_toBlocks₂₁ {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p) :
    M.toBlocks₂₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₁ = M.toBlocks₂₁ := by
  have h22 := isSymm_toBlocks₂₂ hM.1
  have h12 := toBlocks₁₂_transpose_of_isSymm hM.1
  have ht := congrArg Matrix.transpose (toBlocks₁₂_mul_pinv_mul_toBlocks₂₂ hM)
  simpa only [transpose_mul, h22.eq, (isSymm_pinv h22).eq, h12, Matrix.mul_assoc] using ht

end PiSet

/-- The strict QMI block class `\pmb{\Pi}_{q,p}^- = \{ M \in \pmb{\Pi}_{q,p} : M_{22} < 0 \}`
where `-M.toBlocks₂₂` is positive definite. -/
@[expose]
def PiSetStrict (q p : ℕ) : Set (Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :=
  {M ∈ PiSet q p | (-M.toBlocks₂₂).PosDef}

/-- Definitional expansion of `Matrix.PiSetStrict`. -/
theorem piSetStrict_def (q p : ℕ) :
    PiSetStrict q p = {M ∈ PiSet q p | (-M.toBlocks₂₂).PosDef} := rfl

/-- Membership characterization for `Matrix.PiSetStrict`. -/
@[simp, grind =]
theorem mem_piSetStrict_iff {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} :
    M ∈ PiSetStrict q p ↔ M ∈ PiSet q p ∧ (-M.toBlocks₂₂).PosDef := Iff.rfl

/-- Inclusion `\pmb{\Pi}_{q,p}^- ⊆ \pmb{\Pi}_{q,p}`. -/
theorem PiSetStrict_subset_PiSet {q p : ℕ} : PiSetStrict q p ⊆ PiSet q p :=
  fun _ h ↦ (mem_piSetStrict_iff.mp h).1

/-- Membership in `Matrix.PiSetStrict q p` requires only symmetry, `(-M₂₂).PosDef`, and positive
semidefiniteness of the inverse Schur complement `M₁₁ - M₁₂ * M₂₂⁻¹ * M₂₁`; the kernel
inclusion holds automatically. -/
theorem mem_piSetStrict_of_posDef {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hSymm : M.IsSymm) (h₂₂ : (-M.toBlocks₂₂).PosDef)
    (hS : (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁).PosSemidef) :
    M ∈ PiSetStrict q p := by
  refine ⟨⟨hSymm, ?_, ?_, ?_⟩, h₂₂⟩
  · rw [Matrix.le_iff, zero_sub]
    exact h₂₂.posSemidef
  · rwa [schurComplement₂₂_eq_inv h₂₂]
  · intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    have hinj : Function.Injective M.toBlocks₂₂.mulVec :=
      mulVec_injective_iff_isUnit.mpr (by simpa only [neg_neg] using h₂₂.isUnit.neg)
    have hx0 : x = 0 := hinj (by simpa only [mulVec_zero] using hx)
    rw [hx0, mulVec_zero]

end BlockClasses

/-! ### QMI Evaluation, Induced Sets, Congruence, and Center -/

section QmiEvalAndSets

/-- The quadratic matrix form `[I; Z]ᵀ * M * [I; Z]` evaluating a QMI at
`Z : Matrix (Fin p) (Fin q) ℝ`. -/
@[expose]
def qmiEval {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  (fromRows 1 Z)ᵀ * M * fromRows 1 Z

/-- Definitional expansion of `Matrix.qmiEval`. -/
theorem qmiEval_def {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    qmiEval Z M = (fromRows 1 Z)ᵀ * M * fromRows 1 Z := rfl

/-- Block polynomial expansion of `Matrix.qmiEval`. -/
theorem qmiEval_apply {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    qmiEval Z M =
      M.toBlocks₁₁ + M.toBlocks₁₂ * Z + Zᵀ * M.toBlocks₂₁ + Zᵀ * M.toBlocks₂₂ * Z := by
  conv_lhs =>
    rw [qmiEval_def, ← fromBlocks_toBlocks M, transpose_fromRows, transpose_one,
      fromCols_mul_fromBlocks, Matrix.one_mul, fromCols_mul_fromRows, Matrix.mul_one]
  simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul]
  abel

/-- `Matrix.qmiEval Z M` is symmetric whenever `M` is symmetric. -/
theorem isSymm_qmiEval {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M.IsSymm) :
    (qmiEval Z M).IsSymm := by
  rw [qmiEval_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq,
    Matrix.mul_assoc]

private theorem qmiEval_eq_schurComplement_sub_of_ker {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hSymm : M.IsSymm)
    (hker : LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    qmiEval Z M =
      schurComplement₂₂ M -
        (Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁))ᵀ * (-M.toBlocks₂₂) *
          (Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁)) := by
  have h22 := isSymm_toBlocks₂₂ hSymm
  have h12 := toBlocks₁₂_transpose_of_isSymm hSymm
  have habs₁ : M.toBlocks₁₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₂ = M.toBlocks₁₂ :=
    toBlocks₁₂_mul_pinv_mul_toBlocks₂₂_of_ker hker
  have habs₂ : M.toBlocks₂₂ * M.toBlocks₂₂.pinv * M.toBlocks₂₁ = M.toBlocks₂₁ := by
    have ht := congrArg Matrix.transpose habs₁
    simpa only [transpose_mul, h22.eq, (isSymm_pinv h22).eq, h12, Matrix.mul_assoc] using ht
  have h21t : (M.toBlocks₂₂.pinv * M.toBlocks₂₁)ᵀ = M.toBlocks₁₂ * M.toBlocks₂₂.pinv := by
    have h21' : M.toBlocks₂₁ᵀ = M.toBlocks₁₂ := by rw [← h12, transpose_transpose]
    rw [transpose_mul, h21', (isSymm_pinv h22).eq]
  rw [qmiEval_apply, schurComplement₂₂_def, Matrix.neg_mul, sub_neg_eq_add, transpose_add,
    h21t, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hA : M.toBlocks₁₂ * (M.toBlocks₂₂.pinv * (M.toBlocks₂₂ * Z)) = M.toBlocks₁₂ * Z := by
    simpa only [Matrix.mul_assoc] using congrArg (· * Z) habs₁
  have hB : Zᵀ * (M.toBlocks₂₂ * (M.toBlocks₂₂.pinv * M.toBlocks₂₁)) = Zᵀ * M.toBlocks₂₁ := by
    simpa only [Matrix.mul_assoc] using congrArg (Zᵀ * ·) habs₂
  have hC : M.toBlocks₁₂ * (M.toBlocks₂₂.pinv * (M.toBlocks₂₂ *
      (M.toBlocks₂₂.pinv * M.toBlocks₂₁))) = M.toBlocks₁₂ * (M.toBlocks₂₂.pinv * M.toBlocks₂₁) := by
    calc M.toBlocks₁₂ * (M.toBlocks₂₂.pinv * (M.toBlocks₂₂ * (M.toBlocks₂₂.pinv * M.toBlocks₂₁)))
        = M.toBlocks₁₂ * ((M.toBlocks₂₂.pinv * M.toBlocks₂₂ * M.toBlocks₂₂.pinv) *
            M.toBlocks₂₁) := by simp only [Matrix.mul_assoc]
      _ = M.toBlocks₁₂ * (M.toBlocks₂₂.pinv * M.toBlocks₂₁) := by rw [pinv_mul_self_mul_pinv]
  rw [hA, hB, hC]; abel

/-- Completing the square for `Matrix.qmiEval` when `M ∈ Matrix.PiSet q p`. -/
theorem qmiEval_eq_schurComplement_sub {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p) :
    qmiEval Z M =
      schurComplement₂₂ M -
        (Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁))ᵀ * (-M.toBlocks₂₂) *
          (Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁)) :=
  qmiEval_eq_schurComplement_sub_of_ker Z hM.1 hM.2.2.2

/-- The QMI-induced set `\mathcal{Z}_p(M) = \{Z \in \mathbb{R}^{p \times q} : qmiEval Z M ≥ 0\}`.
-/
@[expose]
def qmiSet (q p : ℕ) (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    Set (Matrix (Fin p) (Fin q) ℝ) :=
  {Z | (qmiEval Z M).PosSemidef}

/-- Definitional expansion of `Matrix.qmiSet`. -/
theorem qmiSet_def (q p : ℕ) (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    qmiSet q p M = {Z | (qmiEval Z M).PosSemidef} := rfl

/-- Membership characterization for `Matrix.qmiSet`. -/
@[simp, grind =]
theorem mem_qmiSet_iff {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    {Z : Matrix (Fin p) (Fin q) ℝ} :
    Z ∈ qmiSet q p M ↔ (qmiEval Z M).PosSemidef := Iff.rfl

/-- For `M ∈ Matrix.PiSet q p`, `Z ∈ qmiSet q p M` iff the quadratic displacement term is bounded
by `schurComplement₂₂ M` in the Loewner order. -/
theorem mem_qmiSet_iff_le_schurComplement₂₂ {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p)
    {Z : Matrix (Fin p) (Fin q) ℝ} :
    Z ∈ qmiSet q p M ↔
      (Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁))ᵀ * (-M.toBlocks₂₂) *
        (Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁)) ≤ schurComplement₂₂ M := by
  rw [mem_qmiSet_iff, qmiEval_eq_schurComplement_sub Z hM, Matrix.le_iff]

/-- The common Chebyshev center `\hat{Z} = -M_{22}^{-1}M_{21}` of a strict QMI-induced set. -/
@[expose]
def qmiCenter {q p : ℕ} (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  -M.toBlocks₂₂⁻¹ * M.toBlocks₂₁

/-- Definitional expansion of `Matrix.qmiCenter`. -/
theorem qmiCenter_def {q p : ℕ} (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    qmiCenter M = -M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ := rfl

/-- When `-M.toBlocks₂₂` is positive definite, `qmiCenter M` equals `-M₂₂.pinv * M₂₁`. -/
theorem qmiCenter_eq_pinv {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (h₂₂ : (-M.toBlocks₂₂).PosDef) :
    qmiCenter M = -M.toBlocks₂₂.pinv * M.toBlocks₂₁ := by
  rw [qmiCenter_def, Matrix.IsUnit.pinv_eq_inv (by simpa only [neg_neg] using h₂₂.isUnit.neg)]

/-- Completing the square for `Matrix.qmiEval` at `qmiCenter M` when
`M ∈ Matrix.PiSetStrict q p`. -/
theorem qmiEval_eq_schurComplement_sub_of_posDef {q p : ℕ} (Z : Matrix (Fin p) (Fin q) ℝ)
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    qmiEval Z M =
      schurComplement₂₂ M -
        (Z - qmiCenter M)ᵀ * (-M.toBlocks₂₂) * (Z - qmiCenter M) := by
  rw [qmiCenter_eq_pinv hM.2]; exact qmiEval_eq_schurComplement_sub Z hM.1

/-- Loewner inequality characterization of `Matrix.qmiSet` for `M ∈ Matrix.PiSetStrict q p`. -/
theorem mem_qmiSet_iff_le_schurComplement₂₂_of_strict {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p)
    {Z : Matrix (Fin p) (Fin q) ℝ} :
    Z ∈ qmiSet q p M ↔
      (Z - qmiCenter M)ᵀ * (-M.toBlocks₂₂) * (Z - qmiCenter M) ≤ schurComplement₂₂ M := by
  rw [mem_qmiSet_iff, qmiEval_eq_schurComplement_sub_of_posDef Z hM, Matrix.le_iff]

/-- Congruence identity for `Matrix.qmiEval` under an upper-triangular block transformation
`E = fromBlocks 1 E₁₂ 0 E₂₂`. -/
theorem qmiEval_congr_mul {q p p' : ℕ} (E₁₂ : Matrix (Fin q) (Fin p) ℝ)
    (E₂₂ : Matrix (Fin p') (Fin p) ℝ) (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ)
    (Z : Matrix (Fin p') (Fin q) ℝ) :
    qmiEval Z (fromBlocks 1 E₁₂ 0 E₂₂ * M * (fromBlocks 1 E₁₂ 0 E₂₂)ᵀ) =
      qmiEval (E₁₂ᵀ + E₂₂ᵀ * Z) M := by
  let E : Matrix (Fin q ⊕ Fin p') (Fin q ⊕ Fin p) ℝ := fromBlocks 1 E₁₂ 0 E₂₂
  let R : Matrix (Fin q ⊕ Fin p) (Fin q) ℝ := Eᵀ * fromRows 1 Z
  have hET : R = fromRows 1 (E₁₂ᵀ + E₂₂ᵀ * Z) := by
    dsimp only [R]
    rw [show Eᵀ = fromBlocks 1 0 E₁₂ᵀ E₂₂ᵀ by
        simp only [E, fromBlocks_transpose, transpose_one, transpose_zero],
      fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero]
  have hET_T : (fromRows 1 Z)ᵀ * E = Rᵀ := by
    dsimp only [R]; rw [transpose_mul, transpose_transpose]
  have heq : qmiEval Z (E * M * Eᵀ) = (Rᵀ * M) * R := by
    rw [qmiEval_def, ← hET_T]; simp only [Matrix.mul_assoc]; rfl
  rw [heq, hET, qmiEval_def]

/-- Congruence membership equivalence for `Matrix.qmiSet` under `E = fromBlocks 1 E₁₂ 0 E₂₂`. -/
theorem qmiSet_congr_mul {q p p' : ℕ} (E₁₂ : Matrix (Fin q) (Fin p) ℝ)
    (E₂₂ : Matrix (Fin p') (Fin p) ℝ) (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ)
    (Z : Matrix (Fin p') (Fin q) ℝ) :
    Z ∈ qmiSet q p' (fromBlocks 1 E₁₂ 0 E₂₂ * M * (fromBlocks 1 E₁₂ 0 E₂₂)ᵀ) ↔
      E₁₂ᵀ + E₂₂ᵀ * Z ∈ qmiSet q p M := by
  simp only [mem_qmiSet_iff, qmiEval_congr_mul]

/-- If `M` is symmetric with `M₂₂ ≤ 0`, `ker M₂₂ ≤ ker M₁₂`, and `qmiSet q p M` is nonempty,
then `schurComplement₂₂ M` is positive semidefinite and `M ∈ Matrix.PiSet q p`. -/
theorem mem_piSet_of_nonempty {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hSymm : M.IsSymm) (h₂₂ : M.toBlocks₂₂ ≤ 0)
    (hker : LinearMap.ker M.toBlocks₂₂.mulVecLin ≤ LinearMap.ker M.toBlocks₁₂.mulVecLin)
    (hne : (qmiSet q p M).Nonempty) :
    M ∈ PiSet q p := by
  obtain ⟨Z, hZ⟩ := hne
  have hq : (qmiEval Z M).PosSemidef := mem_qmiSet_iff.mp hZ
  have hneg22 : (-M.toBlocks₂₂).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp h₂₂
  let W : Matrix (Fin p) (Fin q) ℝ := Z - (-M.toBlocks₂₂.pinv * M.toBlocks₂₁)
  have hW : (Wᵀ * (-M.toBlocks₂₂) * W).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hneg22.conjTranspose_mul_mul_same W
  have hschur_eq : schurComplement₂₂ M = qmiEval Z M + Wᵀ * (-M.toBlocks₂₂) * W := by
    rw [qmiEval_eq_schurComplement_sub_of_ker Z hSymm hker]
    abel
  exact ⟨hSymm, h₂₂, hschur_eq ▸ hq.add hW, hker⟩

end QmiEvalAndSets

/-! ### Structural Properties of QMI-Induced Sets (Proposition 2) -/

section PropositionTwo

private lemma norm_sq_toEuclideanLin_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin m, ‖(M.toEuclideanLin v) i‖ ^ 2 = (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]; rfl
  have hdot : v.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ v.ofLp = (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact hsum.trans hdot.symm

private lemma l2_opNorm_le_sqrt_of_transpose_mul_le {p q : ℕ}
    {B : Matrix (Fin p) (Fin q) ℝ} {A : Matrix (Fin q) (Fin q) ℝ} (hle : Bᵀ * B ≤ A) :
    open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ Real.sqrt ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hAB : u.ofLp ⬝ᵥ (Bᵀ * B) *ᵥ u.ofLp ≤ u.ofLp ⬝ᵥ A *ᵥ u.ofLp := by
    have hpos := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg u.ofLp
    rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hpos
    simpa only [star_trivial] using hpos
  have hnormA : u.ofLp ⬝ᵥ A *ᵥ u.ofLp ≤ ‖A‖ * ‖u‖ ^ 2 := by
    have hin : u.ofLp ⬝ᵥ A *ᵥ u.ofLp = ⟪u, A.toEuclideanLin u⟫_ℝ := by
      rw [← toEuclideanCLM_apply, ← inner_toEuclideanCLM]
    have hop : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec u
    rw [hin]
    calc ⟪u, A.toEuclideanLin u⟫_ℝ
        ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖A‖ * ‖u‖ ^ 2 := by ring
  change ‖B.toEuclideanLin u‖ ^ 2 ≤ (Real.sqrt ‖A‖ * ‖u‖) ^ 2
  rw [norm_sq_toEuclideanLin_eq B u, mul_pow, Real.sq_sqrt (norm_nonneg A)]
  exact hAB.trans hnormA

/-- For `M ∈ Matrix.PiSet q p`, `-M₂₂.pinv * M₂₁` always belongs to `qmiSet q p M`. -/
theorem neg_pinv_mul_mem_qmiSet {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSet q p) :
    -M.toBlocks₂₂.pinv * M.toBlocks₂₁ ∈ qmiSet q p M := by
  rw [mem_qmiSet_iff, qmiEval_eq_schurComplement_sub _ hM, sub_self, transpose_zero,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  exact hM.2.2.1

/-- For `M ∈ Matrix.PiSetStrict q p`, `qmiCenter M` belongs to `qmiSet q p M`. -/
theorem qmiCenter_mem_qmiSet {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSetStrict q p) :
    qmiCenter M ∈ qmiSet q p M := by
  rw [qmiCenter_eq_pinv hM.2]
  exact neg_pinv_mul_mem_qmiSet hM.1

/-- When `M.toBlocks₂₂ ≤ 0`, `qmiSet q p M` is convex over `ℝ`. -/
theorem convex_qmiSet_of_toBlocks₂₂_le_zero {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (h₂₂ : M.toBlocks₂₂ ≤ 0) :
    Convex ℝ (qmiSet q p M) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  rw [mem_qmiSet_iff] at hZ₁ hZ₂ ⊢
  have hneg22 : (-M.toBlocks₂₂).PosSemidef := by
    simpa only [zero_sub] using Matrix.le_iff.mp h₂₂
  let X₁ : Matrix (Fin q ⊕ Fin p) (Fin q) ℝ := fromRows 1 Z₁
  let X₂ : Matrix (Fin q ⊕ Fin p) (Fin q) ℝ := fromRows 1 Z₂
  have hX : fromRows 1 (a • Z₁ + b • Z₂) = a • X₁ + b • X₂ := by
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, X₁, X₂]
      calc (1 : Matrix (Fin q) (Fin q) ℝ) i j
          = (a + b) * (1 : Matrix (Fin q) (Fin q) ℝ) i j := by rw [hab, one_mul]
        _ = a * (1 : Matrix (Fin q) (Fin q) ℝ) i j +
              b * (1 : Matrix (Fin q) (Fin q) ℝ) i j := add_mul a b _
    · simp [X₁, X₂]
  have hdiff : X₁ - X₂ = fromRows 0 (Z₁ - Z₂) := by ext (i | i) j <;> simp [X₁, X₂]
  have hdiff_eval : (X₁ - X₂)ᵀ * M * (X₁ - X₂) = (Z₁ - Z₂)ᵀ * M.toBlocks₂₂ * (Z₁ - Z₂) := by
    conv_lhs =>
      rw [hdiff, ← fromBlocks_toBlocks M, transpose_fromRows, transpose_zero,
        fromCols_mul_fromBlocks, fromCols_mul_fromRows]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add]
  have ha_sq : a ^ 2 = a - a * b := by nlinarith
  have hb_sq : b ^ 2 = b - a * b := by nlinarith
  have hX12 : X₁ᵀ * M * X₂ + X₂ᵀ * M * X₁ =
      X₁ᵀ * M * X₁ + X₂ᵀ * M * X₂ - (X₁ - X₂)ᵀ * M * (X₁ - X₂) := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hid :
      qmiEval (a • Z₁ + b • Z₂) M =
        a • qmiEval Z₁ M + b • qmiEval Z₂ M +
          (a * b) • ((Z₁ - Z₂)ᵀ * (-M.toBlocks₂₂) * (Z₁ - Z₂)) := by
    have h1 : X₁ᵀ * M * X₁ = qmiEval Z₁ M := rfl
    have h2 : X₂ᵀ * M * X₂ = qmiEval Z₂ M := rfl
    have hexp : (a • X₁ + b • X₂)ᵀ * M * (a • X₁ + b • X₂) =
        (a ^ 2) • qmiEval Z₁ M + (b ^ 2) • qmiEval Z₂ M +
          (a * b) • (X₁ᵀ * M * X₂ + X₂ᵀ * M * X₁) := by
      rw [transpose_add, transpose_smul, transpose_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, h1, h2, show b * a = a * b by ring, sq]
      abel
    rw [qmiEval_def, hX, hexp, hX12, ha_sq, hb_sq, sub_smul, sub_smul, smul_sub, smul_add,
      h1, h2, hdiff_eval, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
    abel
  rw [hid]
  have hterm : ((Z₁ - Z₂)ᵀ * (-M.toBlocks₂₂) * (Z₁ - Z₂)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hneg22.conjTranspose_mul_mul_same (Z₁ - Z₂)
  exact ((hZ₁.smul ha).add (hZ₂.smul hb)).add (hterm.smul (mul_nonneg ha hb))

/-- **Proposition 2(a)**: for `M ∈ Matrix.PiSet q p`, `qmiSet q p M` is nonempty and convex. -/
theorem prop_qmi_a {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSet q p) :
    (qmiSet q p M).Nonempty ∧ Convex ℝ (qmiSet q p M) :=
  ⟨⟨_, neg_pinv_mul_mem_qmiSet hM⟩, convex_qmiSet_of_toBlocks₂₂_le_zero hM.2.1⟩

/-- `Matrix.qmiSet q p M` is always closed in `Matrix (Fin p) (Fin q) ℝ`. -/
theorem isClosed_qmiSet {q p : ℕ} (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ) :
    IsClosed (qmiSet q p M) := by
  have hrows : Continuous (fun Z : Matrix (Fin p) (Fin q) ℝ ↦
      fromRows (1 : Matrix (Fin q) (Fin q) ℝ) Z) :=
    continuous_matrix fun i j ↦ by
      cases i with
      | inl i => exact continuous_const
      | inr i => exact continuous_apply_apply i j
  have hcont : Continuous (fun Z : Matrix (Fin p) (Fin q) ℝ ↦ qmiEval Z M) := by
    simp_rw [qmiEval_def]
    exact (hrows.matrix_transpose.matrix_mul continuous_const).matrix_mul hrows
  change IsClosed ((fun Z ↦ qmiEval Z M) ⁻¹' {A : Matrix (Fin q) (Fin q) ℝ | A.PosSemidef})
  exact isClosed_setOfPred_posSemidef.preimage hcont

section L2BoundedCompact

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_sub_le_of_mul_le {p q : ℕ}
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.PosDef)
    {A : Matrix (Fin q) (Fin q) ℝ} {Z₀ Z : Matrix (Fin p) (Fin q) ℝ}
    (hle : (Z - Z₀)ᵀ * D * (Z - Z₀) ≤ A) :
    ‖Z‖ ≤ ‖Z₀‖ + ‖(CFC.sqrt D)⁻¹‖ * Real.sqrt ‖A‖ := by
  have hsqrt_pd : (CFC.sqrt D).PosDef := hD.cfc_sqrt
  have hsqrt_symm : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    rw [← conjTranspose_eq_transpose_of_trivial, hsqrt_pd.isHermitian.eq]
  have hsqrt_sq : CFC.sqrt D * CFC.sqrt D = D :=
    CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hsqrt_inv_mul : (CFC.sqrt D)⁻¹ * CFC.sqrt D = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hsqrt_pd.isUnit)
  have hBTB : (CFC.sqrt D * (Z - Z₀))ᵀ * (CFC.sqrt D * (Z - Z₀)) ≤ A := by
    rw [transpose_mul, hsqrt_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt D), hsqrt_sq,
      ← Matrix.mul_assoc]
    exact hle
  have hB_norm : ‖CFC.sqrt D * (Z - Z₀)‖ ≤ Real.sqrt ‖A‖ :=
    l2_opNorm_le_sqrt_of_transpose_mul_le hBTB
  have hW_eq : Z - Z₀ = (CFC.sqrt D)⁻¹ * (CFC.sqrt D * (Z - Z₀)) := by
    rw [← Matrix.mul_assoc, hsqrt_inv_mul, Matrix.one_mul]
  have hW_norm : ‖Z - Z₀‖ ≤ ‖(CFC.sqrt D)⁻¹‖ * Real.sqrt ‖A‖ := by
    calc ‖Z - Z₀‖ = ‖(CFC.sqrt D)⁻¹ * (CFC.sqrt D * (Z - Z₀))‖ := congrArg norm hW_eq
      _ ≤ ‖(CFC.sqrt D)⁻¹‖ * ‖CFC.sqrt D * (Z - Z₀)‖ := l2_opNorm_mul _ _
      _ ≤ ‖(CFC.sqrt D)⁻¹‖ * Real.sqrt ‖A‖ := mul_le_mul_of_nonneg_left hB_norm (norm_nonneg _)
  have htri : ‖Z‖ ≤ ‖Z₀‖ + ‖Z - Z₀‖ := by
    calc ‖Z‖ = ‖Z₀ + (Z - Z₀)‖ := congrArg norm (by abel)
      _ ≤ ‖Z₀‖ + ‖Z - Z₀‖ := norm_add_le _ _
  linarith [htri, hW_norm]

private theorem isBounded_qmiSet_of_piSetStrict {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    Bornology.IsBounded (qmiSet q p M) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin p) (Fin q) ℝ)).mpr
    ⟨‖qmiCenter M‖ + ‖(CFC.sqrt (-M.toBlocks₂₂))⁻¹‖ * Real.sqrt ‖schurComplement₂₂ M‖,
      fun Z hZ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact l2_opNorm_sub_le_of_mul_le hM.2
    ((mem_qmiSet_iff_le_schurComplement₂₂_of_strict hM).mp hZ)

/-- For `M ∈ Matrix.PiSetStrict q p`, `qmiSet q p M` is compact (for all `q, p : ℕ`, including
`q = 0`). -/
theorem isCompact_qmiSet {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSetStrict q p) : IsCompact (qmiSet q p M) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_qmiSet M)
    (isBounded_qmiSet_of_piSetStrict hM)

/-- **Proposition 2(b)**: for `[NeZero q]` and `M ∈ Matrix.PiSet q p`, `qmiSet q p M` is bounded
(in the `ℓ²` operator norm) if and only if `M ∈ Matrix.PiSetStrict q p`. -/
theorem prop_qmi_b {q p : ℕ} [NeZero q] {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSet q p) :
    Bornology.IsBounded (qmiSet q p M) ↔ M ∈ PiSetStrict q p := by
  refine ⟨fun hbdd ↦ ⟨hM, ?_⟩, isBounded_qmiSet_of_piSetStrict⟩
  by_contra hnot_pd
  have hpsd : (-M.toBlocks₂₂).PosSemidef := PiSet.neg_toBlocks₂₂_posSemidef hM
  have hv_ex : ∃ v : Fin p → ℝ, v ≠ 0 ∧ (-M.toBlocks₂₂) *ᵥ v = 0 := by
    rw [posDef_iff_dotProduct_mulVec] at hnot_pd
    push Not at hnot_pd
    obtain ⟨v, hv_ne, hv_le⟩ := hnot_pd hpsd.isHermitian
    have hv_zero : v ⬝ᵥ (-M.toBlocks₂₂) *ᵥ v = 0 :=
      le_antisymm hv_le (by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v)
    exact ⟨v, hv_ne, hpsd.dotProduct_mulVec_zero_iff.mp
      (by simpa only [star_trivial] using hv_zero)⟩
  obtain ⟨v, hv_ne, hv_ker⟩ := hv_ex
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
  let j₀ : Fin q := ⟨0, NeZero.pos q⟩
  let Z₀ : Matrix (Fin p) (Fin q) ℝ := -M.toBlocks₂₂.pinv * M.toBlocks₂₁
  let E : Matrix (Fin p) (Fin q) ℝ := vecMulVec v (Pi.single j₀ (1 : ℝ))
  have hDE : (-M.toBlocks₂₂) * E = 0 := by
    rw [mul_vecMulVec, hv_ker, zero_vecMulVec]
  have hmem (t : ℝ) : Z₀ + t • E ∈ qmiSet q p M := by
    rw [mem_qmiSet_iff_le_schurComplement₂₂ hM]
    have hzero : (Z₀ + t • E - Z₀)ᵀ * (-M.toBlocks₂₂) * (Z₀ + t • E - Z₀) = 0 := by
      rw [add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_smul, hDE, smul_zero, Matrix.mul_zero]
    rw [hzero, Matrix.le_iff, sub_zero]
    exact PiSet.schurComplement₂₂_posSemidef hM
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin p) (Fin q) ℝ)).mp hbdd
  let t : ℝ := (|C| + 1 - Z₀ i₀ j₀) / v i₀
  have hZt_norm : ‖Z₀ + t • E‖ ≤ |C| := by
    have hmemC := Metric.mem_closedBall.mp (hC (hmem t))
    rw [dist_zero_right] at hmemC
    exact hmemC.trans (le_abs_self C)
  have hZt_entry : (Z₀ + t • E) i₀ j₀ = |C| + 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, E, vecMulVec_apply,
      Pi.single_eq_same, mul_one, t]
    rw [div_mul_cancel₀ _ hi₀, add_sub_cancel]
  have hle_entry : |(Z₀ + t • E) i₀ j₀| ≤ ‖Z₀ + t • E‖ := by
    simpa only [Real.norm_eq_abs] using norm_apply_le_l2_opNorm (Z₀ + t • E) i₀ j₀
  rw [hZt_entry, abs_of_pos (by positivity)] at hle_entry
  linarith

/-- For `[NeZero q]` and `M ∈ Matrix.PiSet q p`, `qmiSet q p M` is compact if and only if
`M ∈ Matrix.PiSetStrict q p`. -/
theorem isCompact_qmiSet_iff {q p : ℕ} [NeZero q]
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSet q p) :
    IsCompact (qmiSet q p M) ↔ M ∈ PiSetStrict q p :=
  ⟨fun hcomp ↦ (prop_qmi_b hM).mp hcomp.isBounded, isCompact_qmiSet⟩

end L2BoundedCompact

section PropQmiC

open scoped Matrix.Norms.L2Operator

/-- **Proposition 2(c)**: for `M ∈ Matrix.PiSetStrict q p`, `Z ∈ qmiSet q p M` if and only if
`Z = qmiCenter M + (-M₂₂)⁻¹/² * S * (M|M₂₂)¹/²` for some contraction `S` (`S * Sᵀ ≤ 1`). -/
theorem prop_qmi_c {q p : ℕ} {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ}
    (hM : M ∈ PiSetStrict q p) (Z : Matrix (Fin p) (Fin q) ℝ) :
    Z ∈ qmiSet q p M ↔
      ∃ S : Matrix (Fin p) (Fin q) ℝ, S * Sᵀ ≤ 1 ∧
        Z = qmiCenter M + (CFC.sqrt (-M.toBlocks₂₂))⁻¹ * S * CFC.sqrt (schurComplement₂₂ M) := by
  let D : Matrix (Fin p) (Fin p) ℝ := -M.toBlocks₂₂
  let Q : Matrix (Fin q) (Fin q) ℝ := schurComplement₂₂ M
  let R : Matrix (Fin q) (Fin q) ℝ := CFC.sqrt Q
  have hD : D.PosDef := hM.2
  have hQ : Q.PosSemidef := PiSet.schurComplement₂₂_posSemidef hM.1
  have hsqrtD : (CFC.sqrt D).PosDef := hD.cfc_sqrt
  have hsqrtD_symm : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    rw [← conjTranspose_eq_transpose_of_trivial, hsqrtD.isHermitian.eq]
  have hsqrtD_sq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hsqrtD_det : IsUnit (CFC.sqrt D).det := (isUnit_iff_isUnit_det _).mp hsqrtD.isUnit
  have hsqrtD_inv_mul : (CFC.sqrt D)⁻¹ * CFC.sqrt D = 1 := nonsing_inv_mul _ hsqrtD_det
  have hsqrtD_mul_inv : CFC.sqrt D * (CFC.sqrt D)⁻¹ = 1 := mul_nonsing_inv _ hsqrtD_det
  have hsqrtD_inv_symm : ((CFC.sqrt D)⁻¹)ᵀ = (CFC.sqrt D)⁻¹ := by
    rw [transpose_nonsing_inv, hsqrtD_symm]
  have hR_psd : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hR_symm : Rᵀ = R := by rw [← conjTranspose_eq_transpose_of_trivial, hR_psd.isHermitian.eq]
  have hR_sq : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  constructor
  · intro hZ
    have hle : (Z - qmiCenter M)ᵀ * D * (Z - qmiCenter M) ≤ Q :=
      (mem_qmiSet_iff_le_schurComplement₂₂_of_strict hM).mp hZ
    let A : Matrix (Fin p) (Fin q) ℝ := CFC.sqrt D * (Z - qmiCenter M)
    let S : Matrix (Fin p) (Fin q) ℝ := A * R.pinv
    have hATA : Aᵀ * A = (Z - qmiCenter M)ᵀ * D * (Z - qmiCenter M) := by
      calc Aᵀ * A = (Z - qmiCenter M)ᵀ * (CFC.sqrt D)ᵀ * (CFC.sqrt D * (Z - qmiCenter M)) := by
            simp only [A, transpose_mul]
        _ = (Z - qmiCenter M)ᵀ * (CFC.sqrt D * CFC.sqrt D) * (Z - qmiCenter M) := by
            rw [hsqrtD_symm]; simp only [Matrix.mul_assoc]
        _ = (Z - qmiCenter M)ᵀ * D * (Z - qmiCenter M) := by rw [hsqrtD_sq]
    have hAR_norm (v : EuclideanSpace ℝ (Fin q)) :
        ‖A.toEuclideanLin v‖ ≤ ‖R.toEuclideanLin v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hsq_R : ‖R.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ Q *ᵥ v.ofLp := by
        rw [norm_sq_toEuclideanLin_eq, hR_symm, hR_sq]
      have hpos : 0 ≤ v.ofLp ⬝ᵥ (Q - Aᵀ * A) *ᵥ v.ofLp :=
        (Matrix.le_iff.mp (hATA ▸ hle)).dotProduct_mulVec_nonneg v.ofLp
      rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hpos
      rwa [norm_sq_toEuclideanLin_eq A v, hsq_R]
    have hSR : S * R = A := by
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
      let v : EuclideanSpace ℝ (Fin q) := R.pinv.toEuclideanLin (R.toEuclideanLin x) - x
      have hRv : R.toEuclideanLin v = 0 := by
        ext i
        change (R *ᵥ (R.pinv *ᵥ (R *ᵥ x.ofLp) - x.ofLp)) i = 0
        rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self, sub_self, Pi.zero_apply]
      have hAv : A.toEuclideanLin v = 0 :=
        norm_le_zero_iff.mp ((hAR_norm v).trans_eq (by rw [hRv, norm_zero]))
      rw [map_sub, sub_eq_zero] at hAv
      ext i
      simpa only [S, toEuclideanLin, toLpLin_apply, mulVec_mulVec, Matrix.mul_assoc] using
        congrFun (congrArg WithLp.ofLp hAv) i
    have hS_norm : ‖S‖ ≤ 1 := by
      rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      have h1 : ‖S.toEuclideanLin y‖ ≤ ‖(R * R.pinv).toEuclideanLin y‖ := by
        have hSy : S.toEuclideanLin y = A.toEuclideanLin (R.pinv.toEuclideanLin y) := by
          ext i; simp [S, toEuclideanLin, mulVec_mulVec]
        have hRy : (R * R.pinv).toEuclideanLin y = R.toEuclideanLin (R.pinv.toEuclideanLin y) := by
          ext i; simp [toEuclideanLin, mulVec_mulVec]
        rw [hSy, hRy]
        exact hAR_norm (R.pinv.toEuclideanLin y)
      have h2 : ‖(R * R.pinv).toEuclideanLin y‖ ≤ ‖y‖ := by
        have hproj : R * R.pinv = R.hermitianRangeProj := by
          rw [pinv_eq_hermitianPseudoInverse hR_psd.isHermitian, hermitianRangeProj_def]
        rw [hproj, ← toEuclideanCLM_apply]
        exact (ContinuousLinearMap.le_opNorm _ y).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            (opNorm_toEuclideanCLM_hermitianRangeProj_le_one hR_psd.isHermitian))
      exact h1.trans h2
    refine ⟨S, (l2_opNorm_le_one_iff_mul_transpose_le_one S).mp hS_norm, ?_⟩
    have hZ_eq : Z = qmiCenter M + (CFC.sqrt D)⁻¹ * S * R := by
      rw [Matrix.mul_assoc, hSR]
      dsimp only [A]
      rw [← Matrix.mul_assoc, hsqrtD_inv_mul, Matrix.one_mul]
      abel
    exact hZ_eq
  · rintro ⟨S, hS, rfl⟩
    rw [mem_qmiSet_iff_le_schurComplement₂₂_of_strict hM, add_sub_cancel_left]
    have hSTS : Sᵀ * S ≤ 1 :=
      (l2_opNorm_le_one_iff_transpose_mul_le_one S).mp
        ((l2_opNorm_le_one_iff_mul_transpose_le_one S).mpr hS)
    have hmid : (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹ = 1 := by
      calc (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹
          = (CFC.sqrt D)⁻¹ * (CFC.sqrt D * CFC.sqrt D) * (CFC.sqrt D)⁻¹ :=
              congrArg (fun X ↦ (CFC.sqrt D)⁻¹ * X * (CFC.sqrt D)⁻¹) hsqrtD_sq.symm
        _ = ((CFC.sqrt D)⁻¹ * CFC.sqrt D) * (CFC.sqrt D * (CFC.sqrt D)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hsqrtD_inv_mul, hsqrtD_mul_inv, Matrix.mul_one]
    have hquad :
        ((CFC.sqrt D)⁻¹ * S * R)ᵀ * D * ((CFC.sqrt D)⁻¹ * S * R) = R * (Sᵀ * S) * R := by
      calc ((CFC.sqrt D)⁻¹ * S * R)ᵀ * D * ((CFC.sqrt D)⁻¹ * S * R)
          = R * Sᵀ * ((CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹) * S * R := by
              simp only [transpose_mul, hR_symm, hsqrtD_inv_symm, Matrix.mul_assoc]
        _ = R * (Sᵀ * S) * R := by rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hquad, Matrix.le_iff]
    change (Q - R * (Sᵀ * S) * R).PosSemidef
    rw [← hR_sq]
    have hcongr : (Rᵀ * (1 - Sᵀ * S) * R).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hSTS).conjTranspose_mul_mul_same R
    simpa only [hR_symm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using hcongr

open scoped Pointwise in
/-- Affine-image form of Proposition 2(c): for `M ∈ Matrix.PiSetStrict q p`, `qmiSet q p M` is
the translate by `qmiCenter M` of the two-sided image of the Euclidean contraction ball
`{S | S * Sᵀ ≤ 1}` under `S ↦ (-M₂₂)⁻¹/² * S * (M|M₂₂)¹/²`. -/
theorem qmiSet_eq_vadd_contraction_image {q p : ℕ}
    {M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ} (hM : M ∈ PiSetStrict q p) :
    qmiSet q p M =
      qmiCenter M +ᵥ
        ((fun S : Matrix (Fin p) (Fin q) ℝ ↦
          (CFC.sqrt (-M.toBlocks₂₂))⁻¹ * S * CFC.sqrt (schurComplement₂₂ M)) ''
          {S | S * Sᵀ ≤ 1}) := by
  ext Z
  simp only [Set.mem_vadd_set, Set.mem_image, Set.mem_ofPred_eq, vadd_eq_add]
  rw [prop_qmi_c hM]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩; exact ⟨S, hS, rfl⟩

end PropQmiC

end PropositionTwo

/-! ### Concrete Ellipsoid and Non-Diagonal Coupled Witnesses -/

section Witnesses

/-- Diagonal `4 × 4` QMI matrix on `Fin 1 ⊕ Fin 3` defining the 3D ellipsoid
`z₀^2 / 4 + z₁^2 / 9 + z₂^2 / 16 ≤ 1` (Figure 2 of the source paper with semi-axes `2, 3, 4`). -/
@[expose]
def ellipsoidPi : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fromBlocks 1 0 0
    (-diagonal fun i : Fin 3 ↦ if i.1 = 0 then 1 / 4 else if i.1 = 1 then 1 / 9 else 1 / 16)

/-- Definitional expansion of `Matrix.ellipsoidPi`. -/
theorem ellipsoidPi_def :
    ellipsoidPi =
      fromBlocks 1 0 0
        (-diagonal fun i : Fin 3 ↦ if i.1 = 0 then 1 / 4 else if i.1 = 1 then 1 / 9 else 1 / 16) :=
  rfl

/-- `Matrix.ellipsoidPi` belongs to `Matrix.PiSetStrict 1 3`. -/
theorem ellipsoidPi_mem_piSetStrict : ellipsoidPi ∈ PiSetStrict 1 3 := by
  have hSymm : ellipsoidPi.IsSymm := by
    rw [ellipsoidPi_def, isSymm_fromBlocks_iff]
    exact ⟨isSymm_one, transpose_zero, transpose_zero, (isSymm_diagonal _).neg⟩
  have h22 : (-ellipsoidPi.toBlocks₂₂).PosDef := by
    rw [ellipsoidPi_def, toBlocks_fromBlocks₂₂, neg_neg]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS :
      (ellipsoidPi.toBlocks₁₁ -
        ellipsoidPi.toBlocks₁₂ * ellipsoidPi.toBlocks₂₂⁻¹ * ellipsoidPi.toBlocks₂₁).PosSemidef := by
    rw [ellipsoidPi_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    exact PosSemidef.one
  exact mem_piSetStrict_of_posDef hSymm h22 hS

/-- Exact ellipsoid inequality characterization of `qmiSet 1 3 ellipsoidPi`. -/
theorem mem_qmiSet_ellipsoidPi_iff (Z : Matrix (Fin 3) (Fin 1) ℝ) :
    Z ∈ qmiSet 1 3 ellipsoidPi ↔ Z 0 0 ^ 2 / 4 + Z 1 0 ^ 2 / 9 + Z 2 0 ^ 2 / 16 ≤ 1 := by
  have heval : qmiEval Z ellipsoidPi =
      Matrix.of fun _ _ : Fin 1 ↦ 1 - (Z 0 0 ^ 2 / 4 + Z 1 0 ^ 2 / 9 + Z 2 0 ^ 2 / 16) := by
    rw [qmiEval_apply, ellipsoidPi_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]
    norm_num; ring
  rw [mem_qmiSet_iff, heval, posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩
    have h0 := hnonneg (fun _ ↦ 1)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial,
      one_mul, mul_one, sub_nonneg] at h0
    exact h0
  · intro hle
    refine ⟨IsHermitian.ext fun i j ↦ ?_, fun x ↦ ?_⟩
    · fin_cases i; fin_cases j; simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
      nlinarith [sq_nonneg (x 0)]

/-- Non-vacuity and boundary separation for the 3D ellipsoid witness `ellipsoidPi`. -/
theorem ellipsoidPi_nontrivial_witness :
    (0 : Matrix (Fin 3) (Fin 1) ℝ) ∈ qmiSet 1 3 ellipsoidPi ∧
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 0 then (2 : ℝ) else 0) ∈
        qmiSet 1 3 ellipsoidPi ∧
      (Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 0 then (3 : ℝ) else 0) ∉
        qmiSet 1 3 ellipsoidPi := by
  simp only [mem_qmiSet_ellipsoidPi_iff, Matrix.zero_apply, Matrix.of_apply]; norm_num

/-- Non-diagonal coupled `4 × 4` QMI matrix on `Fin 2 ⊕ Fin 2` with nonzero coupling block `M₁₂`,
non-diagonal negative definite `M₂₂`, and nonzero center. -/
@[expose]
def coupledPi : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 1 (Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∨ j.1 = 1 then 1 else 0)
    (Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∨ j.1 = 1 then 1 else 0)ᵀ
    (-(Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1))

/-- Definitional expansion of `Matrix.coupledPi`. -/
theorem coupledPi_def :
    coupledPi =
      fromBlocks 1 (Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∨ j.1 = 1 then 1 else 0)
        (Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∨ j.1 = 1 then 1 else 0)ᵀ
        (-(Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1)) :=
  rfl

/-- The off-diagonal coupling block `coupledPi.toBlocks₁₂` is nonzero. -/
theorem coupledPi_toBlocks₁₂_ne_zero : coupledPi.toBlocks₁₂ ≠ 0 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0; simp [coupledPi_def] at h00

private def coupledB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∨ j.1 = 1 then 1 else 0

private def coupledD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 1

private def coupledDinv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then 2 else -1

private lemma coupledPi_eq : coupledPi = fromBlocks 1 coupledB coupledBᵀ (-coupledD) := rfl

private lemma coupledD_posDef : coupledD.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.ext fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [coupledD]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, coupledD, Matrix.of_apply, star_trivial]
    norm_num
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma coupledD_neg_inv : (-coupledD)⁻¹ = -coupledDinv := by
  refine Matrix.inv_eq_right_inv ?_; rw [neg_mul_neg]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coupledD, coupledDinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma finTwo_diag_one_posSemidef {a b : ℝ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (Matrix.of fun i j : Fin 2 ↦
      if i.1 = 0 ∧ j.1 = 0 then a else if i.1 = 1 ∧ j.1 = 1 then b else 1).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j ↦ ?_) fun x ↦ ?_
  · fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, star_trivial]
    norm_num; nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `Matrix.coupledPi` belongs to `Matrix.PiSetStrict 2 2`. -/
theorem coupledPi_mem_piSetStrict : coupledPi ∈ PiSetStrict 2 2 := by
  have hSymm : coupledPi.IsSymm := by
    rw [coupledPi_eq, isSymm_fromBlocks_iff]
    refine ⟨isSymm_one, rfl, transpose_transpose _, IsSymm.neg (IsSymm.ext fun i j ↦ ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [coupledD]
  have h22 : (-coupledPi.toBlocks₂₂).PosDef := by
    rw [coupledPi_eq, toBlocks_fromBlocks₂₂, neg_neg]; exact coupledD_posDef
  have hS :
      (coupledPi.toBlocks₁₁ -
        coupledPi.toBlocks₁₂ * coupledPi.toBlocks₂₂⁻¹ * coupledPi.toBlocks₂₁).PosSemidef := by
    rw [coupledPi_eq, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, coupledD_neg_inv]
    have hS_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) - coupledB * (-coupledDinv) * coupledBᵀ =
        Matrix.of fun i j ↦
          if i.1 = 0 ∧ j.1 = 0 then 2 else if i.1 = 1 ∧ j.1 = 1 then 3 else 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [coupledB, coupledDinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hS_eq]; exact finTwo_diag_one_posSemidef (by norm_num) (by norm_num)
  exact mem_piSetStrict_of_posDef hSymm h22 hS

/-- `qmiSet 2 2 coupledPi` contains `qmiCenter coupledPi` together with a distinct matrix,
witnessing joint non-vacuity and non-singleton behavior on a coupled non-diagonal QMI. -/
theorem coupledPi_qmiSet_nontrivial :
    qmiCenter coupledPi ∈ qmiSet 2 2 coupledPi ∧
      ∃ Z ∈ qmiSet 2 2 coupledPi, Z ≠ qmiCenter coupledPi := by
  refine ⟨qmiCenter_mem_qmiSet coupledPi_mem_piSetStrict, ?_⟩
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 / 2 else 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := qmiCenter coupledPi + E
  refine ⟨Z, ?_, fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [Z, E] at h00⟩
  rw [mem_qmiSet_iff_le_schurComplement₂₂_of_strict coupledPi_mem_piSetStrict,
    show Z - qmiCenter coupledPi = E by simp [Z]]
  have h22 : (-coupledPi.toBlocks₂₂).PosDef := (mem_piSetStrict_iff.mp coupledPi_mem_piSetStrict).2
  rw [schurComplement₂₂_eq_inv h22, coupledPi_eq, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, neg_neg, coupledD_neg_inv]
  have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℝ) - coupledB * (-coupledDinv) * coupledBᵀ -
      Eᵀ * coupledD * E =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then 3 / 2 else if i.1 = 1 ∧ j.1 = 1 then 3 else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coupledB, coupledD, coupledDinv, E, Matrix.mul_apply, Fin.sum_univ_two,
        Function.swap] <;> norm_num
  rw [Matrix.le_iff, hdiff]; exact finTwo_diag_one_posSemidef (by norm_num) (by norm_num)

end Witnesses


end Papers.arxiv_2403_05315

end

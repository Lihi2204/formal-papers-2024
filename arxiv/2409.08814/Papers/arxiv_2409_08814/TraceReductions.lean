module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. Eshmirzayev, U. Bekbaev, "A description
   of automorphisms and derivations of all two-dimensional algebras over an arbitrary field",
   arXiv:2409.08814, https://arxiv.org/abs/2409.08814. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_08814/README.md.
-/

public import Papers.arxiv_2409_08814.MatrixBridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Automorphism and Derivation Matrices and Relative Trace Reductions

This module formalizes the two-dimensional coordinate matrix sets `autMatrices M` and
`derMatrices M`, the 8-equation derivation system `(SE4)` (Equation (3.1)), and the relative trace
matrix $P(M)$ covariance and lower-triangular / lower-row reductions of Section 3 of
Sh. Eshmirzayev and U. Bekbaev, *A Description of Automorphisms and Derivations of All
Two-Dimensional Algebras over an Arbitrary Field* (`arXiv:2409.08814`, under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2409_08814.autToMatrix`, `Papers.arxiv_2409_08814.derToMatrix`,
  `Papers.arxiv_2409_08814.autMatrices`, `Papers.arxiv_2409_08814.derMatrices`,
  `Papers.arxiv_2409_08814.derSubmodule`, `Papers.arxiv_2409_08814.autEquivAutMatrices`,
  `Papers.arxiv_2409_08814.derEquivDerSubmodule`: coordinate matrix representations of
  `M.Alg ≃ₙₐ[F] M.Alg` and `TauCeti.derivationLieAlgebra F M.Alg`.
- `Papers.arxiv_2409_08814.mem_autMatrices_iff`,
  `Papers.arxiv_2409_08814.mem_autMatrices_mat2Mk_iff`,
  `Papers.arxiv_2409_08814.mem_autMatrices_iff_changeBasis`,
  `Papers.arxiv_2409_08814.mem_derMatrices_iff`,
  `Papers.arxiv_2409_08814.mem_derMatrices_mat2Mk_iff`: explicit $2 \times 4$ Kronecker equations
  and the 8-equation derivation system `(SE4)`.
- `Papers.arxiv_2409_08814.traceMatrix`, `Papers.arxiv_2409_08814.traceMatrix_changeBasis`,
  `Papers.arxiv_2409_08814.traceMatrix_mul_aut`, `Papers.arxiv_2409_08814.traceMatrix_mul_der`,
  `Papers.arxiv_2409_08814.aut_eq_one_of_traceMatrix_eq_one`,
  `Papers.arxiv_2409_08814.der_eq_zero_of_traceMatrix_eq_one`,
  `Papers.arxiv_2409_08814.aut_lowerTri_of_rightTrace`,
  `Papers.arxiv_2409_08814.aut_lowerTri_of_leftTrace`,
  `Papers.arxiv_2409_08814.der_lowerRow_of_rightTrace`,
  `Papers.arxiv_2409_08814.der_lowerRow_of_leftTrace`: relative trace matrix $P(M)$ covariance
  and lower-triangular / lower-row reductions.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`:
- Section 3, trace covariance and automorphism reductions (lines 545–569).
- Section 3, Equation (3.1) (`\label{SE4}`, lines 901–928).

## Formalization Notes

None in these general two-dimensional trace and `(SE4)` reductions.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

/-! ### 1. Automorphism and derivation matrices of `StructMatrix.Alg` -/

section AutDerTwoDim

variable {F : Type*} [Field F]

/-- Matrix of a non-unital algebra automorphism of `M.Alg` with respect to `M.stdBasis`. -/
noncomputable def autToMatrix (M : StructMatrix F) (φ : M.Alg ≃ₙₐ[F] M.Alg) :
    Matrix (Fin 2) (Fin 2) F :=
  LinearMap.toMatrix M.stdBasis M.stdBasis (NonAssocAlgebra.toLinearEquiv φ).toLinearMap

/-- Matrix of a derivation of `M.Alg` with respect to `M.stdBasis`. -/
noncomputable def derToMatrix (M : StructMatrix F)
    (D : TauCeti.derivationLieAlgebra F M.Alg) : Matrix (Fin 2) (Fin 2) F :=
  LinearMap.toMatrix M.stdBasis M.stdBasis (D : Module.End F M.Alg)

/-- The set `Aut(M)` of $2 \times 2$ matrices representing automorphisms of `M.Alg` in the
standard basis `(e₁, e₂)`. -/
noncomputable def autMatrices (M : StructMatrix F) : Set (Matrix (Fin 2) (Fin 2) F) :=
  Set.range (autToMatrix M)

/-- The set `Der(M)` of $2 \times 2$ matrices representing derivations of `M.Alg` in the
standard basis `(e₁, e₂)`. -/
noncomputable def derMatrices (M : StructMatrix F) : Set (Matrix (Fin 2) (Fin 2) F) :=
  Set.range (derToMatrix M)

theorem autMatrices_def (M : StructMatrix F) : autMatrices M = Set.range (autToMatrix M) := (rfl)
theorem derMatrices_def (M : StructMatrix F) : derMatrices M = Set.range (derToMatrix M) := (rfl)

theorem autToMatrix_injective (M : StructMatrix F) : Function.Injective (autToMatrix M) := by
  intro φ ψ h
  have hlin : (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv ψ).toLinearMap :=
    (LinearMap.toMatrix M.stdBasis M.stdBasis).injective h
  ext u
  · exact congrArg StructMatrix.Alg.fst (LinearMap.congr_fun hlin u)
  · exact congrArg StructMatrix.Alg.snd (LinearMap.congr_fun hlin u)

theorem derToMatrix_injective (M : StructMatrix F) : Function.Injective (derToMatrix M) := by
  intro D E h
  have hlin : (D : Module.End F M.Alg) = (E : Module.End F M.Alg) :=
    (LinearMap.toMatrix M.stdBasis M.stdBasis).injective h
  ext u
  · exact congrArg StructMatrix.Alg.fst (LinearMap.congr_fun hlin u)
  · exact congrArg StructMatrix.Alg.snd (LinearMap.congr_fun hlin u)

/-- Canonical bijection between intrinsic automorphisms `M.Alg ≃ₙₐ[F] M.Alg` and `autMatrices M`. -/
noncomputable def autEquivAutMatrices (M : StructMatrix F) :
    (M.Alg ≃ₙₐ[F] M.Alg) ≃ autMatrices M :=
  Equiv.ofInjective (autToMatrix M) (autToMatrix_injective M)

/-- `F`-linear map sending a derivation of `M.Alg` to its $2 \times 2$ matrix in `M.stdBasis`. -/
noncomputable def derToMatrixLinear (M : StructMatrix F) :
    TauCeti.derivationLieAlgebra F M.Alg →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun := derToMatrix M
  map_add' D E := map_add (LinearMap.toMatrix M.stdBasis M.stdBasis)
    (D : Module.End F M.Alg) (E : Module.End F M.Alg)
  map_smul' c D := map_smul (LinearMap.toMatrix M.stdBasis M.stdBasis)
    c (D : Module.End F M.Alg)

/-- The `F`-submodule of $2 \times 2$ derivation matrices of `M`. -/
noncomputable def derSubmodule (M : StructMatrix F) : Submodule F (Matrix (Fin 2) (Fin 2) F) :=
  LinearMap.range (derToMatrixLinear M)

theorem coe_derSubmodule (M : StructMatrix F) :
    (derSubmodule M : Set (Matrix (Fin 2) (Fin 2) F)) = derMatrices M := (rfl)

/-- Canonical `F`-linear equivalence between `TauCeti.derivationLieAlgebra F M.Alg` and
`derSubmodule M`. -/
noncomputable def derEquivDerSubmodule (M : StructMatrix F) :
    TauCeti.derivationLieAlgebra F M.Alg ≃ₗ[F] derSubmodule M :=
  LinearEquiv.ofInjective (derToMatrixLinear M) (derToMatrix_injective M)

@[simp]
theorem autToMatrix_refl (M : StructMatrix F) :
    autToMatrix M (NonUnitalAlgEquiv.refl F M.Alg) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [autToMatrix, LinearMap.toMatrix_apply]

@[simp]
theorem one_mem_autMatrices (M : StructMatrix F) : (1 : Matrix (Fin 2) (Fin 2) F) ∈ autMatrices M :=
  ⟨NonUnitalAlgEquiv.refl F M.Alg, autToMatrix_refl M⟩

@[simp]
theorem zero_mem_derMatrices (M : StructMatrix F) :
    (0 : Matrix (Fin 2) (Fin 2) F) ∈ derMatrices M :=
  ⟨0, by simp [derToMatrix]⟩

private theorem toMatrix2x4_mul_reindex_iff (M : StructMatrix F) (A : Matrix (Fin 2) (Fin 2) F)
    (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F) :
    A * M.toMatrix2x4 =
      M.toMatrix2x4 * Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4 K ↔
      A * mscMatrix M.stdBasis = mscMatrix M.stdBasis * K := by
  rw [← reindex_mscMatrix_stdBasis M, ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine ⟨fun h i p ↦ ?_, fun h i k ↦ ?_⟩
  · have hk := h i (fin2ProdEquivFin4 p)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_apply_apply] at hk ⊢
    rw [hk, ← fin2ProdEquivFin4.sum_comp]
    simp only [Equiv.symm_apply_apply]
  · have hp := h i (fin2ProdEquivFin4.symm k)
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply] at hp ⊢
    rw [hp, ← fin2ProdEquivFin4.symm.sum_comp]

/-- Matrix-Kronecker characterization of `autMatrices M`: `g ∈ autMatrices M` if and only if
`g.det ≠ 0` and `g * M.toMatrix2x4 = M.toMatrix2x4 * kron2x2 g g`. -/
theorem mem_autMatrices_iff (M : StructMatrix F) (g : Matrix (Fin 2) (Fin 2) F) :
    g ∈ autMatrices M ↔
      g.det ≠ 0 ∧ g * M.toMatrix2x4 = M.toMatrix2x4 * kron2x2 g g := by
  rw [kron2x2_def, toMatrix2x4_mul_reindex_iff M g (Matrix.kroneckerMap (· * ·) g g)]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    exact (automorph_iff_toMatrix_mscMatrix M.stdBasis
      (NonAssocAlgebra.toLinearEquiv φ).toLinearMap).mp
      ⟨(NonAssocAlgebra.toLinearEquiv φ).bijective, fun u v ↦ map_mul φ u v⟩
  · rintro ⟨hdet, hmul⟩
    let f : M.Alg →ₗ[F] M.Alg := Matrix.toLin M.stdBasis M.stdBasis g
    have hf : LinearMap.toMatrix M.stdBasis M.stdBasis f = g := LinearMap.toMatrix_toLin _ _ g
    obtain ⟨hbij, hpres⟩ := (automorph_iff_toMatrix_mscMatrix M.stdBasis f).mpr
      (by rw [hf]; exact ⟨hdet, hmul⟩)
    let eL : M.Alg ≃ₗ[F] M.Alg := LinearEquiv.ofBijective f hbij
    exact ⟨{
      toFun := eL, invFun := eL.symm, left_inv := eL.left_inv, right_inv := eL.right_inv,
      map_mul' := hpres, map_add' := map_add eL, map_smul' := map_smul eL }, hf⟩

/-- Matrix-Kronecker characterization of `derMatrices M`: `D ∈ derMatrices M` if and only if
`D * M.toMatrix2x4 = M.toMatrix2x4 * (kron2x2 D 1 + kron2x2 1 D)`. -/
theorem mem_derMatrices_iff (M : StructMatrix F) (D : Matrix (Fin 2) (Fin 2) F) :
    D ∈ derMatrices M ↔
      D * M.toMatrix2x4 = M.toMatrix2x4 * (kron2x2 D 1 + kron2x2 1 D) := by
  have hadd : kron2x2 D 1 + kron2x2 1 D =
      Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4
        (Matrix.kroneckerMap (· * ·) D 1 + Matrix.kroneckerMap (· * ·) 1 D) := by
    ext p q
    simp [kron2x2_def]
  rw [hadd, toMatrix2x4_mul_reindex_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    exact (mem_derivationLieAlgebra_iff_toMatrix_mscMatrix M.stdBasis (d : Module.End F M.Alg)).mp
      d.2
  · intro hD
    let f : Module.End F M.Alg := Matrix.toLin M.stdBasis M.stdBasis D
    have hf : LinearMap.toMatrix M.stdBasis M.stdBasis f = D := LinearMap.toMatrix_toLin _ _ D
    have hmem : f ∈ TauCeti.derivationLieAlgebra F M.Alg :=
      (mem_derivationLieAlgebra_iff_toMatrix_mscMatrix M.stdBasis f).mpr (by rw [hf]; exact hD)
    exact ⟨⟨f, hmem⟩, hf⟩

/-- Explicit entrywise polynomial criterion for `mat2Mk a b c d ∈ autMatrices M` (avoiding matrix
inversion). -/
theorem mem_autMatrices_mat2Mk_iff (M : StructMatrix F) (a b c d : F) :
    mat2Mk a b c d ∈ autMatrices M ↔
      a * d - b * c ≠ 0 ∧
      a * M.α₁ + b * M.β₁ =
        M.α₁ * (a * a) + M.α₂ * (a * c) + M.α₃ * (c * a) + M.α₄ * (c * c) ∧
      a * M.α₂ + b * M.β₂ =
        M.α₁ * (a * b) + M.α₂ * (a * d) + M.α₃ * (c * b) + M.α₄ * (c * d) ∧
      a * M.α₃ + b * M.β₃ =
        M.α₁ * (b * a) + M.α₂ * (b * c) + M.α₃ * (d * a) + M.α₄ * (d * c) ∧
      a * M.α₄ + b * M.β₄ =
        M.α₁ * (b * b) + M.α₂ * (b * d) + M.α₃ * (d * b) + M.α₄ * (d * d) ∧
      c * M.α₁ + d * M.β₁ =
        M.β₁ * (a * a) + M.β₂ * (a * c) + M.β₃ * (c * a) + M.β₄ * (c * c) ∧
      c * M.α₂ + d * M.β₂ =
        M.β₁ * (a * b) + M.β₂ * (a * d) + M.β₃ * (c * b) + M.β₄ * (c * d) ∧
      c * M.α₃ + d * M.β₃ =
        M.β₁ * (b * a) + M.β₂ * (b * c) + M.β₃ * (d * a) + M.β₄ * (d * c) ∧
      c * M.α₄ + d * M.β₄ =
        M.β₁ * (b * b) + M.β₂ * (b * d) + M.β₃ * (d * b) + M.β₄ * (d * d) := by
  rw [mem_autMatrices_iff, det_mat2Mk, ← Matrix.ext_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ i k ↦ ?_⟩
  · exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 0 0,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 0 1,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 0 2,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 0 3,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 1 0,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 1 1,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 1 2,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply]
        using h 1 3⟩
  · fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply,
        h00, h01, h02, h03, h10, h11, h12, h13]

private theorem cancel_inv_det {x y Δ : F} (hΔ : Δ ≠ 0) (h : x = y * Δ) :
    x * Δ⁻¹ = y := by
  apply mul_right_cancel₀ hΔ
  rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
  exact h

/-- Bridge between `autMatrices M` and `StructMatrix.changeBasis`: `g ∈ autMatrices M` if and only
if `g = h.val` for some `h : GL (Fin 2) F` with `M.changeBasis h = M`. -/
theorem mem_autMatrices_iff_changeBasis (M : StructMatrix F) (g : Matrix (Fin 2) (Fin 2) F) :
    g ∈ autMatrices M ↔ ∃ h : GL (Fin 2) F, h.val = g ∧ M.changeBasis h = M := by
  rw [eq_mat2Mk g]
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  rw [mem_autMatrices_mat2Mk_iff]
  refine ⟨fun ⟨hdet, h00, h01, h02, h03, h10, h11, h12, h13⟩ ↦ ?_,
    fun ⟨h, hval, hcb⟩ ↦ ?_⟩
  · refine ⟨gl2Mk a b c d hdet, gl2Mk_val a b c d hdet, ?_⟩
    ext
    · rw [M.changeBasis_gl2Mk_α₁ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination -d * h00 + b * h10)
    · rw [M.changeBasis_gl2Mk_α₂ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination -d * h01 + b * h11)
    · rw [M.changeBasis_gl2Mk_α₃ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination -d * h02 + b * h12)
    · rw [M.changeBasis_gl2Mk_α₄ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination -d * h03 + b * h13)
    · rw [M.changeBasis_gl2Mk_β₁ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination c * h00 - a * h10)
    · rw [M.changeBasis_gl2Mk_β₂ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination c * h01 - a * h11)
    · rw [M.changeBasis_gl2Mk_β₃ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination c * h02 - a * h12)
    · rw [M.changeBasis_gl2Mk_β₄ a b c d hdet]
      exact cancel_inv_det hdet (by linear_combination c * h03 - a * h13)
  · have hdet : a * d - b * c ≠ 0 := by
      have hd : h.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero h
      rwa [hval, det_mat2Mk] at hd
    have hh : h = gl2Mk a b c d hdet := Units.ext (by rw [hval, gl2Mk_val])
    rw [hh] at hcb
    have k1 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.α₁ hcb)
    rw [M.changeBasis_gl2Mk_α₁, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k1
    have k2 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.α₂ hcb)
    rw [M.changeBasis_gl2Mk_α₂, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k2
    have k3 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.α₃ hcb)
    rw [M.changeBasis_gl2Mk_α₃, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k3
    have k4 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.α₄ hcb)
    rw [M.changeBasis_gl2Mk_α₄, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k4
    have k5 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.β₁ hcb)
    rw [M.changeBasis_gl2Mk_β₁, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k5
    have k6 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.β₂ hcb)
    rw [M.changeBasis_gl2Mk_β₂, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k6
    have k7 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.β₃ hcb)
    rw [M.changeBasis_gl2Mk_β₃, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k7
    have k8 := congrArg (· * (a * d - b * c)) (congrArg StructMatrix.β₄ hcb)
    rw [M.changeBasis_gl2Mk_β₄, mul_assoc, inv_mul_cancel₀ hdet, mul_one] at k8
    exact ⟨hdet,
      mul_right_cancel₀ hdet (by linear_combination -(a * k1 + b * k5)),
      mul_right_cancel₀ hdet (by linear_combination -(a * k2 + b * k6)),
      mul_right_cancel₀ hdet (by linear_combination -(a * k3 + b * k7)),
      mul_right_cancel₀ hdet (by linear_combination -(a * k4 + b * k8)),
      mul_right_cancel₀ hdet (by linear_combination -(c * k1 + d * k5)),
      mul_right_cancel₀ hdet (by linear_combination -(c * k2 + d * k6)),
      mul_right_cancel₀ hdet (by linear_combination -(c * k3 + d * k7)),
      mul_right_cancel₀ hdet (by linear_combination -(c * k4 + d * k8))⟩

private theorem der_entry_eq (M : StructMatrix F) (a b c d : F) (i : Fin 2) (k : Fin 4) :
    (mat2Mk a b c d * M.toMatrix2x4) i k =
      mat2Mk a b c d i 0 * M.toMatrix2x4 0 k + mat2Mk a b c d i 1 * M.toMatrix2x4 1 k := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem der_rhs_eq (M : StructMatrix F) (a b c d : F) (i : Fin 2) (k : Fin 4) :
    (M.toMatrix2x4 * (kron2x2 (mat2Mk a b c d) 1 + kron2x2 1 (mat2Mk a b c d))) i k =
      ∑ r : Fin 4, M.toMatrix2x4 i r *
        (kron2x2 (mat2Mk a b c d) 1 r k + kron2x2 1 (mat2Mk a b c d) r k) := by
  simp [Matrix.mul_apply]

/-- Explicit 8-equation linear system (`SE4`) characterizing when `mat2Mk a b c d` is a derivation
matrix of `M : StructMatrix F`. -/
theorem mem_derMatrices_mat2Mk_iff (M : StructMatrix F) (a b c d : F) :
    mat2Mk a b c d ∈ derMatrices M ↔
      a * M.α₁ - b * M.β₁ + M.α₂ * c + M.α₃ * c = 0 ∧
      M.α₁ * b - b * M.β₂ + M.α₄ * c + M.α₂ * d = 0 ∧
      M.α₁ * b - b * M.β₃ + M.α₄ * c + M.α₃ * d = 0 ∧
      -a * M.α₄ + M.α₂ * b + M.α₃ * b - b * M.β₄ + 2 * M.α₄ * d = 0 ∧
      M.β₁ * (2 * a - d) - M.α₁ * c + (M.β₂ + M.β₃) * c = 0 ∧
      a * M.β₂ + b * M.β₁ - M.α₂ * c + M.β₄ * c = 0 ∧
      a * M.β₃ + b * M.β₁ - M.α₃ * c + M.β₄ * c = 0 ∧
      b * M.β₂ + b * M.β₃ - M.α₄ * c + M.β₄ * d = 0 := by
  rw [mem_derMatrices_iff, ← Matrix.ext_iff]
  have expand : ∀ (i : Fin 2) (k : Fin 4),
      ((mat2Mk a b c d * M.toMatrix2x4) i k =
        (M.toMatrix2x4 * (kron2x2 (mat2Mk a b c d) 1 + kron2x2 1 (mat2Mk a b c d))) i k) ↔
      (match i, k with
        | 0, 0 => a * M.α₁ - b * M.β₁ + M.α₂ * c + M.α₃ * c = 0
        | 0, 1 => M.α₁ * b - b * M.β₂ + M.α₄ * c + M.α₂ * d = 0
        | 0, 2 => M.α₁ * b - b * M.β₃ + M.α₄ * c + M.α₃ * d = 0
        | 0, 3 => -a * M.α₄ + M.α₂ * b + M.α₃ * b - b * M.β₄ + 2 * M.α₄ * d = 0
        | 1, 0 => M.β₁ * (2 * a - d) - M.α₁ * c + (M.β₂ + M.β₃) * c = 0
        | 1, 1 => a * M.β₂ + b * M.β₁ - M.α₂ * c + M.β₄ * c = 0
        | 1, 2 => a * M.β₃ + b * M.β₁ - M.α₃ * c + M.β₄ * c = 0
        | 1, 3 => b * M.β₂ + b * M.β₃ - M.α₄ * c + M.β₄ * d = 0) := by
    intro i k
    rw [der_entry_eq, der_rhs_eq, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kron2x2_apply,
        fin2ProdEquivFin4_symm_0, fin2ProdEquivFin4_symm_1, fin2ProdEquivFin4_symm_2,
        fin2ProdEquivFin4_symm_3, mat2Mk_0_0, mat2Mk_0_1, mat2Mk_1_0, mat2Mk_1_1,
        Matrix.one_apply, Fin.reduceEq, ite_true, ite_false, StructMatrix.toMatrix2x4_0_0,
        StructMatrix.toMatrix2x4_0_1, StructMatrix.toMatrix2x4_0_2, StructMatrix.toMatrix2x4_0_3,
        StructMatrix.toMatrix2x4_1_0, StructMatrix.toMatrix2x4_1_1, StructMatrix.toMatrix2x4_1_2,
        StructMatrix.toMatrix2x4_1_3] <;>
      exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  refine ⟨fun h ↦ ⟨(expand 0 0).mp (h 0 0), (expand 0 1).mp (h 0 1), (expand 0 2).mp (h 0 2),
      (expand 0 3).mp (h 0 3), (expand 1 0).mp (h 1 0), (expand 1 1).mp (h 1 1),
      (expand 1 2).mp (h 1 2), (expand 1 3).mp (h 1 3)⟩,
    fun ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ i k ↦ ?_⟩
  fin_cases i <;> fin_cases k
  · exact (expand 0 0).mpr e0
  · exact (expand 0 1).mpr e1
  · exact (expand 0 2).mpr e2
  · exact (expand 0 3).mpr e3
  · exact (expand 1 0).mpr e4
  · exact (expand 1 1).mpr e5
  · exact (expand 1 2).mpr e6
  · exact (expand 1 3).mpr e7

/-- `autMatrices M = {1}` implies `M.Alg ≃ₙₐ[F] M.Alg` is a subsingleton (trivial automorphism
group). -/
theorem subsingleton_aut_of_autMatrices_eq_singleton_one {M : StructMatrix F}
    (h : autMatrices M = {1}) : Subsingleton (M.Alg ≃ₙₐ[F] M.Alg) := by
  refine ⟨fun φ ψ ↦ autToMatrix_injective M ?_⟩
  have hφ : autToMatrix M φ ∈ ({1} : Set (Matrix (Fin 2) (Fin 2) F)) := h ▸ ⟨φ, rfl⟩
  have hψ : autToMatrix M ψ ∈ ({1} : Set (Matrix (Fin 2) (Fin 2) F)) := h ▸ ⟨ψ, rfl⟩
  exact hφ.trans hψ.symm

/-- `derMatrices M = {0}` implies `TauCeti.derivationLieAlgebra F M.Alg = ⊥`. -/
theorem derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero {M : StructMatrix F}
    (h : derMatrices M = {0}) : TauCeti.derivationLieAlgebra F M.Alg = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  have hm : derToMatrix M ⟨D, hD⟩ ∈ ({0} : Set (Matrix (Fin 2) (Fin 2) F)) := h ▸ ⟨⟨D, hD⟩, rfl⟩
  have hz : derToMatrix M ⟨D, hD⟩ = derToMatrix M 0 := by simpa [derToMatrix] using hm
  have heq := derToMatrix_injective M hz
  exact congrArg Subtype.val heq

end AutDerTwoDim

/-! ### 2. Relative trace matrix $P(M)$ covariance and automorphism / derivation reductions -/

section TraceMatrix

/-- The $2 \times 2$ relative trace matrix $P(M)$ whose rows are
$\overline{\mathrm{tr}}_1(M) = (\alpha_1 + \beta_3, \alpha_2 + \beta_4)$ (`rightTrace`) and
$\overline{\mathrm{tr}}_2(M) = (\alpha_1 + \beta_2, \alpha_3 + \beta_4)$ (`leftTrace`). -/
def traceMatrix {R : Type*} [CommRing R] (M : StructMatrix R) : Matrix (Fin 2) (Fin 2) R :=
  mat2Mk M.rightTrace₁ M.rightTrace₂ M.leftTrace₁ M.leftTrace₂

@[simp, grind =]
theorem traceMatrix_0_0 {R : Type*} [CommRing R] (M : StructMatrix R) :
    traceMatrix M 0 0 = M.rightTrace₁ := mat2Mk_0_0 _ _ _ _

@[simp, grind =]
theorem traceMatrix_0_1 {R : Type*} [CommRing R] (M : StructMatrix R) :
    traceMatrix M 0 1 = M.rightTrace₂ := mat2Mk_0_1 _ _ _ _

@[simp, grind =]
theorem traceMatrix_1_0 {R : Type*} [CommRing R] (M : StructMatrix R) :
    traceMatrix M 1 0 = M.leftTrace₁ := mat2Mk_1_0 _ _ _ _

@[simp, grind =]
theorem traceMatrix_1_1 {R : Type*} [CommRing R] (M : StructMatrix R) :
    traceMatrix M 1 1 = M.leftTrace₂ := mat2Mk_1_1 _ _ _ _

section TraceField

variable {F : Type*} [Field F]

/-- Relative trace covariance under `changeBasis`: `P(M.changeBasis g) = P(M) * g`. -/
theorem traceMatrix_changeBasis (M : StructMatrix F) (g : GL (Fin 2) F) :
    traceMatrix (M.changeBasis g) = traceMatrix M * g.val := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [traceMatrix, M.rightTrace₁_changeBasis, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [traceMatrix, M.rightTrace₂_changeBasis, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [traceMatrix, M.leftTrace₁_changeBasis, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [traceMatrix, M.leftTrace₂_changeBasis, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Relative trace covariance in the $g A (g^{-1})^{\otimes 2}$ convention:
`P(M.changeBasis g⁻¹) = P(M) * g⁻¹`. -/
theorem traceMatrix_changeBasis_inv (M : StructMatrix F) (g : GL (Fin 2) F) :
    traceMatrix (M.changeBasis g⁻¹) = traceMatrix M * (g⁻¹).val :=
  traceMatrix_changeBasis M g⁻¹

/-- Every automorphism matrix `g ∈ autMatrices M` fixes `traceMatrix M` on the right:
`traceMatrix M * g = traceMatrix M`. -/
theorem traceMatrix_mul_aut {M : StructMatrix F} {g : Matrix (Fin 2) (Fin 2) F}
    (hg : g ∈ autMatrices M) : traceMatrix M * g = traceMatrix M := by
  obtain ⟨h, rfl, hcb⟩ := (mem_autMatrices_iff_changeBasis M g).mp hg
  simpa [hcb] using (traceMatrix_changeBasis M h).symm

/-- Every derivation matrix `D ∈ derMatrices M` satisfies `traceMatrix M * D = 0`, i.e.
$\overline{\mathrm{tr}}_1(M) D = \overline{\mathrm{tr}}_2(M) D = 0$. -/
theorem traceMatrix_mul_der {M : StructMatrix F} {D : Matrix (Fin 2) (Fin 2) F}
    (hD : D ∈ derMatrices M) : traceMatrix M * D = 0 := by
  rw [eq_mat2Mk D] at hD ⊢
  obtain ⟨e0, e1, e2, _, _, e5, e6, e7⟩ := (mem_derMatrices_mat2Mk_iff M _ _ _ _).mp hD
  rw [traceMatrix, mul_mat2Mk, StructMatrix.rightTrace₁_def, StructMatrix.rightTrace₂_def,
    StructMatrix.leftTrace₁_def, StructMatrix.leftTrace₂_def, ← mat2Mk_zero, mat2Mk_inj]
  exact ⟨by linear_combination e0 + e6, by linear_combination e1 + e7,
    by linear_combination e0 + e5, by linear_combination e2 + e7⟩

/-- If `traceMatrix M = 1`, then `autMatrices M = {1}`. -/
theorem aut_eq_one_of_traceMatrix_eq_one {M : StructMatrix F} (hP : traceMatrix M = 1) :
    autMatrices M = {1} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices M⟩
  have hm := traceMatrix_mul_aut hg
  rwa [hP, Matrix.one_mul] at hm

/-- If `traceMatrix M = 1`, then `derMatrices M = {0}`. -/
theorem der_eq_zero_of_traceMatrix_eq_one {M : StructMatrix F} (hP : traceMatrix M = 1) :
    derMatrices M = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices M⟩
  have hm := traceMatrix_mul_der hD
  rwa [hP, Matrix.one_mul] at hm

/-- If $\overline{\mathrm{tr}}_1(M) = (1, 0)$, then every `g ∈ autMatrices M` has first row
`(1, 0)` and `g 1 1 ≠ 0`. -/
theorem aut_lowerTri_of_rightTrace {M : StructMatrix F}
    (hr1 : M.rightTrace₁ = 1) (hr2 : M.rightTrace₂ = 0)
    {g : Matrix (Fin 2) (Fin 2) F} (hg : g ∈ autMatrices M) :
    ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d := by
  have hm := traceMatrix_mul_aut hg
  have h00 : g 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hr1, hr2] using congrFun (congrFun hm 0) 0
  have h01 : g 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hr1, hr2] using congrFun (congrFun hm 0) 1
  have hdet := ((mem_autMatrices_iff M g).mp hg).1
  have hge : g = mat2Mk 1 0 (g 1 0) (g 1 1) := by conv_lhs => rw [eq_mat2Mk g]; rw [h00, h01]
  rw [hge, det_mat2Mk] at hdet
  exact ⟨g 1 0, g 1 1, by simpa using hdet, hge⟩

/-- If $\overline{\mathrm{tr}}_2(M) = (1, 0)$, then every `g ∈ autMatrices M` has first row
`(1, 0)` and `g 1 1 ≠ 0`. -/
theorem aut_lowerTri_of_leftTrace {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 1) (hl2 : M.leftTrace₂ = 0)
    {g : Matrix (Fin 2) (Fin 2) F} (hg : g ∈ autMatrices M) :
    ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d := by
  have hm := traceMatrix_mul_aut hg
  have h00 : g 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hl1, hl2] using congrFun (congrFun hm 1) 0
  have h01 : g 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hl1, hl2] using congrFun (congrFun hm 1) 1
  have hdet := ((mem_autMatrices_iff M g).mp hg).1
  have hge : g = mat2Mk 1 0 (g 1 0) (g 1 1) := by conv_lhs => rw [eq_mat2Mk g]; rw [h00, h01]
  rw [hge, det_mat2Mk] at hdet
  exact ⟨g 1 0, g 1 1, by simpa using hdet, hge⟩

/-- If $\overline{\mathrm{tr}}_1(M) = (1, 0)$, then every `D ∈ derMatrices M` has first row
`(0, 0)`. -/
theorem der_lowerRow_of_rightTrace {M : StructMatrix F}
    (hr1 : M.rightTrace₁ = 1) (hr2 : M.rightTrace₂ = 0)
    {D : Matrix (Fin 2) (Fin 2) F} (hD : D ∈ derMatrices M) :
    ∃ c d : F, D = mat2Mk 0 0 c d := by
  have hm := traceMatrix_mul_der hD
  have h00 : D 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hr1, hr2] using congrFun (congrFun hm 0) 0
  have h01 : D 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hr1, hr2] using congrFun (congrFun hm 0) 1
  refine ⟨D 1 0, D 1 1, ?_⟩
  conv_lhs => rw [eq_mat2Mk D]
  rw [h00, h01]

/-- If $\overline{\mathrm{tr}}_2(M) = (1, 0)$, then every `D ∈ derMatrices M` has first row
`(0, 0)`. -/
theorem der_lowerRow_of_leftTrace {M : StructMatrix F}
    (hl1 : M.leftTrace₁ = 1) (hl2 : M.leftTrace₂ = 0)
    {D : Matrix (Fin 2) (Fin 2) F} (hD : D ∈ derMatrices M) :
    ∃ c d : F, D = mat2Mk 0 0 c d := by
  have hm := traceMatrix_mul_der hD
  have h00 : D 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hl1, hl2] using congrFun (congrFun hm 1) 0
  have h01 : D 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hl1, hl2] using congrFun (congrFun hm 1) 1
  refine ⟨D 1 0, D 1 1, ?_⟩
  conv_lhs => rw [eq_mat2Mk D]
  rw [h00, h01]

end TraceField

end TraceMatrix

end Papers.arxiv_2409_08814

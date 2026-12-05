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

public import Papers.arxiv_2409_08814.AutDerCharNe
public import Papers.arxiv_2409_08814.AutDerCharThree
public import Papers.arxiv_2409_08814.AutDerCharTwo
public import Papers.arxiv_2409_08814.ClassificationCharNe
public import Papers.arxiv_2409_08814.ClassificationCharThree
public import Papers.arxiv_2409_08814.ClassificationCharTwo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Field Similarity Bridge and Synthesis (Theorems 2.5–2.7 and 3.1–3.3)

This module connects abstract two-dimensional algebras `A` over an arbitrary field `F` to the
canonical classification forms of Theorems 2.5–2.7 (`ClassFormCharNe`, `ClassFormCharTwo`,
`ClassFormCharThree`, and `StructMatrix.zero` for zero multiplication) and to the explicit
matrix descriptions of automorphisms and derivations in Theorems 3.1–3.3 up to `GL (Fin 2) F`
similarity. It also includes concrete intended-domain witnesses over `ℚ`, `ZMod 2`, and `ZMod 3`.

## Main declarations

- `Papers.arxiv_2409_08814.autMatrixOfBasis`, `Papers.arxiv_2409_08814.derMatrixOfBasis`,
  `Papers.arxiv_2409_08814.autMatricesOfBasis`, `Papers.arxiv_2409_08814.derMatricesOfBasis`,
  `Papers.arxiv_2409_08814.transitionMatrix`: coordinate matrix representations of automorphisms
  and derivations in an arbitrary basis `b : Module.Basis (Fin 2) F A` and `GL (Fin 2) F` basis
  transition matrices.
- `Papers.arxiv_2409_08814.autMatricesOfBasis_eq_conj_struct`,
  `Papers.arxiv_2409_08814.derMatricesOfBasis_eq_conj_struct`,
  `Papers.arxiv_2409_08814.autMatrices_changeBasis_eq`,
  `Papers.arxiv_2409_08814.derMatrices_changeBasis_eq`: exact similarity conjugation laws under
  algebra isomorphisms and `StructMatrix.changeBasis`.
- `Papers.arxiv_2409_08814.ClassFormCharNe.autMatrices_exhaustive`,
  `Papers.arxiv_2409_08814.ClassFormCharNe.derMatrices_exhaustive`,
  `Papers.arxiv_2409_08814.ClassFormCharTwo.autMatrices_exhaustive`,
  `Papers.arxiv_2409_08814.ClassFormCharTwo.derMatrices_exhaustive`,
  `Papers.arxiv_2409_08814.ClassFormCharThree.autMatrices_exhaustive`,
  `Papers.arxiv_2409_08814.ClassFormCharThree.derMatrices_exhaustive`: exhaustive branch-by-branch
  coverage of all canonical tags in Theorems 3.1–3.3.
- `Papers.arxiv_2409_08814.arbitraryField_classification_and_autDer`,
  `Papers.arxiv_2409_08814.allTwoDimAlgebras_classification`: complete arbitrary-field
  classification and up-to-similarity description of automorphisms and derivations for all
  two-dimensional algebras (both non-trivial and zero-multiplication).
- `Papers.arxiv_2409_08814.witness_ratProd`,
  `Papers.arxiv_2409_08814.witness_algA8Char2_zmod2`,
  `Papers.arxiv_2409_08814.witness_algA9Char3_zmod3`: concrete non-vacuity witnesses across
  characteristic `≠ 2, 3`, `= 2`, and `= 3`.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`,
Section 1 (lines 52–54), Section 2 (lines 56–397), and Section 3 (lines 399–1413).

## Formalization Notes

None in the similarity bridge itself; compiled-source discrepancies in the underlying canonical
families are documented in `ClassificationCharNe`, `ClassificationCharTwo`,
`ClassificationCharThree`, `AutDerCharTwo`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

/-! ### 1. Basis matrix representations and similarity conjugation laws -/

section SimilarityBridges

variable {F : Type*} [Field F]

section AutBasisSingle

variable {A : Type*} [NonUnitalNonAssocRing A] [Module F A]

/-- Matrix of a non-unital algebra automorphism `φ : A ≃ₙₐ[F] A` in a basis `b`. -/
noncomputable def autMatrixOfBasis (b : Module.Basis (Fin 2) F A) (φ : A ≃ₙₐ[F] A) :
    Matrix (Fin 2) (Fin 2) F :=
  LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv φ).toLinearMap

/-- Set of $2 \times 2$ automorphism matrices of `A` with respect to a basis `b`. -/
noncomputable def autMatricesOfBasis (b : Module.Basis (Fin 2) F A) :
    Set (Matrix (Fin 2) (Fin 2) F) :=
  Set.range (autMatrixOfBasis b)

/-- Definitional unfolding of `autMatrixOfBasis`. -/
theorem autMatrixOfBasis_def (b : Module.Basis (Fin 2) F A) (φ : A ≃ₙₐ[F] A) :
    autMatrixOfBasis b φ =
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv φ).toLinearMap := (rfl)

/-- Definitional unfolding of `autMatricesOfBasis`. -/
theorem autMatricesOfBasis_def (b : Module.Basis (Fin 2) F A) :
    autMatricesOfBasis b = Set.range (autMatrixOfBasis b) := (rfl)

/-- `autMatrixOfBasis b` is injective on `A ≃ₙₐ[F] A`. -/
theorem autMatrixOfBasis_injective (b : Module.Basis (Fin 2) F A) :
    Function.Injective (autMatrixOfBasis b) := by
  intro φ ψ h
  have hlin : (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv ψ).toLinearMap :=
    (LinearMap.toMatrix b b).injective h
  ext x
  exact LinearMap.congr_fun hlin x

/-- Bijection between intrinsic automorphisms `A ≃ₙₐ[F] A` and `autMatricesOfBasis b`. -/
noncomputable def autEquivAutMatricesOfBasis (b : Module.Basis (Fin 2) F A) :
    (A ≃ₙₐ[F] A) ≃ autMatricesOfBasis b :=
  Equiv.ofInjective (autMatrixOfBasis b) (autMatrixOfBasis_injective b)

end AutBasisSingle

section DerBasisSingle

variable {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Matrix of a derivation `D : TauCeti.derivationLieAlgebra F A` in a basis `b`. -/
noncomputable def derMatrixOfBasis (b : Module.Basis (Fin 2) F A)
    (D : TauCeti.derivationLieAlgebra F A) : Matrix (Fin 2) (Fin 2) F :=
  LinearMap.toMatrix b b (D : Module.End F A)

/-- Set of $2 \times 2$ derivation matrices of `A` with respect to a basis `b`. -/
noncomputable def derMatricesOfBasis (b : Module.Basis (Fin 2) F A) :
    Set (Matrix (Fin 2) (Fin 2) F) :=
  Set.range (derMatrixOfBasis b)

/-- Definitional unfolding of `derMatrixOfBasis`. -/
theorem derMatrixOfBasis_def (b : Module.Basis (Fin 2) F A)
    (D : TauCeti.derivationLieAlgebra F A) :
    derMatrixOfBasis b D = LinearMap.toMatrix b b (D : Module.End F A) := (rfl)

/-- Definitional unfolding of `derMatricesOfBasis`. -/
theorem derMatricesOfBasis_def (b : Module.Basis (Fin 2) F A) :
    derMatricesOfBasis b = Set.range (derMatrixOfBasis b) := (rfl)

/-- `derMatrixOfBasis b` is injective on `TauCeti.derivationLieAlgebra F A`. -/
theorem derMatrixOfBasis_injective (b : Module.Basis (Fin 2) F A) :
    Function.Injective (derMatrixOfBasis b) := by
  intro D E h
  have hlin : (D : Module.End F A) = (E : Module.End F A) :=
    (LinearMap.toMatrix b b).injective h
  exact TauCeti.derivationLieAlgebra.ext fun x ↦ LinearMap.congr_fun hlin x

/-- `F`-linear map sending a derivation of `A` to its matrix in basis `b`. -/
noncomputable def derToMatrixLinearOfBasis (b : Module.Basis (Fin 2) F A) :
    TauCeti.derivationLieAlgebra F A →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun := derMatrixOfBasis b
  map_add' D E := map_add (LinearMap.toMatrix b b) (D : Module.End F A) (E : Module.End F A)
  map_smul' c D := map_smul (LinearMap.toMatrix b b) c (D : Module.End F A)

/-- The `F`-submodule of $2 \times 2$ derivation matrices of `A` in basis `b`. -/
noncomputable def derSubmoduleOfBasis (b : Module.Basis (Fin 2) F A) :
    Submodule F (Matrix (Fin 2) (Fin 2) F) :=
  LinearMap.range (derToMatrixLinearOfBasis b)

/-- Underlying set of `derSubmoduleOfBasis b` equals `derMatricesOfBasis b`. -/
theorem coe_derSubmoduleOfBasis (b : Module.Basis (Fin 2) F A) :
    (derSubmoduleOfBasis b : Set (Matrix (Fin 2) (Fin 2) F)) = derMatricesOfBasis b :=
  LinearMap.coe_range (derToMatrixLinearOfBasis b)

/-- Canonical `F`-linear equivalence between `TauCeti.derivationLieAlgebra F A` and
`derSubmoduleOfBasis b`. -/
noncomputable def derEquivDerSubmoduleOfBasis (b : Module.Basis (Fin 2) F A) :
    TauCeti.derivationLieAlgebra F A ≃ₗ[F] derSubmoduleOfBasis b :=
  LinearEquiv.ofInjective (derToMatrixLinearOfBasis b) (derMatrixOfBasis_injective b)

/-- Matrix-Kronecker characterization of `autMatricesOfBasis b` via `mscMatrix b`. -/
theorem mem_autMatricesOfBasis_iff (b : Module.Basis (Fin 2) F A)
    (g : Matrix (Fin 2) (Fin 2) F) :
    g ∈ autMatricesOfBasis b ↔
      g.det ≠ 0 ∧ g * mscMatrix b = mscMatrix b * Matrix.kroneckerMap (· * ·) g g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    exact (automorph_iff_toMatrix_mscMatrix b
      (NonAssocAlgebra.toLinearEquiv φ).toLinearMap).mp
      ⟨(NonAssocAlgebra.toLinearEquiv φ).bijective, fun u v ↦ map_mul φ u v⟩
  · rintro ⟨hdet, hmul⟩
    let f : A →ₗ[F] A := Matrix.toLin b b g
    have hf : LinearMap.toMatrix b b f = g := LinearMap.toMatrix_toLin b b g
    obtain ⟨hbij, hpres⟩ := (automorph_iff_toMatrix_mscMatrix b f).mpr
      (by rw [hf]; exact ⟨hdet, hmul⟩)
    let eL : A ≃ₗ[F] A := LinearEquiv.ofBijective f hbij
    exact ⟨{
      toFun := eL, invFun := eL.symm, left_inv := eL.left_inv, right_inv := eL.right_inv,
      map_mul' := hpres, map_add' := map_add eL, map_smul' := map_smul eL }, hf⟩

/-- Matrix-Kronecker characterization of `derMatricesOfBasis b` via `mscMatrix b`. -/
theorem mem_derMatricesOfBasis_iff (b : Module.Basis (Fin 2) F A)
    (D : Matrix (Fin 2) (Fin 2) F) :
    D ∈ derMatricesOfBasis b ↔
      D * mscMatrix b =
        mscMatrix b * (Matrix.kroneckerMap (· * ·) D 1 + Matrix.kroneckerMap (· * ·) 1 D) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    exact (mem_derivationLieAlgebra_iff_toMatrix_mscMatrix b (d : Module.End F A)).mp d.2
  · intro hD
    let f : Module.End F A := Matrix.toLin b b D
    have hf : LinearMap.toMatrix b b f = D := LinearMap.toMatrix_toLin b b D
    have hmem : f ∈ TauCeti.derivationLieAlgebra F A :=
      (mem_derivationLieAlgebra_iff_toMatrix_mscMatrix b f).mpr (by rw [hf]; exact hD)
    exact ⟨⟨f, hmem⟩, hf⟩

end DerBasisSingle

section AutBasisCongr

variable {A B : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [NonUnitalNonAssocRing B] [Module F B]

/-- Invertible transition matrix in `GL (Fin 2) F` associated to an algebra isomorphism
`e : A ≃ₙₐ[F] B` with respect to bases `bA` and `bB`. -/
noncomputable def transitionMatrix (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B) : GL (Fin 2) F where
  val := LinearMap.toMatrix bA bB (NonAssocAlgebra.toLinearEquiv e).toLinearMap
  inv := LinearMap.toMatrix bB bA (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : (NonAssocAlgebra.toLinearEquiv e).toLinearMap.comp
        (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap = LinearMap.id := by
      ext x; exact e.apply_symm_apply x
    rw [hcomp, LinearMap.toMatrix_id]
  inv_val := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap.comp
        (NonAssocAlgebra.toLinearEquiv e).toLinearMap = LinearMap.id := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, LinearMap.toMatrix_id]

/-- Underlying matrix of `transitionMatrix bA bB e`. -/
theorem transitionMatrix_val (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B) :
    (transitionMatrix bA bB e).val =
      LinearMap.toMatrix bA bB (NonAssocAlgebra.toLinearEquiv e).toLinearMap := (rfl)

/-- Underlying inverse matrix of `transitionMatrix bA bB e`. -/
theorem transitionMatrix_inv_val (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B) :
    ((transitionMatrix bA bB e)⁻¹).val =
      LinearMap.toMatrix bB bA (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap := (rfl)

/-- Matrix conjugation identity for `NonUnitalAlgEquiv.autCongr e φ`. -/
theorem autMatrixOfBasis_autCongr (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B) (φ : A ≃ₙₐ[F] A) :
    autMatrixOfBasis bB (NonUnitalAlgEquiv.autCongr e φ) =
      (transitionMatrix bA bB e).val * autMatrixOfBasis bA φ *
        ((transitionMatrix bA bB e)⁻¹).val := by
  rw [autMatrixOfBasis_def, autMatrixOfBasis_def, transitionMatrix_val,
    transitionMatrix_inv_val, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1

/-- Conjugation law for automorphism matrix sets under any algebra isomorphism `e : A ≃ₙₐ[F] B`. -/
theorem autMatricesOfBasis_eq_conj (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B) :
    autMatricesOfBasis bA =
      {g | (transitionMatrix bA bB e).val * g * ((transitionMatrix bA bB e)⁻¹).val ∈
        autMatricesOfBasis bB} := by
  let P := transitionMatrix bA bB e
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨NonUnitalAlgEquiv.autCongr e φ, autMatrixOfBasis_autCongr bA bB e φ⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨(NonUnitalAlgEquiv.autCongr e).symm ψ, ?_⟩
    have hconj := autMatrixOfBasis_autCongr bA bB e ((NonUnitalAlgEquiv.autCongr e).symm ψ)
    rw [MulEquiv.apply_symm_apply, hψ] at hconj
    calc
      autMatrixOfBasis bA ((NonUnitalAlgEquiv.autCongr e).symm ψ)
        = ((P⁻¹).val * P.val) * autMatrixOfBasis bA ((NonUnitalAlgEquiv.autCongr e).symm ψ) *
            ((P⁻¹).val * P.val) := by rw [P.inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (P⁻¹).val * (P.val * autMatrixOfBasis bA ((NonUnitalAlgEquiv.autCongr e).symm ψ) *
            (P⁻¹).val) * P.val := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹).val * (P.val * g * (P⁻¹).val) * P.val := by rw [hconj.symm]
      _ = ((P⁻¹).val * P.val) * g * ((P⁻¹).val * P.val) := by simp only [Matrix.mul_assoc]
      _ = g := by rw [P.inv_mul, Matrix.one_mul, Matrix.mul_one]

/-- `NonAssocAlgebra.toLinearEquiv e` preserves multiplication. -/
theorem toLinearEquiv_map_mul (e : A ≃ₙₐ[F] B) (x y : A) :
    (NonAssocAlgebra.toLinearEquiv e) (x * y) =
      (NonAssocAlgebra.toLinearEquiv e) x * (NonAssocAlgebra.toLinearEquiv e) y := by
  simp

end AutBasisCongr

section DerBasisCongr

variable {A B : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]
  [NonUnitalNonAssocRing B] [Module F B]
  [IsScalarTower F B B] [SMulCommClass F B B]

/-- Matrix conjugation identity for `TauCeti.derivationLieAlgebraCongr`. -/
theorem derMatrixOfBasis_derivationLieAlgebraCongr (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B)
    (D : TauCeti.derivationLieAlgebra F A) :
    derMatrixOfBasis bB (TauCeti.derivationLieAlgebraCongr
        (NonAssocAlgebra.toLinearEquiv e) (toLinearEquiv_map_mul e) D) =
      (transitionMatrix bA bB e).val * derMatrixOfBasis bA D *
        ((transitionMatrix bA bB e)⁻¹).val := by
  rw [derMatrixOfBasis_def, derMatrixOfBasis_def, transitionMatrix_val,
    transitionMatrix_inv_val, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1
  ext x
  rw [TauCeti.derivationLieAlgebraCongr_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, NonAssocAlgebra.toLinearEquiv_apply,
    NonAssocAlgebra.toLinearEquiv_symm_apply]

/-- Conjugation law for derivation matrix sets under any algebra isomorphism `e : A ≃ₙₐ[F] B`. -/
theorem derMatricesOfBasis_eq_conj (bA : Module.Basis (Fin 2) F A)
    (bB : Module.Basis (Fin 2) F B) (e : A ≃ₙₐ[F] B) :
    derMatricesOfBasis bA =
      {D | (transitionMatrix bA bB e).val * D * ((transitionMatrix bA bB e)⁻¹).val ∈
        derMatricesOfBasis bB} := by
  let P := transitionMatrix bA bB e
  let ce := TauCeti.derivationLieAlgebraCongr (NonAssocAlgebra.toLinearEquiv e)
    (toLinearEquiv_map_mul e)
  ext D
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    exact ⟨ce d, derMatrixOfBasis_derivationLieAlgebraCongr bA bB e d⟩
  · rintro ⟨dB, hdB⟩
    refine ⟨ce.symm dB, ?_⟩
    have hconj := derMatrixOfBasis_derivationLieAlgebraCongr bA bB e (ce.symm dB)
    change derMatrixOfBasis bB (ce (ce.symm dB)) = _ at hconj
    rw [ce.apply_symm_apply, hdB] at hconj
    calc
      derMatrixOfBasis bA (ce.symm dB)
        = ((P⁻¹).val * P.val) * derMatrixOfBasis bA (ce.symm dB) *
            ((P⁻¹).val * P.val) := by rw [P.inv_mul, Matrix.one_mul, Matrix.mul_one]
      _ = (P⁻¹).val * (P.val * derMatrixOfBasis bA (ce.symm dB) * (P⁻¹).val) * P.val := by
          simp only [Matrix.mul_assoc]
      _ = (P⁻¹).val * (P.val * D * (P⁻¹).val) * P.val := by rw [hconj.symm]
      _ = ((P⁻¹).val * P.val) * D * ((P⁻¹).val * P.val) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [P.inv_mul, Matrix.one_mul, Matrix.mul_one]

end DerBasisCongr

section StructBridges

private theorem toMatrix2x4_mul_reindex_iff_msc (M : StructMatrix F) (A : Matrix (Fin 2) (Fin 2) F)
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

@[simp]
theorem autMatricesOfBasis_stdBasis (M : StructMatrix F) :
    autMatricesOfBasis M.stdBasis = autMatrices M := by
  ext g
  rw [mem_autMatricesOfBasis_iff, mem_autMatrices_iff, kron2x2_def,
    toMatrix2x4_mul_reindex_iff_msc]

@[simp]
theorem derMatricesOfBasis_stdBasis (M : StructMatrix F) :
    derMatricesOfBasis M.stdBasis = derMatrices M := by
  ext D
  have hadd : kron2x2 D 1 + kron2x2 1 D =
      Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4
        (Matrix.kroneckerMap (· * ·) D 1 + Matrix.kroneckerMap (· * ·) 1 D) := by
    ext p q
    simp [kron2x2_def]
  rw [mem_derMatricesOfBasis_iff, mem_derMatrices_iff, hadd, toMatrix2x4_mul_reindex_iff_msc]

/-- Conjugation law relating `autMatricesOfBasis bA` to `autMatrices M` along an isomorphism
`e : A ≃ₙₐ[F] M.Alg`. -/
theorem autMatricesOfBasis_eq_conj_struct {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    (bA : Module.Basis (Fin 2) F A) {M : StructMatrix F} (e : A ≃ₙₐ[F] M.Alg) :
    autMatricesOfBasis bA =
      {g | (transitionMatrix bA M.stdBasis e).val * g *
        ((transitionMatrix bA M.stdBasis e)⁻¹).val ∈ autMatrices M} := by
  simpa only [autMatricesOfBasis_stdBasis] using autMatricesOfBasis_eq_conj bA M.stdBasis e

/-- Conjugation law relating `derMatricesOfBasis bA` to `derMatrices M` along an isomorphism
`e : A ≃ₙₐ[F] M.Alg`. -/
theorem derMatricesOfBasis_eq_conj_struct {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (bA : Module.Basis (Fin 2) F A) {M : StructMatrix F} (e : A ≃ₙₐ[F] M.Alg) :
    derMatricesOfBasis bA =
      {D | (transitionMatrix bA M.stdBasis e).val * D *
        ((transitionMatrix bA M.stdBasis e)⁻¹).val ∈ derMatrices M} := by
  simpa only [derMatricesOfBasis_stdBasis] using derMatricesOfBasis_eq_conj bA M.stdBasis e

private theorem transitionMatrix_changeBasisAlgEquiv_symm (M : StructMatrix F)
    (g : GL (Fin 2) F) :
    transitionMatrix (M.changeBasis g).stdBasis M.stdBasis (M.changeBasisAlgEquiv g).symm = g := by
  apply Units.ext
  ext i j
  rw [transitionMatrix_val, LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Automorphism matrix similarity under `StructMatrix.changeBasis`:
`h ∈ autMatrices (M.changeBasis g) ↔ g.val * h * (g⁻¹).val ∈ autMatrices M`. -/
theorem autMatrices_changeBasis_eq (M : StructMatrix F) (g : GL (Fin 2) F) :
    autMatrices (M.changeBasis g) = {h | g.val * h * (g⁻¹).val ∈ autMatrices M} := by
  have h := autMatricesOfBasis_eq_conj_struct (M.changeBasis g).stdBasis
    (M.changeBasisAlgEquiv g).symm
  simpa only [autMatricesOfBasis_stdBasis, transitionMatrix_changeBasisAlgEquiv_symm] using h

/-- Derivation matrix similarity under `StructMatrix.changeBasis`:
`D ∈ derMatrices (M.changeBasis g) ↔ g.val * D * (g⁻¹).val ∈ derMatrices M`. -/
theorem derMatrices_changeBasis_eq (M : StructMatrix F) (g : GL (Fin 2) F) :
    derMatrices (M.changeBasis g) = {D | g.val * D * (g⁻¹).val ∈ derMatrices M} := by
  have h := derMatricesOfBasis_eq_conj_struct (M.changeBasis g).stdBasis
    (M.changeBasisAlgEquiv g).symm
  simpa only [derMatricesOfBasis_stdBasis, transitionMatrix_changeBasisAlgEquiv_symm] using h

/-- Similarity of automorphism matrix sets for any isomorphism `e : M.Alg ≃ₙₐ[F] N.Alg`. -/
theorem autMatrices_eq_conj_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    autMatrices M =
      {g | (transitionMatrix M.stdBasis N.stdBasis e).val * g *
        ((transitionMatrix M.stdBasis N.stdBasis e)⁻¹).val ∈ autMatrices N} := by
  simpa only [autMatricesOfBasis_stdBasis] using autMatricesOfBasis_eq_conj_struct M.stdBasis e

/-- Similarity of derivation matrix sets for any isomorphism `e : M.Alg ≃ₙₐ[F] N.Alg`. -/
theorem derMatrices_eq_conj_of_algEquiv {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    derMatrices M =
      {D | (transitionMatrix M.stdBasis N.stdBasis e).val * D *
        ((transitionMatrix M.stdBasis N.stdBasis e)⁻¹).val ∈ derMatrices N} := by
  simpa only [derMatricesOfBasis_stdBasis] using derMatricesOfBasis_eq_conj_struct M.stdBasis e

end StructBridges

end SimilarityBridges

/-! ### 2. Exhaustive canonical-tag coverage of Theorems 3.1, 3.2, and 3.3 -/

section ExhaustiveCanonical

variable {F : Type*} [Field F]

/-- Every Theorem 2.5 canonical tag `c : ClassFormCharNe F` has its automorphism matrices
explicitly determined by Theorem 3.1 ($\mathrm{Char}(F) \neq 2, 3$). -/
theorem ClassFormCharNe.autMatrices_exhaustive (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c : ClassFormCharNe F) :
    match c with
    | .a1 α₁ α₂ α₄ β₁ => autMatrices (algA1 α₁ α₂ α₄ β₁) = {1}
    | .a2 α₁ α₄ β₂ _ => autMatrices (algA2 α₁ α₄ β₂) = {1}
    | .a3 α₁ α₄ β₂ =>
      (α₄ ≠ 0 → autMatrices (algA3 α₁ α₄ β₂) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)}) ∧
      (α₄ = 0 → β₂ ≠ 2 * α₁ - 1 →
        autMatrices (algA3 α₁ α₄ β₂) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d}) ∧
      (α₄ = 0 → β₂ = 2 * α₁ - 1 →
        autMatrices (algA3 α₁ α₄ β₂) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d})
    | .a4 β₁ β₂ => autMatrices (algA4 β₁ β₂) = {1}
    | .a5 α₁ => autMatrices (algA5 α₁) = {g | ∃ c : F, g = mat2Mk 1 0 c 1}
    | .a6 α₁ α₄ _ => autMatrices (algA6 α₁ α₄) = {1}
    | .a7 α₁ α₄ =>
      (α₄ ≠ 0 → autMatrices (algA7 α₁ α₄) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)}) ∧
      (α₄ = 0 → α₁ ≠ (3 : F)⁻¹ →
        autMatrices (algA7 α₁ α₄) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d}) ∧
      (α₄ = 0 → α₁ = (3 : F)⁻¹ →
        autMatrices (algA7 α₁ α₄) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d})
    | .a8 β₁ => autMatrices (algA8 β₁) = {1}
    | .a9 => autMatrices (algA9 F) = {g | ∃ c : F, g = mat2Mk 1 0 c 1}
    | .a10 β₁ =>
      (β₁ ≠ 0 → β₁ ≠ 4 → autMatrices (algA10 β₁) =
        {1} ∪
          {g | ∃ d : F, 1 + 2 * d ≠ 0 ∧ d ^ 2 + d + 1 ≠ 0 ∧
            β₁ = (1 + 2 * d) ^ 2 / (d ^ 2 + d + 1) ∧
            g = mat2Mk (-1 - d) (-(1 + d + d ^ 2) / (1 + 2 * d)) (1 + 2 * d) d} ∪
          {g | ∃ d : F, d ≠ 0 ∧ 1 + 2 * d ≠ 0 ∧
            β₁ = (d - 1) * (1 + 2 * d) ^ 2 / d ^ 3 ∧
            g = mat2Mk (-d) (-(d + d ^ 2) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d}) ∧
      (β₁ = 0 → autMatrices (algA10 β₁) =
        {g | ∃ a : F, 3 * a + 1 ≠ 0 ∧ g = mat2Mk (3 * a + 1) a 0 1}) ∧
      (β₁ = 4 → autMatrices (algA10 β₁) =
        {g | ∃ d : F, 3 * d - 1 ≠ 0 ∧ g = mat2Mk ((1 + d) / 2) ((1 - d) / 2) (1 - d) d})
    | .a11 β₁ =>
      (β₁ ≠ 0 → autMatrices (algA11 β₁) =
        {g | ∃ a : F, a ^ 3 = 1 ∧ g = mat2Mk a 0 0 (a ^ 2)} ∪
          {g | ∃ b : F, b ≠ 0 ∧ b⁻¹ ^ 3 = β₁ ∧ g = mat2Mk 0 b b⁻¹ 0}) ∧
      (β₁ = 0 → autMatrices (algA11 β₁) =
        {g | ∃ b d : F, d ≠ 0 ∧ g = mat2Mk (d ^ 2) b 0 d})
    | .a12 β₁ =>
      (β₁ ≠ 0 → autMatrices (algA12 β₁) =
        {mat2Mk 1 0 0 1, mat2Mk (-1) 0 0 1} ∪
          {g | ∃ ε : F, (ε = 1 ∨ ε = -1) ∧ ∃ b : F, b ≠ 0 ∧ β₁ = 3 / (4 * b ^ 2) ∧
            g = mat2Mk (ε * (2 : F)⁻¹) b (ε * 3 / (4 * b)) (-(2 : F)⁻¹)}) ∧
      (β₁ = 0 → autMatrices (algA12 β₁) = {g | ∃ a : F, a ≠ 0 ∧ g = mat2Mk a 0 0 1}) := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ => exact autMatrices_algA1 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ hα₄ => exact autMatrices_algA2 hα₄
  | a3 α₁ α₄ β₂ =>
    exact ⟨fun h ↦ autMatrices_algA3_of_ne_zero h,
      by rintro rfl hne; exact autMatrices_algA3_zero_of_ne hne,
      by rintro rfl rfl; exact autMatrices_algA3_zero_eq α₁⟩
  | a4 β₁ β₂ => exact autMatrices_algA4 h2 β₁ β₂
  | a5 α₁ => exact autMatrices_algA5 α₁
  | a6 α₁ α₄ hα₄ => exact autMatrices_algA6 hα₄
  | a7 α₁ α₄ =>
    exact ⟨fun h ↦ autMatrices_algA7_of_ne_zero h,
      by rintro rfl hne; exact autMatrices_algA7_zero_of_ne h3 hne,
      by rintro rfl rfl; exact autMatrices_algA7_zero_third h3⟩
  | a8 β₁ => exact autMatrices_algA8 h2 β₁
  | a9 => exact autMatrices_algA9 h3
  | a10 β₁ =>
    exact ⟨fun h0 h4 ↦ autMatrices_algA10 h2 h3 h0 h4,
      by rintro rfl; exact autMatrices_algA10_zero,
      by rintro rfl; exact autMatrices_algA10_four h2⟩
  | a11 β₁ =>
    exact ⟨fun h ↦ autMatrices_algA11_of_ne_zero h, by rintro rfl; exact autMatrices_algA11_zero⟩
  | a12 β₁ =>
    exact ⟨fun h ↦ autMatrices_algA12_of_ne_zero h2 h3 h,
      by rintro rfl; exact autMatrices_algA12_zero h3⟩

/-- Every Theorem 2.5 canonical tag `c : ClassFormCharNe F` has its derivation matrices explicitly
determined by Theorem 3.1 ($\mathrm{Char}(F) \neq 2, 3$). -/
theorem ClassFormCharNe.derMatrices_exhaustive (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c : ClassFormCharNe F) :
    match c with
    | .a1 α₁ α₂ α₄ β₁ => derMatrices (algA1 α₁ α₂ α₄ β₁) = {0}
    | .a2 α₁ α₄ β₂ _ => derMatrices (algA2 α₁ α₄ β₂) = {0}
    | .a3 α₁ α₄ β₂ =>
      (α₄ ≠ 0 → derMatrices (algA3 α₁ α₄ β₂) = {0}) ∧
      (α₄ = 0 → β₂ ≠ 2 * α₁ - 1 →
        derMatrices (algA3 α₁ α₄ β₂) = {D | ∃ d : F, D = mat2Mk 0 0 0 d}) ∧
      (α₄ = 0 → β₂ = 2 * α₁ - 1 →
        derMatrices (algA3 α₁ α₄ β₂) = {D | ∃ c d : F, D = mat2Mk 0 0 c d})
    | .a4 β₁ β₂ => derMatrices (algA4 β₁ β₂) = {0}
    | .a5 α₁ => derMatrices (algA5 α₁) = {D | ∃ c : F, D = mat2Mk 0 0 c 0}
    | .a6 α₁ α₄ _ => derMatrices (algA6 α₁ α₄) = {0}
    | .a7 α₁ α₄ =>
      (α₄ ≠ 0 → derMatrices (algA7 α₁ α₄) = {0}) ∧
      (α₄ = 0 → α₁ ≠ (3 : F)⁻¹ →
        derMatrices (algA7 α₁ α₄) = {D | ∃ d : F, D = mat2Mk 0 0 0 d}) ∧
      (α₄ = 0 → α₁ = (3 : F)⁻¹ →
        derMatrices (algA7 α₁ α₄) = {D | ∃ c d : F, D = mat2Mk 0 0 c d})
    | .a8 β₁ => derMatrices (algA8 β₁) = {0}
    | .a9 => derMatrices (algA9 F) = {D | ∃ c : F, D = mat2Mk 0 0 c 0}
    | .a10 β₁ =>
      (β₁ ≠ 0 → β₁ ≠ 4 → derMatrices (algA10 β₁) = {0}) ∧
      (β₁ = 0 → derMatrices (algA10 β₁) = {D | ∃ a : F, D = mat2Mk (3 * a) a 0 0}) ∧
      (β₁ = 4 → derMatrices (algA10 β₁) = {D | ∃ a : F, D = mat2Mk a (-a) (-2 * a) (2 * a)})
    | .a11 β₁ =>
      (β₁ ≠ 0 → derMatrices (algA11 β₁) = {0}) ∧
      (β₁ = 0 → derMatrices (algA11 β₁) = {D | ∃ a b : F, D = mat2Mk (2 * a) b 0 a})
    | .a12 β₁ =>
      (β₁ ≠ 0 → derMatrices (algA12 β₁) = {0}) ∧
      (β₁ = 0 → derMatrices (algA12 β₁) = {D | ∃ a : F, D = mat2Mk a 0 0 0}) := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ => exact derMatrices_algA1 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ hα₄ => exact derMatrices_algA2 h2 hα₄
  | a3 α₁ α₄ β₂ =>
    exact ⟨fun h ↦ derMatrices_algA3_of_ne_zero h2 h,
      by rintro rfl hne; exact derMatrices_algA3_zero_of_ne hne,
      by rintro rfl rfl; exact derMatrices_algA3_zero_eq α₁⟩
  | a4 β₁ β₂ => exact derMatrices_algA4 h2 β₁ β₂
  | a5 α₁ => exact derMatrices_algA5 α₁
  | a6 α₁ α₄ hα₄ => exact derMatrices_algA6 h2 hα₄
  | a7 α₁ α₄ =>
    exact ⟨fun h ↦ derMatrices_algA7_of_ne_zero h2 h,
      by rintro rfl hne; exact derMatrices_algA7_zero_of_ne h3 hne,
      by rintro rfl rfl; exact derMatrices_algA7_zero_third h3⟩
  | a8 β₁ => exact derMatrices_algA8 h2 β₁
  | a9 => exact derMatrices_algA9 h3
  | a10 β₁ =>
    exact ⟨fun h0 h4 ↦ derMatrices_algA10 h2 h3 h0 h4,
      by rintro rfl; exact derMatrices_algA10_zero h2,
      by rintro rfl; exact derMatrices_algA10_four h2 h3⟩
  | a11 β₁ =>
    exact ⟨fun h ↦ derMatrices_algA11_of_ne_zero h3 h, by rintro rfl; exact derMatrices_algA11_zero⟩
  | a12 β₁ =>
    exact ⟨fun h ↦ derMatrices_algA12_of_ne_zero h2 h3 h,
      by rintro rfl; exact derMatrices_algA12_zero h2 h3⟩

/-- Every Theorem 2.6 canonical tag `c : ClassFormCharTwo F` has its automorphism matrices
explicitly determined by Theorem 3.2 ($\mathrm{Char}(F) = 2$). -/
theorem ClassFormCharTwo.autMatrices_exhaustive (h2 : (2 : F) = 0) (c : ClassFormCharTwo F) :
    match c with
    | .a1 α₁ α₂ α₄ β₁ => autMatrices (algA1Char2 α₁ α₂ α₄ β₁) = {1}
    | .a2 α₁ α₄ β₂ _ =>
      (α₄ ≠ 0 → autMatrices (algA2Char2 α₁ α₄ β₂) = {1}) ∧
      (α₄ = 0 → β₂ = 1 →
        autMatrices (algA2Char2 α₁ α₄ β₂) = {g | ∃ c : F, g = mat2Mk 1 0 c 1})
    | .a3 α₁ α₄ β₂ =>
      (α₄ ≠ 0 → autMatrices (algA3Char2 α₁ α₄ β₂) = {1}) ∧
      (α₄ = 0 → β₂ ≠ 1 →
        autMatrices (algA3Char2 α₁ α₄ β₂) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d}) ∧
      (α₄ = 0 → β₂ = 1 →
        autMatrices (algA3Char2 α₁ α₄ β₂) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d})
    | .a4 α₁ β₁ β₂ =>
      autMatrices (algA4Char2 α₁ β₁ β₂) = {1, mat2Mk 1 0 (1 + β₂) 1}
    | .a5 α₁ α₄ _ =>
      (α₄ ≠ 0 → autMatrices (algA5Char2 α₁ α₄) = {1}) ∧
      (α₁ = 1 → α₄ = 0 →
        autMatrices (algA5Char2 α₁ α₄) = {g | ∃ c : F, g = mat2Mk 1 0 c 1})
    | .a6 α₁ α₄ =>
      (α₄ ≠ 0 → autMatrices (algA6Char2 α₁ α₄) = {1}) ∧
      (α₄ = 0 → α₁ ≠ 1 →
        autMatrices (algA6Char2 α₁ α₄) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d}) ∧
      (α₁ = 1 → α₄ = 0 →
        autMatrices (algA6Char2 α₁ α₄) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d})
    | .a7 α₁ β₁ => autMatrices (algA7Char2 α₁ β₁) = {1, mat2Mk 1 0 (α₁ + 1) 1}
    | .a8 β₁ =>
      (β₁ ≠ 0 → autMatrices (algA8Char2 β₁) =
        {1} ∪
          {g | ∃ d : F, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (d ^ 2 + d + 1)⁻¹ ∧
            g = mat2Mk (1 + d) (1 + d + d ^ 2) 1 d} ∪
          {g | ∃ d : F, d ≠ 0 ∧ β₁ = (1 + d) / d ^ 3 ∧
            g = mat2Mk d (d + d ^ 2) ((1 + d) / d) d}) ∧
      (β₁ = 0 →
        autMatrices (algA8Char2 β₁) = {g | ∃ b : F, 1 + b ≠ 0 ∧ g = mat2Mk (1 + b) b 0 1})
    | .a9 β₁ =>
      (β₁ ≠ 0 → autMatrices (algA9Char2 β₁) =
        {g | ∃ d : F, d ^ 3 = 1 ∧ g = mat2Mk (d ^ 2) 0 0 d} ∪
          {g | ∃ b : F, b ≠ 0 ∧ b⁻¹ ^ 3 = β₁ ∧ g = mat2Mk 0 b b⁻¹ 0}) ∧
      (β₁ = 0 →
        autMatrices (algA9Char2 β₁) = {g | ∃ b d : F, d ≠ 0 ∧ g = mat2Mk (d ^ 2) b 0 d})
    | .a10 β₁ =>
      autMatrices (algA10Char2 β₁) =
        {1, mat2Mk 1 0 1 1} ∪
          {g | ∃ d : F, β₁ = d + d ^ 2 ∧
            (g = mat2Mk d 1 (1 + d ^ 2) d ∨ g = mat2Mk d 1 (1 + d + d ^ 2) (1 + d) ∨
              g = mat2Mk (1 + d) 1 (1 + d + d ^ 2) d ∨
              g = mat2Mk (1 + d) 1 (d ^ 2) (1 + d))}
    | .a11 β₁ =>
      autMatrices (algA11Char2 β₁) =
        {g | ∃ a c : F, a ≠ 0 ∧ c ^ 2 = (1 + a ^ 2) * β₁ ∧ g = mat2Mk a 0 c 1} := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ => exact autMatrices_algA1Char2 h2 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ _ =>
    exact ⟨fun h ↦ autMatrices_algA2Char2_of_ne_zero h2 h,
      by rintro rfl rfl; exact autMatrices_algA2Char2_zero_one h2 α₁⟩
  | a3 α₁ α₄ β₂ =>
    exact ⟨fun h ↦ autMatrices_algA3Char2_of_ne_zero h2 h,
      by rintro rfl hne; exact autMatrices_algA3Char2_zero_of_ne h2 hne,
      by rintro rfl rfl; exact autMatrices_algA3Char2_zero_one h2 α₁⟩
  | a4 α₁ β₁ β₂ => exact autMatrices_algA4Char2 h2 α₁ β₁ β₂
  | a5 α₁ α₄ _ =>
    exact ⟨fun h ↦ autMatrices_algA5Char2_of_ne_zero h,
      by rintro rfl rfl; exact autMatrices_algA5Char2_one_zero h2⟩
  | a6 α₁ α₄ =>
    exact ⟨fun h ↦ autMatrices_algA6Char2_of_ne_zero h2 h,
      by rintro rfl hne; exact autMatrices_algA6Char2_zero_of_ne h2 hne,
      by rintro rfl rfl; exact autMatrices_algA6Char2_one_zero h2⟩
  | a7 α₁ β₁ => exact autMatrices_algA7Char2 h2 α₁ β₁
  | a8 β₁ =>
    exact ⟨fun h ↦ autMatrices_algA8Char2_of_ne_zero h2 h,
      by rintro rfl; exact autMatrices_algA8Char2_zero h2⟩
  | a9 β₁ =>
    exact ⟨fun h ↦ autMatrices_algA9Char2_of_ne_zero h,
      by rintro rfl; exact autMatrices_algA9Char2_zero⟩
  | a10 β₁ => exact autMatrices_algA10Char2 h2 β₁
  | a11 β₁ => exact autMatrices_algA11Char2 h2 β₁

/-- Every Theorem 2.6 canonical tag `c : ClassFormCharTwo F` has its derivation matrices explicitly
determined by Theorem 3.2 ($\mathrm{Char}(F) = 2$). -/
theorem ClassFormCharTwo.derMatrices_exhaustive (h2 : (2 : F) = 0) (c : ClassFormCharTwo F) :
    match c with
    | .a1 α₁ α₂ α₄ β₁ => derMatrices (algA1Char2 α₁ α₂ α₄ β₁) = {0}
    | .a2 α₁ α₄ β₂ _ =>
      ((α₄ ≠ 0 ∨ β₂ ≠ 1) → derMatrices (algA2Char2 α₁ α₄ β₂) = {0}) ∧
      (α₄ = 0 → β₂ = 1 →
        derMatrices (algA2Char2 α₁ α₄ β₂) = {D | ∃ c : F, D = mat2Mk 0 0 c 0})
    | .a3 α₁ α₄ β₂ =>
      ((α₄ ≠ 0 ∨ β₂ ≠ 1) →
        derMatrices (algA3Char2 α₁ α₄ β₂) = {D | ∃ d : F, D = mat2Mk 0 0 0 d}) ∧
      (α₄ = 0 → β₂ = 1 →
        derMatrices (algA3Char2 α₁ α₄ β₂) = {D | ∃ c d : F, D = mat2Mk 0 0 c d})
    | .a4 α₁ β₁ β₂ =>
      (β₂ ≠ 1 → derMatrices (algA4Char2 α₁ β₁ β₂) = {0}) ∧
      (β₂ = 1 → derMatrices (algA4Char2 α₁ β₁ β₂) = {D | ∃ c : F, D = mat2Mk 0 0 c 0})
    | .a5 α₁ α₄ _ =>
      (α₄ ≠ 0 → derMatrices (algA5Char2 α₁ α₄) = {0}) ∧
      (α₁ = 1 → α₄ = 0 →
        derMatrices (algA5Char2 α₁ α₄) = {D | ∃ c : F, D = mat2Mk 0 0 c 0})
    | .a6 α₁ α₄ =>
      ((α₁ ≠ 1 ∨ α₄ ≠ 0) →
        derMatrices (algA6Char2 α₁ α₄) = {D | ∃ d : F, D = mat2Mk 0 0 0 d}) ∧
      (α₁ = 1 → α₄ = 0 →
        derMatrices (algA6Char2 α₁ α₄) = {D | ∃ c d : F, D = mat2Mk 0 0 c d})
    | .a7 α₁ β₁ =>
      (α₁ ≠ 1 → derMatrices (algA7Char2 α₁ β₁) = {0}) ∧
      (α₁ = 1 → derMatrices (algA7Char2 α₁ β₁) = {D | ∃ c : F, D = mat2Mk 0 0 c 0})
    | .a8 β₁ =>
      (β₁ ≠ 0 → derMatrices (algA8Char2 β₁) = {0}) ∧
      (β₁ = 0 → derMatrices (algA8Char2 β₁) = {D | ∃ a c : F, D = mat2Mk a a c c})
    | .a9 β₁ =>
      (β₁ ≠ 0 → derMatrices (algA9Char2 β₁) = {0}) ∧
      (β₁ = 0 → derMatrices (algA9Char2 β₁) = {D | ∃ b d : F, D = mat2Mk 0 b 0 d})
    | .a10 β₁ => derMatrices (algA10Char2 β₁) = {0}
    | .a11 β₁ => derMatrices (algA11Char2 β₁) = {D | ∃ a c : F, D = mat2Mk a 0 c 0} := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ => exact derMatrices_algA1Char2 h2 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ h =>
    exact ⟨fun hne ↦ derMatrices_algA2Char2_of_ne h2 h hne,
      by rintro rfl rfl; exact derMatrices_algA2Char2_zero_one h2 α₁⟩
  | a3 α₁ α₄ β₂ =>
    exact ⟨fun hne ↦ derMatrices_algA3Char2_of_ne h2 hne,
      by rintro rfl rfl; exact derMatrices_algA3Char2_zero_one h2 α₁⟩
  | a4 α₁ β₁ β₂ =>
    exact ⟨fun hne ↦ derMatrices_algA4Char2_of_ne h2 hne,
      by rintro rfl; exact derMatrices_algA4Char2_one h2 α₁ β₁⟩
  | a5 α₁ α₄ _ =>
    exact ⟨fun hne ↦ derMatrices_algA5Char2_of_ne_zero h2 hne,
      by rintro rfl rfl; exact derMatrices_algA5Char2_one_zero h2⟩
  | a6 α₁ α₄ =>
    exact ⟨fun hne ↦ derMatrices_algA6Char2_of_ne h2 hne,
      by rintro rfl rfl; exact derMatrices_algA6Char2_one_zero h2⟩
  | a7 α₁ β₁ =>
    exact ⟨fun hne ↦ derMatrices_algA7Char2_of_ne h2 hne β₁,
      by rintro rfl; exact derMatrices_algA7Char2_one h2 β₁⟩
  | a8 β₁ =>
    exact ⟨fun h ↦ derMatrices_algA8Char2_of_ne_zero h2 h,
      by rintro rfl; exact derMatrices_algA8Char2_zero h2⟩
  | a9 β₁ =>
    exact ⟨fun h ↦ derMatrices_algA9Char2_of_ne_zero h2 h,
      by rintro rfl; exact derMatrices_algA9Char2_zero h2⟩
  | a10 β₁ => exact derMatrices_algA10Char2 h2 β₁
  | a11 β₁ => exact derMatrices_algA11Char2 h2 β₁

/-- Every Theorem 2.7 canonical tag `c : ClassFormCharThree F` has its automorphism matrices
explicitly determined by Theorem 3.3 ($\mathrm{Char}(F) = 3$). -/
theorem ClassFormCharThree.autMatrices_exhaustive (h3 : (3 : F) = 0)
    (c : ClassFormCharThree F) :
    match c with
    | .a1 α₁ α₂ α₄ β₁ => autMatrices (algA1Char3 α₁ α₂ α₄ β₁) = {1}
    | .a2 α₁ α₄ β₂ _ => autMatrices (algA2Char3 α₁ α₄ β₂) = {1}
    | .a3 α₁ α₄ β₂ =>
      (α₄ ≠ 0 → autMatrices (algA3Char3 α₁ α₄ β₂) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)}) ∧
      (α₄ = 0 → β₂ ≠ 2 * α₁ - 1 →
        autMatrices (algA3Char3 α₁ α₄ β₂) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d}) ∧
      (α₄ = 0 → β₂ = 2 * α₁ - 1 →
        autMatrices (algA3Char3 α₁ α₄ β₂) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d})
    | .a4 β₁ β₂ => autMatrices (algA4Char3 β₁ β₂) = {1}
    | .a5 α₁ => autMatrices (algA5Char3 α₁) = {g | ∃ c : F, g = mat2Mk 1 0 c 1}
    | .a6 α₁ α₄ _ => autMatrices (algA6Char3 α₁ α₄) = {1}
    | .a7 α₁ α₄ =>
      (α₄ ≠ 0 → autMatrices (algA7Char3 α₁ α₄) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)}) ∧
      (α₄ = 0 → autMatrices (algA7Char3 α₁ α₄) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d})
    | .a8 β₁ => autMatrices (algA8Char3 β₁) = {1}
    | .a9 β₁ =>
      (β₁ ≠ 0 → β₁ ≠ 1 → β₁ ≠ 2 → autMatrices (algA9Char3 β₁) =
        {1} ∪
          {g | ∃ d : F, d ≠ 0 ∧ d ≠ 1 ∧ β₁ = (d ^ 3 - 1) / d ^ 3 ∧
            g = mat2Mk (-d) (-d * (1 + d) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d}) ∧
      (β₁ = 0 → autMatrices (algA9Char3 β₁) = {g | ∃ b : F, g = mat2Mk 1 b 0 1}) ∧
      (β₁ = 1 → autMatrices (algA9Char3 β₁) =
        {g | ∃ d : F, g = mat2Mk ((1 + d) / 2) ((1 - d) / 2) (1 - d) d}) ∧
      (β₁ = 2 → autMatrices (algA9Char3 β₁) = {1, mat2Mk 1 0 1 2})
    | .a10 β₁ =>
      (β₁ ≠ 0 → autMatrices (algA10Char3 β₁) =
        {g | ∃ a : F, a ^ 3 = 1 ∧ g = mat2Mk a 0 0 (a ^ 2)} ∪
          {g | ∃ b : F, b ≠ 0 ∧ b⁻¹ ^ 3 = β₁ ∧ g = mat2Mk 0 b b⁻¹ 0}) ∧
      (β₁ = 0 → autMatrices (algA10Char3 β₁) =
        {g | ∃ b d : F, d ≠ 0 ∧ g = mat2Mk (d ^ 2) b 0 d})
    | .a11 β₁ =>
      (β₁ ≠ 0 → autMatrices (algA11Char3 β₁) = {mat2Mk 1 0 0 1, mat2Mk (-1) 0 0 1}) ∧
      (β₁ = 0 → autMatrices (algA11Char3 β₁) =
        {g | ∃ a b : F, a ≠ 0 ∧ g = mat2Mk a b 0 1}) := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ => exact autMatrices_algA1Char3 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ hα₄ => exact autMatrices_algA2Char3 hα₄
  | a3 α₁ α₄ β₂ =>
    exact ⟨fun h ↦ autMatrices_algA3Char3_of_ne_zero h,
      by rintro rfl hne; exact autMatrices_algA3Char3_zero_of_ne hne,
      by rintro rfl rfl; exact autMatrices_algA3Char3_zero_eq α₁⟩
  | a4 β₁ β₂ => exact autMatrices_algA4Char3 h3 β₁ β₂
  | a5 α₁ => exact autMatrices_algA5Char3 α₁
  | a6 α₁ α₄ hα₄ => exact autMatrices_algA6Char3 hα₄
  | a7 α₁ α₄ =>
    exact ⟨fun h ↦ autMatrices_algA7Char3_of_ne_zero h,
      by rintro rfl; exact autMatrices_algA7Char3_zero h3 α₁⟩
  | a8 β₁ => exact autMatrices_algA8Char3 h3 β₁
  | a9 β₁ =>
    exact ⟨fun h0 h1 h2 ↦ autMatrices_algA9Char3_of_ne h3 h0 h1 h2,
      by rintro rfl; exact autMatrices_algA9Char3_zero h3,
      by rintro rfl; exact autMatrices_algA9Char3_one h3,
      by rintro rfl; exact autMatrices_algA9Char3_two h3⟩
  | a10 β₁ =>
    exact ⟨fun h ↦ autMatrices_algA10Char3_of_ne_zero h,
      by rintro rfl; exact autMatrices_algA10Char3_zero⟩
  | a11 β₁ =>
    exact ⟨fun h ↦ autMatrices_algA11Char3_of_ne_zero h3 h,
      by rintro rfl; exact autMatrices_algA11Char3_zero h3⟩

/-- Every Theorem 2.7 canonical tag `c : ClassFormCharThree F` has its derivation matrices
explicitly determined by Theorem 3.3 ($\mathrm{Char}(F) = 3$). -/
theorem ClassFormCharThree.derMatrices_exhaustive (h3 : (3 : F) = 0)
    (c : ClassFormCharThree F) :
    match c with
    | .a1 α₁ α₂ α₄ β₁ => derMatrices (algA1Char3 α₁ α₂ α₄ β₁) = {0}
    | .a2 α₁ α₄ β₂ _ => derMatrices (algA2Char3 α₁ α₄ β₂) = {0}
    | .a3 α₁ α₄ β₂ =>
      (α₄ ≠ 0 → derMatrices (algA3Char3 α₁ α₄ β₂) = {0}) ∧
      (α₄ = 0 → β₂ ≠ 2 * α₁ - 1 →
        derMatrices (algA3Char3 α₁ α₄ β₂) = {D | ∃ d : F, D = mat2Mk 0 0 0 d}) ∧
      (α₄ = 0 → β₂ = 2 * α₁ - 1 →
        derMatrices (algA3Char3 α₁ α₄ β₂) = {D | ∃ c d : F, D = mat2Mk 0 0 c d})
    | .a4 β₁ β₂ => derMatrices (algA4Char3 β₁ β₂) = {0}
    | .a5 α₁ => derMatrices (algA5Char3 α₁) = {D | ∃ c : F, D = mat2Mk 0 0 c 0}
    | .a6 α₁ α₄ _ => derMatrices (algA6Char3 α₁ α₄) = {0}
    | .a7 α₁ α₄ =>
      (α₄ ≠ 0 → derMatrices (algA7Char3 α₁ α₄) = {0}) ∧
      (α₄ = 0 → derMatrices (algA7Char3 α₁ α₄) = {D | ∃ d : F, D = mat2Mk 0 0 0 d})
    | .a8 β₁ => derMatrices (algA8Char3 β₁) = {0}
    | .a9 β₁ =>
      derMatrices (algA9Char3 β₁) =
        {D | ∃ b : F, D = mat2Mk (2 * b * β₁) b (2 * b * β₁) (b * β₁)}
    | .a10 β₁ =>
      (β₁ ≠ 0 → derMatrices (algA10Char3 β₁) = {D | ∃ a : F, D = mat2Mk a 0 0 (-a)}) ∧
      (β₁ = 0 → derMatrices (algA10Char3 β₁) = {D | ∃ a b : F, D = mat2Mk a b 0 (-a)})
    | .a11 β₁ =>
      (β₁ ≠ 0 → derMatrices (algA11Char3 β₁) = {D | ∃ c : F, D = mat2Mk 0 (2 * c / β₁) c 0}) ∧
      (β₁ = 0 → derMatrices (algA11Char3 β₁) = {D | ∃ a b : F, D = mat2Mk a b 0 0}) := by
  cases c with
  | a1 α₁ α₂ α₄ β₁ => exact derMatrices_algA1Char3 α₁ α₂ α₄ β₁
  | a2 α₁ α₄ β₂ hα₄ => exact derMatrices_algA2Char3 h3 hα₄
  | a3 α₁ α₄ β₂ =>
    exact ⟨fun h ↦ derMatrices_algA3Char3_of_ne_zero h3 h,
      by rintro rfl hne; exact derMatrices_algA3Char3_zero_of_ne hne,
      by rintro rfl rfl; exact derMatrices_algA3Char3_zero_eq α₁⟩
  | a4 β₁ β₂ => exact derMatrices_algA4Char3 h3 β₁ β₂
  | a5 α₁ => exact derMatrices_algA5Char3 α₁
  | a6 α₁ α₄ hα₄ => exact derMatrices_algA6Char3 h3 hα₄
  | a7 α₁ α₄ =>
    exact ⟨fun h ↦ derMatrices_algA7Char3_of_ne_zero h3 h,
      by rintro rfl; exact derMatrices_algA7Char3_zero h3 α₁⟩
  | a8 β₁ => exact derMatrices_algA8Char3 h3 β₁
  | a9 β₁ => exact derMatrices_algA9Char3 h3 β₁
  | a10 β₁ =>
    exact ⟨fun h ↦ derMatrices_algA10Char3_of_ne_zero h3 h,
      by rintro rfl; exact derMatrices_algA10Char3_zero h3⟩
  | a11 β₁ =>
    exact ⟨fun h ↦ derMatrices_algA11Char3_of_ne_zero h3 h,
      by rintro rfl; exact derMatrices_algA11Char3_zero h3⟩

end ExhaustiveCanonical

/-! ### 3. Trivial zero-multiplication algebras and arbitrary-field synthesis -/

section ArbitraryFieldSynthesis

variable {F : Type*} [Field F]

@[simp, grind =] theorem zero_α₁ : (StructMatrix.zero F).α₁ = 0 := (rfl)
@[simp, grind =] theorem zero_α₂ : (StructMatrix.zero F).α₂ = 0 := (rfl)
@[simp, grind =] theorem zero_α₃ : (StructMatrix.zero F).α₃ = 0 := (rfl)
@[simp, grind =] theorem zero_α₄ : (StructMatrix.zero F).α₄ = 0 := (rfl)
@[simp, grind =] theorem zero_β₁ : (StructMatrix.zero F).β₁ = 0 := (rfl)
@[simp, grind =] theorem zero_β₂ : (StructMatrix.zero F).β₂ = 0 := (rfl)
@[simp, grind =] theorem zero_β₃ : (StructMatrix.zero F).β₃ = 0 := (rfl)
@[simp, grind =] theorem zero_β₄ : (StructMatrix.zero F).β₄ = 0 := (rfl)

/-- For the trivial two-dimensional algebra `StructMatrix.zero F`, every invertible $2 \times 2$
matrix is an automorphism. -/
theorem autMatrices_zero :
    autMatrices (StructMatrix.zero F) = {g : Matrix (Fin 2) (Fin 2) F | g.det ≠ 0} := by
  ext g
  change g ∈ autMatrices (StructMatrix.zero F) ↔ g.det ≠ 0
  rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff, det_mat2Mk]
  simp only [zero_α₁, zero_α₂, zero_α₃, zero_α₄,
    zero_β₁, zero_β₂, zero_β₃, zero_β₄, mul_zero, zero_mul, add_zero, and_true]

/-- For the trivial two-dimensional algebra `StructMatrix.zero F`, every $2 \times 2$ matrix is
a derivation. -/
theorem derMatrices_zero : derMatrices (StructMatrix.zero F) = Set.univ := by
  ext D
  rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff]
  simp only [zero_α₁, zero_α₂, zero_α₃, zero_α₄, zero_β₁, zero_β₂, zero_β₃, zero_β₄,
    mul_zero, zero_mul, add_zero, sub_zero, and_self, Set.mem_univ]

/-- Any two-dimensional algebra `A` with zero multiplication (`¬ IsNonZeroMul A`) is isomorphic to
`(StructMatrix.zero F).Alg`. -/
theorem exists_algEquiv_zero_of_not_isNonZeroMul {A : Type*} [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2)
    (hz : ¬ NonAssocAlgebra.IsNonZeroMul A) :
    Nonempty (A ≃ₙₐ[F] (StructMatrix.zero F).Alg) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  have hMz : ¬ NonAssocAlgebra.IsNonZeroMul M.Alg := fun h ↦
    hz ((NonAssocAlgebra.isNonZeroMul_congr e).mpr h)
  rw [StructMatrix.isNonZeroMul_alg_iff] at hMz
  push Not at hMz
  rcases hMz with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hMeq : M = StructMatrix.zero F := StructMatrix.ext h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨hMeq ▸ e⟩

/-- Every trivial two-dimensional algebra (`¬ IsNonZeroMul A`) has `autMatricesOfBasis b` equal
to all invertible $2 \times 2$ matrices and `derMatricesOfBasis b = Set.univ`. -/
theorem aut_derMatricesOfBasis_of_not_isNonZeroMul {A : Type*} [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (b : Module.Basis (Fin 2) F A)
    (hdim : Module.finrank F A = 2) (hz : ¬ NonAssocAlgebra.IsNonZeroMul A) :
    autMatricesOfBasis b = {g : Matrix (Fin 2) (Fin 2) F | g.det ≠ 0} ∧
      derMatricesOfBasis b = Set.univ := by
  obtain ⟨e⟩ := exists_algEquiv_zero_of_not_isNonZeroMul hdim hz
  let P := transitionMatrix b (StructMatrix.zero F).stdBasis e
  refine ⟨?_, ?_⟩
  · rw [autMatricesOfBasis_eq_conj_struct b e, autMatrices_zero]
    ext g
    simp only [Set.mem_ofPred_eq, Matrix.det_mul, mul_ne_zero_iff]
    have hp : P.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero P
    have hpinv : (P⁻¹).val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero P⁻¹
    exact ⟨fun h ↦ h.1.2, fun hg ↦ ⟨⟨hp, hg⟩, hpinv⟩⟩
  · rw [derMatricesOfBasis_eq_conj_struct b e, derMatrices_zero]
    ext D
    simp

/-- Complete arbitrary-field classification and up-to-similarity `Aut`/`Der` description for all
non-trivial two-dimensional algebras `A` over `F`, with respect to any basis `b`. -/
theorem arbitraryField_classification_and_autDer {A : Type*} [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (b : Module.Basis (Fin 2) F A)
    (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ((2 : F) ≠ 0 ∧ (3 : F) ≠ 0 ∧
      ∃ (c : ClassFormCharNe F) (e : A ≃ₙₐ[F] c.toStructMatrix.Alg),
        (∀ c' : ClassFormCharNe F, Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c') ∧
        autMatricesOfBasis b = {g | (transitionMatrix b c.toStructMatrix.stdBasis e).val * g *
          ((transitionMatrix b c.toStructMatrix.stdBasis e)⁻¹).val ∈ autMatrices c.toStructMatrix} ∧
        derMatricesOfBasis b = {D | (transitionMatrix b c.toStructMatrix.stdBasis e).val * D *
          ((transitionMatrix b c.toStructMatrix.stdBasis e)⁻¹).val ∈
            derMatrices c.toStructMatrix}) ∨
    ((2 : F) = 0 ∧
      ∃ (c : ClassFormCharTwo F) (e : A ≃ₙₐ[F] c.toStructMatrix.Alg),
        (∀ c' : ClassFormCharTwo F,
          Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c') ∧
        autMatricesOfBasis b = {g | (transitionMatrix b c.toStructMatrix.stdBasis e).val * g *
          ((transitionMatrix b c.toStructMatrix.stdBasis e)⁻¹).val ∈ autMatrices c.toStructMatrix} ∧
        derMatricesOfBasis b = {D | (transitionMatrix b c.toStructMatrix.stdBasis e).val * D *
          ((transitionMatrix b c.toStructMatrix.stdBasis e)⁻¹).val ∈
            derMatrices c.toStructMatrix}) ∨
    ((3 : F) = 0 ∧
      ∃ (c : ClassFormCharThree F) (e : A ≃ₙₐ[F] c.toStructMatrix.Alg),
        (∀ c' : ClassFormCharThree F,
          Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c') ∧
        autMatricesOfBasis b = {g | (transitionMatrix b c.toStructMatrix.stdBasis e).val * g *
          ((transitionMatrix b c.toStructMatrix.stdBasis e)⁻¹).val ∈ autMatrices c.toStructMatrix} ∧
        derMatricesOfBasis b = {D | (transitionMatrix b c.toStructMatrix.stdBasis e).val * D *
          ((transitionMatrix b c.toStructMatrix.stdBasis e)⁻¹).val ∈
            derMatrices c.toStructMatrix}) := by
  by_cases h2 : (2 : F) = 0
  · right; left
    obtain ⟨⟨c, ⟨e⟩⟩, huniq⟩ := exists_algEquiv_and_unique_classFormCharTwo h2 hdim hA
    refine ⟨h2, c, e, fun c' ↦ ⟨fun h ↦ huniq c c' ⟨e⟩ h, fun hsc ↦ ?_⟩,
      autMatricesOfBasis_eq_conj_struct b e, derMatricesOfBasis_eq_conj_struct b e⟩
    obtain ⟨e'⟩ := ClassFormCharTwo.algEquiv_of_sameClass h2 hsc
    exact ⟨e.trans e'⟩
  · by_cases h3 : (3 : F) = 0
    · right; right
      obtain ⟨c, ⟨e⟩, huniq⟩ := exists_algEquiv_and_unique_classFormCharThree h3 hdim hA
      exact ⟨h3, c, e, huniq, autMatricesOfBasis_eq_conj_struct b e,
        derMatricesOfBasis_eq_conj_struct b e⟩
    · left
      obtain ⟨c, ⟨e⟩, huniq⟩ := exists_algEquiv_and_unique_classFormCharNe h2 h3 hdim hA
      exact ⟨h2, h3, c, e, huniq, autMatricesOfBasis_eq_conj_struct b e,
        derMatricesOfBasis_eq_conj_struct b e⟩

/-- Complete classification and `Aut`/`Der` characterization of *all* two-dimensional algebras `A`
over an arbitrary field `F` (both trivial and non-trivial). -/
theorem allTwoDimAlgebras_classification {A : Type*} [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (b : Module.Basis (Fin 2) F A)
    (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.IsNonZeroMul A ∧
      (((2 : F) ≠ 0 ∧ (3 : F) ≠ 0 ∧ ∃ c : ClassFormCharNe F,
          Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg)) ∨
        ((2 : F) = 0 ∧ ∃ c : ClassFormCharTwo F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg)) ∨
        ((3 : F) = 0 ∧ ∃ c : ClassFormCharThree F, Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg)))) ∨
    (¬ NonAssocAlgebra.IsNonZeroMul A ∧
      Nonempty (A ≃ₙₐ[F] (StructMatrix.zero F).Alg) ∧
      autMatricesOfBasis b = {g : Matrix (Fin 2) (Fin 2) F | g.det ≠ 0} ∧
      derMatricesOfBasis b = Set.univ) := by
  by_cases hA : NonAssocAlgebra.IsNonZeroMul A
  · left; refine ⟨hA, ?_⟩
    rcases arbitraryField_classification_and_autDer b hdim hA with
      ⟨h2, h3, c, e, _⟩ | ⟨h2, c, e, _⟩ | ⟨h3, c, e, _⟩
    · exact Or.inl ⟨h2, h3, c, ⟨e⟩⟩
    · exact Or.inr (Or.inl ⟨h2, c, ⟨e⟩⟩)
    · exact Or.inr (Or.inr ⟨h3, c, ⟨e⟩⟩)
  · right
    exact ⟨hA, exists_algEquiv_zero_of_not_isNonZeroMul hdim hA,
      aut_derMatricesOfBasis_of_not_isNonZeroMul b hdim hA⟩

end ArbitraryFieldSynthesis

/-! ### 4. Intended-domain joint non-vacuity witnesses across all characteristics -/

section ConcreteWitnesses

/-- Joint non-vacuity witness in characteristic `0 ≠ 2, 3`: `ℚ × ℚ` satisfies `finrank = 2` and
`IsNonZeroMul`, is isomorphic to `A_3(1/2, 2, 1/2)` (Theorem 2.5), has exactly `{1, swap}` as its
automorphism matrices in the standard basis, and has zero derivation Lie algebra. -/
theorem witness_ratProd :
    Module.finrank ℚ (ℚ × ℚ) = 2 ∧
      NonAssocAlgebra.IsNonZeroMul (ℚ × ℚ) ∧
      Nonempty ((ℚ × ℚ) ≃ₙₐ[ℚ] (ClassFormCharNe.a3 (2⁻¹ : ℚ) 2 (2⁻¹)).toStructMatrix.Alg) ∧
      autMatrices (algA3 (2⁻¹ : ℚ) 2 (2⁻¹)) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)} ∧
      TauCeti.derivationLieAlgebra ℚ (algA3 (2⁻¹ : ℚ) 2 (2⁻¹)).Alg = ⊥ := by
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hmul : NonAssocAlgebra.IsNonZeroMul (ℚ × ℚ) := ⟨(1, 1), (1, 1), by norm_num⟩
  let e : (ℚ × ℚ) ≃ₙₐ[ℚ] (algA3 (2⁻¹ : ℚ) 2 (2⁻¹)).Alg :=
    { toFun := fun p ↦ ⟨p.1 + p.2, (p.1 - p.2) * 2⁻¹⟩
      invFun := fun u ↦ (u.fst * 2⁻¹ + u.snd, u.fst * 2⁻¹ - u.snd)
      left_inv := fun p ↦ by ext <;> dsimp <;> ring
      right_inv := fun u ↦ by ext <;> dsimp <;> ring
      map_mul' := fun p q ↦ by
        ext <;> simp only [Prod.fst_mul, Prod.snd_mul, StructMatrix.mul_fst,
          StructMatrix.mul_snd, algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂,
          algA3_β₃, algA3_β₄] <;> ring
      map_add' := fun p q ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, StructMatrix.add_fst,
          StructMatrix.add_snd] <;> ring
      map_smul' := fun r p ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, StructMatrix.smul_fst,
          StructMatrix.smul_snd] <;> ring }
  refine ⟨hdim, hmul, ⟨e⟩, autMatrices_algA3_of_ne_zero (by norm_num),
    derivationLieAlgebra_algA3_eq_bot_of_ne_zero (by norm_num) (by norm_num)⟩

private theorem finrank_alg (F : Type*) [Field F] (M : StructMatrix F) :
    Module.finrank F M.Alg = 2 := by
  rw [Module.finrank_eq_card_basis M.stdBasis, Fintype.card_fin]

local instance instFactPrimeTwoWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreeWitness : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Joint non-vacuity witness in characteristic `2` over `ZMod 2`: `A_{8,2}(1)` satisfies all
Theorem 2.6 and Theorem 3.2 hypotheses (`finrank = 2`, `IsNonZeroMul`, `(2 : ZMod 2) = 0`) and
has trivial derivation Lie algebra and automorphism set `{1, mat2Mk 0 1 1 1, mat2Mk 1 0 0 1}`. -/
theorem witness_algA8Char2_zmod2 :
    (2 : ZMod 2) = 0 ∧
      Module.finrank (ZMod 2) (ClassFormCharTwo.a8 (1 : ZMod 2)).toStructMatrix.Alg = 2 ∧
      NonAssocAlgebra.IsNonZeroMul (ClassFormCharTwo.a8 (1 : ZMod 2)).toStructMatrix.Alg ∧
      TauCeti.derivationLieAlgebra (ZMod 2) (algA8Char2 (1 : ZMod 2)).Alg = ⊥ ∧
      mat2Mk (0 : ZMod 2) 1 1 1 ∈ autMatrices (algA8Char2 (1 : ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨h2, finrank_alg _ _, ClassFormCharTwo.isNonZeroMul _,
    derivationLieAlgebra_algA8Char2_eq_bot_of_ne_zero h2 one_ne_zero, ?_⟩
  rw [autMatrices_algA8Char2_of_ne_zero h2 one_ne_zero]
  left; right
  refine ⟨1, by decide, ?_, ?_⟩
  · have h1 : ((1 : ZMod 2) ^ 2 + 1 + 1) = 1 := by decide
    rw [h1, inv_one]
  · rw [mat2Mk_inj]
    decide

/-- Joint non-vacuity witness in characteristic `3` over `ZMod 3`: `A_{9,3}(2)` satisfies all
Theorem 2.7 and Theorem 3.3 hypotheses (`finrank = 2`, `IsNonZeroMul`, `(3 : ZMod 3) = 0`), with
explicit `Aut` and `Der` sets. -/
theorem witness_algA9Char3_zmod3 :
    (3 : ZMod 3) = 0 ∧
      Module.finrank (ZMod 3) (ClassFormCharThree.a9 (2 : ZMod 3)).toStructMatrix.Alg = 2 ∧
      NonAssocAlgebra.IsNonZeroMul (ClassFormCharThree.a9 (2 : ZMod 3)).toStructMatrix.Alg ∧
      autMatrices (algA9Char3 (2 : ZMod 3)) = {1, mat2Mk 1 0 1 2} ∧
      derMatrices (algA9Char3 (2 : ZMod 3)) =
        {D | ∃ b : ZMod 3, D = mat2Mk (2 * b * 2) b (2 * b * 2) (b * 2)} := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  exact ⟨h3, finrank_alg _ _, ClassFormCharThree.isNonZeroMul _,
    autMatrices_algA9Char3_two h3, derMatrices_algA9Char3 h3 2⟩

end ConcreteWitnesses

end Papers.arxiv_2409_08814

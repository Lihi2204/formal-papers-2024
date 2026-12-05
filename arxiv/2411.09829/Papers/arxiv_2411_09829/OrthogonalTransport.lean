module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2411_09829.GeneralOrthogonality
public import TauCeti.FieldTheory.Finite.Four

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Classical Orthogonal Transport, Self-Duality, and Coordinate Examples

This module continues the study of the general twisted scalar products `Matrix.genCircDot` and
`Matrix.genStarDot` (defined in `Papers.«arxiv-2411.09829».GeneralOrthogonality`) inside
`namespace Papers.«arxiv-2411.09829»`, establishing the four transport formulas relating twisted
orthogonals (`^{⊥*} C`, `C^{*⊥}`, `^{⊥∘} C`, `C^{∘⊥}`) to classical dot-product orthogonality,
additive-subgroup lifts, Galois-connection double-orthogonal inclusions, self-duality
characterizations (with a counterexample over `𝔽₄` to an un-inverted implication in the source
preprint), and the explicit ternary coordinate example over `𝔽₄`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* Transport to classical orthogonality, subgroup lifts, and double orthogonals (`namespace Matrix`):
  `Matrix.genRightStarOrth_eq_image_rightDotOrth`,
  `Matrix.symm_image_genLeftStarOrth_eq_leftDotOrth`,
  `Matrix.genLeftStarOrth_eq_image_leftDotOrth`,
  `Matrix.genLeftCircOrth_eq_symm_image_leftDotOrth`,
  `Matrix.genRightCircOrth_eq_symm_image_rightDotOrth`,
  `Matrix.rowVecAddEquiv_image_genRightStarOrth`,
  `Matrix.rowMatLiftAddEquiv_symm_image_genLeftStarOrth`,
  `Matrix.rowVecAddEquiv_image_genLeftCircOrth`, `Matrix.rowVecAddEquiv_image_genRightCircOrth`,
  `Matrix.genLeftStarOrthAddSubgroup`, `Matrix.genRightStarOrthAddSubgroup`,
  `Matrix.genLeftCircOrthAddSubgroup`, `Matrix.genRightCircOrthAddSubgroup`,
  `Matrix.subset_genLeftStarOrth_iff_subset_genRightStarOrth`,
  `Matrix.subset_genLeftCircOrth_iff_subset_genRightCircOrth`,
  `Matrix.subset_genLeftStarOrth_genRightStarOrth`,
  `Matrix.subset_genRightStarOrth_genLeftStarOrth`,
  `Matrix.subset_genLeftCircOrth_genRightCircOrth`,
  `Matrix.subset_genRightCircOrth_genLeftCircOrth`.
* Self-duality characterizations, `𝔽₄` counterexample, and length-`3` example (`namespace Matrix`):
  `Matrix.selfDual_genRightStarOrth_iff`, `Matrix.selfDual_genRightCircOrth_iff`,
  `Matrix.selfDual_genLeftStarOrth_iff`, `Matrix.selfDual_genLeftCircOrth_iff`,
  `Matrix.selfDual_genRightStarOrth_matrix_iff`, `Matrix.selfDual_genLeftStarOrth_matrix_iff`,
  `Matrix.scaleZeroColAddEquiv`, `Matrix.corollary_2_11_leftStar_counterexample`,
  `Matrix.example212PhiRow`, `Matrix.example212PhiCol`, `Matrix.example212Code`,
  `Matrix.genCircDot_example212`, `Matrix.genStarDot_example212`,
  `Matrix.genRightCircOrth_example212`, `Matrix.genRightStarOrth_example212`,
  `Matrix.genRightStarOrth_ne_genRightCircOrth_example212`, `Matrix.example_2_12_galoisField_four`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 2,
lines 500–552 and line 626):
* Proposition 2.10 (`\label{pro:L-LCD}`, `lines 500–526`, items 1–4):
  `Matrix.genRightStarOrth_eq_image_rightDotOrth`,
  `Matrix.symm_image_genLeftStarOrth_eq_leftDotOrth`,
  `Matrix.genLeftStarOrth_eq_image_leftDotOrth`,
  `Matrix.genLeftCircOrth_eq_symm_image_leftDotOrth`,
  `Matrix.genRightCircOrth_eq_symm_image_rightDotOrth`,
  `Matrix.rowVecAddEquiv_image_genRightStarOrth`,
  `Matrix.rowMatLiftAddEquiv_symm_image_genLeftStarOrth`,
  `Matrix.rowVecAddEquiv_image_genLeftCircOrth`, `Matrix.rowVecAddEquiv_image_genRightCircOrth`.
* Corollary 2.11 (`lines 530–536`): `Matrix.selfDual_genRightStarOrth_iff`,
  `Matrix.selfDual_genRightStarOrth_matrix_iff`, `Matrix.selfDual_genLeftStarOrth_iff`,
  `Matrix.selfDual_genLeftCircOrth_iff`, `Matrix.corollary_2_11_leftStar_counterexample`.
* Examples 2.12 (`lines 538–546`): `Matrix.example212PhiRow`, `Matrix.example212PhiCol`,
  `Matrix.example212Code`, `Matrix.genCircDot_example212`, `Matrix.genStarDot_example212`,
  `Matrix.genRightCircOrth_example212`, `Matrix.genRightStarOrth_example212`,
  `Matrix.example_2_12_galoisField_four`.
* General validity remark after Proposition 2.13 (`line 626`):
  `Matrix.genLeftStarOrthAddSubgroup`, `Matrix.genRightStarOrthAddSubgroup`,
  `Matrix.genLeftCircOrthAddSubgroup`, `Matrix.genRightCircOrthAddSubgroup`,
  `Matrix.subset_genLeftStarOrth_genRightStarOrth`,
  `Matrix.subset_genRightStarOrth_genLeftStarOrth`,
  `Matrix.subset_genLeftCircOrth_genRightCircOrth`,
  `Matrix.subset_genRightCircOrth_genLeftCircOrth`.

-/

public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Transport to classical orthogonality, subgroup lifts, and double orthogonals -/

section TransportAndGalois

private lemma rowMatLiftAddEquiv_image_rowVecAddEquiv {R ι : Type*} [Add R]
    (φ : (ι → R) ≃+ (ι → R)) (S : Set (ι → R)) :
    rowMatLiftAddEquiv φ '' (rowVecAddEquiv '' S) = rowVecAddEquiv '' (φ '' S) := by
  ext M; simp [Set.mem_image]

private lemma colMatLiftAddEquiv_image_colVecAddEquiv {R ι : Type*} [Add R]
    (φ : (ι → R) ≃+ (ι → R)) (S : Set (ι → R)) :
    colMatLiftAddEquiv φ '' (colVecAddEquiv '' S) = colVecAddEquiv '' (φ '' S) := by
  ext M; simp [Set.mem_image]

variable {R ι : Type*} [Ring R] [Fintype ι]
variable (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R)

/-- Transport formula expressing `Matrix.genRightStarOrth` as
`φCol '' rightDotOrth (φRow⁻¹ '' C)`. -/
theorem genRightStarOrth_eq_image_rightDotOrth (C : Set (ι → R)) :
    genRightStarOrth φRow φCol φScalar C = φCol '' rightDotOrth (φRow.symm '' C) := by
  ext x
  simp only [mem_genRightStarOrth, genStarDot_eq_zero_iff, Set.mem_image, mem_rightDotOrth,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun hx ↦ ⟨φCol.symm x, hx, φCol.apply_symm_apply x⟩,
    by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

/-- Transport formula expressing `φRow⁻¹ '' genLeftStarOrth φRow φCol φScalar C` as
`leftDotOrth (φCol⁻¹ '' C)`. -/
theorem symm_image_genLeftStarOrth_eq_leftDotOrth (C : Set (ι → R)) :
    φRow.symm '' genLeftStarOrth φRow φCol φScalar C = leftDotOrth (φCol.symm '' C) := by
  ext y
  simp only [Set.mem_image, mem_genLeftStarOrth, genStarDot_eq_zero_iff, mem_leftDotOrth,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
    fun hy ↦ ⟨φRow y, by simpa using hy, φRow.symm_apply_apply y⟩⟩

/-- Transport formula expressing `Matrix.genLeftStarOrth` as `φRow '' leftDotOrth (φCol⁻¹ '' C)`. -/
theorem genLeftStarOrth_eq_image_leftDotOrth (C : Set (ι → R)) :
    genLeftStarOrth φRow φCol φScalar C = φRow '' leftDotOrth (φCol.symm '' C) := by
  rw [← symm_image_genLeftStarOrth_eq_leftDotOrth φRow φCol φScalar C, Set.image_image]
  simp

/-- Transport formula expressing `Matrix.genLeftCircOrth` as `φRow⁻¹ '' leftDotOrth (φCol '' C)`. -/
theorem genLeftCircOrth_eq_symm_image_leftDotOrth (C : Set (ι → R)) :
    genLeftCircOrth φRow φCol φScalar C = φRow.symm '' leftDotOrth (φCol '' C) :=
  genLeftStarOrth_eq_image_leftDotOrth φRow.symm φCol.symm φScalar.symm C

/-- Transport formula expressing `Matrix.genRightCircOrth` as
`φCol⁻¹ '' rightDotOrth (φRow '' C)`. -/
theorem genRightCircOrth_eq_symm_image_rightDotOrth (C : Set (ι → R)) :
    genRightCircOrth φRow φCol φScalar C = φCol.symm '' rightDotOrth (φRow '' C) :=
  genRightStarOrth_eq_image_rightDotOrth φRow.symm φCol.symm φScalar.symm C

/-- Explicit `1 × ι` / `ι × 1` matrix-transpose form `(Φₙ₁(Φ₁ₙ⁻¹(S)^⊥))^t` for
`Matrix.genRightStarOrth`. -/
theorem rowVecAddEquiv_image_genRightStarOrth (C : Set (ι → R)) :
    rowVecAddEquiv '' genRightStarOrth φRow φCol φScalar C =
      colToRowSet
        (colMatLiftAddEquiv φCol ''
          rowRightOrth ((rowMatLiftAddEquiv φRow).symm '' (rowVecAddEquiv '' C))) := by
  rw [genRightStarOrth_eq_image_rightDotOrth, rowMatLiftAddEquiv_symm,
    rowMatLiftAddEquiv_image_rowVecAddEquiv, rowRightOrth_image_rowVecAddEquiv,
    colMatLiftAddEquiv_image_colVecAddEquiv, colToRowSet_image_colVecAddEquiv]

/-- Explicit `1 × ι` / `ι × 1` matrix-transpose form `Φ₁ₙ⁻¹(^{⊥*} S) = (Φₙ₁⁻¹(S^t))^⊥` for
`Matrix.genLeftStarOrth`. -/
theorem rowMatLiftAddEquiv_symm_image_genLeftStarOrth (C : Set (ι → R)) :
    (rowMatLiftAddEquiv φRow).symm '' (rowVecAddEquiv '' genLeftStarOrth φRow φCol φScalar C) =
      colLeftOrth
        ((colMatLiftAddEquiv φCol).symm '' rowToColSet (rowVecAddEquiv '' C)) := by
  rw [rowToColSet_image_rowVecAddEquiv, colMatLiftAddEquiv_symm,
    colMatLiftAddEquiv_image_colVecAddEquiv, colLeftOrth_image_colVecAddEquiv,
    rowMatLiftAddEquiv_symm, rowMatLiftAddEquiv_image_rowVecAddEquiv,
    symm_image_genLeftStarOrth_eq_leftDotOrth]

/-- Explicit `1 × ι` / `ι × 1` matrix-transpose form `^{⊥∘} S = Φ₁ₙ⁻¹((Φₙ₁(S^t))^⊥)` for
`Matrix.genLeftCircOrth`. -/
theorem rowVecAddEquiv_image_genLeftCircOrth (C : Set (ι → R)) :
    rowVecAddEquiv '' genLeftCircOrth φRow φCol φScalar C =
      (rowMatLiftAddEquiv φRow).symm ''
        colLeftOrth (colMatLiftAddEquiv φCol '' rowToColSet (rowVecAddEquiv '' C)) := by
  rw [rowToColSet_image_rowVecAddEquiv, colMatLiftAddEquiv_image_colVecAddEquiv,
    colLeftOrth_image_colVecAddEquiv, rowMatLiftAddEquiv_symm,
    rowMatLiftAddEquiv_image_rowVecAddEquiv, genLeftCircOrth_eq_symm_image_leftDotOrth]

/-- Explicit `1 × ι` / `ι × 1` matrix-transpose form `S^{∘⊥} = (Φₙ₁⁻¹(Φ₁ₙ(S)^⊥))^t` for
`Matrix.genRightCircOrth`. -/
theorem rowVecAddEquiv_image_genRightCircOrth (C : Set (ι → R)) :
    rowVecAddEquiv '' genRightCircOrth φRow φCol φScalar C =
      colToRowSet
        ((colMatLiftAddEquiv φCol).symm ''
          rowRightOrth (rowMatLiftAddEquiv φRow '' (rowVecAddEquiv '' C))) :=
  rowVecAddEquiv_image_genRightStarOrth φRow.symm φCol.symm φScalar.symm C

/-- Additive subgroup structure on `Matrix.genLeftStarOrth φRow φCol φScalar C`. -/
def genLeftStarOrthAddSubgroup (C : Set (ι → R)) : AddSubgroup (ι → R) where
  carrier := genLeftStarOrth φRow φCol φScalar C
  zero_mem' c _ := genStarDot_zero_left φRow φCol φScalar c
  add_mem' {x y} hx hy c hc := by rw [genStarDot_add_left, hx c hc, hy c hc, add_zero]
  neg_mem' {x} hx c hc := by rw [genStarDot_neg_left, hx c hc, neg_zero]

@[simp, grind =] theorem coe_genLeftStarOrthAddSubgroup (C : Set (ι → R)) :
    (genLeftStarOrthAddSubgroup φRow φCol φScalar C : Set (ι → R)) =
      genLeftStarOrth φRow φCol φScalar C := by rfl
@[simp, grind =] theorem mem_genLeftStarOrthAddSubgroup {C : Set (ι → R)} {x : ι → R} :
    x ∈ genLeftStarOrthAddSubgroup φRow φCol φScalar C ↔
      ∀ c ∈ C, genStarDot φRow φCol φScalar x c = 0 := by rfl

/-- Additive subgroup structure on `Matrix.genRightStarOrth φRow φCol φScalar C`. -/
def genRightStarOrthAddSubgroup (C : Set (ι → R)) : AddSubgroup (ι → R) where
  carrier := genRightStarOrth φRow φCol φScalar C
  zero_mem' c _ := genStarDot_zero_right φRow φCol φScalar c
  add_mem' {x y} hx hy c hc := by rw [genStarDot_add_right, hx c hc, hy c hc, add_zero]
  neg_mem' {x} hx c hc := by rw [genStarDot_neg_right, hx c hc, neg_zero]

@[simp, grind =] theorem coe_genRightStarOrthAddSubgroup (C : Set (ι → R)) :
    (genRightStarOrthAddSubgroup φRow φCol φScalar C : Set (ι → R)) =
      genRightStarOrth φRow φCol φScalar C := by rfl
@[simp, grind =] theorem mem_genRightStarOrthAddSubgroup {C : Set (ι → R)} {x : ι → R} :
    x ∈ genRightStarOrthAddSubgroup φRow φCol φScalar C ↔
      ∀ c ∈ C, genStarDot φRow φCol φScalar c x = 0 := by rfl

/-- Additive subgroup structure on `Matrix.genLeftCircOrth φRow φCol φScalar C`. -/
def genLeftCircOrthAddSubgroup (C : Set (ι → R)) : AddSubgroup (ι → R) :=
  genLeftStarOrthAddSubgroup φRow.symm φCol.symm φScalar.symm C

@[simp, grind =] theorem coe_genLeftCircOrthAddSubgroup (C : Set (ι → R)) :
    (genLeftCircOrthAddSubgroup φRow φCol φScalar C : Set (ι → R)) =
      genLeftCircOrth φRow φCol φScalar C := by rfl
@[simp, grind =] theorem mem_genLeftCircOrthAddSubgroup {C : Set (ι → R)} {x : ι → R} :
    x ∈ genLeftCircOrthAddSubgroup φRow φCol φScalar C ↔
      ∀ c ∈ C, genCircDot φRow φCol φScalar x c = 0 := by rfl

/-- Additive subgroup structure on `Matrix.genRightCircOrth φRow φCol φScalar C`. -/
def genRightCircOrthAddSubgroup (C : Set (ι → R)) : AddSubgroup (ι → R) :=
  genRightStarOrthAddSubgroup φRow.symm φCol.symm φScalar.symm C

@[simp, grind =] theorem coe_genRightCircOrthAddSubgroup (C : Set (ι → R)) :
    (genRightCircOrthAddSubgroup φRow φCol φScalar C : Set (ι → R)) =
      genRightCircOrth φRow φCol φScalar C := by rfl
@[simp, grind =] theorem mem_genRightCircOrthAddSubgroup {C : Set (ι → R)} {x : ι → R} :
    x ∈ genRightCircOrthAddSubgroup φRow φCol φScalar C ↔
      ∀ c ∈ C, genCircDot φRow φCol φScalar c x = 0 := by rfl

/-- Galois connection between `Matrix.genLeftStarOrth` and `Matrix.genRightStarOrth`. -/
theorem subset_genLeftStarOrth_iff_subset_genRightStarOrth {C D : Set (ι → R)} :
    C ⊆ genLeftStarOrth φRow φCol φScalar D ↔ D ⊆ genRightStarOrth φRow φCol φScalar C :=
  ⟨fun h _ hd _ hc ↦ h hc _ hd, fun h _ hc _ hd ↦ h hd _ hc⟩
/-- Galois connection between `Matrix.genLeftCircOrth` and `Matrix.genRightCircOrth`. -/
theorem subset_genLeftCircOrth_iff_subset_genRightCircOrth {C D : Set (ι → R)} :
    C ⊆ genLeftCircOrth φRow φCol φScalar D ↔ D ⊆ genRightCircOrth φRow φCol φScalar C :=
  ⟨fun h _ hd _ hc ↦ h hc _ hd, fun h _ hc _ hd ↦ h hd _ hc⟩
/-- Double-orthogonal inclusion `C ⊆ ^{⊥*}(C^{*⊥})` for arbitrary twisted `*`-pairings. -/
theorem subset_genLeftStarOrth_genRightStarOrth (C : Set (ι → R)) :
    C ⊆ genLeftStarOrth φRow φCol φScalar (genRightStarOrth φRow φCol φScalar C) :=
  fun _ hc _ hx ↦ hx _ hc
/-- Double-orthogonal inclusion `C ⊆ (^{⊥*} C)^{*⊥}` for arbitrary twisted `*`-pairings. -/
theorem subset_genRightStarOrth_genLeftStarOrth (C : Set (ι → R)) :
    C ⊆ genRightStarOrth φRow φCol φScalar (genLeftStarOrth φRow φCol φScalar C) :=
  fun _ hc _ hx ↦ hx _ hc
/-- Double-orthogonal inclusion `C ⊆ ^{⊥∘}(C^{∘⊥})` for arbitrary twisted `∘`-pairings. -/
theorem subset_genLeftCircOrth_genRightCircOrth (C : Set (ι → R)) :
    C ⊆ genLeftCircOrth φRow φCol φScalar (genRightCircOrth φRow φCol φScalar C) :=
  fun _ hc _ hx ↦ hx _ hc
/-- Double-orthogonal inclusion `C ⊆ (^{⊥∘} C)^{∘⊥}` for arbitrary twisted `∘`-pairings. -/
theorem subset_genRightCircOrth_genLeftCircOrth (C : Set (ι → R)) :
    C ⊆ genRightCircOrth φRow φCol φScalar (genLeftCircOrth φRow φCol φScalar C) :=
  fun _ hc _ hx ↦ hx _ hc

/-! ### Self-duality characterizations -/

/-- Right `*`-self-duality `C = C^{*⊥}` holds if and only if `φCol⁻¹ '' C = (φRow⁻¹ '' C)^⊥`. -/
theorem selfDual_genRightStarOrth_iff (C : Set (ι → R)) :
    C = genRightStarOrth φRow φCol φScalar C ↔
      φCol.symm '' C = rightDotOrth (φRow.symm '' C) := by
  rw [genRightStarOrth_eq_image_rightDotOrth]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Set.image_image] using congrArg (φCol.symm '' ·) h
  · simpa [Set.image_image] using congrArg (φCol '' ·) h

/-- Right `∘`-self-duality `C = C^{∘⊥}` holds if and only if `φCol '' C = (φRow '' C)^⊥`. -/
theorem selfDual_genRightCircOrth_iff (C : Set (ι → R)) :
    C = genRightCircOrth φRow φCol φScalar C ↔
      φCol '' C = rightDotOrth (φRow '' C) :=
  selfDual_genRightStarOrth_iff φRow.symm φCol.symm φScalar.symm C

/-- Repaired left `*`-self-duality characterization: `C = ^{⊥*} C` holds if and only if
`φRow⁻¹ '' C = (φCol⁻¹ '' C)^⊥`. -/
theorem selfDual_genLeftStarOrth_iff (C : Set (ι → R)) :
    C = genLeftStarOrth φRow φCol φScalar C ↔
      φRow.symm '' C = leftDotOrth (φCol.symm '' C) := by
  rw [genLeftStarOrth_eq_image_leftDotOrth]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Set.image_image] using congrArg (φRow.symm '' ·) h
  · simpa [Set.image_image] using congrArg (φRow '' ·) h

/-- Left `∘`-self-duality characterization: `C = ^{⊥∘} C` holds if and only if
`φRow '' C = (φCol '' C)^⊥`. -/
theorem selfDual_genLeftCircOrth_iff (C : Set (ι → R)) :
    C = genLeftCircOrth φRow φCol φScalar C ↔
      φRow '' C = leftDotOrth (φCol '' C) :=
  selfDual_genLeftStarOrth_iff φRow.symm φCol.symm φScalar.symm C

/-- Matrix-transpose form of right `*`-self-duality:
`C = C^{*⊥} ↔ Φₙ₁⁻¹(S^t) = Φ₁ₙ⁻¹(S)^⊥` where `S = rowVecAddEquiv '' C`. -/
theorem selfDual_genRightStarOrth_matrix_iff (C : Set (ι → R)) :
    C = genRightStarOrth φRow φCol φScalar C ↔
      (colMatLiftAddEquiv φCol).symm '' rowToColSet (rowVecAddEquiv '' C) =
        rowRightOrth ((rowMatLiftAddEquiv φRow).symm '' (rowVecAddEquiv '' C)) := by
  rw [selfDual_genRightStarOrth_iff, rowToColSet_image_rowVecAddEquiv, colMatLiftAddEquiv_symm,
    colMatLiftAddEquiv_image_colVecAddEquiv, rowMatLiftAddEquiv_symm,
    rowMatLiftAddEquiv_image_rowVecAddEquiv, rowRightOrth_image_rowVecAddEquiv]
  exact (Set.image_injective.mpr colVecAddEquiv.injective).eq_iff.symm

/-- Matrix-transpose form of repaired left `*`-self-duality:
`C = ^{⊥*} C ↔ Φ₁ₙ⁻¹(S) = Φₙ₁⁻¹(S^t)^⊥` where `S = rowVecAddEquiv '' C`. -/
theorem selfDual_genLeftStarOrth_matrix_iff (C : Set (ι → R)) :
    C = genLeftStarOrth φRow φCol φScalar C ↔
      (rowMatLiftAddEquiv φRow).symm '' (rowVecAddEquiv '' C) =
        colLeftOrth ((colMatLiftAddEquiv φCol).symm '' rowToColSet (rowVecAddEquiv '' C)) := by
  rw [selfDual_genLeftStarOrth_iff, rowToColSet_image_rowVecAddEquiv, rowMatLiftAddEquiv_symm,
    rowMatLiftAddEquiv_image_rowVecAddEquiv, colMatLiftAddEquiv_symm,
    colMatLiftAddEquiv_image_colVecAddEquiv, colLeftOrth_image_colVecAddEquiv]
  exact (Set.image_injective.mpr rowVecAddEquiv.injective).eq_iff.symm

end TransportAndGalois

/-! ### `𝔽₄` counterexample and length-`3` example -/

section CounterexampleF4

/-- Additive automorphism on `Fin 2 → F` scaling coordinate `0` by a root `ω` of `X² + X + 1`
(whose inverse scales coordinate `0` by `ω²`). -/
def scaleZeroColAddEquiv {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (Fin 2 → F) ≃+ (Fin 2 → F) where
  toFun b := ![ω * b 0, b 1]
  invFun b := ![ω ^ 2 * b 0, b 1]
  left_inv b := by
    have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    ext i; fin_cases i
    · simp only [Fin.zero_eta, cons_val_zero]; linear_combination b 0 * h3
    · rfl
  right_inv b := by
    have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    ext i; fin_cases i
    · simp only [Fin.zero_eta, cons_val_zero]; linear_combination b 0 * h3
    · rfl
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]

@[simp, grind =] theorem scaleZeroColAddEquiv_apply {F : Type*} [CommRing F] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (b : Fin 2 → F) :
    scaleZeroColAddEquiv hω b = ![ω * b 0, b 1] := by rfl
@[simp, grind =] theorem scaleZeroColAddEquiv_symm_apply {F : Type*} [CommRing F] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (b : Fin 2 → F) :
    (scaleZeroColAddEquiv hω).symm b = ![ω ^ 2 * b 0, b 1] := by rfl

/-- Counterexample over `𝔽₄` (`GaloisField 2 2`) showing that left `*`-self-duality
`C = genLeftStarOrth φRow φCol φScalar C` does not imply the un-inverted relation
`φRow '' C = leftDotOrth (φCol '' C)`. -/
theorem corollary_2_11_leftStar_counterexample :
    ∃ (ω : GaloisField 2 2) (hω : ω ^ 2 + ω + 1 = 0),
      let φRow : (Fin 2 → GaloisField 2 2) ≃+ (Fin 2 → GaloisField 2 2) := AddEquiv.refl _
      let φCol : (Fin 2 → GaloisField 2 2) ≃+ (Fin 2 → GaloisField 2 2) :=
        scaleZeroColAddEquiv hω
      let φScalar : GaloisField 2 2 ≃+ GaloisField 2 2 := AddEquiv.refl _
      let C : Set (Fin 2 → GaloisField 2 2) :=
        (Submodule.span (GaloisField 2 2) {![1, ω]} : Set (Fin 2 → GaloisField 2 2))
      (∀ b, φCol b = ![ω * b 0, b 1]) ∧
        C = genLeftStarOrth φRow φCol φScalar C ∧
        φRow '' C ≠ leftDotOrth (φCol '' C) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  refine ⟨ω, hω, fun _ ↦ rfl, ?_, ?_⟩
  · ext x
    simp only [SetLike.mem_coe, Submodule.mem_span_singleton, mem_genLeftStarOrth,
      genStarDot_eq_zero_iff, AddEquiv.refl_symm, AddEquiv.refl_apply]
    constructor
    · rintro ⟨t, rfl⟩ c ⟨s, rfl⟩
      simp only [scaleZeroColAddEquiv_symm_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Fin.isValue, cons_val_zero, cons_val_one]
      linear_combination t * s * ω ^ 2 * h2
    · intro hx
      have hdot := hx ![1, ω] ⟨1, one_smul _ _⟩
      simp only [scaleZeroColAddEquiv_symm_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
        cons_val_zero, cons_val_one, mul_one] at hdot
      refine ⟨x 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val_zero]
        linear_combination ω ^ 2 * hdot - (x 0 * ω + x 1) * h3 - x 1 * h2
  · intro heq
    have hmem : ![1, ω] ∈ (AddEquiv.refl (Fin 2 → GaloisField 2 2)) ''
        (Submodule.span (GaloisField 2 2) {![1, ω]} : Set (Fin 2 → GaloisField 2 2)) :=
      ⟨![1, ω], Submodule.subset_span (Set.mem_singleton _), rfl⟩
    rw [heq, mem_leftDotOrth] at hmem
    have hcol : scaleZeroColAddEquiv hω ![1, ω] ∈
        scaleZeroColAddEquiv hω ''
          (Submodule.span (GaloisField 2 2) {![1, ω]} : Set (Fin 2 → GaloisField 2 2)) :=
      ⟨![1, ω], Submodule.subset_span (Set.mem_singleton _), rfl⟩
    have hzero := hmem _ hcol
    simp only [scaleZeroColAddEquiv_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      cons_val_zero, cons_val_one, mul_one, one_mul] at hzero
    exact one_ne_zero (α := GaloisField 2 2) (by linear_combination hω - hzero)

end CounterexampleF4

section Example212
section GeneralRing
/-- Column additive automorphism `b ↦ ![b 1, b 0, b 2]` on `Fin 3 → R` swapping the first two
coordinates. -/
def example212PhiCol {R : Type*} [Add R] : (Fin 3 → R) ≃+ (Fin 3 → R) where
  toFun b := ![b 1, b 0, b 2]
  invFun b := ![b 1, b 0, b 2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv b := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem example212PhiCol_apply {R : Type*} [Add R] (b : Fin 3 → R) :
    example212PhiCol b = ![b 1, b 0, b 2] := by rfl
@[simp, grind =] theorem example212PhiCol_symm_apply {R : Type*} [Add R] (b : Fin 3 → R) :
    (example212PhiCol (R := R)).symm b = ![b 1, b 0, b 2] := by rfl
end GeneralRing

section CommRing
variable {F : Type*} [CommRing F]

/-- Row additive automorphism `a ↦ ![ω * a 2, a 0, a 1]` on `Fin 3 → F` for a root `ω` of
`X² + X + 1`, with inverse `y ↦ ![y 1, y 2, ω² * y 0]`. -/
def example212PhiRow (ω : F) (hω : ω ^ 2 + ω + 1 = 0) : (Fin 3 → F) ≃+ (Fin 3 → F) where
  toFun a := ![ω * a 2, a 0, a 1]
  invFun y := ![y 1, y 2, ω ^ 2 * y 0]
  left_inv a := by
    have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    ext i; fin_cases i
    · rfl
    · rfl
    · simp only [Fin.reduceFinMk, cons_val]; linear_combination a 2 * h3
  right_inv y := by
    have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    ext i; fin_cases i
    · simp only [Fin.zero_eta, cons_val_zero, cons_val]; linear_combination y 0 * h3
    · rfl
    · rfl
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]

@[simp, grind =] theorem example212PhiRow_apply (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (a : Fin 3 → F) :
    example212PhiRow ω hω a = ![ω * a 2, a 0, a 1] := by rfl
@[simp, grind =] theorem example212PhiRow_symm_apply (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    (y : Fin 3 → F) :
    (example212PhiRow ω hω).symm y = ![y 1, y 2, ω ^ 2 * y 0] := by rfl

/-- The submodule `⟨![1, 0, 1], ![ω, 1, 0]⟩` in `Fin 3 → F`. -/
def example212Code (ω : F) : Submodule F (Fin 3 → F) := Submodule.span F {![1, 0, 1], ![ω, 1, 0]}
/-- Definitional unfolding of `Matrix.example212Code`. -/
theorem example212Code_def (ω : F) :
    example212Code ω = Submodule.span F {![1, 0, 1], ![ω, 1, 0]} := by rfl

/-- Explicit coordinate formula for `Matrix.genCircDot` with `example212PhiRow` and
`example212PhiCol`: `ω * a 2 * b 1 + a 0 * b 0 + a 1 * b 2`. -/
theorem genCircDot_example212 (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (a b : Fin 3 → F) :
    genCircDot (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl F) a b =
      ω * a 2 * b 1 + a 0 * b 0 + a 1 * b 2 := by
  simp only [genCircDot_def, AddEquiv.refl_symm, AddEquiv.refl_apply, example212PhiRow_apply,
    example212PhiCol_apply, dotProduct, Fin.sum_univ_three, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val]

/-- Explicit coordinate formula for `Matrix.genStarDot` with `example212PhiRow` and
`example212PhiCol`: `a 1 * b 1 + a 2 * b 0 + ω ^ 2 * a 0 * b 2`. -/
theorem genStarDot_example212 (ω : F) (hω : ω ^ 2 + ω + 1 = 0) (a b : Fin 3 → F) :
    genStarDot (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl F) a b =
      a 1 * b 1 + a 2 * b 0 + ω ^ 2 * a 0 * b 2 := by
  simp only [genStarDot_def, AddEquiv.refl_apply, example212PhiRow_symm_apply,
    example212PhiCol_symm_apply, dotProduct, Fin.sum_univ_three, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val]

private lemma example212PhiRow_map_smul (ω : F) (hω : ω ^ 2 + ω + 1 = 0)
    (r : F) (a : Fin 3 → F) :
    example212PhiRow ω hω (r • a) = r • example212PhiRow ω hω a := by
  ext i; fin_cases i
  · simp [mul_left_comm]
  · rfl
  · rfl
end CommRing

section CharTwo
variable {F : Type*} [Field F] [CharP F 2]

/-- In characteristic `2` with `ω² + ω + 1 = 0`, the right `∘`-orthogonal of
`⟨![1, 0, 1], ![ω, 1, 0]⟩` equals `{v | ∃ x : F, v = ![x, ω² * x, ω * x]}`. -/
theorem genRightCircOrth_example212 (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    genRightCircOrth (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl F)
        (example212Code ω : Set (Fin 3 → F)) =
      {v | ∃ x : F, v = ![x, ω ^ 2 * x, ω * x]} := by
  have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext v
  simp only [mem_genRightCircOrth]
  constructor
  · intro hv
    have hg1 := hv ![1, 0, 1] (Submodule.subset_span (by simp))
    have hg2 := hv ![ω, 1, 0] (Submodule.subset_span (by simp))
    rw [genCircDot_example212] at hg1 hg2
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val, mul_one, one_mul, mul_zero,
      zero_mul, add_zero, zero_add] at hg1 hg2
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i
    · rfl
    · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
      linear_combination ω ^ 2 * hg1 - v 1 * h3 - ω ^ 2 * v 0 * h2
    · simp only [Fin.reduceFinMk, cons_val]
      linear_combination hg2 - ω * v 0 * h2
  · rintro ⟨x, rfl⟩ c hc
    refine Submodule.span_induction ?_ (by simp)
      (fun y z _ _ hy hz ↦ by rw [genCircDot_add_left, hy, hz, add_zero])
      (fun r y _ hy ↦ by rw [genCircDot_smul_left (example212PhiRow_map_smul ω hω), hy, mul_zero])
      hc
    rintro g (rfl | rfl)
    · rw [genCircDot_example212]
      simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val]
      linear_combination x * h3 + x * h2
    · rw [genCircDot_example212]
      simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val]
      linear_combination ω * x * h2

/-- In characteristic `2` with `ω² + ω + 1 = 0`, the right `*`-orthogonal of
`⟨![1, 0, 1], ![ω, 1, 0]⟩` equals `{v | ∃ x : F, v = ![x, ω * x, ω * x]}`. -/
theorem genRightStarOrth_example212 (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    genRightStarOrth (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl F)
        (example212Code ω : Set (Fin 3 → F)) =
      {v | ∃ x : F, v = ![x, ω * x, ω * x]} := by
  have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  ext v
  simp only [mem_genRightStarOrth]
  constructor
  · intro hv
    have hg1 := hv ![1, 0, 1] (Submodule.subset_span (by simp))
    have hg2 := hv ![ω, 1, 0] (Submodule.subset_span (by simp))
    rw [genStarDot_example212] at hg1 hg2
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val, one_mul, zero_mul,
      zero_add] at hg1 hg2
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i
    · rfl
    · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
      linear_combination hg2 + ω * hg1 - ω * v 0 * h2 - ω ^ 3 * v 2 * h2
    · simp only [Fin.reduceFinMk, cons_val]
      linear_combination ω * hg1 - v 2 * h3 - ω * v 0 * h2
  · rintro ⟨x, rfl⟩ c hc
    refine Submodule.span_induction ?_ (by simp)
      (fun y z _ _ hy hz ↦ by rw [genStarDot_add_left, hy, hz, add_zero])
      (fun r y _ hy ↦ by rw [genStarDot_smul_left (example212PhiRow_map_smul ω hω), hy, mul_zero])
      hc
    rintro g (rfl | rfl)
    · rw [genStarDot_example212]
      simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val]
      linear_combination x * h3 + x * h2
    · rw [genStarDot_example212]
      simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val]
      linear_combination ω * x * h3 + ω * x * h2

/-- In characteristic `2` with `ω² + ω + 1 = 0`, the right `*`-orthogonal and right
`∘`-orthogonal of `Matrix.example212Code ω` are distinct subspaces. -/
theorem genRightStarOrth_ne_genRightCircOrth_example212 (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    genRightStarOrth (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl F)
        (example212Code ω : Set (Fin 3 → F)) ≠
      genRightCircOrth (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl F)
        (example212Code ω : Set (Fin 3 → F)) := by
  rw [genRightStarOrth_example212, genRightCircOrth_example212]
  intro heq
  have hmem : ![1, ω, ω] ∈ {v : Fin 3 → F | ∃ x : F, v = ![x, ω * x, ω * x]} := ⟨1, by simp⟩
  rw [heq] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hx0 : (1 : F) = x := congrFun hx 0
  have hx1 : ω = ω ^ 2 * x := congrFun hx 1
  rw [← hx0, mul_one] at hx1
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  exact one_ne_zero (α := F) (by linear_combination hω + hx1 - ω * h2)
end CharTwo

/-- Concrete instantiation on `𝔽₄` (`GaloisField 2 2`) of the length-`3` twisted scalar product
and its right `∘`- and `*`-orthogonals. -/
theorem example_2_12_galoisField_four :
    ∃ (ω : GaloisField 2 2) (hω : ω ^ 2 + ω + 1 = 0),
      (∀ a b : Fin 3 → GaloisField 2 2,
        genCircDot (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl _) a b =
          ω * a 2 * b 1 + a 0 * b 0 + a 1 * b 2) ∧
      genRightCircOrth (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl _)
          (example212Code ω : Set (Fin 3 → GaloisField 2 2)) =
        {v | ∃ x : GaloisField 2 2, v = ![x, ω ^ 2 * x, ω * x]} ∧
      genRightStarOrth (example212PhiRow ω hω) example212PhiCol (AddEquiv.refl _)
          (example212Code ω : Set (Fin 3 → GaloisField 2 2)) =
        {v | ∃ x : GaloisField 2 2, v = ![x, ω * x, ω * x]} := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  exact ⟨ω, hω, genCircDot_example212 ω hω, genRightCircOrth_example212 ω hω,
    genRightStarOrth_example212 ω hω⟩

end Example212
end Matrix

end Papers.arxiv_2411_09829

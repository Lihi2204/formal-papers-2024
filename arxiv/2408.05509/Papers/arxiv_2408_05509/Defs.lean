module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Nikseresht, Shohreh Namazi, Marziyeh
   Beygi Khormaei, "Linear Complementary Equi-Dual Codes", arXiv:2408.05509 (v1),
   https://arxiv.org/abs/2408.05509v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Linear Complementary Equi-Dual Codes: Core Definitions and Matrix Characterizations

This module introduces linear complementary pairs (LCPs) of codes, linear complementary equi-dual
(LCED) codes and matrices, condition `\Pi_k`, and the open conjectures from `arXiv:2408.05509v1`,
and establishes the matrix-theoretic characterizations, permutation-equivalence invariance, and
duality invariance of LCED codes and matrices on canonical `TauCeti.LinearCode` and
`Matrix.permMatrixHom` carriers.

## Main declarations

* `Papers.arxiv_2408_05509.IsLCP`: linear complementary pair of linear codes (`IsCompl C D`).
* `Papers.arxiv_2408_05509.IsLCED`: linear complementary equi-dual linear code.
* `Papers.arxiv_2408_05509.IsLCEDMatrix`: matrix `G` admitting a permutation matrix `P` with
  `G * P * Gᵀ` invertible.
* `Papers.arxiv_2408_05509.PiCondition`: condition `\Pi_k` on a field `F`.
* `Papers.arxiv_2408_05509.ConjectureLCEDFor`, `Papers.arxiv_2408_05509.ConjectureLCED`,
  `Papers.arxiv_2408_05509.ConjecturePi`, `Papers.arxiv_2408_05509.StrongConjecturePi`:
  the two open conjectures stated as explicit `Prop` predicates.
* `Papers.arxiv_2408_05509.isLCP_iff_finrank_and_bijective_mul_transpose`,
  `Papers.arxiv_2408_05509.isLCP_iff_finrank_and_isUnit_mul_transpose`: matrix characterization
  of LCPs of linear codes.
* `Papers.arxiv_2408_05509.isLCED_iff_exists_perm_isUnit_mul_transpose`: characterization of
  LCED codes via generator matrices.
* `Papers.arxiv_2408_05509.isLCEDMatrix_iff_linearIndependent_and_isLCED`: equivalence between
  the matrix and code notions of LCED.
* `Papers.arxiv_2408_05509.isLCEDMatrix_tfae`,
  `Papers.arxiv_2408_05509.rank_eq_of_isLCEDMatrix`: invariance under invertible left and
  permutation right multiplication, and full row rank.
* `Papers.arxiv_2408_05509.isLCED_of_isPermutationEquivalent`,
  `Papers.arxiv_2408_05509.isLCED_euclideanDual_iff`,
  `Papers.arxiv_2408_05509.isLCEDMatrix_fromCols_one_iff_neg_transpose`: permutation invariance
  and Euclidean duality invariance for codes and systematic matrices.
* `Papers.arxiv_2408_05509.hasEigenvalue_neg_one_iff_det_one_add_eq_zero`: eigenvalue `-1`
  bridge between `Module.End.HasEigenvalue`, `det (1 + M) = 0`, and `M.charpoly.IsRoot (-1)`.
* `Papers.arxiv_2408_05509.transpose_permMatrixHom`: permutation-matrix transpose/inverse helper.

## Source correspondence

* `main.tex` (`arXiv:2408.05509v1`):
  - `\label{main defn}`: `IsLCED`, `isLCED_def`
  - `\label{LCP mat}`: `isLCP_iff_finrank_and_bijective_mul_transpose`,
    `isLCP_iff_finrank_and_isUnit_mul_transpose`
  - `\label{GC}`: `isLCED_iff_exists_perm_isUnit_mul_transpose`
  - `\label{defn mat LCED}`: `IsLCEDMatrix`, `isLCEDMatrix_def`,
    `isLCEDMatrix_iff_linearIndependent_and_isLCED`
  - `\label{3e}`: `isLCEDMatrix_mul_left_iff`, `isLCEDMatrix_mul_perm_right_iff`,
    `isLCEDMatrix_tfae`, `rank_eq_of_isLCEDMatrix`
  - `\label{c2}`: `isLCED_of_isPermutationEquivalent`, `isLCED_iff_of_isPermutationEquivalent`
  - `\label{c2d}`: `isLCED_euclideanDual`, `isLCED_euclideanDual_iff`
  - `\label{gt}`: `isLCEDMatrix_fromCols_one_iff_neg_transpose`
  - `\label{guess}`: `ConjectureLCEDFor`, `ConjectureLCED`
  - Definition of condition `\Pi_k`: `PiCondition`
  - `\label{conj Pk}`: `ConjecturePi`, `StrongConjecturePi`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Matrix

namespace Papers.arxiv_2408_05509

/-! ### Core definitions: LCP, LCED codes, LCED matrices, condition `\Pi_k`, and conjectures -/

section CoreDefs

variable {F ι κ : Type*} [Field F]

/-- Two linear codes `C` and `D` over `F` form a *linear complementary pair* (*LCP*) when they
are lattice complements in the ambient word space `ι → F`, i.e., `C ⊓ D = ⊥` and `C ⊔ D = ⊤`. -/
def IsLCP (C D : LinearCode F ι) : Prop :=
  IsCompl C D

/-- Definitional unfolding of `IsLCP`. -/
theorem isLCP_def {C D : LinearCode F ι} :
    IsLCP C D ↔ IsCompl C D :=
  Iff.rfl

/-- Characterization of an LCP of linear codes via trivial intersection and full sum. -/
theorem isLCP_iff_inf_sup {C D : LinearCode F ι} :
    IsLCP C D ↔ C ⊓ D = ⊥ ∧ C ⊔ D = ⊤ := by
  rw [isLCP_def, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- The LCP relation is symmetric. -/
theorem isLCP_comm {C D : LinearCode F ι} :
    IsLCP C D ↔ IsLCP D C :=
  isCompl_comm

/-- For finite-length codes, `(C, D)` is an LCP if and only if `C ⊓ D = ⊥` and their dimensions
sum to the ambient code length. -/
theorem isLCP_iff_inf_eq_bot_and_finrank_add [Fintype ι] {C D : LinearCode F ι} :
    IsLCP C D ↔ C ⊓ D = ⊥ ∧ Module.finrank F C + Module.finrank F D = Fintype.card ι := by
  rw [isLCP_iff_inf_sup]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C D
  have htop : Module.finrank F (⊤ : Submodule F (ι → F)) = Fintype.card ι := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
  constructor
  · rintro ⟨hinf, hsup⟩
    rw [hinf, finrank_bot, add_zero, hsup, htop] at hsum
    exact ⟨hinf, hsum.symm⟩
  · rintro ⟨hinf, hdim⟩
    refine ⟨hinf, ?_⟩
    rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq
      (hsum.trans (hdim.trans (Module.finrank_fintype_fun_eq_card F).symm))

/-- Over a field, `(C, D)` is an LCP if and only if `(C.euclideanDual, D.euclideanDual)` is an
LCP. -/
theorem isLCP_euclideanDual_iff [Fintype ι] {C D : LinearCode F ι} :
    IsLCP C.euclideanDual D.euclideanDual ↔ IsLCP C D := by
  simp only [isLCP_iff_inf_sup, ← Submodule.euclideanDual_sup, ← Submodule.euclideanDual_inf]
  constructor
  · rintro ⟨hsup, hinf⟩
    refine ⟨?_, ?_⟩
    · have := congrArg Submodule.euclideanDual hinf
      simpa using this
    · have := congrArg Submodule.euclideanDual hsup
      simpa using this
  · rintro ⟨hinf, hsup⟩
    rw [hsup, hinf]
    simp

/-- A linear code `C` of finite length over a field `F` is *linear complementary equi-dual*
(*LCED*) if there exists a linear code `D` permutation equivalent to `C.euclideanDual` such that
`(C, D)` is an LCP of codes. -/
def IsLCED [Fintype ι] (C : LinearCode F ι) : Prop :=
  ∃ D : LinearCode F ι, IsPermutationEquivalent D C.euclideanDual ∧ IsLCP C D

/-- Definitional unfolding of `IsLCED`. -/
theorem isLCED_def [Fintype ι] {C : LinearCode F ι} :
    IsLCED C ↔ ∃ D : LinearCode F ι, IsPermutationEquivalent D C.euclideanDual ∧ IsLCP C D :=
  Iff.rfl

/-- Every LCD linear code is LCED. -/
theorem isLCED_of_isLCD [Fintype ι] {C : LinearCode F ι} (hC : C.IsLCD) :
    IsLCED C :=
  ⟨C.euclideanDual, IsPermutationEquivalent.refl _, hC.isCompl⟩

/-- The zero code is LCED. -/
@[simp]
theorem isLCED_bot [Fintype ι] : IsLCED (⊥ : LinearCode F ι) :=
  isLCED_of_isLCD Submodule.isLCD_bot

/-- The full ambient word space is LCED. -/
@[simp]
theorem isLCED_top [Fintype ι] : IsLCED (⊤ : LinearCode F ι) :=
  isLCED_of_isLCD Submodule.isLCD_top

/-- A matrix `G : Matrix κ ι F` over a field `F` is an *LCED matrix* if there exists a
permutation `σ : Equiv.Perm ι` whose permutation matrix `P = Matrix.permMatrixHom (R := F) σ`
makes `G * P * Gᵀ` invertible. -/
def IsLCEDMatrix [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (G : Matrix κ ι F) : Prop :=
  ∃ σ : Equiv.Perm ι, IsUnit (G * Matrix.permMatrixHom (R := F) σ * Gᵀ)

/-- Definitional unfolding of `IsLCEDMatrix`. -/
theorem isLCEDMatrix_def [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {G : Matrix κ ι F} :
    IsLCEDMatrix G ↔ ∃ σ : Equiv.Perm ι, IsUnit (G * Matrix.permMatrixHom (R := F) σ * Gᵀ) :=
  Iff.rfl

/-- A matrix `G` over a field is LCED if and only if `det (G * P * Gᵀ) ≠ 0` for some permutation
matrix `P`. -/
theorem isLCEDMatrix_iff_det_ne_zero [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {G : Matrix κ ι F} :
    IsLCEDMatrix G ↔ ∃ σ : Equiv.Perm ι, (G * Matrix.permMatrixHom (R := F) σ * Gᵀ).det ≠ 0 := by
  simp only [isLCEDMatrix_def, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end CoreDefs

section Conjectures

/-- A field `F` satisfies *condition `\Pi_k`* when for every `k × k` symmetric matrix `M` over `F`
such that `-1` is an eigenvalue of `P * M` for every `k × k` permutation matrix `P`, the sum of
all entries of `M` equals `-k`. -/
def PiCondition (F : Type*) [Field F] (k : ℕ) : Prop :=
  ∀ M : Matrix (Fin k) (Fin k) F, M.IsSymm →
    (∀ σ : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) σ * M).toLin' (-1)) →
    ∑ i : Fin k, ∑ j : Fin k, M i j = -(k : F)

/-- Definitional unfolding of `PiCondition`. -/
theorem piCondition_def (F : Type*) [Field F] (k : ℕ) :
    PiCondition F k ↔
      ∀ M : Matrix (Fin k) (Fin k) F, M.IsSymm →
        (∀ σ : Equiv.Perm (Fin k),
          Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) σ * M).toLin' (-1)) →
        ∑ i : Fin k, ∑ j : Fin k, M i j = -(k : F) :=
  Iff.rfl

/-- The all-ones codeword `(1, ..., 1)` in `ι → F`. -/
@[expose] def allOnes (F ι : Type*) [One F] : ι → F :=
  fun _ ↦ (1 : F)

/-- Evaluation of `allOnes` at any coordinate. -/
@[simp]
theorem allOnes_apply (F ι : Type*) [One F] (i : ι) : allOnes F ι i = 1 :=
  rfl

/-- The LCED characterization conjecture specialized to a fixed field `F`: every non-LCED linear
code `C` of positive length `n` over `F` contains the all-ones vector in `C ⊓ C.euclideanDual`. -/
def ConjectureLCEDFor (F : Type*) [Field F] : Prop :=
  ∀ (n : ℕ) [NeZero n] (C : LinearCode F (Fin n)),
    ¬ IsLCED C → allOnes F (Fin n) ∈ C ⊓ C.euclideanDual

/-- Definitional unfolding of `ConjectureLCEDFor`. -/
theorem conjectureLCEDFor_def (F : Type*) [Field F] :
    ConjectureLCEDFor F ↔
      ∀ (n : ℕ) [NeZero n] (C : LinearCode F (Fin n)),
        ¬ IsLCED C → allOnes F (Fin n) ∈ C ⊓ C.euclideanDual :=
  Iff.rfl

/-- The LCED characterization conjecture over all fields in a fixed universe. -/
def ConjectureLCED.{u} : Prop :=
  ∀ (F : Type u) [Field F], ConjectureLCEDFor F

/-- Definitional unfolding of `ConjectureLCED`. -/
theorem conjectureLCED_def.{u} :
    ConjectureLCED.{u} ↔ ∀ (F : Type u) [Field F], ConjectureLCEDFor F :=
  Iff.rfl

/-- The conjecture that every field in universe `u` satisfies condition `\Pi_k` for every positive
integer `k`. -/
def ConjecturePi.{u} : Prop :=
  ∀ (F : Type u) [Field F] (k : ℕ), 1 ≤ k → PiCondition F k

/-- Definitional unfolding of `ConjecturePi`. -/
theorem conjecturePi_def.{u} :
    ConjecturePi.{u} ↔ ∀ (F : Type u) [Field F] (k : ℕ), 1 ≤ k → PiCondition F k :=
  Iff.rfl

/-- The stronger non-symmetric form of the `\Pi_k` conjecture: for any `k × k` matrix `M` over
`F` (not necessarily symmetric) with `-1` an eigenvalue of `P * M` for every permutation matrix
`P`, the sum of all entries of `M` equals `-k`. -/
def StrongConjecturePi.{u} : Prop :=
  ∀ (F : Type u) [Field F] (k : ℕ), 1 ≤ k →
    ∀ M : Matrix (Fin k) (Fin k) F,
      (∀ σ : Equiv.Perm (Fin k),
        Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) σ * M).toLin' (-1)) →
      ∑ i : Fin k, ∑ j : Fin k, M i j = -(k : F)

/-- Definitional unfolding of `StrongConjecturePi`. -/
theorem strongConjecturePi_def.{u} :
    StrongConjecturePi.{u} ↔
      ∀ (F : Type u) [Field F] (k : ℕ), 1 ≤ k →
        ∀ M : Matrix (Fin k) (Fin k) F,
          (∀ σ : Equiv.Perm (Fin k),
            Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) σ * M).toLin' (-1)) →
          ∑ i : Fin k, ∑ j : Fin k, M i j = -(k : F) :=
  Iff.rfl

/-- The stronger non-symmetric `\Pi_k` conjecture implies `ConjecturePi`. -/
theorem conjecturePi_of_strongConjecturePi.{u} (h : StrongConjecturePi.{u}) :
    ConjecturePi.{u} :=
  fun F _ k hk M _ hM ↦ h F k hk M hM

end Conjectures

/-! ### Eigenvalue `-1` characterization for square matrices -/

section EigenvalueBridge

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- For a square matrix `M` over a field `F`, `-1` is an eigenvalue of `M.toLin'` if and only if
`det (1 + M) = 0`. -/
theorem hasEigenvalue_neg_one_iff_det_one_add_eq_zero (M : Matrix ι ι F) :
    Module.End.HasEigenvalue M.toLin' (-1) ↔ (1 + M).det = 0 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  have heig : ∀ v : ι → F, v ∈ Module.End.eigenspace M.toLin' (-1) ↔ (1 + M) *ᵥ v = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff]
    simp only [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec, neg_one_smul]
    constructor
    · intro h
      rw [h, add_neg_cancel]
    · intro h
      exact eq_neg_of_add_eq_zero_right h
  simp_rw [heig]
  constructor
  · rintro ⟨v, hv0, hvne⟩
    by_contra hdet
    have hu : IsUnit (1 + M) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
    exact hvne (hinj (hv0.trans (Matrix.mulVec_zero _).symm))
  · intro hdet
    have hnu : ¬ IsUnit (1 + M) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact not_not.mpr hdet
    have hninj : ¬ Function.Injective (1 + M).mulVecLin := by
      simpa only [Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff_isUnit] using hnu
    rw [injective_iff_map_eq_zero] at hninj
    push Not at hninj
    obtain ⟨v, hv0, hvne⟩ := hninj
    exact ⟨v, by simpa only [Matrix.mulVecLin_apply] using hv0, hvne⟩

/-- For a square matrix `M` over a field `F`, `-1` is an eigenvalue of `M.toLin'` if and only if
`-1` is a root of `M.charpoly`. -/
theorem hasEigenvalue_neg_one_iff_charpoly_isRoot (M : Matrix ι ι F) :
    Module.End.HasEigenvalue M.toLin' (-1) ↔ M.charpoly.IsRoot (-1) := by
  rw [hasEigenvalue_neg_one_iff_det_one_add_eq_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hmat : Matrix.scalar ι (-1 : F) - M = -(1 + M) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hmat, Matrix.det_neg]
  simp

/-- For an invertible matrix `E`, `-1` is an eigenvalue of `E⁻¹ * M` if and only if
`det (E + M) = 0`. -/
theorem hasEigenvalue_neg_one_inv_mul_iff_det_add_eq_zero {E : Matrix ι ι F} (hE : IsUnit E)
    (M : Matrix ι ι F) :
    Module.End.HasEigenvalue (E⁻¹ * M).toLin' (-1) ↔ (E + M).det = 0 := by
  rw [hasEigenvalue_neg_one_iff_det_one_add_eq_zero]
  have hdetE : E.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  have hmul : E * (1 + E⁻¹ * M) = E + M := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv E ((Matrix.isUnit_iff_isUnit_det E).mp hE), Matrix.one_mul]
  rw [← hmul, Matrix.det_mul, mul_eq_zero, or_iff_right hdetE]

/-- For an invertible matrix `E`, `-1` is an eigenvalue of `M * E⁻¹` if and only if
`det (E + M) = 0`. -/
theorem hasEigenvalue_neg_one_mul_inv_iff_det_add_eq_zero {E : Matrix ι ι F} (hE : IsUnit E)
    (M : Matrix ι ι F) :
    Module.End.HasEigenvalue (M * E⁻¹).toLin' (-1) ↔ (E + M).det = 0 := by
  rw [hasEigenvalue_neg_one_iff_det_one_add_eq_zero]
  have hdetE : E.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  have hmul : (1 + M * E⁻¹) * E = E + M := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul E ((Matrix.isUnit_iff_isUnit_det E).mp hE), Matrix.mul_one]
  rw [← hmul, Matrix.det_mul, mul_eq_zero, or_iff_left hdetE]

end EigenvalueBridge

/-! ### Permutation matrix helpers -/

section PermMatrixHelpers

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Entrywise formula for `Matrix.permMatrixHom σ`: `(P_σ)_{i, j} = δ_{σ(j), i}`. -/
theorem permMatrixHom_apply (σ : Equiv.Perm ι) (i j : ι) :
    Matrix.permMatrixHom (R := R) σ i j = if σ j = i then 1 else 0 := by
  change (σ⁻¹.toPEquiv.toMatrix : Matrix ι ι R) i j = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply,
    eq_comm]

/-- The transpose of `Matrix.permMatrixHom σ` is `Matrix.permMatrixHom σ⁻¹`. -/
theorem transpose_permMatrixHom (σ : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := R) σ)ᵀ = Matrix.permMatrixHom (R := R) σ⁻¹ := by
  simp only [Matrix.permMatrixHom_apply, Matrix.transpose_permMatrix, inv_inv]

/-- Every permutation matrix `Matrix.permMatrixHom σ` is a unit with inverse
`Matrix.permMatrixHom σ⁻¹`. -/
theorem isUnit_permMatrixHom (σ : Equiv.Perm ι) :
    IsUnit (Matrix.permMatrixHom (R := R) σ) :=
  ⟨⟨Matrix.permMatrixHom (R := R) σ, Matrix.permMatrixHom (R := R) σ⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one],
    by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩

/-- The nonsingular inverse of `Matrix.permMatrixHom σ` is `Matrix.permMatrixHom σ⁻¹`. -/
theorem nonsing_inv_permMatrixHom (σ : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := R) σ)⁻¹ = Matrix.permMatrixHom (R := R) σ⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, mul_inv_cancel, map_one]

/-- Right multiplication of a matrix by `Matrix.permMatrixHom σ` permutes its columns by `σ`. -/
theorem mul_permMatrixHom_eq_submatrix {κ : Type*} (G : Matrix κ ι R) (σ : Equiv.Perm ι) :
    G * Matrix.permMatrixHom (R := R) σ = G.submatrix id σ := by
  ext r j
  simp only [Matrix.mul_apply, permMatrixHom_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq]

/-- Left multiplication of a matrix by `Matrix.permMatrixHom σ` permutes its rows by `σ.symm`. -/
theorem permMatrixHom_mul_eq_submatrix {κ : Type*} (σ : Equiv.Perm ι) (G : Matrix ι κ R) :
    Matrix.permMatrixHom (R := R) σ * G = G.submatrix σ.symm id := by
  ext i c
  simp only [Matrix.mul_apply, permMatrixHom_apply, ite_mul, one_mul, zero_mul,
    Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro b _ hb
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    exact absurd (by rw [← h, Equiv.symm_apply_apply]) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Matrix.permMatrixHom σ` acts on column vectors by precomposition with `σ.symm`. -/
theorem permMatrixHom_mulVec (σ : Equiv.Perm ι) (v : ι → R) :
    Matrix.permMatrixHom (R := R) σ *ᵥ v = v ∘ σ.symm := by
  simpa [Matrix.permMatrixHom_apply, Equiv.Perm.inv_def] using
    Matrix.permMatrix_mulVec (R := R) (σ := σ⁻¹) (v := v)

/-- `Matrix.permMatrixHom σ` fixes the all-ones vector. -/
theorem permMatrixHom_mulVec_allOnes (σ : Equiv.Perm ι) :
    Matrix.permMatrixHom (R := R) σ *ᵥ allOnes R ι = allOnes R ι := by
  rw [permMatrixHom_mulVec]
  ext i
  simp [allOnes]

/-- Reindexing a permutation matrix along a coordinate equivalence `e : ι' ≃ ι` produces the
conjugated permutation matrix on `ι'`. -/
theorem submatrix_permMatrixHom {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (σ : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := R) σ).submatrix e e =
      Matrix.permMatrixHom (R := R) ((e.trans σ).trans e.symm) := by
  ext i j
  simp only [Matrix.submatrix_apply, permMatrixHom_apply, Equiv.trans_apply]
  by_cases h1 : σ (e j) = e i
  · simp [h1]
  · have h2 : e.symm (σ (e j)) ≠ i := fun h ↦ h1 (by simpa using congrArg e h)
    simp [h1, h2]

end PermMatrixHelpers

/-! ### Matrix characterizations of LCP and LCED codes -/

section MatrixChar

variable {F ι κ μ : Type*} [Field F] [Fintype ι]

private theorem bijective_mulVecLin_iff_bijective_vecMulLinear
    [Fintype κ] [Fintype μ] (M : Matrix κ μ F) :
    Function.Bijective M.mulVecLin ↔ Function.Bijective M.vecMulLinear := by
  have hcard : ∀ (A : Matrix κ μ F), Function.Bijective A.mulVecLin →
      Fintype.card μ = Fintype.card κ := by
    intro A hA
    have heq := (LinearEquiv.ofBijective A.mulVecLin hA).finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card] using heq
  have hcard' : ∀ (A : Matrix κ μ F), Function.Bijective A.vecMulLinear →
      Fintype.card κ = Fintype.card μ := by
    intro A hA
    have heq := (LinearEquiv.ofBijective A.vecMulLinear hA).finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card] using heq
  have htr : M.vecMulLinear = Mᵀ.mulVecLin := by
    ext v j
    exact congrFun (Matrix.mulVec_transpose M v).symm j
  constructor
  · intro h
    have hcm : Fintype.card μ = Fintype.card κ := hcard M h
    rw [htr]
    have hfin : Module.finrank F (κ → F) = Module.finrank F (μ → F) := by
      simp [Module.finrank_fintype_fun_eq_card, hcm]
    have hsurj : Function.Surjective Mᵀ.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      change Mᵀ.rank = Module.finrank F (μ → F)
      rw [Matrix.rank_transpose, Matrix.rank, LinearMap.range_eq_top.mpr h.2, finrank_top,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcm]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  · intro h
    have hcm : Fintype.card κ = Fintype.card μ := hcard' M h
    rw [htr] at h
    have hfin : Module.finrank F (μ → F) = Module.finrank F (κ → F) := by
      simp [Module.finrank_fintype_fun_eq_card, hcm]
    have hsurj : Function.Surjective M.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      change M.rank = Module.finrank F (κ → F)
      rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.range_eq_top.mpr h.2, finrank_top,
        Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcm]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

/-- **Matrix characterization of LCPs of codes (general row-type form)**: if `G` is a
full-row-rank generator matrix for `C` and `H` is a full-row-rank parity-check matrix for `D`,
then `(C, D)` is an LCP of codes if and only if `dim C + dim D = n` and `(G * Hᵀ).mulVecLin` is
bijective. -/
theorem isLCP_iff_finrank_and_bijective_mul_transpose
    [Fintype κ] [Fintype μ]
    {C D : LinearCode F ι} {G : Matrix κ ι F} {H : Matrix μ ι F}
    (hG : C.IsGeneratorMatrix G) (hliG : LinearIndependent F G.row)
    (hH : D.IsParityCheckMatrix H) (hliH : LinearIndependent F H.row) :
    IsLCP C D ↔
      Module.finrank F C + Module.finrank F D = Fintype.card ι ∧
        Function.Bijective (G * Hᵀ).mulVecLin := by
  have hcardG : Fintype.card κ = Module.finrank F C :=
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hliG
  have hcardH : Fintype.card μ = Fintype.card ι - Module.finrank F D :=
    LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent hH hliH
  have hdimD : Module.finrank F D ≤ Fintype.card ι := by
    calc Module.finrank F D ≤ Module.finrank F (ι → F) := Submodule.finrank_le D
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card F
  have hker : ∀ a : κ → F, (G * Hᵀ).vecMulLinear a = 0 ↔ a ᵥ* G ∈ D := by
    intro a
    rw [Matrix.vecMulLinear_apply, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
      ← Matrix.mem_checkedBy_iff, (LinearCode.isParityCheckMatrix_def D H).mp hH]
  have hinf : C ⊓ D = ⊥ ↔ Function.Injective (G * Hᵀ).vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    simp_rw [hker]
    have hCG : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
    constructor
    · intro hbot a ha
      have hmem : a ᵥ* G ∈ C ⊓ D := ⟨hCG ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, ha⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Matrix.vecMul_injective_iff.mpr hliG) (hmem.trans (Matrix.zero_vecMul G).symm)
    · intro hinj
      rw [eq_bot_iff]
      rintro x ⟨hxC, hxD⟩
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hCG.symm ▸ hxC)
      rw [hinj a hxD, Matrix.zero_vecMul]
      exact Submodule.zero_mem _
  rw [isLCP_iff_inf_eq_bot_and_finrank_add, bijective_mulVecLin_iff_bijective_vecMulLinear]
  constructor
  · rintro ⟨hbot, hdim⟩
    have hcm : Fintype.card κ = Fintype.card μ := by omega
    have hfin : Module.finrank F (κ → F) = Module.finrank F (μ → F) := by
      simp [Module.finrank_fintype_fun_eq_card, hcm]
    have hinj := hinf.mp hbot
    exact ⟨hdim, hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  · rintro ⟨hdim, hbij⟩
    exact ⟨hinf.mpr hbij.1, hdim⟩

/-- **Matrix characterization of LCPs of codes (square-product form)**: when `G` and `H` share
row index type `κ`, `(C, D)` is an LCP of codes if and only if `dim C + dim D = n` and
`G * Hᵀ` is invertible. -/
theorem isLCP_iff_finrank_and_isUnit_mul_transpose
    [Fintype κ] [DecidableEq κ]
    {C D : LinearCode F ι} {G H : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hliG : LinearIndependent F G.row)
    (hH : D.IsParityCheckMatrix H) (hliH : LinearIndependent F H.row) :
    IsLCP C D ↔
      Module.finrank F C + Module.finrank F D = Fintype.card ι ∧ IsUnit (G * Hᵀ) := by
  rw [isLCP_iff_finrank_and_bijective_mul_transpose hG hliG hH hliH]
  refine and_congr_right fun _ ↦ ?_
  have hfin : Module.finrank F (κ → F) = Module.finrank F (κ → F) := rfl
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp h⟩⟩

/-- **Generator-matrix characterization of LCED codes**: if `G` is a full-row-rank generator matrix
for `C`, then `C` is LCED if and only if there exists a permutation matrix `P` such that
`G * P * Gᵀ` is invertible. -/
theorem isLCED_iff_exists_perm_isUnit_mul_transpose
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    IsLCED C ↔ IsLCEDMatrix G := by
  have hdual_check : LinearCode.IsParityCheckMatrix C.euclideanDual G :=
    (LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual).mp hG
  have hCG : G.checkedBy = C.euclideanDual :=
    (LinearCode.isParityCheckMatrix_def _ G).mp hdual_check
  constructor
  · rintro ⟨D, hperm, hLCP⟩
    obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp hperm
    let σ : Equiv.Perm ι := e.symm
    let H : Matrix κ ι F := G * Matrix.permMatrixHom (R := F) σ⁻¹
    have hH_sub : H = G.submatrix id σ.symm := mul_permMatrixHom_eq_submatrix G σ⁻¹
    have hH_check : D.IsParityCheckMatrix H := by
      rw [LinearCode.isParityCheckMatrix_def, hH_sub, Matrix.checkedBy_submatrix_equiv, hCG]
      have he' := (Submodule.map_symm_eq_iff (LinearEquiv.funCongrLeft F F e.symm)).mpr he
      simpa only [σ, LinearEquiv.funCongrLeft_symm, Equiv.symm_symm] using he'
    have hliH : LinearIndependent F H.row := by
      have hrow : H.row = LinearEquiv.funCongrLeft F F σ.symm ∘ G.row := by
        ext r j
        simp [H, hH_sub]
      rw [hrow]
      exact hli.map' (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap (LinearEquiv.ker _)
    have hres := (isLCP_iff_finrank_and_isUnit_mul_transpose hG hli hH_check hliH).mp hLCP
    refine ⟨σ, ?_⟩
    have hprod : G * Hᵀ = G * Matrix.permMatrixHom (R := F) σ * Gᵀ := by
      simp only [H, Matrix.transpose_mul, transpose_permMatrixHom, inv_inv, Matrix.mul_assoc]
    exact hprod ▸ hres.2
  · rintro ⟨σ, hunit⟩
    let H : Matrix κ ι F := G * Matrix.permMatrixHom (R := F) σ⁻¹
    have hH_sub : H = G.submatrix id σ.symm := mul_permMatrixHom_eq_submatrix G σ⁻¹
    let D : LinearCode F ι := H.checkedBy
    have hD_eq : D = C.euclideanDual.map
        (LinearEquiv.funCongrLeft F F σ.symm : (ι → F) →ₗ[F] (ι → F)) := by
      dsimp only [D]
      rw [hH_sub, Matrix.checkedBy_submatrix_equiv, hCG]
    have hperm : IsPermutationEquivalent D C.euclideanDual :=
      (isPermutationEquivalent_iff.mpr ⟨σ, hD_eq.symm⟩).symm
    have hliH : LinearIndependent F H.row := by
      have hrow : H.row = LinearEquiv.funCongrLeft F F σ.symm ∘ G.row := by
        ext r j
        simp [H, hH_sub]
      rw [hrow]
      exact hli.map' (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap (LinearEquiv.ker _)
    have hdim : Module.finrank F C + Module.finrank F D = Fintype.card ι := by
      rw [hperm.finrank_eq]
      exact Submodule.finrank_add_finrank_euclideanDual C
    have hprod : G * Hᵀ = G * Matrix.permMatrixHom (R := F) σ * Gᵀ := by
      simp only [H, Matrix.transpose_mul, transpose_permMatrixHom, inv_inv, Matrix.mul_assoc]
    refine ⟨D, hperm, ?_⟩
    exact (isLCP_iff_finrank_and_isUnit_mul_transpose hG hli
      (Matrix.isParityCheckMatrix_checkedBy H) hliH).mpr ⟨hdim, hprod.symm ▸ hunit⟩

/-- **Full row rank of LCED matrices**: if `G` is an LCED matrix, then its rows are linearly
independent and `G.rank = Fintype.card κ`. -/
theorem linearIndependent_row_of_isLCEDMatrix
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι F} (hG : IsLCEDMatrix G) :
    LinearIndependent F G.row := by
  obtain ⟨σ, hunit⟩ := hG
  rw [← Matrix.vecMul_injective_iff]
  intro a b hab
  have hmul : a ᵥ* (G * Matrix.permMatrixHom (R := F) σ * Gᵀ) =
      b ᵥ* (G * Matrix.permMatrixHom (R := F) σ * Gᵀ) := by
    simp only [Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hab]
  exact Matrix.vecMul_injective_iff_isUnit.mpr hunit hmul

/-- An LCED matrix `G : Matrix κ ι F` has full row rank `G.rank = Fintype.card κ`. -/
theorem rank_eq_of_isLCEDMatrix
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι F} (hG : IsLCEDMatrix G) :
    G.rank = Fintype.card κ :=
  (linearIndependent_row_of_isLCEDMatrix hG).rank_matrix

/-- Equivalence between LCED matrices and full-row-rank generators of LCED codes. -/
theorem isLCEDMatrix_iff_linearIndependent_and_isLCED
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (G : Matrix κ ι F) :
    IsLCEDMatrix G ↔ LinearIndependent F G.row ∧ IsLCED G.generatedBy := by
  constructor
  · intro hG
    have hli := linearIndependent_row_of_isLCEDMatrix hG
    exact ⟨hli, (isLCED_iff_exists_perm_isUnit_mul_transpose
      (Matrix.isGeneratorMatrix_generatedBy G) hli).mpr hG⟩
  · rintro ⟨hli, hC⟩
    exact (isLCED_iff_exists_perm_isUnit_mul_transpose
      (Matrix.isGeneratorMatrix_generatedBy G) hli).mp hC

/-- Left multiplication by an invertible matrix preserves the LCED matrix property. -/
theorem isLCEDMatrix_mul_left_iff
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {G : Matrix κ ι F} {E : Matrix κ κ F} (hE : IsUnit E) :
    IsLCEDMatrix (E * G) ↔ IsLCEDMatrix G := by
  have hEd : E.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  simp only [isLCEDMatrix_iff_det_ne_zero]
  refine exists_congr fun σ ↦ ?_
  have hprod : E * G * Matrix.permMatrixHom (R := F) σ * (E * G)ᵀ =
      E * (G * Matrix.permMatrixHom (R := F) σ * Gᵀ) * Eᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp [hEd]

/-- Right multiplication by a permutation matrix preserves the LCED matrix property. -/
theorem isLCEDMatrix_mul_perm_right_iff
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (G : Matrix κ ι F) (τ : Equiv.Perm ι) :
    IsLCEDMatrix (G * Matrix.permMatrixHom (R := F) τ) ↔ IsLCEDMatrix G := by
  constructor
  · rintro ⟨σ, hunit⟩
    refine ⟨τ * σ * τ⁻¹, ?_⟩
    have hprod : (G * Matrix.permMatrixHom (R := F) τ) * Matrix.permMatrixHom (R := F) σ *
        (G * Matrix.permMatrixHom (R := F) τ)ᵀ =
        G * Matrix.permMatrixHom (R := F) (τ * σ * τ⁻¹) * Gᵀ := by
      simp only [Matrix.transpose_mul, transpose_permMatrixHom, map_mul, Matrix.mul_assoc]
    rwa [← hprod]
  · rintro ⟨σ, hunit⟩
    refine ⟨τ⁻¹ * σ * τ, ?_⟩
    have hprod : (G * Matrix.permMatrixHom (R := F) τ) *
        Matrix.permMatrixHom (R := F) (τ⁻¹ * σ * τ) *
        (G * Matrix.permMatrixHom (R := F) τ)ᵀ =
        G * Matrix.permMatrixHom (R := F) σ * Gᵀ := by
      simp only [Matrix.transpose_mul, transpose_permMatrixHom, map_mul, Matrix.mul_assoc]
      have h1 : Matrix.permMatrixHom (R := F) τ * Matrix.permMatrixHom (R := F) τ⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have h2 : Matrix.permMatrixHom (R := F) τ *
          (Matrix.permMatrixHom (R := F) τ⁻¹ * Gᵀ) = Gᵀ := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [h2, ← Matrix.mul_assoc (Matrix.permMatrixHom (R := F) τ), h1, Matrix.one_mul]
    rwa [hprod]

/-- **Three-way equivalence for LCED matrices**: `G` is LCED if and only if `E * G` is LCED (for
any invertible `E`), if and only if `G * P` is LCED (for any permutation matrix `P`). -/
theorem isLCEDMatrix_tfae
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (G : Matrix κ ι F) {E : Matrix κ κ F} (hE : IsUnit E) (τ : Equiv.Perm ι) :
    List.TFAE [IsLCEDMatrix G, IsLCEDMatrix (E * G),
      IsLCEDMatrix (G * Matrix.permMatrixHom (R := F) τ)] := by
  tfae_have 1 ↔ 2 := (isLCEDMatrix_mul_left_iff hE).symm
  tfae_have 1 ↔ 3 := (isLCEDMatrix_mul_perm_right_iff G τ).symm
  tfae_finish

/-- Reindexing rows and columns of a matrix along equivalences preserves the LCED property. -/
theorem isLCEDMatrix_submatrix_equiv_iff
    {κ' ι' : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    [Fintype κ'] [DecidableEq κ'] [Fintype ι'] [DecidableEq ι']
    (G : Matrix κ ι F) (e₁ : κ' ≃ κ) (e₂ : ι' ≃ ι) :
    IsLCEDMatrix (G.submatrix e₁ e₂) ↔ IsLCEDMatrix G := by
  have hmul : ∀ σ : Equiv.Perm ι,
      G.submatrix e₁ e₂ * Matrix.permMatrixHom (R := F) ((e₂.trans σ).trans e₂.symm) *
        (G.submatrix e₁ e₂)ᵀ =
      (G * Matrix.permMatrixHom (R := F) σ * Gᵀ).submatrix e₁ e₁ := by
    intro σ
    rw [← submatrix_permMatrixHom e₂ σ, Matrix.transpose_submatrix,
      Matrix.submatrix_mul (he₂ := e₂.bijective), Matrix.submatrix_mul (he₂ := e₂.bijective)]
  constructor
  · rintro ⟨τ, hunit⟩
    let σ : Equiv.Perm ι := (e₂.symm.trans τ).trans e₂
    have hτ : (e₂.trans σ).trans e₂.symm = τ := by
      ext x
      simp [σ]
    refine ⟨σ, ?_⟩
    rw [← hτ, hmul σ, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self] at hunit
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hunit
  · rintro ⟨σ, hunit⟩
    refine ⟨(e₂.trans σ).trans e₂.symm, ?_⟩
    rw [hmul σ, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit

/-! ### Permutation invariance and duality invariance of LCED codes -/

/-- Any linear code permutation equivalent to an LCED code is LCED. -/
theorem isLCED_of_isPermutationEquivalent
    {ι' : Type*} [Fintype ι'] {C : LinearCode F ι} {C' : LinearCode F ι'}
    (hC : IsLCED C) (heq : IsPermutationEquivalent C C') :
    IsLCED C' := by
  obtain ⟨D, hD, hLCP⟩ := hC
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp heq
  let f : (ι → F) ≃ₗ[F] (ι' → F) := LinearEquiv.funCongrLeft F F e.symm
  refine ⟨D.map (f : (ι → F) →ₗ[F] (ι' → F)), ?_, ?_⟩
  · have h1 : IsPermutationEquivalent (D.map (f : (ι → F) →ₗ[F] (ι' → F))) D :=
      (isPermutationEquivalent_iff.mpr ⟨e, rfl⟩).symm
    have h2 : IsPermutationEquivalent C.euclideanDual
        (C.map (f : (ι → F) →ₗ[F] (ι' → F))).euclideanDual :=
      (isPermutationEquivalent_iff.mpr ⟨e, rfl⟩).euclideanDual
    exact h1.trans (hD.trans h2)
  · rw [isLCP_iff_inf_sup] at hLCP ⊢
    constructor
    · rw [← Submodule.map_inf _ f.injective, hLCP.1, Submodule.map_bot]
    · rw [← Submodule.map_sup, hLCP.2, Submodule.map_top, LinearMap.range_eq_top.mpr f.surjective]

/-- Permutation equivalence preserves the LCED property in both directions. -/
theorem isLCED_iff_of_isPermutationEquivalent
    {ι' : Type*} [Fintype ι'] {C : LinearCode F ι} {C' : LinearCode F ι'}
    (heq : IsPermutationEquivalent C C') :
    IsLCED C ↔ IsLCED C' :=
  ⟨fun h ↦ isLCED_of_isPermutationEquivalent h heq,
    fun h ↦ isLCED_of_isPermutationEquivalent h heq.symm⟩

/-- If `C` is an LCED code, then its Euclidean dual `C.euclideanDual` is also LCED. -/
theorem isLCED_euclideanDual {C : LinearCode F ι} (hC : IsLCED C) :
    IsLCED C.euclideanDual := by
  obtain ⟨D, hD, hLCP⟩ := hC
  refine ⟨D.euclideanDual, ?_, ?_⟩
  · simpa only [Submodule.euclideanDual_euclideanDual] using hD.euclideanDual
  · exact isLCP_euclideanDual_iff.mpr hLCP

/-- A linear code is LCED if and only if its Euclidean dual is LCED. -/
@[simp]
theorem isLCED_euclideanDual_iff {C : LinearCode F ι} :
    IsLCED C.euclideanDual ↔ IsLCED C :=
  ⟨fun h ↦ by simpa only [Submodule.euclideanDual_euclideanDual] using isLCED_euclideanDual h,
    isLCED_euclideanDual⟩

/-- **Systematic dual equivalence**: `(I_k | A)` is LCED if and only if `(I_{n-k} | -Aᵀ)` is
LCED. -/
theorem isLCEDMatrix_fromCols_one_iff_neg_transpose
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix κ μ F) :
    IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A) ↔
      IsLCEDMatrix (Matrix.fromCols (1 : Matrix μ μ F) (-Aᵀ)) := by
  have hli1 : LinearIndependent F (Matrix.fromCols (1 : Matrix κ κ F) A).row :=
    Matrix.linearIndependent_row_one_fromCols A
  have hswap : Matrix.fromCols (1 : Matrix μ μ F) (-Aᵀ) =
      (Matrix.fromCols (-Aᵀ) (1 : Matrix μ μ F)).submatrix (Equiv.refl μ) (Equiv.sumComm μ κ) := by
    ext i (j | j) <;> simp
  rw [isLCEDMatrix_iff_linearIndependent_and_isLCED, and_iff_right hli1,
    hswap, isLCEDMatrix_submatrix_equiv_iff,
    isLCEDMatrix_iff_linearIndependent_and_isLCED,
    and_iff_right (Matrix.linearIndependent_row_fromCols_one (-Aᵀ))]
  have hdual : (Matrix.fromCols (1 : Matrix κ κ F) A).generatedBy.euclideanDual =
      (Matrix.fromCols (-Aᵀ) (1 : Matrix μ μ F)).generatedBy := by
    rw [Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one,
      Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  rw [← hdual, isLCED_euclideanDual_iff]

end MatrixChar

end Papers.arxiv_2408_05509


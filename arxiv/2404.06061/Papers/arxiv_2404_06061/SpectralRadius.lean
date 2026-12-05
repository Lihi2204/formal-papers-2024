module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhang, Yiyi Luo, "A preconditioned
   iteration method for solving saddle point problems", arXiv:2404.06061,
   https://arxiv.org/abs/2404.06061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EntireCalculus
public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.Normed.NeumannExpansion
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Radius Bounds, Matrix Power Series Convergence, and Neumann Convergence Theorem

This module formalizes Section 3.1 (`\label{sec:converge}`) of Juan Zhang and Yiyi Luo,
*"A preconditioned iteration method for solving saddle point problems"* (`arXiv:2404.06061`),
under standard Lean axioms.

## Main declarations

- **Matrix norms, induced operator norms, and compatible norms**:
  `VecNormCopy`, `opAlgebraNormOfVecNorm`, `linftyScaledSeminorm`,
  `opAlgebraNormOfVecNorm_linftyScaled_eq`, `spectralRadius_le_algebraNorm` (Lemma 3.2(1)),
  and `exists_opAlgebraNorm_le_spectralRadius_add` (Lemma 3.2(2)).
- **Convergent matrices (`A^k → 0`)**:
  `IsConvergentMatrix`, `isConvergentMatrix_def`, and `isConvergentMatrix_iff_spectralRadius_lt_one`
  (Lemma 3.3).
- **Analytic scalar power series on matrices**:
  `hasSum_matrix_powerSeries_of_spectralRadius_lt` (Lemma 3.4).
- **Neumann matrix geometric series theorem**:
  `summable_pow_iff_spectralRadius_lt_one` (Theorem 3.5(1)),
  `hasSum_pow_inv_one_sub_of_spectralRadius_lt_one`, and
  `exists_opAlgebraNorm_inv_one_sub_sub_sum_le` (Theorem 3.5(2)).
- **Nontrivial `Fin 2` witnesses**:
  `exists_sheared_nilpotent_spectralRadius_zero_norm_gt_one`,
  `exists_sheared_contraction_spectralRadius_lt_one_norm_gt_one`, and
  `exists_sheared_jordan_block_divergent_pow`.

## Source correspondence

Corresponds to `main.tex`, Section 3.1:
- Definition 3.1: `IsConvergentMatrix`, `isConvergentMatrix_def`.
- Lemma 3.2 (`\label{le1}`): `spectralRadius_le_algebraNorm` (part 1) and
  `exists_opAlgebraNorm_le_spectralRadius_add` (part 2).
- Lemma 3.3 (`\label{le2}`): `isConvergentMatrix_iff_spectralRadius_lt_one`.
- Lemma 3.4 (`\label{le3}`): `hasSum_matrix_powerSeries_of_spectralRadius_lt`.
- Theorem 3.5: `summable_pow_iff_spectralRadius_lt_one` (part 1),
  `hasSum_pow_inv_one_sub_of_spectralRadius_lt_one` and
  `exists_opAlgebraNorm_inv_one_sub_sub_sum_le` (part 2).
-/

@[expose] public section

namespace Papers.arxiv_2404_06061

noncomputable section

open Filter Topology Polynomial
open scoped Matrix ENNReal NNReal

/-! ### 1. Induced Matrix Norms and Horn–Johnson Lemma (Lemma 3.2) -/

section InducedNorms

section VecNormCopy

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Type synonym of a complex vector space `V` endowed with the normed space structure induced by
a positive-definite complex seminorm `p : Seminorm ℂ V`. -/
def VecNormCopy (p : Seminorm ℂ V) (_hp : ∀ x : V, p x = 0 → x = 0) : Type _ := V

namespace VecNormCopy

variable (p : Seminorm ℂ V) (hp : ∀ x : V, p x = 0 → x = 0)

instance instAddCommGroup : AddCommGroup (VecNormCopy p hp) := inferInstanceAs (AddCommGroup V)

instance instModule : Module ℂ (VecNormCopy p hp) := inferInstanceAs (Module ℂ V)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (VecNormCopy p hp) :=
  AddGroupNorm.toNormedAddCommGroup
    { p.toAddGroupSeminorm with
      eq_zero_of_map_eq_zero' := fun x hx ↦ hp x hx }

noncomputable instance instNormedSpace : NormedSpace ℂ (VecNormCopy p hp) where
  norm_smul_le c x := (map_smul_eq_mul p c x).le

/-- Canonical `ℂ`-linear equivalence between `V` and `VecNormCopy p hp`. -/
def toVecNormCopy : V ≃ₗ[ℂ] VecNormCopy p hp := LinearEquiv.refl ℂ V

theorem norm_toVecNormCopy (x : V) : ‖toVecNormCopy p hp x‖ = p x := rfl

theorem norm_eq (x : VecNormCopy p hp) : ‖x‖ = p ((toVecNormCopy p hp).symm x) := rfl

@[simp]
theorem toVecNormCopy_apply (x : V) : toVecNormCopy p hp x = x := rfl

theorem toVecNormCopy_symm_toVecNormCopy (x : V) :
    (toVecNormCopy p hp).symm (toVecNormCopy p hp x) = x := rfl

end VecNormCopy

/-- Conjugation of `A.mulVecLin` along `VecNormCopy.toVecNormCopy p hp`. -/
def conjMatrixMap {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0)
    (A : Matrix n n ℂ) : VecNormCopy p hp →ₗ[ℂ] VecNormCopy p hp :=
  (VecNormCopy.toVecNormCopy p hp).toLinearMap ∘ₗ A.mulVecLin ∘ₗ
    (VecNormCopy.toVecNormCopy p hp).symm.toLinearMap

@[simp]
theorem conjMatrixMap_apply {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0)
    (A : Matrix n n ℂ) (x : VecNormCopy p hp) :
    conjMatrixMap p hp A x =
      VecNormCopy.toVecNormCopy p hp (A *ᵥ (VecNormCopy.toVecNormCopy p hp).symm x) :=
  rfl

private lemma conjMatrixMap_zero {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) :
    conjMatrixMap p hp 0 = 0 := by
  ext x
  rw [conjMatrixMap_apply, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply]

private lemma conjMatrixMap_add {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (A B : Matrix n n ℂ) :
    conjMatrixMap p hp (A + B) = conjMatrixMap p hp A + conjMatrixMap p hp B := by
  ext x
  rw [LinearMap.add_apply, conjMatrixMap_apply, conjMatrixMap_apply, conjMatrixMap_apply,
    Matrix.add_mulVec, map_add]

private lemma conjMatrixMap_neg {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (A : Matrix n n ℂ) :
    conjMatrixMap p hp (-A) = -conjMatrixMap p hp A := by
  ext x
  rw [LinearMap.neg_apply, conjMatrixMap_apply, conjMatrixMap_apply, Matrix.neg_mulVec, map_neg]

private lemma conjMatrixMap_smul {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (c : ℂ) (A : Matrix n n ℂ) :
    conjMatrixMap p hp (c • A) = c • conjMatrixMap p hp A := by
  ext x
  rw [LinearMap.smul_apply, conjMatrixMap_apply, conjMatrixMap_apply, Matrix.smul_mulVec, map_smul]

private lemma conjMatrixMap_mul {n : Type*} [Fintype n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (A B : Matrix n n ℂ) :
    conjMatrixMap p hp (A * B) = conjMatrixMap p hp A ∘ₗ conjMatrixMap p hp B := by
  ext x
  rw [LinearMap.comp_apply, conjMatrixMap_apply, conjMatrixMap_apply, conjMatrixMap_apply,
    VecNormCopy.toVecNormCopy_symm_toVecNormCopy, Matrix.mulVec_mulVec]

/-- Operator algebra norm on `Matrix n n ℂ` induced by a positive-definite complex vector norm
`p : Seminorm ℂ (n → ℂ)`. -/
def opAlgebraNormOfVecNorm {n : Type*} [Fintype n] [DecidableEq n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) :
    AlgebraNorm ℂ (Matrix n n ℂ) :=
  let : FiniteDimensional ℂ (VecNormCopy p hp) :=
    (VecNormCopy.toVecNormCopy p hp).finiteDimensional
  { toFun := fun A ↦ ‖LinearMap.toContinuousLinearMap (conjMatrixMap p hp A)‖
    map_zero' := by rw [conjMatrixMap_zero, map_zero, norm_zero]
    add_le' := fun A B ↦ by
      rw [conjMatrixMap_add, map_add]
      exact ContinuousLinearMap.opNorm_add_le _ _
    neg' := fun A ↦ by rw [conjMatrixMap_neg, map_neg, norm_neg]
    smul' := fun c A ↦ by rw [conjMatrixMap_smul, map_smul, norm_smul]
    mul_le' := fun A B ↦ by
      have hcomp : LinearMap.toContinuousLinearMap (conjMatrixMap p hp A ∘ₗ conjMatrixMap p hp B) =
          (LinearMap.toContinuousLinearMap (conjMatrixMap p hp A)).comp
            (LinearMap.toContinuousLinearMap (conjMatrixMap p hp B)) := rfl
      rw [conjMatrixMap_mul, hcomp]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    eq_zero_of_map_eq_zero' := fun A hA ↦ by
      have h0 := norm_eq_zero.mp hA
      have hlin : ∀ x : n → ℂ, A *ᵥ x = 0 := fun x ↦ by
        have hx := DFunLike.congr_fun h0 (VecNormCopy.toVecNormCopy p hp x)
        have hzero : (LinearMap.toContinuousLinearMap (conjMatrixMap p hp A))
            (VecNormCopy.toVecNormCopy p hp x) = 0 := by
          simpa only [zero_apply] using hx
        have h1 : conjMatrixMap p hp A (VecNormCopy.toVecNormCopy p hp x) = 0 := hzero
        rw [conjMatrixMap_apply, VecNormCopy.toVecNormCopy_symm_toVecNormCopy] at h1
        exact (VecNormCopy.toVecNormCopy p hp).injective (by simpa [map_zero] using h1)
      ext i j
      have hv := congrFun (hlin (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using hv }

/-- Definitional equation for `opAlgebraNormOfVecNorm`. -/
theorem opAlgebraNormOfVecNorm_def {n : Type*} [Fintype n] [DecidableEq n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (A : Matrix n n ℂ) :
    opAlgebraNormOfVecNorm p hp A =
      let : FiniteDimensional ℂ (VecNormCopy p hp) :=
        (VecNormCopy.toVecNormCopy p hp).finiteDimensional
      ‖LinearMap.toContinuousLinearMap (conjMatrixMap p hp A)‖ :=
  rfl

/-- Characterization of `opAlgebraNormOfVecNorm` as the operator norm of `A *ᵥ ·` on
`VecNormCopy p hp`: `opAlgebraNormOfVecNorm p hp A ≤ C` whenever `0 ≤ C` and
`∀ x, p (A *ᵥ x) ≤ C * p x`. -/
theorem opAlgebraNormOfVecNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (A : Matrix n n ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : n → ℂ, p (A *ᵥ x) ≤ C * p x) :
    opAlgebraNormOfVecNorm p hp A ≤ C := by
  let : FiniteDimensional ℂ (VecNormCopy p hp) :=
    (VecNormCopy.toVecNormCopy p hp).finiteDimensional
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  exact h ((VecNormCopy.toVecNormCopy p hp).symm x)

/-- Lower bound on `opAlgebraNormOfVecNorm`: for every `x : n → ℂ`,
`p (A *ᵥ x) ≤ opAlgebraNormOfVecNorm p hp A * p x`. -/
theorem mulVec_le_opAlgebraNormOfVecNorm {n : Type*} [Fintype n] [DecidableEq n]
    (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0) (A : Matrix n n ℂ)
    (x : n → ℂ) :
    p (A *ᵥ x) ≤ opAlgebraNormOfVecNorm p hp A * p x := by
  let : FiniteDimensional ℂ (VecNormCopy p hp) :=
    (VecNormCopy.toVecNormCopy p hp).finiteDimensional
  exact ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (conjMatrixMap p hp A))
    (VecNormCopy.toVecNormCopy p hp x)

end VecNormCopy

open scoped Matrix.Norms.Operator in
/-- Scaled `ℓ∞` vector seminorm `x ↦ ‖S *ᵥ x‖_∞` on `n → ℂ`. -/
def linftyScaledSeminorm {n : Type*} [Fintype n] (S : Matrix n n ℂ) : Seminorm ℂ (n → ℂ) where
  toFun x := ‖S *ᵥ x‖
  map_zero' := by simp
  add_le' x y := by rw [Matrix.mulVec_add]; exact norm_add_le _ _
  neg' x := by rw [Matrix.mulVec_neg, norm_neg]
  smul' c x := by rw [Matrix.mulVec_smul, norm_smul]

/-- Definitional equation for `linftyScaledSeminorm`. -/
theorem linftyScaledSeminorm_def {n : Type*} [Fintype n] (S : Matrix n n ℂ) (x : n → ℂ) :
    linftyScaledSeminorm S x = ‖S *ᵥ x‖ :=
  rfl

/-- Positivity of `linftyScaledSeminorm S` when `IsUnit S`. -/
theorem linftyScaledSeminorm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : IsUnit S) (x : n → ℂ)
    (hx : linftyScaledSeminorm S x = 0) : x = 0 :=
  Matrix.mulVec_injective_iff_isUnit.mpr hS ((norm_eq_zero.mp hx).trans (Matrix.mulVec_zero S).symm)

open scoped Matrix.Norms.Operator in
/-- When `IsUnit S`, the operator norm induced by `linftyScaledSeminorm S` equals the `L∞`
operator norm of `S * A * S⁻¹`. -/
theorem opAlgebraNormOfVecNorm_linftyScaled_eq {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : IsUnit S) (A : Matrix n n ℂ) :
    opAlgebraNormOfVecNorm (linftyScaledSeminorm S) (linftyScaledSeminorm_eq_zero hS) A =
      ‖S * A * S⁻¹‖ := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let : FiniteDimensional ℂ
      (VecNormCopy (linftyScaledSeminorm S) (linftyScaledSeminorm_eq_zero hS)) :=
    (VecNormCopy.toVecNormCopy _ _).finiteDimensional
  refine le_antisymm ?_ ?_
  · refine opAlgebraNormOfVecNorm_le _ _ _ (norm_nonneg _) fun v ↦ ?_
    have heq : (S * A * S⁻¹) *ᵥ (S *ᵥ v) = S *ᵥ (A *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc S A S⁻¹,
        Matrix.mul_assoc S (A * S⁻¹) S, Matrix.mul_assoc A S⁻¹ S,
        Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one]
    have hle := Matrix.linfty_opNorm_mulVec (S * A * S⁻¹) (S *ᵥ v)
    rw [heq] at hle
    exact hle
  · rw [Matrix.linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg _ A) fun y ↦ ?_
    let v : n → ℂ := S⁻¹ *ᵥ y
    have hSv : S *ᵥ v = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec]
    have heq : (S * A * S⁻¹) *ᵥ y = S *ᵥ (A *ᵥ v) := by
      calc
        (S * A * S⁻¹) *ᵥ y = (S * A * S⁻¹) *ᵥ (S *ᵥ v) := by rw [hSv]
        _ = (S * A * S⁻¹ * S) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = (S * A * (S⁻¹ * S)) *ᵥ v := by simp only [Matrix.mul_assoc]
        _ = (S * A * 1) *ᵥ v := by rw [Matrix.nonsing_inv_mul S hSdet]
        _ = (S * A) *ᵥ v := by rw [Matrix.mul_one]
        _ = S *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v S A).symm
    have hle := mulVec_le_opAlgebraNormOfVecNorm (linftyScaledSeminorm S)
      (linftyScaledSeminorm_eq_zero hS) A v
    change ‖(S * A * S⁻¹) *ᵥ y‖ ≤
      opAlgebraNormOfVecNorm (linftyScaledSeminorm S) (linftyScaledSeminorm_eq_zero hS) A * ‖y‖
    rw [heq]
    simpa only [linftyScaledSeminorm_def, hSv] using hle

/-- Spectral radius lower bound by any compatible (submultiplicative complex algebra) norm:
`spectralRadius ℂ A ≤ ENNReal.ofReal (N A)` for every `N : AlgebraNorm ℂ (Matrix n n ℂ)`. -/
theorem spectralRadius_le_algebraNorm {n : Type*} [Fintype n] [DecidableEq n]
    (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    spectralRadius ℂ A ≤ ENNReal.ofReal (N A) := by
  let nr : NormedRing (Matrix n n ℂ) := N.toRingNorm.toNormedRing
  let na : @NormedAlgebra ℂ (Matrix n n ℂ) _ nr.toSeminormedRing :=
    { toAlgebra := Matrix.instAlgebra
      norm_smul_le := fun c x ↦ (map_smul_eq_mul N c x).le }
  let : NormedRing (Matrix n n ℂ) := nr
  let : NormedAlgebra ℂ (Matrix n n ℂ) := na
  have hcs : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ (Matrix n n ℂ)
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_le_ofReal (gelfandRadius_le_norm A)

/-- Real-valued spectral radius bound by any compatible matrix norm:
`(spectralRadius ℂ A).toReal ≤ N A`. -/
theorem toReal_spectralRadius_le_algebraNorm {n : Type*} [Fintype n] [DecidableEq n]
    (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    (spectralRadius ℂ A).toReal ≤ N A := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (spectralRadius_le_algebraNorm N A)
  rwa [ENNReal.toReal_ofReal (apply_nonneg N A)] at hle

open scoped Matrix.Norms.Operator in
private lemma spectralRadius_le_linftyOpNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : spectralRadius ℂ A ≤ ENNReal.ofReal ‖A‖ :=
  (spectralRadius_le_nnNorm A).trans (by simp [ENNReal.coe_nnreal_eq])

open scoped Matrix.Norms.Operator in
/-- Horn–Johnson induced-norm approximation: for any complex square matrix `A` and any `ε > 0`,
there exists a positive-definite complex vector norm `p : Seminorm ℂ (n → ℂ)` whose induced
operator norm `N := opAlgebraNormOfVecNorm p hp` satisfies
`N A ≤ (spectralRadius ℂ A).toReal + ε`. -/
theorem exists_opAlgebraNorm_le_spectralRadius_add {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0),
      opAlgebraNormOfVecNorm p hp A ≤ (spectralRadius ℂ A).toReal + ε := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · refine ⟨linftyScaledSeminorm (1 : Matrix n n ℂ), linftyScaledSeminorm_eq_zero isUnit_one, ?_⟩
    rw [opAlgebraNormOfVecNorm_linftyScaled_eq isUnit_one]
    have hzero : (1 : Matrix n n ℂ) * A * (1 : Matrix n n ℂ)⁻¹ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  · set d := Fintype.card n
    let e : n ≃ Fin d := Fintype.equivFin n
    let A' : Matrix (Fin d) (Fin d) ℂ := Matrix.reindex e e A
    obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A'
    set T : Matrix (Fin d) (Fin d) ℂ := star U * A' * U
    let offSum : ℝ := ∑ i : Fin d, ∑ j : Fin d, if i < j then ‖T i j‖ else 0
    have hoffSum_nonneg : 0 ≤ offSum :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    let δ : ℝ := min 1 (ε / (offSum + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i : Fin d ↦ ((δ ^ (i : ℕ) : ℝ) : ℂ)
    have hD_unit : IsUnit D :=
      Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
        (Complex.ofReal_ne_zero.mpr (pow_pos hδ_pos (i : ℕ)).ne').isUnit)
    have hD_inv : D⁻¹ = Matrix.diagonal fun i : Fin d ↦ (((δ ^ (i : ℕ))⁻¹ : ℝ) : ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hδ_pos (i : ℕ)).ne', Complex.ofReal_one]
      · simp [D, hij]
    have hU_unit : IsUnit (star U) :=
      ⟨⟨star U, U, Unitary.star_mul_self_of_mem hU, Matrix.mem_unitaryGroup_iff.mp hU⟩, rfl⟩
    let S' : Matrix (Fin d) (Fin d) ℂ := D⁻¹ * star U
    have hS'_unit : IsUnit S' := by
      have hDinv_unit : IsUnit D⁻¹ := by
        rw [hD_inv]
        exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
          (Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_pos hδ_pos (i : ℕ)).ne')).isUnit)
      exact hDinv_unit.mul hU_unit
    have hS'_inv : S'⁻¹ = U * D := by
      apply Matrix.inv_eq_right_inv
      calc
        (D⁻¹ * star U) * (U * D) = D⁻¹ * (star U * U) * D := by simp only [Matrix.mul_assoc]
        _ = D⁻¹ * 1 * D := by rw [Unitary.star_mul_self_of_mem hU]
        _ = D⁻¹ * D := by rw [Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD_unit)
    let S : Matrix n n ℂ := Matrix.reindex e.symm e.symm S'
    have hS_unit : IsUnit S :=
      (MulEquiv.isUnit_map (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toMulEquiv).mpr hS'_unit
    have hS_conj : Matrix.reindex e e (S * A * S⁻¹) = D⁻¹ * T * D := by
      have hSinv_eq : S⁻¹ = Matrix.reindex e.symm e.symm S'⁻¹ := by
        apply Matrix.inv_eq_right_inv
        calc
          Matrix.reindex e.symm e.symm S' * Matrix.reindex e.symm e.symm S'⁻¹
              = Matrix.reindex e.symm e.symm (S' * S'⁻¹) := by
                simp only [Matrix.reindex_apply]
                exact Matrix.submatrix_mul_equiv S' S'⁻¹ e.symm.symm e.symm.symm e.symm.symm
          _ = Matrix.reindex e.symm e.symm 1 := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS'_unit)]
          _ = 1 := by
              ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
      have hS_e : Matrix.reindex e e S = S' := by
        ext i j
        simp [S]
      have hSinv_e : Matrix.reindex e e S⁻¹ = S'⁻¹ := by
        ext i j
        simp [hSinv_eq]
      calc
        Matrix.reindex e e (S * A * S⁻¹)
            = Matrix.reindex e e (S * A) * Matrix.reindex e e S⁻¹ := by
              simp only [Matrix.reindex_apply]
              exact (Matrix.submatrix_mul_equiv (S * A) S⁻¹ e.symm e.symm e.symm).symm
        _ = Matrix.reindex e e S * A' * Matrix.reindex e e S⁻¹ := by
              simp only [Matrix.reindex_apply, A']
              rw [Matrix.submatrix_mul_equiv S A e.symm e.symm e.symm]
        _ = S' * A' * S'⁻¹ := by rw [hS_e, hSinv_e]
        _ = D⁻¹ * (star U * A' * U) * D := by
              rw [hS'_inv]
              simp only [S', Matrix.mul_assoc]
        _ = D⁻¹ * T * D := rfl
    have hnorm_reindex : ‖S * A * S⁻¹‖ = ‖D⁻¹ * T * D‖ := by
      rw [← hS_conj, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
      congr 1
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        have hsum : ∑ j : n, ‖(S * A * S⁻¹) i j‖₊ =
            ∑ j : Fin d, ‖Matrix.reindex e e (S * A * S⁻¹) (e i) j‖₊ := by
          rw [← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ by simp
        rw [hsum]
        exact Finset.le_sup (f := fun r ↦ ∑ j : Fin d, ‖Matrix.reindex e e (S * A * S⁻¹) r j‖₊)
          (Finset.mem_univ (e i))
      · refine Finset.sup_le fun i _ ↦ ?_
        have hsum : ∑ j : Fin d, ‖Matrix.reindex e e (S * A * S⁻¹) i j‖₊ =
            ∑ j : n, ‖(S * A * S⁻¹) (e.symm i) j‖₊ := by
          rw [← e.symm.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ by simp
        rw [hsum]
        exact Finset.le_sup (f := fun r ↦ ∑ j : n, ‖(S * A * S⁻¹) r j‖₊)
          (Finset.mem_univ (e.symm i))
    have hdiag_le : ∀ i : Fin d, ‖T i i‖ ≤ (spectralRadius ℂ A).toReal := fun i ↦ by
      have hroot : A'.charpoly.eval (T i i) = 0 := by
        have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular
          hU hT
        have hmem : T i i ∈ A'.charpoly.roots := by
          rw [hroots]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        exact (Polynomial.mem_roots (Matrix.charpoly_monic A').ne_zero).mp hmem
      have hspec : T i i ∈ spectrum ℂ A := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
          isUnit_iff_ne_zero, not_not]
        have hdet : (T i i • (1 : Matrix n n ℂ) - A).det = A.charpoly.eval (T i i) := by
          rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
        rw [hdet, ← Matrix.charpoly_reindex e A]
        exact hroot
      have hle_enn : (‖T i i‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ A) ↦ (‖k‖₊ : ℝ≥0∞)) (T i i) hspec
      have hfin : spectralRadius ℂ A ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_linftyOpNorm A)
      simpa using ENNReal.toReal_mono hfin hle_enn
    have hrow_le : ∀ i : Fin d, ∑ j : Fin d, ‖(D⁻¹ * T * D) i j‖ ≤
        (spectralRadius ℂ A).toReal + ε := fun i ↦ by
      have hentry : ∀ j : Fin d, (D⁻¹ * T * D) i j =
          (((δ ^ (j : ℕ) * (δ ^ (i : ℕ))⁻¹ : ℝ) : ℂ)) * T i j := fun j ↦ by
        rw [Matrix.mul_assoc, hD_inv, Matrix.diagonal_mul, Matrix.mul_diagonal]
        simp only [Complex.ofReal_mul]
        ring
      have hsplit : ∑ j : Fin d, ‖(D⁻¹ * T * D) i j‖ =
          ‖T i i‖ + ∑ j ∈ Finset.univ.erase i, ‖(D⁻¹ * T * D) i j‖ := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖(D⁻¹ * T * D) i j‖) (Finset.mem_univ i)]
        congr 1
        rw [hentry i, mul_inv_cancel₀ (pow_pos hδ_pos _).ne', Complex.ofReal_one, one_mul]
      rw [hsplit]
      have htail : ∑ j ∈ Finset.univ.erase i, ‖(D⁻¹ * T * D) i j‖ ≤ ε := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ‖(D⁻¹ * T * D) i j‖ ≤ δ * (if i < j then ‖T i j‖ else 0) := fun j hj ↦ by
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h0 : T i j = 0 := hT hlt
            rw [hentry j, h0, mul_zero, norm_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hlt)), mul_zero]
          · rw [hentry j, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (pow_nonneg hδ_pos.le _)
                (inv_nonneg.mpr (pow_nonneg hδ_pos.le _)))]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hij : (i : ℕ) + 1 ≤ (j : ℕ) := hgt
            calc
              δ ^ (j : ℕ) * (δ ^ (i : ℕ))⁻¹
                  = δ ^ ((j : ℕ) - (i : ℕ) + (i : ℕ)) * (δ ^ (i : ℕ))⁻¹ := by
                    rw [Nat.sub_add_cancel (Nat.le_of_lt hgt)]
              _ = δ ^ ((j : ℕ) - (i : ℕ)) := by
                    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_pos hδ_pos _).ne', mul_one]
              _ ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le_one (by omega)
              _ = δ := pow_one δ
        have hsub_le : ∑ j ∈ Finset.univ.erase i, (if i < j then ‖T i j‖ else 0) ≤
            ∑ j : Fin d, (if i < j then ‖T i j‖ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
            split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        calc
          ∑ j ∈ Finset.univ.erase i, ‖(D⁻¹ * T * D) i j‖
              ≤ ∑ j ∈ Finset.univ.erase i, δ * (if i < j then ‖T i j‖ else 0) :=
                Finset.sum_le_sum hterm
          _ = δ * ∑ j ∈ Finset.univ.erase i, if i < j then ‖T i j‖ else 0 := by
                rw [Finset.mul_sum]
          _ ≤ δ * ∑ j : Fin d, if i < j then ‖T i j‖ else 0 :=
                mul_le_mul_of_nonneg_left hsub_le hδ_pos.le
          _ ≤ δ * offSum := by
                gcongr
                exact Finset.single_le_sum (f := fun r ↦ ∑ j : Fin d, if r < j then ‖T r j‖ else 0)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                    split_ifs <;> [exact norm_nonneg _; exact le_rfl]) (Finset.mem_univ i)
          _ ≤ (ε / (offSum + 1)) * offSum := by
                gcongr
                exact min_le_right _ _
          _ ≤ (ε / (offSum + 1)) * (offSum + 1) := by
                gcongr
                linarith
          _ = ε := div_mul_cancel₀ ε (by linarith)
      linarith [hdiag_le i]
    refine ⟨linftyScaledSeminorm S, linftyScaledSeminorm_eq_zero hS_unit, ?_⟩
    rw [opAlgebraNormOfVecNorm_linftyScaled_eq hS_unit, hnorm_reindex, Matrix.linfty_opNorm_def]
    have hrhs_nn : 0 ≤ (spectralRadius ℂ A).toReal + ε := by positivity
    have hsup_le : (Finset.univ.sup fun i ↦ ∑ j, ‖(D⁻¹ * T * D) i j‖₊) ≤
        ((spectralRadius ℂ A).toReal + ε).toNNReal := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hrhs_nn]
      simpa only [NNReal.coe_sum, coe_nnNorm] using hrow_le i
    calc
      ((Finset.univ.sup fun i ↦ ∑ j, ‖(D⁻¹ * T * D) i j‖₊ : ℝ≥0) : ℝ)
          ≤ (((spectralRadius ℂ A).toReal + ε).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup_le
      _ = (spectralRadius ℂ A).toReal + ε := Real.coe_toNNReal _ hrhs_nn

end InducedNorms

/-! ### 2. Convergent Matrices (`A^k → 0`) and Criterion `ρ(A) < 1` (Lemma 3.3) -/

section ConvergentMatrix

/-- A square complex matrix `A : Matrix n n ℂ` is *convergent* if
`A ^ k → 0` as `k → ∞` (in the finite-dimensional matrix topology). -/
def IsConvergentMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)

/-- Definitional equation for `IsConvergentMatrix`. -/
theorem isConvergentMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    IsConvergentMatrix A ↔ Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) :=
  Iff.rfl

/-- Characterization of `IsConvergentMatrix` in any `NormedRing` topology on `Matrix n n ℂ`
compatible with the entrywise product topology (e.g. `L∞` operator norm). -/
theorem isConvergentMatrix_iff_tendsto_norm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    open scoped Matrix.Norms.Operator in
    IsConvergentMatrix A ↔ Tendsto (fun k : ℕ ↦ ‖A ^ k‖) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Operator in
  rw [isConvergentMatrix_def]
  constructor
  · intro h
    have hp := tendsto_pi_nhds.mp h
    have hnorm : Tendsto (fun k : ℕ ↦ ∑ i : n, ∑ j : n, ‖(A ^ k) i j‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : n, ∑ _j : n, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ by
        simpa using (tendsto_pi_nhds.mp (hp i) j).norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Matrix.linfty_opNorm_def]
    have hsup : (Finset.univ.sup fun i ↦ ∑ j, ‖(A ^ k) i j‖₊) ≤
        ∑ i : n, ∑ j : n, ‖(A ^ k) i j‖₊ :=
      Finset.sup_le fun i _ ↦ Finset.single_le_sum (f := fun r : n ↦ ∑ j : n, ‖(A ^ k) r j‖₊)
        (fun _ _ ↦ NNReal.zero_le_coe) (Finset.mem_univ i)
    simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr hsup
  · intro h
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.zero_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ norm_nonneg _) fun k ↦ Matrix.norm_apply_le_linfty_opNorm (A ^ k) i j


open scoped Matrix.Norms.Operator in
/-- Spectral radius characterization of convergent matrices: `A ^ k → 0` as `k → ∞` iff
`spectralRadius ℂ A < 1`. -/
theorem isConvergentMatrix_iff_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    IsConvergentMatrix A ↔ spectralRadius ℂ A < 1 := by
  rw [isConvergentMatrix_iff_tendsto_norm]
  constructor
  · intro hconv
    rcases isEmpty_or_nonempty n with _ | hne
    · have h0 : A = 0 := Subsingleton.elim _ _
      simp [h0]
    · by_contra hnot
      rw [not_lt] at hnot
      have h_ev : ∀ᶠ k : ℕ in atTop, ‖A ^ k‖ < 1 / 2 :=
        hconv.eventually (gt_mem_nhds (by norm_num))
      obtain ⟨k, hk1, hk_lt⟩ := (h_ev.and (eventually_ge_atTop 1)).exists
      have hpow_sr : (1 : ℝ≥0∞) ≤ spectralRadius ℂ (A ^ k) := by
        have hspec_pow : spectralRadius ℂ (A ^ k) = spectralRadius ℂ A ^ k := by
          rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius,
            gelfandRadius_pow, ENNReal.ofReal_pow (gelfandRadius_nonneg A)]
        rw [hspec_pow]
        exact one_le_pow₀ hnot
      have hle_norm : spectralRadius ℂ (A ^ k) ≤ ‖A ^ k‖₊ := spectralRadius_le_nnNorm (A ^ k)
      have h1_le_nn : (1 : ℝ≥0) ≤ ‖A ^ k‖₊ := by exact_mod_cast hpow_sr.trans hle_norm
      have h1_le : (1 : ℝ) ≤ ‖A ^ k‖ := by exact_mod_cast h1_le_nn
      linarith
  · intro hρ
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
    have hgr : gelfandRadius A < 1 := ENNReal.ofReal_lt_one.mp hρ
    let γ : ℝ := (gelfandRadius A + 1) / 2
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith [gelfandRadius_nonneg A]
    have hγ1 : γ < 1 := by dsimp [γ]; linarith
    obtain ⟨C, _, hpow⟩ :=
      norm_pow_le_mul_pow_of_gelfandRadius_lt A (r := γ) (by dsimp [γ]; linarith)
    have hlim : Tendsto (fun k : ℕ ↦ C * γ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) hpow

end ConvergentMatrix

/-! ### 3. Analytic Matrix Power Series and Neumann Series Theorem (Lemma 3.4, Theorem 3.5) -/

section PowerSeriesConvergence

open scoped Matrix.Norms.Operator in
/-- Matrix power series convergence within the scalar disk of analyticity: if
`∑ ‖a k‖ * r ^ k` is summable for all `0 ≤ r < R` and `spectralRadius ℂ A < ENNReal.ofReal R`,
then `∑' k, a k • A ^ k` converges unconditionally in `Matrix n n ℂ`. -/
theorem hasSum_matrix_powerSeries_of_spectralRadius_lt {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℕ → ℂ} {R : ℝ} (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ ‖a k‖ * r ^ k))
    {A : Matrix n n ℂ} (hρ : spectralRadius ℂ A < ENNReal.ofReal R) :
    Summable (fun k : ℕ ↦ a k • A ^ k) := by
  have hRpos : 0 < R := by
    by_contra hnot
    rw [not_lt] at hnot
    rw [ENNReal.ofReal_of_nonpos hnot] at hρ
    exact not_lt_zero hρ
  have hgr_lt : gelfandRadius A < R := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
    exact ENNReal.ofReal_lt_ofReal_iff hRpos |>.mp hρ
  let r : ℝ := (gelfandRadius A + R) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [gelfandRadius_nonneg A]
  have hrR : r < R := by dsimp [r]; linarith
  have hgr_r : gelfandRadius A < r := by dsimp [r]; linarith
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hgr_r
  have hsum_maj : Summable (fun k : ℕ ↦ C * (‖a k‖ * r ^ k)) := (ha r hr0 hrR).mul_left C
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖a k • A ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_maj
    rw [norm_smul]
    calc
      ‖a k‖ * ‖A ^ k‖ ≤ ‖a k‖ * (C * r ^ k) := mul_le_mul_of_nonneg_left (hpow k) (norm_nonneg _)
      _ = C * (‖a k‖ * r ^ k) := by ring
  exact hnorm_sum.of_norm

open scoped Matrix.Norms.Operator in
/-- Specialization of matrix power-series convergence to `FormalMultilinearSeries.ofScalars`: if
`spectralRadius ℂ A` is strictly smaller than the power-series radius of `a`, then
`∑' k, a k • A ^ k` converges in `Matrix n n ℂ`. -/
theorem summable_smul_pow_of_spectralRadius_lt_radius {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℕ → ℂ} {A : Matrix n n ℂ}
    (hρ : spectralRadius ℂ A < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    Summable (fun k : ℕ ↦ a k • A ^ k) := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  obtain ⟨R, hR0, hρR, hRP⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ
  have hR_pos : 0 < R := by
    by_contra hnot
    rw [not_lt] at hnot
    rw [ENNReal.ofReal_of_nonpos hnot] at hρR
    exact not_lt_zero hρR
  refine hasSum_matrix_powerSeries_of_spectralRadius_lt (R := R) (fun r hr0 hrR ↦ ?_) hρR
  let rr : NNReal := ⟨r, hr0⟩
  have hrr_lt : (rr : ℝ≥0∞) < P.radius := by
    have h1 : (rr : ℝ≥0∞) < ENNReal.ofReal R := by
      have hrr_coe : (rr : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr0).symm
      rw [hrr_coe]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hrR
    exact h1.trans hRP
  have hnorm := P.summable_norm_mul_pow hrr_lt
  refine hnorm.congr fun k ↦ ?_
  have hPn : ‖P k‖ = ‖a k‖ := by
    simp [P, FormalMultilinearSeries.ofScalars, norm_smul]
  rw [hPn]
  rfl

open scoped Matrix.Norms.Operator in
private lemma summable_pow_iff_linftyOp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    Summable (fun k : ℕ ↦ A ^ k) ↔ spectralRadius ℂ A < 1 := by
  constructor
  · intro hsum
    rw [← isConvergentMatrix_iff_spectralRadius_lt_one, isConvergentMatrix_def]
    exact hsum.tendsto_cofinite_zero.mono_left Nat.cofinite_eq_atTop.ge
  · intro hρ
    have ha : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ ↦ ‖(1 : ℂ)‖ * r ^ k) :=
      fun r hr0 hr1 ↦ by
        simpa only [norm_one, one_mul] using summable_geometric_of_lt_one hr0 hr1
    simpa only [one_smul] using
      hasSum_matrix_powerSeries_of_spectralRadius_lt ha (by simpa using hρ)

open scoped Matrix.Norms.Operator in
/-- Neumann series convergence equivalence: `∑' k : ℕ, A ^ k` converges in `Matrix n n ℂ`
(under the `L∞` operator norm, and hence entrywise) if and only if `spectralRadius ℂ A < 1`. -/
theorem summable_pow_iff_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    Summable (fun k : ℕ ↦ A ^ k) ↔ spectralRadius ℂ A < 1 := by
  let _ := Matrix.linftyOpNormedRing (α := ℂ) (n := n)
  exact summable_pow_iff_linftyOp A

private lemma matrix_one_sub_mul_sum_range {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (m : ℕ) :
    (1 - A) * ∑ k ∈ Finset.range m, A ^ k = 1 - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    abel

open scoped Matrix.Norms.Operator in
/-- Neumann series limit: whenever `spectralRadius ℂ A < 1`, `1 - A` is invertible and the
geometric matrix series `∑' k : ℕ, A ^ k` converges to `(1 - A)⁻¹`. -/
theorem hasSum_pow_inv_one_sub_of_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hρ : spectralRadius ℂ A < 1) :
    IsUnit (1 - A) ∧ HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  have hsum : Summable (fun k : ℕ ↦ A ^ k) := (summable_pow_iff_linftyOp A).mpr hρ
  have hconv : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, A ^ k) atTop (𝓝 (∑' k : ℕ, A ^ k)) :=
    hsum.hasSum.tendsto_sum_nat
  have hlim0 : Tendsto (fun m : ℕ ↦ A ^ m) atTop (𝓝 0) :=
    (isConvergentMatrix_iff_spectralRadius_lt_one A).mpr hρ
  have hprod : Tendsto (fun m : ℕ ↦ (1 - A) * ∑ k ∈ Finset.range m, A ^ k) atTop
      (𝓝 ((1 - A) * ∑' k : ℕ, A ^ k)) :=
    tendsto_const_nhds.mul hconv
  have htele : (fun m : ℕ ↦ (1 - A) * ∑ k ∈ Finset.range m, A ^ k) = fun m : ℕ ↦ 1 - A ^ m :=
    funext (matrix_one_sub_mul_sum_range A)
  have hlim1 : Tendsto (fun m : ℕ ↦ (1 - A) * ∑ k ∈ Finset.range m, A ^ k) atTop (𝓝 1) := by
    rw [htele]
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim0
  have hmul1 : (1 - A) * ∑' k : ℕ, A ^ k = 1 := tendsto_nhds_unique hprod hlim1
  have hmul1_comm : (∑' k : ℕ, A ^ k) * (1 - A) = 1 := by
    have hlim' : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, A ^ k) * (1 - A)) atTop
        (𝓝 ((∑' k : ℕ, A ^ k) * (1 - A))) := hconv.mul tendsto_const_nhds
    have htele' : (fun m : ℕ ↦ (∑ k ∈ Finset.range m, A ^ k) * (1 - A)) =
        fun m : ℕ ↦ 1 - A ^ m := by
      funext m
      have hcomm : Commute (1 - A) (∑ k ∈ Finset.range m, A ^ k) := by
        rw [Commute, SemiconjBy, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← pow_succ, ← pow_succ']
      rw [← hcomm.eq]
      exact matrix_one_sub_mul_sum_range A m
    rw [htele'] at hlim'
    have hlim1' : Tendsto (fun m : ℕ ↦ 1 - A ^ m) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim0
    exact tendsto_nhds_unique hlim' hlim1'
  have hunit : IsUnit (1 - A) :=
    ⟨⟨1 - A, ∑' k : ℕ, A ^ k, hmul1, hmul1_comm⟩, rfl⟩
  have hinv : (1 - A)⁻¹ = ∑' k : ℕ, A ^ k := Matrix.inv_eq_right_inv hmul1
  exact ⟨hunit, hinv ▸ hsum.hasSum⟩

/-- Truncated Neumann error bound under an adapted induced norm: whenever `spectralRadius ℂ A < 1`,
there exists a positive-definite complex vector norm `p : Seminorm ℂ (n → ℂ)` whose induced
operator algebra norm `N := opAlgebraNormOfVecNorm p hp` satisfies `N A < 1`, and for every `m : ℕ`,
`N ((1 - A)⁻¹ - ∑ k ∈ Finset.range (m + 1), A ^ k) ≤ N A ^ (m + 1) / (1 - N A)`. -/
theorem exists_opAlgebraNorm_inv_one_sub_sub_sum_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hρ : spectralRadius ℂ A < 1) :
    ∃ (p : Seminorm ℂ (n → ℂ)) (hp : ∀ x : n → ℂ, p x = 0 → x = 0),
      let N := opAlgebraNormOfVecNorm p hp
      N A < 1 ∧
        ∀ m : ℕ,
          N ((1 - A)⁻¹ - ∑ k ∈ Finset.range (m + 1), A ^ k) ≤
            N A ^ (m + 1) / (1 - N A) := by
  have hgr_lt : (spectralRadius ℂ A).toReal < 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hρ
  let ε : ℝ := (1 - (spectralRadius ℂ A).toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨p, hp, hNA_le⟩ := exists_opAlgebraNorm_le_spectralRadius_add A hε
  let N := opAlgebraNormOfVecNorm p hp
  have hNA_lt : N A < 1 := by
    change opAlgebraNormOfVecNorm p hp A < 1
    dsimp [ε] at hNA_le
    linarith
  have hN1 : N 1 ≤ 1 := opAlgebraNormOfVecNorm_le p hp 1 zero_le_one fun x ↦ by simp
  have hunit : IsUnit (1 - A) := (hasSum_pow_inv_one_sub_of_spectralRadius_lt_one hρ).1
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul_inv : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hinv_decomp : (1 - A)⁻¹ = 1 + A * (1 - A)⁻¹ := by
    have h1 := hmul_inv
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    exact eq_add_of_sub_eq h1
  have hNinv_le : N (1 - A)⁻¹ ≤ 1 / (1 - N A) := by
    have h1 : N (1 - A)⁻¹ ≤ N 1 + N (A * (1 - A)⁻¹) := by
      calc
        N (1 - A)⁻¹ = N (1 + A * (1 - A)⁻¹) := congrArg N hinv_decomp
        _ ≤ N 1 + N (A * (1 - A)⁻¹) := map_add_le_add N 1 (A * (1 - A)⁻¹)
    have h2 : N (A * (1 - A)⁻¹) ≤ N A * N (1 - A)⁻¹ := map_mul_le_mul N A (1 - A)⁻¹
    have h3 : (1 - N A) * N (1 - A)⁻¹ ≤ 1 := by linarith
    exact (le_div_iff₀' (sub_pos.mpr hNA_lt)).mpr h3
  have hNpow : ∀ k : ℕ, N (A ^ (k + 1)) ≤ N A ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ A (k + 1), pow_succ (N A) (k + 1)]
      exact (map_mul_le_mul N (A ^ (k + 1)) A).trans
        (mul_le_mul_of_nonneg_right ih (apply_nonneg N A))
  refine ⟨p, hp, hNA_lt, fun m ↦ ?_⟩
  have hdiff : (1 - A)⁻¹ - ∑ k ∈ Finset.range (m + 1), A ^ k = (1 - A)⁻¹ * A ^ (m + 1) := by
    calc
      (1 - A)⁻¹ - ∑ k ∈ Finset.range (m + 1), A ^ k
          = (1 - A)⁻¹ * (1 - (1 - A) * ∑ k ∈ Finset.range (m + 1), A ^ k) := by
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
      _ = (1 - A)⁻¹ * (1 - (1 - A ^ (m + 1))) := by
            rw [matrix_one_sub_mul_sum_range A (m + 1)]
      _ = (1 - A)⁻¹ * A ^ (m + 1) := by rw [sub_sub_cancel]
  rw [hdiff]
  calc
    N ((1 - A)⁻¹ * A ^ (m + 1))
        ≤ N (1 - A)⁻¹ * N (A ^ (m + 1)) := map_mul_le_mul N (1 - A)⁻¹ (A ^ (m + 1))
    _ ≤ (1 / (1 - N A)) * N A ^ (m + 1) :=
        mul_le_mul hNinv_le (hNpow m) (apply_nonneg N _) (by positivity)
    _ = N A ^ (m + 1) / (1 - N A) := by ring

end PowerSeriesConvergence

/-! ### 4. Nontrivial Witnesses Separating Spectral Radius from Standard Norms -/

section Witnesses

open scoped Matrix.Norms.Operator in
/-- **Nilpotent witness with `ρ(A) = 0` and `‖A‖ = 2 > 1`**: for
`A = Matrix.of ![![0, 2], ![0, 0]]`, `A ^ 2 = 0`, `spectralRadius ℂ A = 0 < 1`, `‖A‖ = 2 > 1`,
`IsConvergentMatrix A`, yet an adapted induced norm satisfies `N A < 1` and `(1 - A)⁻¹ = 1 + A`. -/
theorem exists_sheared_nilpotent_spectralRadius_zero_norm_gt_one :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 2], ![0, 0]]
    A ^ 2 = 0 ∧ spectralRadius ℂ A = 0 ∧ 1 < ‖A‖ ∧ IsConvergentMatrix A ∧
      IsUnit (1 - A) ∧ (1 - A)⁻¹ = 1 + A ∧
      ∃ (p : Seminorm ℂ (Fin 2 → ℂ)) (hp : ∀ x : Fin 2 → ℂ, p x = 0 → x = 0),
        opAlgebraNormOfVecNorm p hp A < 1 := by
  intro A
  have hA2 : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hspec : spectralRadius ℂ A = 0 := by
    have hpow0 : spectralRadius ℂ A ^ 2 = 0 := by
      have hsq : spectralRadius ℂ (A ^ 2) = spectralRadius ℂ A ^ 2 := by
        rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius,
          gelfandRadius_pow, ENNReal.ofReal_pow (gelfandRadius_nonneg A)]
      rw [← hsq, hA2, spectrum.spectralRadius_zero]
    exact pow_eq_zero_iff (by norm_num) |>.mp hpow0
  have hnorm : 1 < ‖A‖ := by
    have h01 := Matrix.norm_apply_le_linfty_opNorm A 0 1
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
    linarith
  have hρ : spectralRadius ℂ A < 1 := by rw [hspec]; exact zero_lt_one
  have hconv : IsConvergentMatrix A := (isConvergentMatrix_iff_spectralRadius_lt_one A).mpr hρ
  have hinv : (1 - A)⁻¹ = 1 + A := by
    apply Matrix.inv_eq_right_inv
    have hmul : (1 - A) * (1 + A) = 1 - A ^ 2 := by
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, pow_two]
      noncomm_ring
    rw [hmul, hA2, sub_zero]
  obtain ⟨p, hp, hN_lt, _⟩ := exists_opAlgebraNorm_inv_one_sub_sub_sum_le hρ
  exact ⟨hA2, hspec, hnorm, hconv, (hasSum_pow_inv_one_sub_of_spectralRadius_lt_one hρ).1, hinv,
    p, hp, hN_lt⟩

open scoped Matrix.Norms.Operator in
/-- **Non-nilpotent contraction witness with `0 < ρ(A) < 1 < ‖A‖`**: for
`A = Matrix.of ![![1 / 2, 2], ![0, 1 / 4]]`, `spectralRadius ℂ A = 1 / 2 < 1` and `‖A‖ = 5 / 2 > 1`,
so `A^k → 0` and `(1 - A)⁻¹ = ∑' k, A^k` even though standard norm criteria `‖A‖ < 1` fail. -/
theorem exists_sheared_contraction_spectralRadius_lt_one_norm_gt_one :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 2, 2], ![0, 1 / 4]]
    spectralRadius ℂ A = (1 / 2 : ℝ≥0) ∧ spectralRadius ℂ A < 1 ∧ 1 < ‖A‖ ∧
      IsConvergentMatrix A ∧ IsUnit (1 - A) ∧ HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  intro A
  have hchar : A.charpoly = (X - C (1 / 2 : ℂ)) * (X - C (1 / 4 : ℂ)) := by
    rw [Matrix.charpoly_fin_two]
    have htr : A.trace = (3 / 4 : ℂ) := by
      simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdet : A.det = (1 / 8 : ℂ) := by
      simp [A, Matrix.det_fin_two]; norm_num
    rw [htr, hdet]
    rw [show (3 / 4 : ℂ) = 1 / 2 + 1 / 4 by norm_num,
      show (1 / 8 : ℂ) = (1 / 2) * (1 / 4) by norm_num, map_add, map_mul]
    ring
  have hspec_eq : spectrum ℂ A = {1 / 2, 1 / 4} := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = A.charpoly.eval z := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [hdet, hchar, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
      sub_eq_zero]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsr : spectralRadius ℂ A = (1 / 2 : ℝ≥0) := by
    rw [spectralRadius_eq_of_unital, hspec_eq]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun z hz ↦ ?_
      rcases hz with rfl | rfl
      · simp [ENNReal.coe_nnreal_eq]
      · norm_num [ENNReal.coe_nnreal_eq]
    · have h12 : (1 / 2 : ℂ) ∈ ({1 / 2, 1 / 4} : Set ℂ) := by simp
      simpa [ENNReal.coe_nnreal_eq] using
        le_iSup₂ (f := fun z (_ : z ∈ ({1 / 2, 1 / 4} : Set ℂ)) ↦ (‖z‖₊ : ℝ≥0∞)) (1 / 2 : ℂ) h12
  have hρ : spectralRadius ℂ A < 1 := by
    rw [hsr]
    norm_cast
    norm_num
  have hnorm : 1 < ‖A‖ := by
    have h01 := Matrix.norm_apply_le_linfty_opNorm A 0 1
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
    linarith
  obtain ⟨hunit, hsum⟩ := hasSum_pow_inv_one_sub_of_spectralRadius_lt_one hρ
  exact ⟨hsr, hρ, hnorm, (isConvergentMatrix_iff_spectralRadius_lt_one A).mpr hρ, hunit, hsum⟩

open scoped Matrix.Norms.Operator in
/-- **Sharpness witness at `ρ(A) = 1`**: for `A = Matrix.of ![![1, 1], ![0, 1]]`,
`spectralRadius ℂ A = 1`, `¬ IsConvergentMatrix A`, and `¬ Summable (fun k : ℕ ↦ A ^ k)`. -/
theorem exists_sheared_jordan_block_divergent_pow :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    spectralRadius ℂ A = 1 ∧ ¬ IsConvergentMatrix A ∧ ¬ Summable (fun k : ℕ ↦ A ^ k) := by
  intro A
  have hchar : A.charpoly = (X - 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two]
    have htr : A.trace = 2 := by simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdet : A.det = 1 := by simp [A, Matrix.det_fin_two]
    rw [htr, hdet]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, C_add, C_1]
    ring
  have hspec_eq : spectrum ℂ A = {1} := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = A.charpoly.eval z := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [hdet, hchar, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sq_eq_zero_iff, sub_eq_zero]
    simp
  have hsr : spectralRadius ℂ A = 1 := by
    rw [spectralRadius_eq_of_unital, hspec_eq]
    simp
  have hnot_lt : ¬ spectralRadius ℂ A < 1 := by rw [hsr]; exact lt_irrefl 1
  exact ⟨hsr, mt (isConvergentMatrix_iff_spectralRadius_lt_one A).mp hnot_lt,
    mt (summable_pow_iff_spectralRadius_lt_one A).mp hnot_lt⟩

end Witnesses

end

end Papers.arxiv_2404_06061

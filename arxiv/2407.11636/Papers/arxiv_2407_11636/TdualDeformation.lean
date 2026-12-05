module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bielli, Christian Ferko, Liam
   Smith, Gabriele Tartaglino-Mazzucchelli, "T-Duality and $T \overline{T}$-like Deformations of
   Sigma Models", arXiv:2407.11636 (v2), https://arxiv.org/abs/2407.11636. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11636.AFSMAndGauging
public import Papers.arxiv_2407_11636.AbelianTDuality

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Deformation of Non-Abelian T-Dual Sigma Models

Formalization of Section IV of Bielli, Ferko, Smith, and Tartaglino-Mazzucchelli
(`arXiv:2407.11636v2`, `arxiv_v2.tex`), verified under standard
Lean axioms:

1. **Field redefinition & operator identities (`Eq. (18)`)**: `fieldRedefPlus`,
   `fieldRedefMinus`, `opSq`, `opSqInv`, and symmetric/skew-adjoint trace identities.
2. **Transformed T-dual AFSM & undeformed recovery (`Eqs. (19)–(21)`)**: `redefinedNu`,
   `redefinedTDualLagrangian`, `afsmNu_eq_redefinedNu`, `tdualAFSMLagrangian_fieldRedef_eq`,
   auxiliary EOM, and `redefinedTDualLagrangian_zero_onShell_eq_undeformedTDual`.
3. **Hilbert stress tensor, repaired `Eqs. (22)–(23)`, & Case-1 disproofs**:
   `covariantRedefinedTDualLagrangian`, `tdualHilbertStress`, `tdualStressTrace_eq`,
   `tdualStressSq_eq`, `tdualStressSq_zero_eq`, `literalEq22_false`, and `literalEq23b_false`.
4. **Commutativity square & `SO(3)` witness**: `nonAbelian_ttbar_commutes_up_to_fieldRedef`
   and `exists_nondegenerate_tdual_deformation_witness`.

Source: `arxiv_v2.tex:909-970` (`\label{secIV}`, Eqs. (18)--(23):
`\label{field-redefined-dual-lagrangian}`).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff GroupLieAlgebra Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_11636

/-! ### 1. Field Redefinition Eq. (18) and Adjoint Operator Identities -/

section FieldRedefinitionAndOperators

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Field redefinition $v_+ := -(1 - \mathrm{ad}_X)^{-1} \tilde{v}_+$ (Eq. (18), `+` branch). -/
def fieldRedefPlus (opMinusInv : gAlg →L[ℝ] gAlg) (vtildeP : gAlg) : gAlg :=
  -(opMinusInv vtildeP)
/-- Definitional formula for `fieldRedefPlus`. -/
theorem fieldRedefPlus_def (opMinusInv : gAlg →L[ℝ] gAlg) (vtildeP : gAlg) :
    fieldRedefPlus opMinusInv vtildeP = -(opMinusInv vtildeP) := by rw [fieldRedefPlus]
/-- Pointwise evaluation of `fieldRedefPlus`. -/
@[simp, grind =] theorem fieldRedefPlus_apply (opMinusInv : gAlg →L[ℝ] gAlg) (vtildeP : gAlg) :
    fieldRedefPlus opMinusInv vtildeP = -(opMinusInv vtildeP) := by rw [fieldRedefPlus_def]

/-- Field redefinition $v_- := +(1 + \mathrm{ad}_X)^{-1} \tilde{v}_-$ (Eq. (18), `-` branch). -/
def fieldRedefMinus (opPlusInv : gAlg →L[ℝ] gAlg) (vtildeM : gAlg) : gAlg :=
  opPlusInv vtildeM
/-- Definitional formula for `fieldRedefMinus`. -/
theorem fieldRedefMinus_def (opPlusInv : gAlg →L[ℝ] gAlg) (vtildeM : gAlg) :
    fieldRedefMinus opPlusInv vtildeM = opPlusInv vtildeM := by rw [fieldRedefMinus]
/-- Pointwise evaluation of `fieldRedefMinus`. -/
@[simp, grind =] theorem fieldRedefMinus_apply (opPlusInv : gAlg →L[ℝ] gAlg) (vtildeM : gAlg) :
    fieldRedefMinus opPlusInv vtildeM = opPlusInv vtildeM := by rw [fieldRedefMinus_def]

/-- Two-sided inverse $(1 - \mathrm{ad}_X^2)^{-1} =
(1 - \mathrm{ad}_X)^{-1}(1 + \mathrm{ad}_X)^{-1}$. -/
def opSqInv (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg) : gAlg →L[ℝ] gAlg :=
  opMinusInv * opPlusInv
/-- Definitional formula for `opSqInv`. -/
theorem opSqInv_def (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg) :
    opSqInv opPlusInv opMinusInv = opMinusInv * opPlusInv := by rw [opSqInv]
/-- Pointwise evaluation of `opSqInv`. -/
@[simp, grind =] theorem opSqInv_apply (opPlusInv opMinusInv : gAlg →L[ℝ] gAlg) (Y : gAlg) :
    opSqInv opPlusInv opMinusInv Y = opMinusInv (opPlusInv Y) := by rw [opSqInv_def]; rfl

section OperatorAlgebra

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- Linear operator $1 - \mathrm{ad}_X^2$ on `GroupLieAlgebra I G`. -/
def opSq (X : gAlg) : gAlg →L[ℝ] gAlg :=
  ContinuousLinearMap.id ℝ gAlg - (adOp X).comp (adOp X)
/-- Definitional formula for `opSq`. -/
theorem opSq_def (X : gAlg) :
    opSq X = ContinuousLinearMap.id ℝ gAlg - (adOp X).comp (adOp X) := by rw [opSq]
/-- Pointwise evaluation of `opSq`. -/
@[simp, grind =] theorem opSq_apply (X Y : gAlg) :
    opSq X Y = Y - ⁅X, ⁅X, Y⁆⁆ := by simp [opSq_def]

/-- Inverse of `fieldRedefPlus`: $\tilde{v}_+ = -(1 - \mathrm{ad}_X) v_+$. -/
theorem opMinus_fieldRedefPlus {X : gAlg} (hm : IsUnit (opMinus X)) (vtildeP : gAlg) :
    -(opMinus X (fieldRedefPlus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)) = vtildeP := by
  rw [fieldRedefPlus_def, map_neg, neg_neg]
  exact DFunLike.congr_fun hm.unit.mul_inv vtildeP

/-- Left inverse of `fieldRedefPlus` on $v_+$. -/
theorem fieldRedefPlus_opMinus {X : gAlg} (hm : IsUnit (opMinus X)) (vp : gAlg) :
    fieldRedefPlus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) (-(opMinus X vp)) = vp := by
  rw [fieldRedefPlus_def, map_neg, neg_neg]
  exact DFunLike.congr_fun hm.unit.inv_mul vp

/-- Inverse of `fieldRedefMinus`: $\tilde{v}_- = (1 + \mathrm{ad}_X) v_-$. -/
theorem opPlus_fieldRedefMinus {X : gAlg} (hp : IsUnit (opPlus X)) (vtildeM : gAlg) :
    opPlus X (fieldRedefMinus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM) = vtildeM := by
  rw [fieldRedefMinus_def]
  exact DFunLike.congr_fun hp.unit.mul_inv vtildeM

/-- Left inverse of `fieldRedefMinus` on $v_-$. -/
theorem fieldRedefMinus_opPlus {X : gAlg} (hp : IsUnit (opPlus X)) (vm : gAlg) :
    fieldRedefMinus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (opPlus X vm) = vm := by
  rw [fieldRedefMinus_def]
  exact DFunLike.congr_fun hp.unit.inv_mul vm

/-- Factorization $(1 - \mathrm{ad}_X)(1 + \mathrm{ad}_X) = 1 - \mathrm{ad}_X^2$. -/
theorem opMinus_mul_opPlus (X : gAlg) : opMinus X * opPlus X = opSq X := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  ext Y; simp only [mul_apply_eq_comp, opMinus_apply, opPlus_apply, opSq_apply, map_add]; abel

/-- Factorization $(1 + \mathrm{ad}_X)(1 - \mathrm{ad}_X) = 1 - \mathrm{ad}_X^2$. -/
theorem opPlus_mul_opMinus (X : gAlg) : opPlus X * opMinus X = opSq X := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  ext Y; simp only [mul_apply_eq_comp, opMinus_apply, opPlus_apply, opSq_apply, map_sub]; abel

private lemma commute_units_inv {R : Type*} [Ring R] {a b : R} (hc : Commute a b)
    (hb : IsUnit b) : Commute a (↑hb.unit⁻¹ : R) := by
  have h1 : (↑hb.unit⁻¹ : R) * b = 1 := hb.unit.inv_mul
  have h2 : b * (↑hb.unit⁻¹ : R) = 1 := hb.unit.mul_inv
  calc a * (↑hb.unit⁻¹ : R)
      = ((↑hb.unit⁻¹ : R) * b) * (a * (↑hb.unit⁻¹ : R)) := by rw [h1, one_mul]
    _ = (↑hb.unit⁻¹ : R) * (b * a) * (↑hb.unit⁻¹ : R) := by simp only [mul_assoc]
    _ = (↑hb.unit⁻¹ : R) * (a * b) * (↑hb.unit⁻¹ : R) := by rw [hc.eq]
    _ = (↑hb.unit⁻¹ : R) * a * (b * (↑hb.unit⁻¹ : R)) := by simp only [mul_assoc]
    _ = (↑hb.unit⁻¹ : R) * a := by rw [h2, mul_one]

/-- `opPlus X` commutes with `adOp X`. -/
theorem commute_opPlus_adOp (X : gAlg) : Commute (opPlus X) (adOp X) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  ext Y; simp [mul_apply_eq_comp, lie_add]

/-- `opMinus X` commutes with `adOp X`. -/
theorem commute_opMinus_adOp (X : gAlg) : Commute (opMinus X) (adOp X) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  ext Y; simp [mul_apply_eq_comp, lie_sub]

/-- `opPlus X` commutes with `opMinus X`. -/
theorem commute_opPlus_opMinus (X : gAlg) : Commute (opPlus X) (opMinus X) :=
  (opPlus_mul_opMinus X).trans (opMinus_mul_opPlus X).symm

/-- `(1 + ad_X)⁻¹` and `(1 - ad_X)⁻¹` commute. -/
theorem commute_opPlusInv_opMinusInv {X : gAlg} (hp : IsUnit (opPlus X))
    (hm : IsUnit (opMinus X)) :
    Commute (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) :=
  commute_units_inv (commute_units_inv (commute_opPlus_opMinus X).symm hp).symm hm

/-- `opSqInv` equals `(1 + ad_X)⁻¹ * (1 - ad_X)⁻¹`. -/
theorem opSqInv_eq_mul_comm {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) =
      (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) * (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) :=
  (commute_opPlusInv_opMinusInv hp hm).eq.symm

/-- Right inverse `opSq X * opSqInv = 1`. -/
theorem opSq_mul_opSqInv {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    opSq X * opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) = 1 := by
  have hp_mul : opPlus X * (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) = 1 := hp.unit.mul_inv
  have hm_mul : opMinus X * (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) = 1 := hm.unit.mul_inv
  rw [opSqInv_def, ← opPlus_mul_opMinus X, mul_assoc, ← mul_assoc (opMinus X), hm_mul,
    one_mul, hp_mul]

/-- Left inverse `opSqInv * opSq X = 1`. -/
theorem opSqInv_mul_opSq {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) * opSq X = 1 := by
  have hp_inv : (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) * opPlus X = 1 := hp.unit.inv_mul
  have hm_inv : (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) * opMinus X = 1 := hm.unit.inv_mul
  calc opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) * opSq X
      = (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) *
          ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) * (opPlus X * opMinus X)) := by
          rw [opSqInv_def, ← opPlus_mul_opMinus X, mul_assoc]
    _ = (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) *
          (((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) * opPlus X) * opMinus X) := by
          rw [mul_assoc (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg)]
    _ = 1 := by rw [hp_inv, one_mul, hm_inv]

/-- Invertibility of $1 - \mathrm{ad}_X^2$ when $1 \pm \mathrm{ad}_X$ are units. -/
theorem isUnit_opSq {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    IsUnit (opSq X) :=
  ⟨⟨opSq X, opSqInv (↑hp.unit⁻¹) (↑hm.unit⁻¹), opSq_mul_opSqInv hp hm, opSqInv_mul_opSq hp hm⟩, rfl⟩

/-- `opSqInv` commutes with `adOp X`. -/
theorem commute_opSqInv_adOp {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    Commute (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)) (adOp X) := by
  rw [opSqInv_def]
  exact (commute_units_inv (commute_opMinus_adOp X).symm hm).symm.mul_left
    (commute_units_inv (commute_opPlus_adOp X).symm hp).symm

/-- `(1 - ad_X)⁻¹ = (1 + ad_X) (1 - ad_X^2)⁻¹`. -/
theorem opPlus_mul_opSqInv {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    opPlus X * opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) =
      (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) := by
  have hp_mul : opPlus X * (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) = 1 := hp.unit.mul_inv
  rw [opSqInv_eq_mul_comm hp hm, ← mul_assoc, hp_mul, one_mul]

/-- Splitting $(1 - \mathrm{ad}_X)^{-1} = (1 - \mathrm{ad}_X^2)^{-1} +
$\mathrm{ad}_X (1 - \mathrm{ad}_X^2)^{-1}$. -/
theorem opMinusInv_eq_opSqInv_add {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) :
    (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) =
      opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) +
        adOp X * opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) := by
  let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
  calc (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
      = opPlus X * opSqI := (opPlus_mul_opSqInv hp hm).symm
    _ = (ContinuousLinearMap.id ℝ gAlg + adOp X) * opSqI := congrArg (· * opSqI) (opPlus_def X)
    _ = ContinuousLinearMap.id ℝ gAlg * opSqI + adOp X * opSqI := add_mul _ _ _
    _ = opSqI + adOp X * opSqI := rfl

/-- Algebraic identity $(2 (1 - \mathrm{ad}_X)^{-1} - 1)(1 + \mathrm{ad}_X)^{-2} =
(1 - \mathrm{ad}_X^2)^{-1}$. -/
theorem two_mul_opMinusInv_sub_one_mul_sq {X : gAlg} (hp : IsUnit (opPlus X))
    (hm : IsUnit (opMinus X)) :
    ((2 : ℝ) • (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) - 1) *
        ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) * (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg)) =
      opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) := by
  have hp_mul : opPlus X * (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) = 1 := hp.unit.mul_inv
  have hm_inv : (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) * opMinus X = 1 := hm.unit.inv_mul
  have hsum : opPlus X + opMinus X = (2 : ℝ) • (1 : gAlg →L[ℝ] gAlg) := by
    ext Y; simp only [add_apply, opPlus_apply, opMinus_apply, smul_apply, one_apply_eq_self]
    module
  have hdiff : (2 : ℝ) • (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) - 1 =
      (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) * opPlus X := by
    have hmul := congrArg ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) * ·) hsum
    rw [mul_add, hm_inv, mul_smul_comm, mul_one] at hmul
    exact (eq_sub_of_add_eq hmul).symm
  rw [hdiff, mul_assoc, ← mul_assoc (opPlus X), hp_mul, one_mul, opSqInv_def]

/-- Adjoint identity $\mathrm{tr}((1 + \mathrm{ad}_X)^{-1} Y, Z) =
$\mathrm{tr}(Y, (1 - \mathrm{ad}_X)^{-1} Z)$. -/
theorem trBilin_opPlusInv_left {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (Y Z : gAlg) :
    trBilin ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) Z =
      trBilin Y ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) := by
  have hY : opPlus X ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) = Y := DFunLike.congr_fun hp.unit.mul_inv Y
  have hZ : opMinus X ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) = Z := DFunLike.congr_fun hm.unit.mul_inv Z
  calc trBilin ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) Z
      = trBilin ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Y)
          (opMinus X ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z)) := by rw [hZ]
    _ = trBilin (opPlus X ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Y)) ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) :=
          (trBilin_opPlus_left X _ _).symm
    _ = trBilin Y ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) := by rw [hY]

/-- Adjoint identity $\mathrm{tr}((1 - \mathrm{ad}_X)^{-1} Y, Z) =
$\mathrm{tr}(Y, (1 + \mathrm{ad}_X)^{-1} Z)$. -/
theorem trBilin_opMinusInv_left {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (Y Z : gAlg) :
    trBilin ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) Z =
      trBilin Y ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) := by
  have hY : opMinus X ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) = Y := DFunLike.congr_fun hm.unit.mul_inv Y
  have hZ : opPlus X ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) = Z := DFunLike.congr_fun hp.unit.mul_inv Z
  calc trBilin ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) Z
      = trBilin ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y)
          (opPlus X ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Z)) := by rw [hZ]
    _ = trBilin (opMinus X ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y)) ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) :=
          (trBilin_opMinus_left X _ _).symm
    _ = trBilin Y ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) := by rw [hY]

/-- Symmetry of $(1 - \mathrm{ad}_X^2)^{-1}$ under `trBilin`. -/
theorem trBilin_opSqInv_symm {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (Y Z : gAlg) :
    trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y) Z =
      trBilin Y (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z) := by
  rw [opSqInv_apply, trBilin_opMinusInv_left hp hm, trBilin_opPlusInv_left hp hm, ← opSqInv_apply]

/-- Skew-adjointness of $\mathrm{ad}_X$ under `trBilin`. -/
theorem trBilin_adOp_left {trBilin : TrB} [IsInvariantTrace I G trBilin] (X Y Z : gAlg) :
    trBilin (adOp X Y) Z = -trBilin Y (adOp X Z) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  rw [adOp_apply, adOp_apply, ← lie_skew X Y, map_neg, neg_apply, trBilin_lie_assoc]

/-- Skew-adjointness of $\mathrm{ad}_X (1 - \mathrm{ad}_X^2)^{-1}$ under `trBilin`. -/
theorem trBilin_adOp_opSqInv_skew {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (Y Z : gAlg) :
    trBilin (adOp X (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Y)) Z =
      -trBilin Y
        (adOp X (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) Z)) := by
  rw [trBilin_adOp_left, trBilin_opSqInv_symm hp hm]
  have hc := DFunLike.congr_fun (commute_opSqInv_adOp hp hm).eq Z
  exact congrArg (fun w ↦ -trBilin Y w) hc

end OperatorAlgebra

end FieldRedefinitionAndOperators

/-! ### 2. Transformed T-Dual Lagrangian Eq. (19), $\tilde{\nu}$ Eq. (20), and Recovery Eq. (21) -/

section RedefinedTDualLagrangian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Quartic auxiliary invariant $\tilde{\nu} := \mathrm{tr}(\tilde{v}_+(1-\mathrm{ad}_X^2)^{-1}
\tilde{v}_+)\,\mathrm{tr}(\tilde{v}_-(1-\mathrm{ad}_X^2)^{-1}\tilde{v}_-)$ (Eq. (20)). -/
def redefinedNu (trBilin : TrB) (opSqInv : gAlg →L[ℝ] gAlg) (vtildeP vtildeM : gAlg) : ℝ :=
  trBilin vtildeP (opSqInv vtildeP) * trBilin vtildeM (opSqInv vtildeM)
/-- Definitional formula for `redefinedNu`. -/
theorem redefinedNu_def (trBilin : TrB) (opSqInv : gAlg →L[ℝ] gAlg) (vtildeP vtildeM : gAlg) :
    redefinedNu trBilin opSqInv vtildeP vtildeM =
      trBilin vtildeP (opSqInv vtildeP) * trBilin vtildeM (opSqInv vtildeM) := by
  rw [redefinedNu]

/-- Field-redefined non-Abelian T-dual AFSM Lagrangian $\tilde{\mathcal{L}}$ (Eq. (19)). -/
def redefinedTDualLagrangian (trBilin : TrB) (Efn : ℝ → ℝ)
    (opSqInv adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg) : ℝ :=
  (1 / 2 : ℝ) * trBilin dXp (opSqInv dXm) + (1 / 2 : ℝ) * trBilin dXp (adX (opSqInv dXm)) +
    trBilin vtildeP (opSqInv dXm) + trBilin dXp (opSqInv vtildeM) +
    trBilin vtildeP (opSqInv vtildeM) + Efn (redefinedNu trBilin opSqInv vtildeP vtildeM)
/-- Definitional formula for `redefinedTDualLagrangian`. -/
theorem redefinedTDualLagrangian_def (trBilin : TrB) (Efn : ℝ → ℝ)
    (opSqInv adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg) :
    redefinedTDualLagrangian trBilin Efn opSqInv adX dXp dXm vtildeP vtildeM =
      (1 / 2 : ℝ) * trBilin dXp (opSqInv dXm) + (1 / 2 : ℝ) * trBilin dXp (adX (opSqInv dXm)) +
        trBilin vtildeP (opSqInv dXm) + trBilin dXp (opSqInv vtildeM) +
        trBilin vtildeP (opSqInv vtildeM) + Efn (redefinedNu trBilin opSqInv vtildeP vtildeM) := by
  rw [redefinedTDualLagrangian]

/-- Undeformed T-dual PCM Lagrangian (Eq. (21), `arxiv_v2.tex:938-940`). -/
def undeformedTDualPCMLagrangian (trBilin : TrB) (opSqInv adX : gAlg →L[ℝ] gAlg)
    (dXp dXm : gAlg) : ℝ :=
  -(1 / 2 : ℝ) * (trBilin dXm (opSqInv dXp) + trBilin dXm (adX (opSqInv dXp)))
/-- Definitional formula for `undeformedTDualPCMLagrangian`. -/
theorem undeformedTDualPCMLagrangian_def (trBilin : TrB) (opSqInv adX : gAlg →L[ℝ] gAlg)
    (dXp dXm : gAlg) :
    undeformedTDualPCMLagrangian trBilin opSqInv adX dXp dXm =
      -(1 / 2 : ℝ) * (trBilin dXm (opSqInv dXp) + trBilin dXm (adX (opSqInv dXp))) := by
  rw [undeformedTDualPCMLagrangian]

section RedefinedEquivalences

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- Invariance of the quartic auxiliary scalar $\nu = \tilde{\nu}$ under Eq. (18) (Eq. (20)). -/
theorem afsmNu_eq_redefinedNu {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (vtildeP vtildeM : gAlg) :
    afsmNu trBilin (fieldRedefPlus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)
        (fieldRedefMinus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM) =
      redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM := by
  simp only [afsmNu_def, redefinedNu_def, fieldRedefPlus_def, fieldRedefMinus_def, map_neg,
    neg_apply, neg_neg, trBilin_opMinusInv_left hp hm, trBilin_opPlusInv_left hp hm,
    opSqInv_eq_mul_comm hp hm, mul_apply_eq_comp]
  exact congrArg
    (fun w ↦ trBilin vtildeP
      ((↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)) *
      trBilin vtildeM w)
    (DFunLike.congr_fun (commute_opPlusInv_opMinusInv hp hm).eq.symm vtildeM)

/-- Substituting Eq. (18) into `tdualAFSMLagrangian` yields `redefinedTDualLagrangian`
(Eq. (19)). -/
theorem tdualAFSMLagrangian_fieldRedef_eq {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (dXp dXm vtildeP vtildeM : gAlg) :
    tdualAFSMLagrangian trBilin Efn (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXp dXm
        (fieldRedefPlus (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)
        (fieldRedefMinus (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM) =
      redefinedTDualLagrangian trBilin Efn
        (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        (adOp X) dXp dXm vtildeP vtildeM := by
  let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹
  let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
  let opSqI := opSqInv opPInv opMInv
  rw [tdualAFSMLagrangian_def, redefinedTDualLagrangian_def, afsmNu_eq_redefinedNu hp hm,
    fieldRedefPlus_def, fieldRedefMinus_def]
  have h1 : trBilin dXp ((↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) dXm) =
      trBilin dXp (opSqI dXm) + trBilin dXp (adOp X (opSqI dXm)) := by
    rw [opMinusInv_eq_opSqInv_add hp hm]; simp [opSqI, opPInv, opMInv]
  have h2 : trBilin (opMInv vtildeP) (opMInv dXm) = trBilin vtildeP (opSqI dXm) := by
    rw [trBilin_opMinusInv_left hp hm]
    exact congrArg (trBilin vtildeP) (DFunLike.congr_fun (opSqInv_eq_mul_comm hp hm).symm dXm)
  have h3 : trBilin dXp (opMInv (opPInv vtildeM)) = trBilin dXp (opSqI vtildeM) := rfl
  have h4a : trBilin (opMInv vtildeP) (opMInv (opPInv vtildeM)) =
      trBilin vtildeP ((opPInv * (opMInv * opPInv)) vtildeM) := by
    rw [trBilin_opMinusInv_left hp hm]; rfl
  have h4b : trBilin (opMInv vtildeP) (opPInv vtildeM) =
      trBilin vtildeP ((opPInv * opPInv) vtildeM) := by
    rw [trBilin_opMinusInv_left hp hm]; rfl
  have h4c : 2 * trBilin vtildeP ((opPInv * (opMInv * opPInv)) vtildeM) -
      trBilin vtildeP ((opPInv * opPInv) vtildeM) = trBilin vtildeP (opSqI vtildeM) := by
    have hop : ((2 : ℝ) • (opPInv * (opMInv * opPInv)) - opPInv * opPInv) vtildeM =
        opSqI vtildeM := by
      have hcomm : opPInv * (opMInv * opPInv) = opMInv * (opPInv * opPInv) := by
        rw [← mul_assoc, (commute_opPlusInv_opMinusInv hp hm).eq, mul_assoc]
      refine DFunLike.congr_fun ?_ vtildeM
      calc (2 : ℝ) • (opPInv * (opMInv * opPInv)) - opPInv * opPInv
          = ((2 : ℝ) • opMInv) * (opPInv * opPInv) - 1 * (opPInv * opPInv) := by
              rw [hcomm, smul_mul_assoc, one_mul]
        _ = ((2 : ℝ) • opMInv - 1) * (opPInv * opPInv) := (sub_mul _ _ _).symm
        _ = opSqI := two_mul_opMinusInv_sub_one_mul_sq hp hm
    rw [← hop, sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul]
  have hneg : dXp - (2 : ℝ) • -(opMInv vtildeP) = dXp + (2 : ℝ) • opMInv vtildeP := by module
  rw [hneg]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply]
  rw [h1, h2, h3, h4a, h4b]; linarith [h4c]

/-- Fréchet derivative of `redefinedTDualLagrangian` with respect to
$(\tilde{v}_+, \tilde{v}_-)$. -/
theorem hasFDerivAt_redefinedTDualLagrangian_aux {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (hE : HasDerivAt Efn dE
      (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM)) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    HasFDerivAt
      (fun p : gAlg × gAlg ↦
        redefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm p.1 p.2)
      ((trBilin.flip (opSqI (dXm + vtildeM +
          (2 * dE * trBilin vtildeM (opSqI vtildeM)) • vtildeP))).comp
          (ContinuousLinearMap.fst ℝ gAlg gAlg) +
        (trBilin.flip (opSqI (dXp + vtildeP +
          (2 * dE * trBilin vtildeP (opSqI vtildeP)) • vtildeM))).comp
          (ContinuousLinearMap.snd ℝ gAlg gAlg)) (vtildeP, vtildeM) := by
  intro opSqI
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg; let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  let Bop : gAlg →L[ℝ] gAlg →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp trBilin (ContinuousLinearMap.id ℝ gAlg) opSqI
  have hBop_apply (a b : gAlg) : Bop a b = trBilin a (opSqI b) := rfl
  have hBop_symm (a b : gAlg) : trBilin a (opSqI b) = trBilin b (opSqI a) :=
    (trBilin_opSqInv_symm hp hm a b).symm.trans (trBilin_symm _ _)
  have h5 := hE.comp_hasFDerivAt (vtildeP, vtildeM)
    ((((Bop.isBoundedBilinearMap.hasFDerivAt (vtildeP, vtildeP)).comp (vtildeP, vtildeM)
        (fst.hasFDerivAt.prodMk fst.hasFDerivAt)).mul
      ((Bop.isBoundedBilinearMap.hasFDerivAt (vtildeM, vtildeM)).comp (vtildeP, vtildeM)
        (snd.hasFDerivAt.prodMk snd.hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ redefinedNu_def trBilin opSqI p.1 p.2))
  let c0 := (1 / 2 : ℝ) * trBilin dXp (opSqI dXm) + (1 / 2 : ℝ) * trBilin dXp (adX (opSqI dXm))
  refine ((((((hasFDerivAt_const (𝕜 := ℝ) c0 (vtildeP, vtildeM)).fun_add
    ((Bop.flip dXm).hasFDerivAt.comp (vtildeP, vtildeM) fst.hasFDerivAt)).fun_add
    ((Bop dXp).hasFDerivAt.comp (vtildeP, vtildeM) snd.hasFDerivAt)).fun_add
    (Bop.isBoundedBilinearMap.hasFDerivAt (vtildeP, vtildeM))).fun_add h5).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ by
      have hfst : fst p = p.1 := rfl
      have hsnd : snd p = p.2 := rfl
      simp only [redefinedTDualLagrangian_def, c0, Function.comp_apply,
        ContinuousLinearMap.flip_apply, hBop_apply, hfst, hsnd])).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
  simp only [add_apply, zero_add, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply, smul_apply, smul_eq_mul,
    map_add, map_smul, hBop_apply, fst, snd]
  rw [hBop_symm dXp δ₂, hBop_symm vtildeP δ₂, hBop_symm vtildeM δ₂, hBop_symm vtildeP δ₁]
  ring

private lemma pair_opSqI_flip_eq_zero_iff {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (a b : gAlg) :
    (trBilin.flip (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) a)).comp
        (ContinuousLinearMap.fst ℝ gAlg gAlg) +
      (trBilin.flip (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) b)).comp
        (ContinuousLinearMap.snd ℝ gAlg gAlg) = 0 ↔
      a = 0 ∧ b = 0 := by
  let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
  have hinj {u : gAlg} (hu : ∀ δ : gAlg, trBilin δ (opSqI u) = 0) : u = 0 := by
    have h0 : opSqI u = 0 := trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin :=
      trBilin) hu
    calc u = (opSq X * opSqI) u := by rw [opSq_mul_opSqInv hp hm]; rfl
      _ = opSq X (opSqI u) := rfl
      _ = 0 := by rw [h0, map_zero]
  refine ⟨fun h ↦ ⟨hinj fun δ ↦ ?_, hinj fun δ ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ha, hb]⟩
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, add_zero, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (δ, 0)) h
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, zero_add, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (0, δ)) h

/-- Auxiliary field EOM for `redefinedTDualLagrangian`:
$\partial_\pm X = -\tilde{v}_\pm - 2 E'(\tilde{\nu})\,\mathrm{tr}(\tilde{v}_\pm
(1 - \mathrm{ad}_X^2)^{-1} \tilde{v}_\pm)\,\tilde{v}_\mp$. -/
theorem fderiv_redefinedTDualLagrangian_aux_eq_zero_iff {trBilin : TrB}
    [IsInvariantTrace I G trBilin] {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (hE : HasDerivAt Efn dE
      (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM)) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    fderiv ℝ (fun p : gAlg × gAlg ↦
        redefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm p.1 p.2) (vtildeP, vtildeM) = 0 ↔
      dXp = -vtildeP - (2 * dE * trBilin vtildeP (opSqI vtildeP)) • vtildeM ∧
      dXm = -vtildeM - (2 * dE * trBilin vtildeM (opSqI vtildeM)) • vtildeP := by
  intro opSqI
  rw [(hasFDerivAt_redefinedTDualLagrangian_aux hp hm adX dXp dXm vtildeP vtildeM hE).fderiv,
    pair_opSqI_flip_eq_zero_iff hp hm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eq_of_sub_eq_zero (by rw [← h2]; abel),
      eq_of_sub_eq_zero (by rw [← h1]; abel)⟩,
    fun ⟨hp', hm'⟩ ↦ ⟨by rw [hm']; abel, by rw [hp']; abel⟩⟩

/-- At $E = 0$, solving the auxiliary EOM gives $\tilde{v}_\pm = -\partial_\pm X$ and recovers
the undeformed T-dual PCM Lagrangian Eq. (21). -/
theorem redefinedTDualLagrangian_zero_onShell_eq_undeformedTDual {trBilin : TrB}
    [IsInvariantTrace I G trBilin] {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (dXp dXm vtildeP vtildeM : gAlg)
    (heom : fderiv ℝ (fun p : gAlg × gAlg ↦
      redefinedTDualLagrangian trBilin (fun _ ↦ 0)
        (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        (adOp X) dXp dXm p.1 p.2) (vtildeP, vtildeM) = 0) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    vtildeP = -dXp ∧ vtildeM = -dXm ∧
      redefinedTDualLagrangian trBilin (fun _ ↦ 0) opSqI (adOp X) dXp dXm vtildeP vtildeM =
        undeformedTDualPCMLagrangian trBilin opSqI (adOp X) dXp dXm := by
  intro opSqI
  have hiff := (fderiv_redefinedTDualLagrangian_aux_eq_zero_iff (Efn := fun _ ↦ 0) (dE := 0)
    hp hm (adOp X) dXp dXm vtildeP vtildeM (hasDerivAt_const _ 0)).mp heom
  simp only [mul_zero, zero_mul, zero_smul, sub_zero] at hiff
  have hvp : vtildeP = -dXp := neg_eq_iff_eq_neg.mp hiff.1.symm
  have hvm : vtildeM = -dXm := neg_eq_iff_eq_neg.mp hiff.2.symm
  refine ⟨hvp, hvm, ?_⟩
  rw [redefinedTDualLagrangian_def, undeformedTDualPCMLagrangian_def, hvp, hvm]
  simp only [map_neg, neg_apply, neg_neg]
  have hsymm : trBilin dXp (opSqI dXm) = trBilin dXm (opSqI dXp) := by
    rw [trBilin_symm, trBilin_opSqInv_symm hp hm]
  have hskew : trBilin dXp (adOp X (opSqI dXm)) = -trBilin dXm (adOp X (opSqI dXp)) := by
    rw [trBilin_symm, trBilin_adOp_opSqInv_skew hp hm]
  linarith [hsymm, hskew]

/-- At $E = 0$, solving the auxiliary EOM for $v_\pm$ in Eq. (17) (`tdualAFSMLagrangian`)
directly also recovers the undeformed T-dual PCM Lagrangian Eq. (21) (`arxiv_v2.tex:941-942`). -/
theorem tdualAFSMLagrangian_zero_v_eom_eq_undeformedTDual {trBilin : TrB}
    [IsInvariantTrace I G trBilin] {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (dXp dXm vp vm : gAlg)
    (heom : fderiv ℝ (fun p : gAlg × gAlg ↦
      tdualAFSMLagrangian trBilin (fun _ ↦ 0) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
        dXp dXm p.1 p.2) (vp, vm) = 0) :
    let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹
    let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
    let opSqI := opSqInv opPInv opMInv
    vp = opMInv dXp ∧ vm = -(opPInv dXm) ∧
      tdualAFSMLagrangian trBilin (fun _ ↦ 0) opMInv dXp dXm vp vm =
        undeformedTDualPCMLagrangian trBilin opSqI (adOp X) dXp dXm := by
  intro opPInv opMInv opSqI
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg
  let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  have hadj (a b : gAlg) : trBilin (opMInv a) b = trBilin a (opPInv b) :=
    trBilin_opMinusInv_left hp hm a b
  have hadj_symm (a b : gAlg) : trBilin a (opMInv b) = trBilin (opPInv a) b := by
    rw [trBilin_symm a, hadj b a, trBilin_symm b]
  have hopM_smul (c : ℝ) (u : gAlg) : opMInv (c • u) = c • opMInv u := map_smul opMInv c u
  have hB_fd : HasFDerivAt (fun p : gAlg × gAlg ↦
      (1 / 2 : ℝ) * trBilin (dXp - (2 : ℝ) • p.1) (opMInv (dXm + (2 : ℝ) • p.2)) +
        trBilin p.1 p.2)
      ((trBilin.flip (-(opMInv dXm) - ((2 : ℝ) • opMInv - 1) vm)).comp fst +
        (trBilin.flip (opPInv dXp - ((2 : ℝ) • opPInv - 1) vp)).comp snd) (vp, vm) := by
    let B1 : gAlg →L[ℝ] gAlg →L[ℝ] ℝ :=
      ContinuousLinearMap.bilinearComp trBilin (ContinuousLinearMap.id ℝ gAlg) opMInv
    have hf1 : HasFDerivAt (fun p : gAlg × gAlg ↦ dXp - (2 : ℝ) • p.1)
        (-(2 : ℝ) • fst) (vp, vm) :=
      ((hasFDerivAt_const (𝕜 := ℝ) dXp (vp, vm)).fun_sub
        (fst.hasFDerivAt.const_smul (2 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    have hf2 : HasFDerivAt (fun p : gAlg × gAlg ↦ dXm + (2 : ℝ) • p.2)
        ((2 : ℝ) • snd) (vp, vm) :=
      ((hasFDerivAt_const (𝕜 := ℝ) dXm (vp, vm)).fun_add
        (snd.hasFDerivAt.const_smul (2 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    have hprod := (B1.isBoundedBilinearMap.hasFDerivAt (dXp - (2 : ℝ) • vp,
      dXm + (2 : ℝ) • vm)).comp (vp, vm) (hf1.prodMk hf2)
    refine ((hprod.const_mul (1 / 2 : ℝ)).fun_add
      (trBilin.isBoundedBilinearMap.hasFDerivAt (vp, vm))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
    have hB1 (a b : gAlg) : B1 a b = trBilin a (opMInv b) := rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
      IsBoundedBilinearMap.deriv_apply, smul_eq_mul, hB1, fst, snd,
      map_sub, map_add, map_neg, hopM_smul, map_smul, sub_apply, one_apply_eq_self]
    rw [hadj_symm dXp δ₂, hadj_symm vp δ₂, trBilin_symm (opPInv dXp) δ₂,
      trBilin_symm (opPInv vp) δ₂, trBilin_symm δ₁ (opMInv dXm),
      trBilin_symm δ₁ (opMInv vm), trBilin_symm vp δ₂]
    ring
  have hL_eq : (fun p : gAlg × gAlg ↦
      tdualAFSMLagrangian trBilin (fun _ ↦ 0) opMInv dXp dXm p.1 p.2) =
      fun p : gAlg × gAlg ↦
        (1 / 2 : ℝ) * trBilin (dXp - (2 : ℝ) • p.1) (opMInv (dXm + (2 : ℝ) • p.2)) +
          trBilin p.1 p.2 := funext fun p ↦ by
    rw [tdualAFSMLagrangian_def, add_zero]
  rw [hL_eq, hB_fd.fderiv] at heom
  have hfst (a b : gAlg) : fst (a, b) = a := rfl
  have hsnd (a b : gAlg) : snd (a, b) = b := rfl
  have hvp_eq : -(opMInv dXm) - ((2 : ℝ) • opMInv - 1) vm = 0 :=
    trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦ by
      have h := congrArg (· (δ, 0)) heom
      simpa only [add_apply, ContinuousLinearMap.comp_apply, hfst, hsnd, map_zero, add_zero,
        ContinuousLinearMap.flip_apply, zero_apply] using h
  have hvm_eq : opPInv dXp - ((2 : ℝ) • opPInv - 1) vp = 0 :=
    trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦ by
      have h := congrArg (· (0, δ)) heom
      simpa only [add_apply, ContinuousLinearMap.comp_apply, hfst, hsnd, map_zero, zero_add,
        ContinuousLinearMap.flip_apply, zero_apply] using h
  have hlin1 : ((2 : ℝ) • opMInv - 1) vm = -(opMInv dXm) := (sub_eq_zero.mp hvp_eq).symm
  have hlin2 : ((2 : ℝ) • opPInv - 1) vp = opPInv dXp := (sub_eq_zero.mp hvm_eq).symm
  have hm_mul_apply (Y : gAlg) : opMinus X (opMInv Y) = Y :=
    DFunLike.congr_fun hm.unit.mul_inv Y
  have hp_mul_apply (Y : gAlg) : opPlus X (opPInv Y) = Y :=
    DFunLike.congr_fun hp.unit.mul_inv Y
  have hm_inv_apply (Y : gAlg) : opMInv (opMinus X Y) = Y :=
    DFunLike.congr_fun hm.unit.inv_mul Y
  have hp_inv_apply (Y : gAlg) : opPInv (opPlus X Y) = Y :=
    DFunLike.congr_fun hp.unit.inv_mul Y
  have h2m1_M (Y : gAlg) : ((2 : ℝ) • opMInv - 1) Y = opPlus X (opMInv Y) := by
    have h := hm_mul_apply Y
    simp only [sub_apply, smul_apply, one_apply_eq_self, opPlus_apply, opMinus_apply] at h ⊢
    calc (2 : ℝ) • opMInv Y - Y
        = (2 : ℝ) • opMInv Y - (opMInv Y - ⁅X, opMInv Y⁆) := by nth_rw 2 [← h]
      _ = opMInv Y + ⁅X, opMInv Y⁆ := by module
  have h2m1_P (Y : gAlg) : ((2 : ℝ) • opPInv - 1) Y = opMinus X (opPInv Y) := by
    have h := hp_mul_apply Y
    simp only [sub_apply, smul_apply, one_apply_eq_self, opPlus_apply, opMinus_apply] at h ⊢
    calc (2 : ℝ) • opPInv Y - Y
        = (2 : ℝ) • opPInv Y - (opPInv Y + ⁅X, opPInv Y⁆) := by nth_rw 2 [← h]
      _ = opPInv Y - ⁅X, opPInv Y⁆ := by module
  have hvp_val : vp = opMInv dXp := by
    have h1 : opMinus X (opPInv vp) = opPInv dXp := (h2m1_P vp).symm.trans hlin2
    have h2 : opMinus X vp = dXp := by
      calc opMinus X vp
          = opMinus X (opPlus X (opPInv vp)) := by rw [hp_mul_apply vp]
        _ = opPlus X (opMinus X (opPInv vp)) :=
              DFunLike.congr_fun (commute_opPlus_opMinus X).eq.symm (opPInv vp)
        _ = opPlus X (opPInv dXp) := by rw [h1]
        _ = dXp := hp_mul_apply dXp
    calc vp = opMInv (opMinus X vp) := (hm_inv_apply vp).symm
      _ = opMInv dXp := by rw [h2]
  have hvm_val : vm = -(opPInv dXm) := by
    have h1 : opPlus X (opMInv vm) = -(opMInv dXm) := (h2m1_M vm).symm.trans hlin1
    have h2 : opPlus X vm = -dXm := by
      calc opPlus X vm
          = opPlus X (opMinus X (opMInv vm)) := by rw [hm_mul_apply vm]
        _ = opMinus X (opPlus X (opMInv vm)) :=
              DFunLike.congr_fun (commute_opPlus_opMinus X).eq (opMInv vm)
        _ = opMinus X (-(opMInv dXm)) := by rw [h1]
        _ = -dXm := by rw [map_neg, hm_mul_apply dXm]
    calc vm = opPInv (opPlus X vm) := (hp_inv_apply vm).symm
      _ = -(opPInv dXm) := by rw [h2, map_neg]
  refine ⟨hvp_val, hvm_val, ?_⟩
  have hvp_redef : vp = fieldRedefPlus opMInv (-dXp) := by
    rw [fieldRedefPlus_def, map_neg, neg_neg, hvp_val]
  have hvm_redef : vm = fieldRedefMinus opPInv (-dXm) := by
    rw [fieldRedefMinus_def, map_neg, hvm_val]
  have hundef_eom : fderiv ℝ (fun p : gAlg × gAlg ↦
      redefinedTDualLagrangian trBilin (fun _ ↦ 0) opSqI (adOp X) dXp dXm p.1 p.2)
      (-dXp, -dXm) = 0 :=
    (fderiv_redefinedTDualLagrangian_aux_eq_zero_iff (trBilin := trBilin) (Efn := fun _ ↦ 0)
      (dE := 0) hp hm (adOp X) dXp dXm (-dXp) (-dXm) (hasDerivAt_const _ 0)).mpr ⟨by simp, by simp⟩
  rw [hvp_redef, hvm_redef,
    tdualAFSMLagrangian_fieldRedef_eq (fun _ ↦ 0) hp hm dXp dXm (-dXp) (-dXm)]
  exact (redefinedTDualLagrangian_zero_onShell_eq_undeformedTDual (trBilin := trBilin)
    hp hm dXp dXm (-dXp) (-dXm) hundef_eom).2.2

end RedefinedEquivalences

end RedefinedTDualLagrangian

/-! ### 3. Hilbert Stress Tensor, Repaired Eqs. (22)–(23), and Case-1 Disproofs -/

section StressTensorAndErrata

attribute [local instance] Matrix.linftyOpTopologicalSpace
  Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Metric-coupled covariant quartic scalar $\tilde{\nu}(g^{-1}) = 2\,\mathrm{tr}((g W)^2) -
(\mathrm{tr}(g W))^2$ on symmetric inverse metric `ginv`. -/
def covariantNuMat (WMat ginv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  2 * (ginv⁻¹ * WMat * (ginv⁻¹ * WMat)).trace - (ginv⁻¹ * WMat).trace ^ 2
/-- Definitional formula for `covariantNuMat`. -/
theorem covariantNuMat_def (WMat ginv : Matrix (Fin 2) (Fin 2) ℝ) :
    covariantNuMat WMat ginv =
      2 * (ginv⁻¹ * WMat * (ginv⁻¹ * WMat)).trace - (ginv⁻¹ * WMat).trace ^ 2 := by
  rw [covariantNuMat]

/-- Metric-coupled covariant T-dual AFSM Lagrangian on inverse metric `ginv` with vector
auxiliary fields $\tilde{v}^\alpha = \eta^{\alpha\beta}\tilde{v}_\beta$. -/
def covariantRedefinedTDualLagrangian (trBilin : TrB) (Efn : ℝ → ℝ)
    (opSqInv adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (ginv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let dX : Fin 2 → gAlg := ![dXp, dXm]
  let vtilde : Fin 2 → gAlg := ![vtildeP, vtildeM]
  let KMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (1 / 2 : ℝ) * trBilin (dX i) (opSqInv (dX j))
  let VMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ trBilin (vtilde i) (opSqInv (vtilde j))
  let WMat : Matrix (Fin 2) (Fin 2) ℝ := etaLCInv * VMat * etaLCInv
  (Real.sqrt (-ginv.det))⁻¹ *
    (-(1 / 2 : ℝ) * (ginv * KMat).trace +
      (1 / 2 : ℝ) * (trBilin vtildeP (opSqInv dXm) + trBilin dXp (opSqInv vtildeM)) -
      (1 / 2 : ℝ) * (ginv⁻¹ * WMat).trace +
      (1 / 2 : ℝ) * Efn (covariantNuMat WMat ginv)) +
    (1 / 2 : ℝ) * trBilin dXp (adX (opSqInv dXm))
/-- Definitional formula for `covariantRedefinedTDualLagrangian`. -/
theorem covariantRedefinedTDualLagrangian_def (trBilin : TrB) (Efn : ℝ → ℝ)
    (opSqInv adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (ginv : Matrix (Fin 2) (Fin 2) ℝ) :
    covariantRedefinedTDualLagrangian trBilin Efn opSqInv adX dXp dXm vtildeP vtildeM ginv =
      let dX : Fin 2 → gAlg := ![dXp, dXm]
      let vtilde : Fin 2 → gAlg := ![vtildeP, vtildeM]
      let KMat : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ (1 / 2 : ℝ) * trBilin (dX i) (opSqInv (dX j))
      let VMat : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ trBilin (vtilde i) (opSqInv (vtilde j))
      let WMat : Matrix (Fin 2) (Fin 2) ℝ := etaLCInv * VMat * etaLCInv
      (Real.sqrt (-ginv.det))⁻¹ *
        (-(1 / 2 : ℝ) * (ginv * KMat).trace +
          (1 / 2 : ℝ) * (trBilin vtildeP (opSqInv dXm) + trBilin dXp (opSqInv vtildeM)) -
          (1 / 2 : ℝ) * (ginv⁻¹ * WMat).trace +
          (1 / 2 : ℝ) * Efn (covariantNuMat WMat ginv)) +
        (1 / 2 : ℝ) * trBilin dXp (adX (opSqInv dXm)) := by
  rw [covariantRedefinedTDualLagrangian]

/-- Hilbert stress-energy tensor $T_{\alpha\beta}$ in lightcone coordinates, defined via Fréchet
derivative of `covariantRedefinedTDualLagrangian` with respect to `ginv` at `etaLCInv`. -/
def tdualHilbertStress (trBilin : TrB) (Efn : ℝ → ℝ)
    (opSqInv adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let L := covariantRedefinedTDualLagrangian trBilin Efn opSqInv adX dXp dXm vtildeP vtildeM
  let Tpm := -fderiv ℝ L etaLCInv (Matrix.single 0 1 1 + Matrix.single 1 0 1)
  let Tpp := -(2 : ℝ) * fderiv ℝ L etaLCInv (Matrix.single 0 0 1)
  let Tmm := -(2 : ℝ) * fderiv ℝ L etaLCInv (Matrix.single 1 1 1)
  !![Tpp, Tpm; Tpm, Tmm]
/-- Definitional formula for `tdualHilbertStress`. -/
theorem tdualHilbertStress_def (trBilin : TrB) (Efn : ℝ → ℝ)
    (opSqInv adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg) :
    tdualHilbertStress trBilin Efn opSqInv adX dXp dXm vtildeP vtildeM =
      let L := covariantRedefinedTDualLagrangian trBilin Efn opSqInv adX dXp dXm vtildeP vtildeM
      let Tpm := -fderiv ℝ L etaLCInv (Matrix.single 0 1 1 + Matrix.single 1 0 1)
      let Tpp := -(2 : ℝ) * fderiv ℝ L etaLCInv (Matrix.single 0 0 1)
      let Tmm := -(2 : ℝ) * fderiv ℝ L etaLCInv (Matrix.single 1 1 1)
      !![Tpp, Tpm; Tpm, Tmm] := by rw [tdualHilbertStress]

/-- Trace invariant $T_\alpha{}^\alpha = \eta^{\alpha\beta} T_{\beta\alpha}$. -/
def tdualStressTrace (T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (etaLCInv * T).trace
/-- Definitional formula for `tdualStressTrace`. -/
theorem tdualStressTrace_def (T : Matrix (Fin 2) (Fin 2) ℝ) :
    tdualStressTrace T = (etaLCInv * T).trace := by rw [tdualStressTrace]

/-- Quadratic invariant $T^{\alpha\beta} T_{\alpha\beta} =
\eta^{\alpha\gamma}\eta^{\beta\delta} T_{\alpha\beta} T_{\gamma\delta}$. -/
def tdualStressSq (T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (etaLCInv * T * (etaLCInv * T)).trace
/-- Definitional formula for `tdualStressSq`. -/
theorem tdualStressSq_def (T : Matrix (Fin 2) (Fin 2) ℝ) :
    tdualStressSq T = (etaLCInv * T * (etaLCInv * T)).trace := by rw [tdualStressSq]

private lemma det_etaLCInv : etaLCInv.det = -(1 / 4 : ℝ) := by
  simp [Matrix.det_fin_two, etaLCInv_def]; norm_num

private lemma inv_etaLCInv : etaLCInv⁻¹ = etaLC :=
  Matrix.inv_eq_right_inv etaLCInv_mul_etaLC

private lemma covariantNuMat_etaLCInv {VMat : Matrix (Fin 2) (Fin 2) ℝ} (hV : VMat 1 0 = VMat 0 1) :
    covariantNuMat (etaLCInv * VMat * etaLCInv) etaLCInv = VMat 0 0 * VMat 1 1 := by
  rw [covariantNuMat_def, inv_etaLCInv]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, etaLC_zero_zero,
    etaLC_zero_one, etaLC_one_zero, etaLC_one_one, etaLCInv_def, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
  rw [hV]; ring

private def trCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ where
  toFun M := (A * M).trace
  map_add' M N := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl
  cont := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    fun_prop

@[simp] private lemma trCLM_apply (A M : Matrix (Fin 2) (Fin 2) ℝ) :
    trCLM A M = (A * M).trace := by rfl

private def matrixAdjugateCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun M := Matrix.adjugate M
  map_add' A B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring
  map_smul' c A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one] <;> fun_prop

private def invEtaLCInvFDeriv : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun H := -etaLC * H * etaLC
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c A := by simp
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

@[simp] private lemma invEtaLCInvFDeriv_apply (H : Matrix (Fin 2) (Fin 2) ℝ) :
    invEtaLCInvFDeriv H = -etaLC * H * etaLC := rfl

private def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp] private lemma entryCLM_apply (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    entryCLM i j M = M i j := by rfl

private lemma hasFDerivAt_det_etaLCInv :
    HasFDerivAt Matrix.det ((-1 / 4 : ℝ) • trCLM etaLC) etaLCInv := by
  have hdet_eq : Matrix.det =
      fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ entryCLM 0 0 M * entryCLM 1 1 M -
        entryCLM 0 1 M * entryCLM 1 0 M :=
    funext fun M ↦ Matrix.det_fin_two M
  rw [hdet_eq]
  refine (((entryCLM 0 0).hasFDerivAt.mul (entryCLM 1 1).hasFDerivAt).sub
    ((entryCLM 0 1).hasFDerivAt.mul (entryCLM 1 0).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, entryCLM_apply, trCLM_apply, etaLCInv_def,
    etaLC_zero_zero, etaLC_zero_one, etaLC_one_zero, etaLC_one_one, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

private lemma hasFDerivAt_inv_etaLCInv :
    HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M⁻¹) invEtaLCInvFDeriv etaLCInv := by
  have hdet0 : etaLCInv.det ≠ 0 := by rw [det_etaLCInv]; norm_num
  have hopen : IsOpen {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} := by
    have hdet_cont : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
      have hdet_eq : (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
          fun M ↦ M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
        funext Matrix.det_fin_two
      rw [hdet_eq]; fun_prop
    exact isOpen_ne.preimage hdet_cont
  have hev : (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M⁻¹) =ᶠ[𝓝 etaLCInv]
      fun M ↦ (M.det)⁻¹ • matrixAdjugateCLM M := by
    filter_upwards [hopen.mem_nhds hdet0] with M hM
    rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  have hdet_fd : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det)⁻¹)
      ((4 : ℝ) • trCLM etaLC) etaLCInv := by
    refine ((hasDerivAt_inv hdet0).comp_hasFDerivAt etaLCInv
      hasFDerivAt_det_etaLCInv).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    simp only [smul_apply, trCLM_apply, smul_eq_mul]
    rw [det_etaLCInv]; ring
  refine (hdet_fd.smul matrixAdjugateCLM.hasFDerivAt).congr_of_eventuallyEq hev |>.congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, trCLM_apply, smul_eq_mul]
  rw [det_etaLCInv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrixAdjugateCLM, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, etaLCInv_def] <;> ring

private lemma hasFDerivAt_sqrtNegDet_inv_etaLCInv :
    HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (Real.sqrt (-M.det))⁻¹)
      ((-1 : ℝ) • trCLM etaLC) etaLCInv := by
  have hneg : 0 < -etaLCInv.det := by rw [det_etaLCInv]; norm_num
  have hsqrt_ne : Real.sqrt (-etaLCInv.det) ≠ 0 := (Real.sqrt_pos.mpr hneg).ne'
  have h1 : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ -M.det)
      ((1 / 4 : ℝ) • trCLM etaLC) etaLCInv := by
    refine hasFDerivAt_det_etaLCInv.neg.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    simp only [neg_apply, smul_apply, trCLM_apply, smul_eq_mul]; ring
  have h2 := (Real.hasDerivAt_sqrt hneg.ne').comp_hasFDerivAt etaLCInv h1
  refine ((hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt etaLCInv h2).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [smul_apply, trCLM_apply, smul_eq_mul]
  rw [Real.sq_sqrt hneg.le, det_etaLCInv]
  have hs : Real.sqrt (-(-(1 / 4 : ℝ))) = 1 / 2 := by
    rw [neg_neg, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hs]; ring

private def covariantNuFDeriv (WMat : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ where
  toFun H :=
    4 * (-etaLC * H * etaLC * WMat * (etaLC * WMat)).trace -
      2 * (etaLC * WMat).trace * (-etaLC * H * etaLC * WMat).trace
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]; ring
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    ring
  cont := by fun_prop

@[simp] private lemma covariantNuFDeriv_apply (WMat H : Matrix (Fin 2) (Fin 2) ℝ) :
    covariantNuFDeriv WMat H =
      4 * (-etaLC * H * etaLC * WMat * (etaLC * WMat)).trace -
        2 * (etaLC * WMat).trace * (-etaLC * H * etaLC * WMat).trace := by rfl

private lemma op_smul_matrix (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    MulOpposite.op A • B = B * A := rfl

private lemma hasFDerivAt_covariantNuMat (WMat : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (covariantNuMat WMat) (covariantNuFDeriv WMat) etaLCInv := by
  let invR := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip WMat
  have hinvW : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M⁻¹ * WMat)
      (invR.comp invEtaLCInvFDeriv) etaLCInv :=
    invR.hasFDerivAt.comp etaLCInv hasFDerivAt_inv_etaLCInv
  have htr1 := (trCLM 1).hasFDerivAt.comp etaLCInv (hinvW.mul' hinvW)
  have htr2 := (trCLM 1).hasFDerivAt.comp etaLCInv hinvW
  have heq : covariantNuMat WMat =
      fun M ↦ 2 * trCLM 1 ((M⁻¹ * WMat) * (M⁻¹ * WMat)) -
        (trCLM 1 (M⁻¹ * WMat)) ^ 2 :=
    funext fun M ↦ by simp [covariantNuMat_def]
  refine heq ▸ ((htr1.const_mul 2).sub (htr2.pow 2)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', trCLM_apply,
    covariantNuFDeriv_apply, Matrix.one_mul, smul_eq_mul, invEtaLCInvFDeriv_apply, invR]
  rw [inv_etaLCInv, op_smul_matrix, Matrix.trace_add, Matrix.trace_mul_comm (etaLC * WMat)]
  norm_num; ring

section CovariantAndStressTheorems

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- Flat lightcone evaluation (`ginv = etaLCInv`) of `covariantRedefinedTDualLagrangian` recovers
`redefinedTDualLagrangian`. -/
theorem covariantRedefinedTDualLagrangian_etaLCInv {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM etaLCInv =
      redefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM := by
  intro opSqI
  rw [covariantRedefinedTDualLagrangian_def, redefinedTDualLagrangian_def, redefinedNu_def]
  dsimp only
  have hV10 : trBilin vtildeM (opSqI vtildeP) = trBilin vtildeP (opSqI vtildeM) := by
    rw [trBilin_symm, trBilin_opSqInv_symm hp hm]
  have hK10 : trBilin dXm (opSqI dXp) = trBilin dXp (opSqI dXm) := by
    rw [trBilin_symm, trBilin_opSqInv_symm hp hm]
  rw [covariantNuMat_etaLCInv (by simp [hV10]), det_etaLCInv, inv_etaLCInv]
  have hsqrt : (Real.sqrt (-(-(1 / 4 : ℝ))))⁻¹ = 2 := by
    rw [neg_neg, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hsqrt]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, etaLC_zero_zero,
    etaLC_zero_one, etaLC_one_zero, etaLC_one_one, etaLCInv_def, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
  rw [hV10, hK10]; ring

private lemma single_fin2_00 :
    Matrix.single (0 : Fin 2) 0 (1 : ℝ) = !![1, 0; 0, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

private lemma single_fin2_11 :
    Matrix.single (1 : Fin 2) 1 (1 : ℝ) = !![0, 0; 0, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

private lemma single_fin2_01_add_10 :
    Matrix.single (0 : Fin 2) 1 (1 : ℝ) + Matrix.single (1 : Fin 2) 0 (1 : ℝ) =
      !![0, 1; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Components of `tdualHilbertStress` on the auxiliary field EOM. -/
theorem tdualHilbertStress_components {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (hE : HasDerivAt Efn dE
      (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM))
    (heomP : dXp = -vtildeP - (2 * dE * trBilin vtildeP
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)) • vtildeM)
    (heomM : dXm = -vtildeM - (2 * dE * trBilin vtildeM
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM)) • vtildeP) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    let νtilde := redefinedNu trBilin opSqI vtildeP vtildeM
    let T := tdualHilbertStress trBilin Efn opSqI adX dXp dXm vtildeP vtildeM
    T 0 1 = -2 * (Efn νtilde - 2 * νtilde * dE) ∧
    T 1 0 = -2 * (Efn νtilde - 2 * νtilde * dE) ∧
    T 0 0 = -trBilin vtildeP (opSqI vtildeP) * (1 - 4 * νtilde * dE ^ 2) ∧
    T 1 1 = -trBilin vtildeM (opSqI vtildeM) * (1 - 4 * νtilde * dE ^ 2) := by
  intro opSqI νtilde T
  let dX : Fin 2 → gAlg := ![dXp, dXm]
  let vtilde : Fin 2 → gAlg := ![vtildeP, vtildeM]
  let KMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (1 / 2 : ℝ) * trBilin (dX i) (opSqI (dX j))
  let VMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ trBilin (vtilde i) (opSqI (vtilde j))
  let WMat : Matrix (Fin 2) (Fin 2) ℝ := etaLCInv * VMat * etaLCInv
  let Ccross : ℝ := (1 / 2 : ℝ) * (trBilin vtildeP (opSqI dXm) + trBilin dXp (opSqI vtildeM))
  let Ctop : ℝ := (1 / 2 : ℝ) * trBilin dXp (adX (opSqI dXm))
  have hs01 : trBilin vtildeM (opSqI vtildeP) = trBilin vtildeP (opSqI vtildeM) := by
    rw [trBilin_symm, trBilin_opSqInv_symm hp hm]
  have hV10 : VMat 1 0 = VMat 0 1 := hs01
  let gScalar : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦
    -(1 / 2 : ℝ) * (M * KMat).trace + Ccross - (1 / 2 : ℝ) * (M⁻¹ * WMat).trace +
      (1 / 2 : ℝ) * Efn (covariantNuMat WMat M)
  have hE' : HasDerivAt Efn dE (covariantNuMat WMat etaLCInv) := by
    rw [covariantNuMat_etaLCInv hV10]; exact hE
  have hg_fd := (((((trCLM KMat).hasFDerivAt (x := etaLCInv)).const_mul
    (-(1 / 2 : ℝ))).add_const Ccross).sub ((((trCLM 1).hasFDerivAt.comp etaLCInv
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip WMat).hasFDerivAt.comp
        etaLCInv hasFDerivAt_inv_etaLCInv))).const_mul (1 / 2 : ℝ))).add
    ((hE'.comp_hasFDerivAt etaLCInv (hasFDerivAt_covariantNuMat WMat)).const_mul (1 / 2 : ℝ))
  have hL_eq : covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM =
      fun M ↦ (Real.sqrt (-M.det))⁻¹ * gScalar M + Ctop :=
    funext fun M ↦ by
      simp only [covariantRedefinedTDualLagrangian_def, gScalar, Ccross, Ctop]
      ring
  have hevL :
      covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM =ᶠ[𝓝 etaLCInv]
      fun M ↦ (Real.sqrt (-M.det))⁻¹ *
        ((-(1 / 2 : ℝ) * (trCLM KMat) M + Ccross -
          (1 / 2 : ℝ) * ((trCLM 1)
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip WMat) M⁻¹))) +
         (1 / 2 : ℝ) * Efn (covariantNuMat WMat M)) + Ctop :=
    Eventually.of_forall fun M ↦ by
      rw [hL_eq]
      dsimp only [gScalar, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      rw [trCLM_apply, trCLM_apply, Matrix.one_mul, Matrix.trace_mul_comm KMat M]
  have hL_fd :=
    ((hasFDerivAt_sqrtNegDet_inv_etaLCInv.mul hg_fd).add_const Ctop).congr_of_eventuallyEq hevL
  have hderiv (H : Matrix (Fin 2) (Fin 2) ℝ) :
      fderiv ℝ (covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM)
        etaLCInv H =
      -(etaLC * H).trace * gScalar etaLCInv +
        2 * (-(1 / 2 : ℝ) * (H * KMat).trace - (1 / 2 : ℝ) * (-etaLC * H * etaLC * WMat).trace +
          (1 / 2 : ℝ) * (dE * (4 * (-etaLC * H * etaLC * WMat * (etaLC * WMat)).trace -
            2 * (etaLC * WMat).trace * (-etaLC * H * etaLC * WMat).trace))) := by
    rw [hL_fd.fderiv]
    simp only [add_apply, sub_apply, smul_apply, Pi.add_apply, Pi.sub_apply,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', trCLM_apply, covariantNuFDeriv_apply,
      Matrix.one_mul, smul_eq_mul, invEtaLCInvFDeriv_apply]
    have hg0_eval :
        -(1 / 2 : ℝ) * (KMat * etaLCInv).trace + Ccross -
          1 / 2 * (etaLCInv⁻¹ * WMat).trace + 1 / 2 * Efn (covariantNuMat WMat etaLCInv) =
          gScalar etaLCInv := by
      dsimp only [gScalar]; rw [Matrix.trace_mul_comm etaLCInv KMat]
    have hs : (Real.sqrt (-etaLCInv.det))⁻¹ = 2 := by
      rw [det_etaLCInv, neg_neg, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hg0_eval, hs, Matrix.trace_mul_comm KMat H]; ring
  have hV00 : VMat 0 0 = trBilin vtildeP (opSqI vtildeP) := rfl
  have hV11 : VMat 1 1 = trBilin vtildeM (opSqI vtildeM) := rfl
  have hV01 : VMat 0 1 = trBilin vtildeP (opSqI vtildeM) := rfl
  have hK00 : KMat 0 0 =
      (1 / 2 : ℝ) * VMat 0 0 + 2 * dE * VMat 0 0 * VMat 0 1 +
        2 * (VMat 0 0 * VMat 1 1) * dE ^ 2 * VMat 0 0 := by
    change (1 / 2 : ℝ) * trBilin dXp (opSqI dXp) = _
    rw [heomP, hV00, hV11, hV01]
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    rw [hs01]; ring
  have hK11 : KMat 1 1 =
      (1 / 2 : ℝ) * VMat 1 1 + 2 * dE * VMat 1 1 * VMat 0 1 +
        2 * (VMat 0 0 * VMat 1 1) * dE ^ 2 * VMat 1 1 := by
    change (1 / 2 : ℝ) * trBilin dXm (opSqI dXm) = _
    rw [heomM, hV00, hV11, hV01]
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    rw [hs01]; ring
  have hK01 : KMat 0 1 =
      (1 / 2 : ℝ) * VMat 0 1 + 2 * (VMat 0 0 * VMat 1 1) * dE +
        2 * (VMat 0 0 * VMat 1 1) * dE ^ 2 * VMat 0 1 := by
    change (1 / 2 : ℝ) * trBilin dXp (opSqI dXm) = _
    rw [heomP, heomM, hV00, hV11, hV01]
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    rw [hs01]; ring
  have hK10 : KMat 1 0 = KMat 0 1 := by
    change (1 / 2 : ℝ) * trBilin dXm (opSqI dXp) = (1 / 2 : ℝ) * trBilin dXp (opSqI dXm)
    rw [trBilin_symm dXm, trBilin_opSqInv_symm hp hm]
  have hCross : Ccross = -VMat 0 1 - 2 * (VMat 0 0 * VMat 1 1) * dE := by
    dsimp only [Ccross]
    rw [heomP, heomM]
    simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (-trBilin vtildeP (opSqI vtildeM) -
      2 * dE * trBilin vtildeM (opSqI vtildeM) * trBilin vtildeP (opSqI vtildeP) +
      (-trBilin vtildeP (opSqI vtildeM) -
      2 * dE * trBilin vtildeP (opSqI vtildeP) * trBilin vtildeM (opSqI vtildeM))) = _
    rw [← hV00, ← hV11, ← hV01]; ring
  have hν : νtilde = VMat 0 0 * VMat 1 1 := rfl
  have hW00 : WMat 0 0 = (1 / 4 : ℝ) * VMat 1 1 := by
    simp only [WMat, etaLCInv_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    ring
  have hW11 : WMat 1 1 = (1 / 4 : ℝ) * VMat 0 0 := by
    simp only [WMat, etaLCInv_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    ring
  have hW01 : WMat 0 1 = (1 / 4 : ℝ) * VMat 0 1 := by
    simp only [WMat, etaLCInv_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [hV10]; ring
  have hW10 : WMat 1 0 = (1 / 4 : ℝ) * VMat 0 1 := by
    simp only [WMat, etaLCInv_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    ring
  have hg0 : gScalar etaLCInv =
      -(1 / 4 : ℝ) * VMat 0 1 - (VMat 0 0 * VMat 1 1) * dE +
        (VMat 0 0 * VMat 1 1) * dE ^ 2 * VMat 0 1 + (1 / 2 : ℝ) * Efn νtilde := by
    dsimp only [gScalar]
    rw [covariantNuMat_etaLCInv hV10, inv_etaLCInv]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      etaLC_zero_zero, etaLC_zero_one, etaLC_one_zero, etaLC_one_one, etaLCInv_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    rw [hK10, hK01, hW01, hW10, hCross, hν]; ring
  have hTpm : -fderiv ℝ
      (covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM) etaLCInv
      (Matrix.single 0 1 1 + Matrix.single 1 0 1) = -2 * (Efn νtilde - 2 * νtilde * dE) := by
    rw [hderiv, hg0, single_fin2_01_add_10]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.neg_apply, etaLC_zero_zero, etaLC_zero_one, etaLC_one_zero, etaLC_one_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    rw [hK10, hK01, hW00, hW11, hW01, hW10, hν]; ring
  have hTpp : -(2 : ℝ) * fderiv ℝ
      (covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM) etaLCInv
      (Matrix.single 0 0 1) =
      -trBilin vtildeP (opSqI vtildeP) * (1 - 4 * νtilde * dE ^ 2) := by
    rw [hderiv, hg0, single_fin2_00]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.neg_apply, etaLC_zero_zero, etaLC_zero_one, etaLC_one_zero, etaLC_one_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    rw [hK00, hW00, hW11, hW01, hW10, ← hV00, hν]; ring
  have hTmm : -(2 : ℝ) * fderiv ℝ
      (covariantRedefinedTDualLagrangian trBilin Efn opSqI adX dXp dXm vtildeP vtildeM) etaLCInv
      (Matrix.single 1 1 1) =
      -trBilin vtildeM (opSqI vtildeM) * (1 - 4 * νtilde * dE ^ 2) := by
    rw [hderiv, hg0, single_fin2_11]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.neg_apply, etaLC_zero_zero, etaLC_zero_one, etaLC_one_zero, etaLC_one_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    rw [hK11, hW00, hW11, hW01, hW10, ← hV11, hν]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [T, tdualHilbertStress_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one]; exact hTpm
  · simp only [T, tdualHilbertStress_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one]; exact hTpm
  · simp only [T, tdualHilbertStress_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one]; exact hTpp
  · simp only [T, tdualHilbertStress_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; exact hTmm

/-- Trace of the T-dual Hilbert stress tensor: $T_\alpha{}^\alpha = 2(E - 2\tilde{\nu} E')$
(Eq. (23a), `arxiv_v2.tex:949`). -/
theorem tdualStressTrace_eq {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (hE : HasDerivAt Efn dE
      (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM))
    (heomP : dXp = -vtildeP - (2 * dE * trBilin vtildeP
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)) • vtildeM)
    (heomM : dXm = -vtildeM - (2 * dE * trBilin vtildeM
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM)) • vtildeP) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    let νtilde := redefinedNu trBilin opSqI vtildeP vtildeM
    tdualStressTrace (tdualHilbertStress trBilin Efn opSqI adX dXp dXm vtildeP vtildeM) =
      2 * (Efn νtilde - 2 * νtilde * dE) := by
  intro opSqI νtilde
  obtain ⟨h01, h10, _, _⟩ :=
    tdualHilbertStress_components hp hm adX dXp dXm vtildeP vtildeM hE heomP heomM
  rw [tdualStressTrace_def]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, etaLCInv_def,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]
  rw [h01, h10]; ring

/-- **Repaired Eq. (23b)** (`arxiv_v2.tex:951`):
$T^{\alpha\beta} T_{\alpha\beta} = 2(E - 2\tilde{\nu} E')^2 +
\frac{\tilde{\nu}}{2}\bigl(1 - 4\tilde{\nu}(E')^2\bigr)^2$. -/
theorem tdualStressSq_eq {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (adX : gAlg →L[ℝ] gAlg) (dXp dXm vtildeP vtildeM : gAlg)
    (hE : HasDerivAt Efn dE
      (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM))
    (heomP : dXp = -vtildeP - (2 * dE * trBilin vtildeP
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)) • vtildeM)
    (heomM : dXm = -vtildeM - (2 * dE * trBilin vtildeM
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM)) • vtildeP) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    let νtilde := redefinedNu trBilin opSqI vtildeP vtildeM
    tdualStressSq (tdualHilbertStress trBilin Efn opSqI adX dXp dXm vtildeP vtildeM) =
      2 * (Efn νtilde - 2 * νtilde * dE) ^ 2 + (νtilde / 2) * (1 - 4 * νtilde * dE ^ 2) ^ 2 := by
  intro opSqI νtilde
  obtain ⟨h01, h10, h00, h11⟩ :=
    tdualHilbertStress_components hp hm adX dXp dXm vtildeP vtildeM hE heomP heomM
  rw [tdualStressSq_def]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, etaLCInv_def,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]
  rw [h01, h10, h00, h11]; simp only [νtilde, redefinedNu_def]; ring

/-- **Repaired Eq. (22)** at $E = 0$ (`arxiv_v2.tex:943-945`):
$T^{\alpha\beta} T_{\alpha\beta}\big|_{E=0} = \frac{1}{2}\,\mathrm{tr}\bigl(\partial_+ X
(1 - \mathrm{ad}_X^2)^{-1} \partial_+ X\bigr)\,\mathrm{tr}\bigl(\partial_- X
(1 - \mathrm{ad}_X^2)^{-1} \partial_- X\bigr)$. -/
theorem tdualStressSq_zero_eq {trBilin : TrB} [IsInvariantTrace I G trBilin] {X : gAlg}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) (dXp dXm vtildeP vtildeM : gAlg)
    (heom : fderiv ℝ (fun p : gAlg × gAlg ↦
      redefinedTDualLagrangian trBilin (fun _ ↦ 0)
        (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        (adOp X) dXp dXm p.1 p.2) (vtildeP, vtildeM) = 0) :
    let opSqI := opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg)
    tdualStressSq (tdualHilbertStress trBilin (fun _ ↦ 0) opSqI (adOp X) dXp dXm vtildeP vtildeM) =
      (1 / 2 : ℝ) * (trBilin dXp (opSqI dXp) * trBilin dXm (opSqI dXm)) := by
  intro opSqI
  obtain ⟨hvp, hvm, _⟩ := redefinedTDualLagrangian_zero_onShell_eq_undeformedTDual
    (trBilin := trBilin) hp hm dXp dXm vtildeP vtildeM heom
  have hsq := tdualStressSq_eq (trBilin := trBilin) (Efn := fun _ ↦ 0) (dE := 0) hp hm (adOp X)
    dXp dXm vtildeP vtildeM (hasDerivAt_const _ 0) (by rw [hvp]; simp) (by rw [hvm]; simp)
  dsimp only at hsq
  rw [hsq, redefinedNu_def, hvp, hvm]
  simp only [map_neg, neg_apply, neg_neg]
  ring

end CovariantAndStressTheorems

end StressTensorAndErrata

section Case1Disproofs

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "so3" => GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

private lemma trBilin_opSqInv_pos_of_ne_zero {trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ}
    [IsInvariantTrace (𝓡 3) SO3 trBilin]
    (hpos : ∀ Y : so3, Y ≠ 0 → 0 < trBilin Y Y) {X : so3}
    (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)) {Y : so3} (hY : Y ≠ 0) :
    0 < trBilin Y (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3) Y) := by
  let Z := (↑hp.unit⁻¹ : so3 →L[ℝ] so3) Y
  have hZ : Z ≠ 0 := fun h0 ↦ hY <| by
    calc Y = opPlus X Z := (DFunLike.congr_fun hp.unit.mul_inv Y).symm
      _ = 0 := by rw [h0, map_zero]
  have heq : trBilin Y (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3) Y) =
      trBilin Z Z := by
    rw [opSqInv_apply, ← trBilin_opPlusInv_left hp hm]
  rw [heq]; exact hpos Z hZ

/-- **Case-1 disproof of literal Eq. (22) (`arxiv_v2.tex:943-945`)**: literal Eq. (22) omits
the overall factor `1 / 2` on the right-hand side and fails on `SO(3)` at $E = 0$. -/
theorem literalEq22_false :
    ∃ (trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ) (_ : IsInvariantTrace (𝓡 3) SO3 trBilin)
      (X dXp dXm vtildeP vtildeM : so3) (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)),
      ⁅X, dXp⁆ ≠ 0 ∧
      fderiv ℝ (fun p : so3 × so3 ↦
        redefinedTDualLagrangian trBilin (fun _ ↦ 0)
          (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3))
          (adOp X) dXp dXm p.1 p.2) (vtildeP, vtildeM) = 0 ∧
      tdualStressSq (tdualHilbertStress trBilin (fun _ ↦ 0)
        (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3))
        (adOp X) dXp dXm vtildeP vtildeM) ≠
        trBilin dXp (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3) dXp) *
          trBilin dXm (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3) dXm) := by
  obtain ⟨trBilin, htr, hpos⟩ := exists_isInvariantTrace_posDef_soThree
  obtain ⟨X, Y, hXY⟩ := soThree_groupLieAlgebra_bracket_ne_zero
  let _ : IsInvariantTrace (𝓡 3) SO3 trBilin := htr
  have hp := isUnit_opPlus_of_posDef hpos X; have hm := isUnit_opMinus_of_posDef hpos X
  have hY0 : Y ≠ 0 := fun h0 ↦ hXY (by rw [h0, lie_zero])
  have heom : fderiv ℝ (fun p : so3 × so3 ↦
      redefinedTDualLagrangian trBilin (fun _ ↦ 0)
        (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3))
        (adOp X) Y Y p.1 p.2) (-Y, -Y) = 0 :=
    (fderiv_redefinedTDualLagrangian_aux_eq_zero_iff (Efn := fun _ ↦ 0) (dE := 0)
      hp hm (adOp X) Y Y (-Y) (-Y) (hasDerivAt_const _ 0)).mpr ⟨by simp, by simp⟩
  have hsq := tdualStressSq_zero_eq hp hm Y Y (-Y) (-Y) heom
  have hposY := trBilin_opSqInv_pos_of_ne_zero hpos hp hm hY0
  refine ⟨trBilin, htr, X, Y, Y, -Y, -Y, hp, hm, hXY, heom, ?_⟩
  dsimp only at hsq ⊢; rw [hsq]; nlinarith [mul_pos hposY hposY]

/-- **Case-1 disproof of literal Eq. (23b) (`arxiv_v2.tex:951`)**: literal Eq. (23b) omits
both squares on `(E - 2 ν̃ E')^2` and `(1 -
  4 ν̃ (E')^2)^2` and fails on `SO(3)` for $E(\nu)=\nu$. -/
theorem literalEq23b_false :
    ∃ (trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ) (_ : IsInvariantTrace (𝓡 3) SO3 trBilin)
      (Efn : ℝ → ℝ) (dE : ℝ) (X dXp dXm vtildeP vtildeM : so3)
      (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)),
      ⁅X, dXp⁆ ≠ 0 ∧
      HasDerivAt Efn dE
        (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3))
          vtildeP vtildeM) ∧
      fderiv ℝ (fun p : so3 × so3 ↦
        redefinedTDualLagrangian trBilin Efn
          (opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3))
          (adOp X) dXp dXm p.1 p.2) (vtildeP, vtildeM) = 0 ∧
      let opSqI := opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3)
      let νtilde := redefinedNu trBilin opSqI vtildeP vtildeM
      tdualStressSq (tdualHilbertStress trBilin Efn opSqI (adOp X) dXp dXm vtildeP vtildeM) ≠
        2 * (Efn νtilde - 2 * νtilde * dE) + (νtilde / 2) * (1 - 4 * νtilde * dE ^ 2) := by
  obtain ⟨trBilin, htr, hpos⟩ := exists_isInvariantTrace_posDef_soThree
  obtain ⟨X, Y, hXY⟩ := soThree_groupLieAlgebra_bracket_ne_zero
  let _ : IsInvariantTrace (𝓡 3) SO3 trBilin := htr
  have hp := isUnit_opPlus_of_posDef hpos X; have hm := isUnit_opMinus_of_posDef hpos X
  let opSqI := opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3)
  have hY0 : Y ≠ 0 := fun h0 ↦ hXY (by rw [h0, lie_zero])
  let c := trBilin Y (opSqI Y)
  have hc : 0 < c := trBilin_opSqInv_pos_of_ne_zero hpos hp hm hY0
  let dX := -(1 + 2 * c) • Y
  have hbr : ⁅X, dX⁆ ≠ 0 := by
    dsimp only [dX]; rw [lie_smul]; exact smul_ne_zero (by nlinarith) hXY
  have hE : HasDerivAt (fun ν : ℝ ↦ ν) 1 (redefinedNu trBilin opSqI Y Y) := hasDerivAt_id _
  have heomP : dX = -Y - (2 * 1 * trBilin Y (opSqI Y)) • Y := by
    dsimp only [dX, c]; module
  have heom : fderiv ℝ (fun p : so3 × so3 ↦
      redefinedTDualLagrangian trBilin (fun ν ↦ ν) opSqI (adOp X) dX dX p.1 p.2) (Y, Y) = 0 :=
    (fderiv_redefinedTDualLagrangian_aux_eq_zero_iff (Efn := fun ν ↦ ν) (dE := 1)
      hp hm (adOp X) dX dX Y Y hE).mpr ⟨heomP, heomP⟩
  have hsq := tdualStressSq_eq (Efn := fun ν ↦ ν) (dE := 1) hp hm (adOp X) dX dX Y Y
    hE heomP heomP
  refine ⟨trBilin, htr, fun ν ↦ ν, 1, X, dX, dX, Y, Y, hp, hm, hbr, hE, heom, ?_⟩
  dsimp only [opSqI] at hsq ⊢
  rw [hsq]
  have hν_pos : 0 < redefinedNu trBilin opSqI Y Y := mul_pos hc hc
  nlinarith [sq_nonneg (redefinedNu trBilin opSqI Y Y)]

end Case1Disproofs

/-! ### 4. Commutativity Square and Concrete `SO(3)` Witness -/

section CommutativityAndWitness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- **Non-Abelian T-duality and $T\overline{T}$-like deformation commutativity square**
(`arxiv_v2.tex:956-968`): deforming PCM by `E(ν)` and T-dualizing agrees with T-dualizing PCM
and deforming by `E(ν̃)` up to the field redefinition Eq. (18), preserving the interaction and
both Hilbert stress-tensor invariants. -/
theorem nonAbelian_ttbar_commutes_up_to_fieldRedef {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) {dE : ℝ} {X : gAlg} (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X))
    (dXp dXm vtildeP vtildeM : gAlg)
    (hE : HasDerivAt Efn dE
      (redefinedNu trBilin (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg))
        vtildeP vtildeM))
    (heomP : dXp = -vtildeP - (2 * dE * trBilin vtildeP
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeP)) • vtildeM)
    (heomM : dXm = -vtildeM - (2 * dE * trBilin vtildeM
      (opSqInv (↑hp.unit⁻¹ : gAlg →L[ℝ] gAlg) (↑hm.unit⁻¹ : gAlg →L[ℝ] gAlg) vtildeM)) • vtildeP) :
    let opPInv : gAlg →L[ℝ] gAlg := ↑hp.unit⁻¹
    let opMInv : gAlg →L[ℝ] gAlg := ↑hm.unit⁻¹
    let opSqI := opSqInv opPInv opMInv
    let vp := fieldRedefPlus opMInv vtildeP
    let vm := fieldRedefMinus opPInv vtildeM
    let jwp := opPInv (dXp - (2 : ℝ) • vp)
    let jwm := -(opMInv (dXm + (2 : ℝ) • vm))
    let νtilde := redefinedNu trBilin opSqI vtildeP vtildeM
    let T := tdualHilbertStress trBilin Efn opSqI (adOp X) dXp dXm vtildeP vtildeM
    fderiv ℝ (fun p : gAlg × gAlg ↦
      masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm p.1 p.2) (jwp, jwm) = 0 ∧
    masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm jwp jwm =
      redefinedTDualLagrangian trBilin Efn opSqI (adOp X) dXp dXm vtildeP vtildeM ∧
    afsmNu trBilin vp vm = νtilde ∧
    redefinedTDualLagrangian trBilin (fun _ ↦ 0) opSqI (adOp X) dXp dXm (-dXp) (-dXm) =
      undeformedTDualPCMLagrangian trBilin opSqI (adOp X) dXp dXm ∧
    tdualStressTrace T = 2 * (Efn νtilde - 2 * νtilde * dE) ∧
    tdualStressSq T =
      2 * (Efn νtilde - 2 * νtilde * dE) ^ 2 + (νtilde / 2) * (1 - 4 * νtilde * dE ^ 2) ^ 2 := by
  intro opPInv opMInv opSqI vp vm jwp jwm νtilde T
  have hge := (masterAlgebraicLagrangian_eom_unique_sol (trBilin := trBilin) Efn X dXp dXm vp vm
    jwp jwm hp hm).mpr ⟨rfl, rfl⟩
  have hmaster := (masterAlgebraicLagrangian_eomSol_eq_tdualAFSMLagrangian (trBilin := trBilin)
    Efn X dXp dXm vp vm jwp jwm hm hge).trans
    (tdualAFSMLagrangian_fieldRedef_eq Efn hp hm dXp dXm vtildeP vtildeM)
  have hundef_eom : fderiv ℝ (fun p : gAlg × gAlg ↦
      redefinedTDualLagrangian trBilin (fun _ ↦ 0) opSqI (adOp X) dXp dXm p.1 p.2)
      (-dXp, -dXm) = 0 :=
    (fderiv_redefinedTDualLagrangian_aux_eq_zero_iff (trBilin := trBilin) (Efn := fun _ ↦ 0)
      (dE := 0) hp hm (adOp X) dXp dXm (-dXp) (-dXm) (hasDerivAt_const _ 0)).mpr ⟨by simp, by simp⟩
  exact ⟨hge, hmaster, afsmNu_eq_redefinedNu hp hm vtildeP vtildeM,
    (redefinedTDualLagrangian_zero_onShell_eq_undeformedTDual (trBilin := trBilin)
      hp hm dXp dXm (-dXp) (-dXm) hundef_eom).2.2,
    tdualStressTrace_eq (trBilin := trBilin) hp hm (adOp X) dXp dXm vtildeP vtildeM hE heomP heomM,
    tdualStressSq_eq (trBilin := trBilin) hp hm (adOp X) dXp dXm vtildeP vtildeM hE heomP heomM⟩

end CommutativityAndWitness

section SOThreeDeformationWitness

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "so3" => GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- Concrete non-abelian witness on `SO(3)` for Section IV: non-commuting generators, non-trivial
field redefinition `v_+ ≠ ṽ_+`, non-vanishing `ν̃ ≠ 0`, and full commutativity and stress-tensor
invariants for the quadratic interaction $E(\nu) = \nu^2$. -/
theorem exists_nondegenerate_tdual_deformation_witness :
    ∃ (trBilin : so3 →L[ℝ] so3 →L[ℝ] ℝ) (_ : IsInvariantTrace (𝓡 3) SO3 trBilin)
      (X dXp dXm vtildeP vtildeM : so3) (hp : IsUnit (opPlus X)) (hm : IsUnit (opMinus X)),
      let opSqI := opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3)
      let Efn : ℝ → ℝ := fun ν ↦ ν ^ 2
      let vp := fieldRedefPlus (↑hm.unit⁻¹ : so3 →L[ℝ] so3) vtildeP
      let vm := fieldRedefMinus (↑hp.unit⁻¹ : so3 →L[ℝ] so3) vtildeM
      let jwp := (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (dXp - (2 : ℝ) • vp)
      let jwm := -((↑hm.unit⁻¹ : so3 →L[ℝ] so3) (dXm + (2 : ℝ) • vm))
      let νtilde := redefinedNu trBilin opSqI vtildeP vtildeM
      let dE := 2 * νtilde
      let T := tdualHilbertStress trBilin Efn opSqI (adOp X) dXp dXm vtildeP vtildeM
      ⁅X, dXp⁆ ≠ 0 ∧ νtilde ≠ 0 ∧ vp ≠ vtildeP ∧
      masterAlgebraicLagrangian trBilin Efn X dXp dXm vp vm jwp jwm =
        redefinedTDualLagrangian trBilin Efn opSqI (adOp X) dXp dXm vtildeP vtildeM ∧
      tdualStressTrace T = 2 * (Efn νtilde - 2 * νtilde * dE) ∧
      tdualStressSq T =
        2 * (Efn νtilde - 2 * νtilde * dE) ^ 2 + (νtilde / 2) * (1 - 4 * νtilde * dE ^ 2) ^ 2 := by
  obtain ⟨trBilin, htr, hpos⟩ := exists_isInvariantTrace_posDef_soThree
  obtain ⟨X, Y, hXY⟩ := soThree_groupLieAlgebra_bracket_ne_zero
  let _ : IsInvariantTrace (𝓡 3) SO3 trBilin := htr
  have hp := isUnit_opPlus_of_posDef hpos X; have hm := isUnit_opMinus_of_posDef hpos X
  let opSqI := opSqInv (↑hp.unit⁻¹ : so3 →L[ℝ] so3) (↑hm.unit⁻¹ : so3 →L[ℝ] so3)
  have hY0 : Y ≠ 0 := fun h0 ↦ hXY (by rw [h0, lie_zero])
  let c := trBilin Y (opSqI Y)
  have hc : 0 < c := trBilin_opSqInv_pos_of_ne_zero hpos hp hm hY0
  let ν0 := redefinedNu trBilin opSqI Y Y
  have hν0 : 0 < ν0 := mul_pos hc hc
  let dX := -(1 + 4 * ν0 * c) • Y
  have hbr : ⁅X, dX⁆ ≠ 0 := by
    dsimp only [dX]; rw [lie_smul]; exact smul_ne_zero (by nlinarith) hXY
  have hE : HasDerivAt (fun ν : ℝ ↦ ν ^ 2) (2 * ν0) ν0 := by
    simpa using (hasDerivAt_pow 2 ν0)
  have heomP : dX = -Y - (2 * (2 * ν0) * trBilin Y (opSqI Y)) • Y := by
    dsimp only [dX, c]; module
  have hvp_ne : fieldRedefPlus (↑hm.unit⁻¹ : so3 →L[ℝ] so3) Y ≠ Y := by
    intro heq
    have h1 := opMinus_fieldRedefPlus hm Y
    rw [heq, opMinus_apply] at h1
    have h2 : ⁅X, Y⁆ = (2 : ℝ) • Y := by
      have h1' : -Y + ⁅X, Y⁆ = Y := by
        calc -Y + ⁅X, Y⁆ = -(Y - ⁅X, Y⁆) := by module
          _ = Y := h1
      calc ⁅X, Y⁆ = (-Y + ⁅X, Y⁆) + Y := by module
        _ = Y + Y := by rw [h1']
        _ = (2 : ℝ) • Y := (two_smul ℝ Y).symm
    have htr0 := trBilin_lie_self_right (trBilin := trBilin) X Y
    rw [h2, map_smul, smul_eq_mul] at htr0
    linarith [hpos Y hY0]
  have hcomm := nonAbelian_ttbar_commutes_up_to_fieldRedef (fun ν ↦ ν ^ 2) hp hm dX dX Y Y
    hE heomP heomP
  exact ⟨trBilin, htr, X, dX, dX, Y, Y, hp, hm, hbr, hν0.ne', hvp_ne,
    hcomm.2.1, hcomm.2.2.2.2.1, hcomm.2.2.2.2.2⟩

end SOThreeDeformationWitness

end Papers.arxiv_2407_11636

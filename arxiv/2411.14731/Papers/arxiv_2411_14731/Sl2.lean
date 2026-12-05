module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majidkhan Azizov, "Anti-Rota-Baxter
   operators on Witt and Virasoro algebras", arXiv:2411.14731v1,
   https://arxiv.org/abs/2411.14731. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14731.Defs
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Anti-Rota-Baxter Operators on $\mathfrak{sl}_2(\mathbb{C})$

Formalizes Section 3 of the source paper under standard Lean axioms, classifying all
anti-Rota-Baxter operators on `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` in the basis
`{e₁, e₂, e₃} = sl2Basis`, proving that every anti-Rota-Baxter operator on
$\mathfrak{sl}_2(\mathbb{C})$ is strong, characterizing invertibility across all ten matrix
families, and establishing the correspondence between invertible anti-derivations
(`IsDeltaDerivation (-1 : ℂ)`) and invertible anti-Rota-Baxter operators.

## Main declarations

* `Sl2MatrixEquations`, `isAntiRotaBaxterOp_endOfRowMatrix_iff`: equivalence between
  `IsAntiRotaBaxterOp (endOfRowMatrix M)` and the nine-equation quadratic system `(sys1)`.
* `sl2Mat1`–`sl2Mat10`, `IsInSl2AntiRBList`, `sl2_antiRB_classification`: the ten matrix
  families `M₁..M₁₀` and full soundness-and-completeness classification theorem.
* `isStrongAntiRotaBaxterOp_of_isAntiRotaBaxterOp_sl2`, `sl2_all_ten_families_strong`,
  `IsClaimedStrongSl2Mat`, `sl2_strong_counterexamples`: proof that every anti-Rota-Baxter
  operator on $\mathfrak{sl}_2(\mathbb{C})$ (including all ten families) is strong, plus
  explicit witnesses in `M₃, M₄, M₇, M₈, M₉, M₁₀`.
* `sl2Mat9DetPoly`, `sl2_rem3_2_repaired`, `sl2_rem3_2_counterexamples`: determinant formulas
  for all ten families, repaired invertibility characterization, and counterexamples at
  `h = 1 / 12` and `h = 1 / 4`.
* `isAntiRotaBaxterOp_symm_of_isDeltaDerivation_neg_one`, `sl2AntiDerivMatrix`,
  `isDeltaDerivation_neg_one_iff_matrix`, `sl2AntiDerivMatrix_det`, `sl2AntiDerivAdjugate`,
  `rowMatrixOfEnd_symm_antiDeriv`, `sl2AntiDerivInv_eq_sl2Mat9`,
  `sl2_rem3_3_zero_aPrime_witness`: Remark 3.3 anti-derivation classification, inverse
  matrix formula, and witness where `a' = 0` gives an inverse in `M₇`.

## Source correspondence

From `main.tex` (`arXiv:2411.14731v1`):

* `\label{suit}`, `\label{sys1}`, `\label{sys2}` (`main.tex:1032-1205`):
  `Sl2MatrixEquations`, `isAntiRotaBaxterOp_endOfRowMatrix_iff`, `sl2_antiRB_classification`.
* Theorem (`main.tex:948-1028`): `sl2Mat1`–`sl2Mat10`, `IsInSl2AntiRBList`,
  `sl2_antiRB_classification`, `sl2_all_ten_families_strong`.
* Remark 3.2 (`main.tex:1255-1275`): `sl2_rem3_2_repaired`.
* Remark 3.3 (`main.tex:112`, `1277-1297`):
  `isAntiRotaBaxterOp_symm_of_isDeltaDerivation_neg_one`, `sl2AntiDerivMatrix`,
  `isDeltaDerivation_neg_one_iff_matrix`, `sl2AntiDerivMatrix_det`,
  `rowMatrixOfEnd_symm_antiDeriv`, `sl2AntiDerivInv_eq_sl2Mat9`.
-/

public section

namespace Papers.arxiv_2411_14731

open LieAlgebra Module

/-! ### 1. Matrix system `(sys1)` and basis reduction -/

section MatrixEquations

/-- The nine-equation quadratic system `(sys1)` characterizing anti-Rota-Baxter operators
on `sl (Fin 2) ℂ` with row matrix `M` in `sl2Basis`. -/
def Sl2MatrixEquations (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  4 * M 0 0 * M 1 2 + (M 0 0 + M 1 1) * M 2 0 = 0 ∧
  4 * M 0 2 * M 1 1 + (M 0 0 + M 1 1) * M 2 1 = 0 ∧
  -(M 0 1 * M 1 0) + M 0 0 * M 1 1 + 4 * M 0 2 * M 1 2 +
    (M 0 0 + M 1 1) * M 2 2 = 0 ∧
  2 * M 0 0 ^ 2 - 2 * M 0 1 * M 1 0 - 2 * M 0 2 * M 2 0 + M 2 0 * M 2 1 +
    4 * M 0 0 * M 2 2 = 0 ∧
  2 * M 0 0 * M 0 1 - 2 * M 0 1 * M 1 1 + 2 * M 0 2 * M 2 1 + M 2 1 ^ 2 = 0 ∧
  2 * M 0 0 * M 0 2 - 2 * M 0 1 * M 1 2 - M 0 1 * M 2 0 + M 0 0 * M 2 1 +
    2 * M 0 2 * M 2 2 + M 2 1 * M 2 2 = 0 ∧
  2 * M 0 0 * M 1 0 - 2 * M 1 0 * M 1 1 - 2 * M 1 2 * M 2 0 - M 2 0 ^ 2 = 0 ∧
  2 * M 0 1 * M 1 0 - 2 * M 1 1 ^ 2 + 2 * M 1 2 * M 2 1 - M 2 0 * M 2 1 -
    4 * M 1 1 * M 2 2 = 0 ∧
  2 * M 0 2 * M 1 0 - 2 * M 1 1 * M 1 2 - M 1 1 * M 2 0 + M 1 0 * M 2 1 -
    2 * M 1 2 * M 2 2 - M 2 0 * M 2 2 = 0

/-- Definitional characterization of `Sl2MatrixEquations`. -/
theorem sl2MatrixEquations_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Sl2MatrixEquations M ↔
      4 * M 0 0 * M 1 2 + (M 0 0 + M 1 1) * M 2 0 = 0 ∧
      4 * M 0 2 * M 1 1 + (M 0 0 + M 1 1) * M 2 1 = 0 ∧
      -(M 0 1 * M 1 0) + M 0 0 * M 1 1 + 4 * M 0 2 * M 1 2 +
        (M 0 0 + M 1 1) * M 2 2 = 0 ∧
      2 * M 0 0 ^ 2 - 2 * M 0 1 * M 1 0 - 2 * M 0 2 * M 2 0 + M 2 0 * M 2 1 +
        4 * M 0 0 * M 2 2 = 0 ∧
      2 * M 0 0 * M 0 1 - 2 * M 0 1 * M 1 1 + 2 * M 0 2 * M 2 1 + M 2 1 ^ 2 = 0 ∧
      2 * M 0 0 * M 0 2 - 2 * M 0 1 * M 1 2 - M 0 1 * M 2 0 + M 0 0 * M 2 1 +
        2 * M 0 2 * M 2 2 + M 2 1 * M 2 2 = 0 ∧
      2 * M 0 0 * M 1 0 - 2 * M 1 0 * M 1 1 - 2 * M 1 2 * M 2 0 - M 2 0 ^ 2 = 0 ∧
      2 * M 0 1 * M 1 0 - 2 * M 1 1 ^ 2 + 2 * M 1 2 * M 2 1 - M 2 0 * M 2 1 -
        4 * M 1 1 * M 2 2 = 0 ∧
      2 * M 0 2 * M 1 0 - 2 * M 1 1 * M 1 2 - M 1 1 * M 2 0 + M 1 0 * M 2 1 -
        2 * M 1 2 * M 2 2 - M 2 0 * M 2 2 = 0 :=
  Iff.rfl

/-- Simplification characterization of `Sl2MatrixEquations`. -/
@[simp, grind =]
theorem sl2MatrixEquations_iff {M : Matrix (Fin 3) (Fin 3) ℂ} :
    Sl2MatrixEquations M ↔
      4 * M 0 0 * M 1 2 + (M 0 0 + M 1 1) * M 2 0 = 0 ∧
      4 * M 0 2 * M 1 1 + (M 0 0 + M 1 1) * M 2 1 = 0 ∧
      -(M 0 1 * M 1 0) + M 0 0 * M 1 1 + 4 * M 0 2 * M 1 2 +
        (M 0 0 + M 1 1) * M 2 2 = 0 ∧
      2 * M 0 0 ^ 2 - 2 * M 0 1 * M 1 0 - 2 * M 0 2 * M 2 0 + M 2 0 * M 2 1 +
        4 * M 0 0 * M 2 2 = 0 ∧
      2 * M 0 0 * M 0 1 - 2 * M 0 1 * M 1 1 + 2 * M 0 2 * M 2 1 + M 2 1 ^ 2 = 0 ∧
      2 * M 0 0 * M 0 2 - 2 * M 0 1 * M 1 2 - M 0 1 * M 2 0 + M 0 0 * M 2 1 +
        2 * M 0 2 * M 2 2 + M 2 1 * M 2 2 = 0 ∧
      2 * M 0 0 * M 1 0 - 2 * M 1 0 * M 1 1 - 2 * M 1 2 * M 2 0 - M 2 0 ^ 2 = 0 ∧
      2 * M 0 1 * M 1 0 - 2 * M 1 1 ^ 2 + 2 * M 1 2 * M 2 1 - M 2 0 * M 2 1 -
        4 * M 1 1 * M 2 2 = 0 ∧
      2 * M 0 2 * M 1 0 - 2 * M 1 1 * M 1 2 - M 1 1 * M 2 0 + M 1 0 * M 2 1 -
        2 * M 1 2 * M 2 2 - M 2 0 * M 2 2 = 0 :=
  Iff.rfl

private lemma sl2_eq_iff_repr {x y : SpecialLinear.sl (Fin 2) ℂ} :
    x = y ↔ (sl2Basis.repr x) 0 = (sl2Basis.repr y) 0 ∧
      (sl2Basis.repr x) 1 = (sl2Basis.repr y) 1 ∧
      (sl2Basis.repr x) 2 = (sl2Basis.repr y) 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    apply sl2Basis.repr.injective
    ext t
    fin_cases t <;> assumption

private lemma sl2_lie_repr (u v : SpecialLinear.sl (Fin 2) ℂ) :
    (sl2Basis.repr ⁅u, v⁆) 0 =
      2 * ((sl2Basis.repr u) 0 * (sl2Basis.repr v) 2 -
        (sl2Basis.repr u) 2 * (sl2Basis.repr v) 0) ∧
    (sl2Basis.repr ⁅u, v⁆) 1 =
      -2 * ((sl2Basis.repr u) 1 * (sl2Basis.repr v) 2 -
        (sl2Basis.repr u) 2 * (sl2Basis.repr v) 1) ∧
    (sl2Basis.repr ⁅u, v⁆) 2 =
      (sl2Basis.repr u) 0 * (sl2Basis.repr v) 1 -
        (sl2Basis.repr u) 1 * (sl2Basis.repr v) 0 := by
  have hu : u.val 1 1 = -u.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero u
  have hv : v.val 1 1 = -v.val 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero v
  simp only [sl2Basis_repr_zero, sl2Basis_repr_one, sl2Basis_repr_two,
    LieSubalgebra.coe_bracket, Ring.lie_def,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hu, hv]
  refine ⟨by ring, by ring, by ring⟩

private lemma endOfRowMatrix_repr (M : Matrix (Fin 3) (Fin 3) ℂ)
    (x : SpecialLinear.sl (Fin 2) ℂ) (j : Fin 3) :
    (sl2Basis.repr (endOfRowMatrix M x)) j =
      (sl2Basis.repr x) 0 * M 0 j + (sl2Basis.repr x) 1 * M 1 j +
        (sl2Basis.repr x) 2 * M 2 j := by
  have hrepr := congrArg (fun z ↦ (sl2Basis.repr (endOfRowMatrix M z)) j)
    (sl2Basis.sum_repr x).symm
  rw [map_sum] at hrepr
  simp only [map_smul, endOfRowMatrix_apply_basis, Fin.sum_univ_three, Fin.isValue] at hrepr
  rw [hrepr]
  fin_cases j <;> simp

private lemma sl2_antiRB_basis_pair_iff (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ⁅endOfRowMatrix M (sl2Basis i), endOfRowMatrix M (sl2Basis j)⁆ =
      -endOfRowMatrix M
        (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
          ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆) ↔
      (sl2Basis.repr
        (⁅endOfRowMatrix M (sl2Basis i), endOfRowMatrix M (sl2Basis j)⁆ +
          endOfRowMatrix M
            (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
              ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆))) 0 = 0 ∧
      (sl2Basis.repr
        (⁅endOfRowMatrix M (sl2Basis i), endOfRowMatrix M (sl2Basis j)⁆ +
          endOfRowMatrix M
            (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
              ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆))) 1 = 0 ∧
      (sl2Basis.repr
        (⁅endOfRowMatrix M (sl2Basis i), endOfRowMatrix M (sl2Basis j)⁆ +
          endOfRowMatrix M
            (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
              ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆))) 2 = 0 := by
  rw [eq_neg_iff_add_eq_zero, sl2_eq_iff_repr]
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]

private lemma antiRB_pair_self {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x : L) :
    ⁅R x, R x⁆ = -R (⁅R x, x⁆ + ⁅x, R x⁆) := by
  rw [lie_self, ← lie_skew (R x) x, neg_add_cancel, map_zero, neg_zero]

private lemma antiRB_pair_symm {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) {x y : L}
    (h : ⁅R x, R y⁆ = -R (⁅R x, y⁆ + ⁅x, R y⁆)) :
    ⁅R y, R x⁆ = -R (⁅R y, x⁆ + ⁅y, R x⁆) := by
  rw [← lie_skew (R y) (R x), h, neg_neg, ← lie_skew (R y) x, ← lie_skew y (R x),
    ← neg_add, map_neg, neg_neg, add_comm]

/-- A matrix operator `endOfRowMatrix M` on `sl (Fin 2) ℂ` is anti-Rota-Baxter if and only
if `M` satisfies the nine-equation system `Sl2MatrixEquations M`. -/
theorem isAntiRotaBaxterOp_endOfRowMatrix_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsAntiRotaBaxterOp (endOfRowMatrix M) ↔ Sl2MatrixEquations M := by
  constructor
  · intro hR
    have h01 := (sl2_antiRB_basis_pair_iff M 0 1).mp (hR.map_lie (sl2Basis 0) (sl2Basis 1))
    have h02 := (sl2_antiRB_basis_pair_iff M 0 2).mp (hR.map_lie (sl2Basis 0) (sl2Basis 2))
    have h12 := (sl2_antiRB_basis_pair_iff M 1 2).mp (hR.map_lie (sl2Basis 1) (sl2Basis 2))
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, endOfRowMatrix_repr,
      (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1, (sl2_lie_repr _ _).2.2,
      Basis.repr_self, Finsupp.single_apply, Fin.isValue] at h01 h02 h12
    norm_num at h01 h02 h12
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | linear_combination h01.1
      | linear_combination h01.2.1
      | linear_combination h01.2.2
      | linear_combination h02.1
      | linear_combination h02.2.1
      | linear_combination h02.2.2
      | linear_combination h12.1
      | linear_combination h12.2.1
      | linear_combination h12.2.2
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    have h01 : ⁅endOfRowMatrix M (sl2Basis 0), endOfRowMatrix M (sl2Basis 1)⁆ =
        -endOfRowMatrix M
          (⁅endOfRowMatrix M (sl2Basis 0), sl2Basis 1⁆ +
            ⁅sl2Basis 0, endOfRowMatrix M (sl2Basis 1)⁆) := by
      rw [sl2_antiRB_basis_pair_iff]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, endOfRowMatrix_repr,
        (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1, (sl2_lie_repr _ _).2.2,
        Basis.repr_self, Finsupp.single_apply, Fin.isValue]
      norm_num
      exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩
    have h02 : ⁅endOfRowMatrix M (sl2Basis 0), endOfRowMatrix M (sl2Basis 2)⁆ =
        -endOfRowMatrix M
          (⁅endOfRowMatrix M (sl2Basis 0), sl2Basis 2⁆ +
            ⁅sl2Basis 0, endOfRowMatrix M (sl2Basis 2)⁆) := by
      rw [sl2_antiRB_basis_pair_iff]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, endOfRowMatrix_repr,
        (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1, (sl2_lie_repr _ _).2.2,
        Basis.repr_self, Finsupp.single_apply, Fin.isValue]
      norm_num
      exact ⟨by linear_combination e4, by linear_combination e5, by linear_combination e6⟩
    have h12 : ⁅endOfRowMatrix M (sl2Basis 1), endOfRowMatrix M (sl2Basis 2)⁆ =
        -endOfRowMatrix M
          (⁅endOfRowMatrix M (sl2Basis 1), sl2Basis 2⁆ +
            ⁅sl2Basis 1, endOfRowMatrix M (sl2Basis 2)⁆) := by
      rw [sl2_antiRB_basis_pair_iff]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, endOfRowMatrix_repr,
        (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1, (sl2_lie_repr _ _).2.2,
        Basis.repr_self, Finsupp.single_apply, Fin.isValue]
      norm_num
      exact ⟨by linear_combination e7, by linear_combination e8, by linear_combination e9⟩
    refine isAntiRotaBaxterOp_of_basis sl2Basis (endOfRowMatrix M) fun i j ↦ ?_
    match i, j with
    | 0, 0 => exact antiRB_pair_self _ _
    | 0, 1 => exact h01
    | 0, 2 => exact h02
    | 1, 0 => exact antiRB_pair_symm _ h01
    | 1, 1 => exact antiRB_pair_self _ _
    | 1, 2 => exact h12
    | 2, 0 => exact antiRB_pair_symm _ h02
    | 2, 1 => exact antiRB_pair_symm _ h12
    | 2, 2 => exact antiRB_pair_self _ _

/-- Equivalence between `IsAntiRotaBaxterOp R` and `Sl2MatrixEquations (rowMatrixOfEnd R)`. -/
theorem isAntiRotaBaxterOp_iff_sl2MatrixEquations
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    IsAntiRotaBaxterOp R ↔ Sl2MatrixEquations (rowMatrixOfEnd R) := by
  conv_lhs => rw [← endOfRowMatrix_rowMatrixOfEnd R]
  exact isAntiRotaBaxterOp_endOfRowMatrix_iff (rowMatrixOfEnd R)

end MatrixEquations

/-! ### 2. The ten matrix families `M₁..M₁₀` and full classification -/

section TenFamilies

/-- Family `M₁(d, m)`. -/
def sl2Mat1 (d m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 0], ![d, 0, 0], ![0, 0, m]]

/-- Defining formula for `sl2Mat1`. -/
theorem sl2Mat1_def (d m : ℂ) :
    sl2Mat1 d m = Matrix.of ![![0, 0, 0], ![d, 0, 0], ![0, 0, m]] := by
  rw [sl2Mat1]

/-- Family `M₂(d, h)` (`h ≠ 0` in the classification list). -/
def sl2Mat2 (d h : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 0], ![d, 0, h], ![0, 0, 0]]

/-- Defining formula for `sl2Mat2`. -/
theorem sl2Mat2_def (d h : ℂ) :
    sl2Mat2 d h = Matrix.of ![![0, 0, 0], ![d, 0, h], ![0, 0, 0]] := by
  rw [sl2Mat2]

/-- Family `M₃(b, c)` (`c ≠ 0` in the classification list). -/
def sl2Mat3 (b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, b, c], ![0, 0, 0], ![0, 0, 0]]

/-- Defining formula for `sl2Mat3`. -/
theorem sl2Mat3_def (b c : ℂ) :
    sl2Mat3 b c = Matrix.of ![![0, b, c], ![0, 0, 0], ![0, 0, 0]] := by
  rw [sl2Mat3]

/-- Family `M₄(b, m)` (`b ≠ 0` in the classification list). -/
def sl2Mat4 (b m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, b, 0], ![0, 0, 0], ![0, 0, m]]

/-- Defining formula for `sl2Mat4`. -/
theorem sl2Mat4_def (b m : ℂ) :
    sl2Mat4 b m = Matrix.of ![![0, b, 0], ![0, 0, 0], ![0, 0, m]] := by
  rw [sl2Mat4]

/-- Family `M₅(d, k, m)` (`k ≠ 0` in the classification list). -/
noncomputable def sl2Mat5 (d k m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 0], ![d, 0, -k / 2], ![k, 0, m]]

/-- Defining formula for `sl2Mat5`. -/
theorem sl2Mat5_def (d k m : ℂ) :
    sl2Mat5 d k m = Matrix.of ![![0, 0, 0], ![d, 0, -k / 2], ![k, 0, m]] := by
  rw [sl2Mat5]

/-- Family `M₆(b, k, m)` (`b ≠ 0, k ≠ 0` in the classification list). -/
noncomputable def sl2Mat6 (b k m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, b, 0], ![0, 0, -k / 2], ![k, 0, m]]

/-- Defining formula for `sl2Mat6`. -/
theorem sl2Mat6_def (b k m : ℂ) :
    sl2Mat6 b k m = Matrix.of ![![0, b, 0], ![0, 0, -k / 2], ![k, 0, m]] := by
  rw [sl2Mat6]

/-- Family `M₇(b, c, d, m)` (`c ≠ 0` in the classification list). -/
noncomputable def sl2Mat7 (b c d m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, b, c], ![d, 0, b * d / (4 * c)], ![-(b * d) / (2 * c), -2 * c, m]]

/-- Defining formula for `sl2Mat7`. -/
theorem sl2Mat7_def (b c d m : ℂ) :
    sl2Mat7 b c d m =
      Matrix.of ![![0, b, c], ![d, 0, b * d / (4 * c)], ![-(b * d) / (2 * c), -2 * c, m]] := by
  rw [sl2Mat7]

/-- Family `M₈(a, l)` (`a ≠ 0, l ≠ 0` in the classification list). -/
noncomputable def sl2Mat8 (a l : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![a, -l ^ 2 / (4 * a), 0], ![4 * a ^ 3 / l ^ 2, -a, 0], ![-4 * a ^ 2 / l, l, 0]]

/-- Defining formula for `sl2Mat8`. -/
theorem sl2Mat8_def (a l : ℂ) :
    sl2Mat8 a l =
      Matrix.of
        ![![a, -l ^ 2 / (4 * a), 0], ![4 * a ^ 3 / l ^ 2, -a, 0],
          ![-4 * a ^ 2 / l, l, 0]] := by
  rw [sl2Mat8]

/-- Family `M₉(a, b, c, d, h)` (`a ≠ 0` in the classification list). -/
noncomputable def sl2Mat9 (a b c d h : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![a, b, c], ![d, a, h], ![-2 * h, -2 * c, (b * d - a ^ 2 - 4 * c * h) / (2 * a)]]

/-- Defining formula for `sl2Mat9`. -/
theorem sl2Mat9_def (a b c d h : ℂ) :
    sl2Mat9 a b c d h =
      Matrix.of
        ![![a, b, c], ![d, a, h],
          ![-2 * h, -2 * c, (b * d - a ^ 2 - 4 * c * h) / (2 * a)]] := by
  rw [sl2Mat9]

/-- Family `M₁₀(a, c, g)` (`c ≠ 0, a ≠ g, a ≠ -g` in the classification list). -/
noncomputable def sl2Mat10 (a c g : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![a, 4 * c ^ 2 * g / (a + g) ^ 2, c],
      ![a * (a + g) ^ 2 / (4 * c ^ 2), g, (a + g) ^ 2 / (4 * c)],
      ![-a * (a + g) / c, -4 * c * g / (a + g), -a - g]]

/-- Defining formula for `sl2Mat10`. -/
theorem sl2Mat10_def (a c g : ℂ) :
    sl2Mat10 a c g =
      Matrix.of
        ![![a, 4 * c ^ 2 * g / (a + g) ^ 2, c],
          ![a * (a + g) ^ 2 / (4 * c ^ 2), g, (a + g) ^ 2 / (4 * c)],
          ![-a * (a + g) / c, -4 * c * g / (a + g), -a - g]] := by
  rw [sl2Mat10]

/-- Membership of a `3 × 3` complex matrix in the ten-family classification list `M₁..M₁₀`. -/
def IsInSl2AntiRBList (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∃ d m : ℂ, M = sl2Mat1 d m) ∨
  (∃ d h : ℂ, h ≠ 0 ∧ M = sl2Mat2 d h) ∨
  (∃ b c : ℂ, c ≠ 0 ∧ M = sl2Mat3 b c) ∨
  (∃ b m : ℂ, b ≠ 0 ∧ M = sl2Mat4 b m) ∨
  (∃ d k m : ℂ, k ≠ 0 ∧ M = sl2Mat5 d k m) ∨
  (∃ b k m : ℂ, b ≠ 0 ∧ k ≠ 0 ∧ M = sl2Mat6 b k m) ∨
  (∃ b c d m : ℂ, c ≠ 0 ∧ M = sl2Mat7 b c d m) ∨
  (∃ a l : ℂ, a ≠ 0 ∧ l ≠ 0 ∧ M = sl2Mat8 a l) ∨
  (∃ a b c d h : ℂ, a ≠ 0 ∧ M = sl2Mat9 a b c d h) ∨
  (∃ a c g : ℂ, c ≠ 0 ∧ a ≠ g ∧ a ≠ -g ∧ M = sl2Mat10 a c g)

/-- Definitional characterization of `IsInSl2AntiRBList`. -/
theorem isInSl2AntiRBList_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsInSl2AntiRBList M ↔
      (∃ d m : ℂ, M = sl2Mat1 d m) ∨
      (∃ d h : ℂ, h ≠ 0 ∧ M = sl2Mat2 d h) ∨
      (∃ b c : ℂ, c ≠ 0 ∧ M = sl2Mat3 b c) ∨
      (∃ b m : ℂ, b ≠ 0 ∧ M = sl2Mat4 b m) ∨
      (∃ d k m : ℂ, k ≠ 0 ∧ M = sl2Mat5 d k m) ∨
      (∃ b k m : ℂ, b ≠ 0 ∧ k ≠ 0 ∧ M = sl2Mat6 b k m) ∨
      (∃ b c d m : ℂ, c ≠ 0 ∧ M = sl2Mat7 b c d m) ∨
      (∃ a l : ℂ, a ≠ 0 ∧ l ≠ 0 ∧ M = sl2Mat8 a l) ∨
      (∃ a b c d h : ℂ, a ≠ 0 ∧ M = sl2Mat9 a b c d h) ∨
      (∃ a c g : ℂ, c ≠ 0 ∧ a ≠ g ∧ a ≠ -g ∧ M = sl2Mat10 a c g) :=
  Iff.rfl

/-- Simplification characterization of `IsInSl2AntiRBList`. -/
@[simp, grind =]
theorem isInSl2AntiRBList_iff {M : Matrix (Fin 3) (Fin 3) ℂ} :
    IsInSl2AntiRBList M ↔
      (∃ d m : ℂ, M = sl2Mat1 d m) ∨
      (∃ d h : ℂ, h ≠ 0 ∧ M = sl2Mat2 d h) ∨
      (∃ b c : ℂ, c ≠ 0 ∧ M = sl2Mat3 b c) ∨
      (∃ b m : ℂ, b ≠ 0 ∧ M = sl2Mat4 b m) ∨
      (∃ d k m : ℂ, k ≠ 0 ∧ M = sl2Mat5 d k m) ∨
      (∃ b k m : ℂ, b ≠ 0 ∧ k ≠ 0 ∧ M = sl2Mat6 b k m) ∨
      (∃ b c d m : ℂ, c ≠ 0 ∧ M = sl2Mat7 b c d m) ∨
      (∃ a l : ℂ, a ≠ 0 ∧ l ≠ 0 ∧ M = sl2Mat8 a l) ∨
      (∃ a b c d h : ℂ, a ≠ 0 ∧ M = sl2Mat9 a b c d h) ∨
      (∃ a c g : ℂ, c ≠ 0 ∧ a ≠ g ∧ a ≠ -g ∧ M = sl2Mat10 a c g) :=
  Iff.rfl

private lemma mat3_ext_entries {M N : Matrix (Fin 3) (Fin 3) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma sl2MatrixEquations_of_isInSl2AntiRBList {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : IsInSl2AntiRBList M) : Sl2MatrixEquations M := by
  rcases hM with ⟨d, m, rfl⟩ | ⟨d, h, _, rfl⟩ | ⟨b, c, _, rfl⟩ | ⟨b, m, _, rfl⟩ |
    ⟨d, k, m, _, rfl⟩ | ⟨b, k, m, _, _, rfl⟩ | ⟨b, c, d, m, hc, rfl⟩ |
    ⟨a, l, ha, hl, rfl⟩ | ⟨a, b, c, d, h, ha, rfl⟩ | ⟨a, c, g, hc, _, hag, rfl⟩
  · simp [Sl2MatrixEquations, sl2Mat1]
  · simp [Sl2MatrixEquations, sl2Mat2]
  · simp [Sl2MatrixEquations, sl2Mat3]
  · simp [Sl2MatrixEquations, sl2Mat4]
  · simp only [sl2MatrixEquations_iff, sl2Mat5, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    repeat' apply And.intro
    all_goals ring
  · simp only [sl2MatrixEquations_iff, sl2Mat6, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    repeat' apply And.intro
    all_goals ring
  · simp only [sl2MatrixEquations_iff, sl2Mat7, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    repeat' apply And.intro
    all_goals (field_simp; ring)
  · simp only [sl2MatrixEquations_iff, sl2Mat8, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    repeat' apply And.intro
    all_goals (field_simp; ring)
  · simp only [sl2MatrixEquations_iff, sl2Mat9, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    repeat' apply And.intro
    all_goals (field_simp; ring)
  · have hag0 : a + g ≠ 0 := fun h0 ↦ hag (eq_neg_of_add_eq_zero_left h0)
    simp only [sl2MatrixEquations_iff, sl2Mat10, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    repeat' apply And.intro
    all_goals (field_simp; ring)

private lemma sl2MatrixEquations_case1 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (ha : M 0 0 = 0) (hg : M 1 1 = 0) (hM : Sl2MatrixEquations M) :
    IsInSl2AntiRBList M := by
  rcases hM with ⟨_, _, e3, e4, e5, e6, e7, e8, e9⟩
  simp only [ha, hg] at e3 e4 e5 e6 e7 e8 e9
  set b := M 0 1
  set c := M 0 2
  set d := M 1 0
  set h := M 1 2
  set k := M 2 0
  set l := M 2 1
  set m := M 2 2
  by_cases hl : l = 0
  · simp only [hl] at e3 e4 e5 e6 e7 e8 e9
    by_cases hk : k = 0
    · simp only [hk] at e3 e4 e6 e9
      have hbd : b * d = 0 := by linear_combination -e4 / 2
      have hch : c * h = 0 := by linear_combination (e3 + hbd) / 4
      have hbh_cm : b * h = c * m := by linear_combination -e6 / 2
      have hcd_hm : c * d = h * m := by linear_combination e9 / 2
      by_cases hb : b = 0
      · rw [hb, zero_mul] at hbh_cm
        by_cases hc : c = 0
        · rw [hc, zero_mul] at hcd_hm
          by_cases hh : h = 0
          · left
            exact ⟨d, m, mat3_ext_entries ha hb hc rfl hg hh hk hl rfl⟩
          · have hm : m = 0 := (mul_eq_zero.mp hcd_hm.symm).resolve_left hh
            right; left
            exact ⟨d, h, hh, mat3_ext_entries ha hb hc rfl hg rfl hk hl hm⟩
        · have hh : h = 0 := (mul_eq_zero.mp hch).resolve_left hc
          have hm : m = 0 := (mul_eq_zero.mp hbh_cm.symm).resolve_left hc
          have hd : d = 0 := by
            rw [hm, mul_zero] at hcd_hm
            exact (mul_eq_zero.mp hcd_hm).resolve_left hc
          right; right; left
          exact ⟨b, c, hc, mat3_ext_entries ha rfl rfl hd hg hh hk hl hm⟩
      · have hd : d = 0 := (mul_eq_zero.mp hbd).resolve_left hb
        have hh : h = 0 := by
          by_contra hh
          have hc : c = 0 := (mul_eq_zero.mp hch).resolve_right hh
          rw [hc, zero_mul] at hbh_cm
          exact hb ((mul_eq_zero.mp hbh_cm).resolve_right hh)
        have hcm : c * m = 0 := by rw [← hbh_cm, hh, mul_zero]
        by_cases hc : c = 0
        · right; right; right; left
          exact ⟨b, m, hb, mat3_ext_entries ha rfl hc hd hg hh hk hl rfl⟩
        · have hm : m = 0 := (mul_eq_zero.mp hcm).resolve_left hc
          right; right; left
          exact ⟨b, c, hc, mat3_ext_entries ha rfl rfl hd hg hh hk hl hm⟩
    · have hk2h : 2 * h + k = 0 := by
        have hmul : k * (2 * h + k) = 0 := by linear_combination -e7
        exact (mul_eq_zero.mp hmul).resolve_left hk
      have hh : h = -k / 2 := by linear_combination hk2h / 2
      have hbd : b * d = 0 := by linear_combination e8 / 2
      have hck : c * k = 0 := by linear_combination (-e4 - 2 * hbd) / 2
      have hc : c = 0 := (mul_eq_zero.mp hck).resolve_right hk
      by_cases hb : b = 0
      · right; right; right; right; left
        exact ⟨d, k, m, hk, mat3_ext_entries ha hb hc rfl hg hh rfl hl rfl⟩
      · have hd : d = 0 := (mul_eq_zero.mp hbd).resolve_left hb
        right; right; right; right; right; left
        exact ⟨b, k, m, hb, hk, mat3_ext_entries ha rfl hc hd hg hh rfl hl rfl⟩
  · have hl2c : 2 * c + l = 0 := by
      have hmul : l * (2 * c + l) = 0 := by linear_combination e5
      exact (mul_eq_zero.mp hmul).resolve_left hl
    have hlval : l = -2 * c := by linear_combination hl2c
    have hc : c ≠ 0 := by
      intro h0
      apply hl
      rw [hlval, h0, mul_zero]
    have h2hk : 2 * h + k = 0 := by
      by_contra hne
      have hk0 : k = 0 :=
        (mul_eq_zero.mp (by linear_combination -e7 : k * (2 * h + k) = 0)).resolve_right hne
      have hb0 : b = 0 :=
        (mul_eq_zero.mp
          (by linear_combination -e6 + m * hl2c : b * (2 * h + k) = 0)).resolve_right hne
      have hh0 : h = 0 := by
        have hhl : 2 * h * l = 0 := by
          linear_combination e8 - 2 * d * hb0 + l * hk0
        have h2h : 2 * h = 0 := (mul_eq_zero.mp hhl).resolve_right hl
        linear_combination h2h / 2
      apply hne
      rw [hh0, hk0]; ring
    have hh : h = b * d / (4 * c) := by
      have h4ch : 4 * c * h = b * d := by linear_combination e3
      field_simp; linear_combination h4ch
    have hkval : k = -(b * d) / (2 * c) := by
      have h2k : 2 * c * k = -(b * d) := by linear_combination 2 * c * h2hk - e3
      field_simp; linear_combination h2k
    right; right; right; right; right; right; left
    exact ⟨b, c, d, m, hc, mat3_ext_entries ha rfl rfl rfl hg hh hkval hlval rfl⟩

private lemma sl2MatrixEquations_case2 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hag : M 0 0 + M 1 1 = 0) (hg : M 1 1 ≠ 0) (hM : Sl2MatrixEquations M) :
    IsInSl2AntiRBList M := by
  rcases hM with ⟨e1, e2, e3, e4, e5, _, e7, e8, _⟩
  set a := M 0 0
  set b := M 0 1
  set c := M 0 2
  set d := M 1 0
  set g := M 1 1
  set h := M 1 2
  set k := M 2 0
  set l := M 2 1
  set m := M 2 2
  have hga : g = -a := by linear_combination hag
  have ha : a ≠ 0 := by
    intro h0; apply hg; rw [hga, h0, neg_zero]
  have hh : h = 0 := by
    have h4ah : 4 * a * h = 0 := by linear_combination e1 - k * hag
    exact (mul_eq_zero.mp h4ah).resolve_left (mul_ne_zero (by norm_num) ha)
  have hc : c = 0 := by
    have h4cg : 4 * c * g = 0 := by linear_combination e2 - l * hag
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h4cg).resolve_right hg)).resolve_left (by norm_num)
  have hm : m = 0 := by
    simp only [hga, hc, hh] at e4 e8
    have h8am : 8 * a * m = 0 := by linear_combination e4 + e8
    exact (mul_eq_zero.mp h8am).resolve_left (mul_ne_zero (by norm_num) ha)
  have hbd : b * d = -a ^ 2 := by
    linear_combination -e3 + m * hag + 4 * h * hc + a * hga
  have hkl : k * l = -4 * a ^ 2 := by
    linear_combination e4 + 2 * hbd + 2 * k * hc - 4 * a * hm
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkl
    exact (pow_ne_zero 2 ha) (by linear_combination hkl / 4)
  have hb : b = -l ^ 2 / (4 * a) := by
    have h4ab : 4 * a * b = -l ^ 2 := by linear_combination e5 + 2 * b * hag - 2 * l * hc
    field_simp; linear_combination h4ab
  have hk : k = -4 * a ^ 2 / l := by
    field_simp; linear_combination hkl
  have hd : d = 4 * a ^ 3 / l ^ 2 := by
    have h4ad : 4 * a * d = k ^ 2 := by linear_combination e7 + 2 * d * hag + 2 * k * hh
    have hd1 : 4 * a * d * l ^ 2 = 16 * a ^ 4 := by
      linear_combination l ^ 2 * h4ad + (k * l - 4 * a ^ 2) * hkl
    have hd_eq : (4 * a) * (d * l ^ 2) = (4 * a) * (4 * a ^ 3) := by linear_combination hd1
    have hd2 : d * l ^ 2 = 4 * a ^ 3 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) hd_eq
    field_simp; exact hd2
  right; right; right; right; right; right; right; left
  exact ⟨a, l, ha, hl, mat3_ext_entries rfl hb hc hd hga hh hk rfl hm⟩

private lemma sl2MatrixEquations_case3 {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hag : M 0 0 + M 1 1 ≠ 0) (hM : Sl2MatrixEquations M) :
    IsInSl2AntiRBList M := by
  rcases hM with ⟨e1, e2, e3, e4, e5, _, e7, e8, _⟩
  set a := M 0 0
  set b := M 0 1
  set c := M 0 2
  set d := M 1 0
  set g := M 1 1
  set h := M 1 2
  set k := M 2 0
  set l := M 2 1
  set m := M 2 2
  have hk : k = -4 * a * h / (a + g) := by field_simp; linear_combination e1
  have hl : l = -4 * c * g / (a + g) := by field_simp; linear_combination e2
  have hm : m = (b * d - a * g - 4 * c * h) / (a + g) := by
    field_simp; linear_combination e3
  by_cases heq : a = g
  · have ha : a ≠ 0 := by
      intro h0; apply hag; rw [← heq, h0, add_zero]
    have hklm : k = -2 * h ∧ l = -2 * c ∧ m = (b * d - a ^ 2 - 4 * c * h) / (2 * a) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hk, ← heq]; field_simp; ring
      · rw [hl, ← heq]; field_simp; ring
      · rw [hm, ← heq]; field_simp; ring
    right; right; right; right; right; right; right; right; left
    exact ⟨a, b, c, d, h, ha,
      mat3_ext_entries rfl rfl rfl rfl heq.symm rfl hklm.1 hklm.2.1 hklm.2.2⟩
  · have hsub : a - g ≠ 0 := sub_ne_zero.mpr heq
    have h4ch : 4 * c * h = (a + g) ^ 2 := by
      have hfac : (a + g) ^ 2 * (2 * a ^ 2 - 2 * b * d - 2 * c * k + k * l + 4 * a * m -
          (2 * b * d - 2 * g ^ 2 + 2 * h * l - k * l - 4 * g * m)) =
          2 * (a - g) ^ 2 * ((a + g) ^ 2 - 4 * c * h) := by
        rw [hk, hl, hm]
        field_simp
        ring
      have hzero : 2 * (a - g) ^ 2 * ((a + g) ^ 2 - 4 * c * h) = 0 := by
        rw [← hfac]; linear_combination (a + g) ^ 2 * e4 - (a + g) ^ 2 * e8
      have hnz : 2 * (a - g) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsub)
      have hdiff : (a + g) ^ 2 - 4 * c * h = 0 := (mul_eq_zero.mp hzero).resolve_left hnz
      linear_combination -hdiff
    have hc : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at h4ch
      exact pow_ne_zero 2 hag h4ch.symm
    have hh : h = (a + g) ^ 2 / (4 * c) := by field_simp; linear_combination h4ch
    have hb : b = 4 * c ^ 2 * g / (a + g) ^ 2 := by
      have hfac : (a + g) ^ 2 * (2 * a * b - 2 * b * g + 2 * c * l + l ^ 2) =
          2 * (a - g) * (b * (a + g) ^ 2 - 4 * c ^ 2 * g) := by
        rw [hl]; field_simp; ring
      have hzero : 2 * (a - g) * (b * (a + g) ^ 2 - 4 * c ^ 2 * g) = 0 := by
        rw [← hfac]; linear_combination (a + g) ^ 2 * e5
      have hnz : 2 * (a - g) ≠ 0 := mul_ne_zero (by norm_num) hsub
      have hbeq : b * (a + g) ^ 2 = 4 * c ^ 2 * g := by
        linear_combination (mul_eq_zero.mp hzero).resolve_left hnz
      field_simp; exact hbeq
    have hd : d = a * (a + g) ^ 2 / (4 * c ^ 2) := by
      have hfac : (a + g) ^ 2 * (2 * a * d - 2 * d * g - 2 * h * k - k ^ 2) =
          2 * (a - g) * (d * (a + g) ^ 2 - 4 * a * h ^ 2) := by
        rw [hk]; field_simp; ring
      have hzero : 2 * (a - g) * (d * (a + g) ^ 2 - 4 * a * h ^ 2) = 0 := by
        rw [← hfac]; linear_combination (a + g) ^ 2 * e7
      have hnz : 2 * (a - g) ≠ 0 := mul_ne_zero (by norm_num) hsub
      have hdeq : d * (a + g) ^ 2 = 4 * a * h ^ 2 := by
        linear_combination (mul_eq_zero.mp hzero).resolve_left hnz
      rw [hh] at hdeq
      field_simp at hdeq
      field_simp
      linear_combination hdeq
    have hkval : k = -a * (a + g) / c := by
      rw [hk, hh]; field_simp
    have hmval : m = -a - g := by
      rw [hm, hb, hd, hh]; field_simp; ring
    have hag' : a ≠ -g := fun h0 ↦ hag (by linear_combination h0)
    right; right; right; right; right; right; right; right; right
    exact ⟨a, c, g, hc, heq, hag',
      mat3_ext_entries rfl hb rfl hd rfl hh hkval hl hmval⟩

/-- Classification of all anti-Rota-Baxter operators on `sl (Fin 2) ℂ`: a linear operator `R`
is an anti-Rota-Baxter operator if and only if its row matrix in `sl2Basis` belongs to the
ten-family list `M₁..M₁₀`. -/
theorem sl2_antiRB_classification
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    IsAntiRotaBaxterOp R ↔ IsInSl2AntiRBList (rowMatrixOfEnd R) := by
  rw [isAntiRotaBaxterOp_iff_sl2MatrixEquations]
  constructor
  · intro hM
    by_cases hag : rowMatrixOfEnd R 0 0 + rowMatrixOfEnd R 1 1 = 0
    · by_cases hg : rowMatrixOfEnd R 1 1 = 0
      · have ha : rowMatrixOfEnd R 0 0 = 0 := by linear_combination hag - hg
        exact sl2MatrixEquations_case1 ha hg hM
      · exact sl2MatrixEquations_case2 hag hg hM
    · exact sl2MatrixEquations_case3 hag hM
  · exact sl2MatrixEquations_of_isInSl2AntiRBList

end TenFamilies

/-! ### 3. Strong anti-Rota-Baxter operators -/

section StrongAntiRB

private noncomputable def strongCyclic {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x y z : L) : L :=
  ⁅⁅R x, R y⁆, z⁆ + ⁅⁅R y, R z⁆, x⁆ + ⁅⁅R z, R x⁆, y⁆

private lemma strongCyclic_cycle {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x y z : L) :
    strongCyclic R y z x = strongCyclic R x y z := by
  simp only [strongCyclic]; abel

private lemma strongCyclic_swap {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x y z : L) :
    strongCyclic R y x z = -strongCyclic R x y z := by
  simp only [strongCyclic, ← lie_skew (R x) (R y), ← lie_skew (R z) (R y),
    ← lie_skew (R x) (R z), neg_lie]
  abel

private lemma strongCyclic_self_fst {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x z : L) :
    strongCyclic R x x z = 0 := by
  simp only [strongCyclic, lie_self, zero_lie, zero_add, ← lie_skew (R x) (R z), neg_lie,
    neg_add_cancel]

private lemma strongCyclic_self_snd {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x y : L) :
    strongCyclic R x y y = 0 := by
  rw [← strongCyclic_cycle, strongCyclic_self_fst]

private lemma strongCyclic_self_trd {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x y : L) :
    strongCyclic R x y x = 0 := by
  rw [strongCyclic_cycle, strongCyclic_self_fst]

private lemma strongCyclic_fin3 {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (R : L →ₗ[F] L) (x : Fin 3 → L) (h012 : strongCyclic R (x 0) (x 1) (x 2) = 0)
    (i j k : Fin 3) : strongCyclic R (x i) (x j) (x k) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp <;>
    first
    | exact h012
    | exact strongCyclic_self_fst _ _ _
    | exact strongCyclic_self_snd _ _ _
    | exact strongCyclic_self_trd _ _ _
    | (rw [strongCyclic_cycle]; exact h012)
    | (rw [← strongCyclic_cycle]; exact h012)
    | (rw [strongCyclic_swap, h012, neg_zero])
    | (rw [strongCyclic_swap, strongCyclic_cycle, h012, neg_zero])
    | (rw [← strongCyclic_cycle, strongCyclic_swap, strongCyclic_cycle, h012, neg_zero])

private lemma isStrongAntiRotaBaxterOp_endOfRowMatrix_of_strong012
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hR : IsAntiRotaBaxterOp (endOfRowMatrix M))
    (hs0 : 2 * M 0 0 * M 1 2 - 2 * M 0 2 * M 1 0 - M 1 0 * M 2 1 + M 1 1 * M 2 0 = 0)
    (hs1 : -M 0 0 * M 2 1 + 2 * M 0 1 * M 1 2 + M 0 1 * M 2 0 - 2 * M 0 2 * M 1 1 = 0)
    (hs2 : -M 0 0 * M 2 2 + M 0 2 * M 2 0 + M 1 1 * M 2 2 - M 1 2 * M 2 1 = 0) :
    IsStrongAntiRotaBaxterOp (endOfRowMatrix M) := by
  have h012 :
      strongCyclic (endOfRowMatrix M) (sl2Basis 0) (sl2Basis 1) (sl2Basis 2) = 0 := by
    rw [sl2_eq_iff_repr]
    simp only [strongCyclic, map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero,
      Pi.add_apply, Pi.zero_apply, (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1,
      (sl2_lie_repr _ _).2.2, endOfRowMatrix_repr, Basis.repr_self, Finsupp.single_apply,
      Fin.isValue]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> [linear_combination 2 * hs0; linear_combination 2 * hs1;
      linear_combination 2 * hs2]
  refine isStrongAntiRotaBaxterOp_of_basis sl2Basis hR fun i j k ↦ ?_
  exact strongCyclic_fin3 (endOfRowMatrix M) sl2Basis h012 i j k

/-- Every matrix in `M₁..M₁₀` defines a strong anti-Rota-Baxter operator on `sl (Fin 2) ℂ`. -/
theorem sl2_all_ten_families_strong (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : IsInSl2AntiRBList M) :
    IsStrongAntiRotaBaxterOp (endOfRowMatrix M) := by
  have hAnti : IsAntiRotaBaxterOp (endOfRowMatrix M) :=
    (isAntiRotaBaxterOp_endOfRowMatrix_iff M).mpr (sl2MatrixEquations_of_isInSl2AntiRBList hM)
  rcases hM with ⟨d, m, rfl⟩ | ⟨d, h, _, rfl⟩ | ⟨b, c, _, rfl⟩ | ⟨b, m, _, rfl⟩ |
    ⟨d, k, m, _, rfl⟩ | ⟨b, k, m, _, _, rfl⟩ | ⟨b, c, d, m, hc, rfl⟩ |
    ⟨a, l, ha, hl, rfl⟩ | ⟨a, b, c, d, h, ha, rfl⟩ | ⟨a, c, g, hc, _, hag, rfl⟩ <;>
    refine isStrongAntiRotaBaxterOp_endOfRowMatrix_of_strong012 _ hAnti ?_ ?_ ?_
  · simp [sl2Mat1]
  · simp [sl2Mat1]
  · simp [sl2Mat1]
  · simp [sl2Mat2]
  · simp [sl2Mat2]
  · simp [sl2Mat2]
  · simp [sl2Mat3]
  · simp [sl2Mat3]
  · simp [sl2Mat3]
  · simp [sl2Mat4]
  · simp [sl2Mat4]
  · simp [sl2Mat4]
  · simp [sl2Mat5]
  · simp [sl2Mat5]
  · simp [sl2Mat5]
  · simp [sl2Mat6]
  · simp only [sl2Mat6, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  · simp [sl2Mat6]
  · simp only [sl2Mat7, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; field_simp; ring
  · simp only [sl2Mat7, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; field_simp; ring
  · simp only [sl2Mat7, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; field_simp; ring
  · simp only [sl2Mat8, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; field_simp; ring
  · simp only [sl2Mat8, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; field_simp; ring
  · simp [sl2Mat8]
  · simp only [sl2Mat9, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  · simp only [sl2Mat9, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  · simp only [sl2Mat9, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
  all_goals
    have hag0 : a + g ≠ 0 := fun h0 ↦ hag (eq_neg_of_add_eq_zero_left h0)
    simp only [sl2Mat10, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; field_simp; ring

/-- Every anti-Rota-Baxter operator on `sl (Fin 2) ℂ` is strong. -/
theorem isStrongAntiRotaBaxterOp_of_isAntiRotaBaxterOp_sl2
    {R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ}
    (hR : IsAntiRotaBaxterOp R) : IsStrongAntiRotaBaxterOp R := by
  have hlist : IsInSl2AntiRBList (rowMatrixOfEnd R) := (sl2_antiRB_classification R).mp hR
  simpa [endOfRowMatrix_rowMatrixOfEnd] using sl2_all_ten_families_strong (rowMatrixOfEnd R) hlist

/-- On `sl (Fin 2) ℂ`, strong anti-Rota-Baxter coincides with anti-Rota-Baxter. -/
theorem isStrongAntiRotaBaxterOp_iff_isAntiRotaBaxterOp_sl2
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    IsStrongAntiRotaBaxterOp R ↔ IsAntiRotaBaxterOp R :=
  ⟨fun h ↦ (isStrongAntiRotaBaxterOp_iff.mp h).1,
    isStrongAntiRotaBaxterOp_of_isAntiRotaBaxterOp_sl2⟩

/-- On `sl (Fin 2) ℂ`, `endOfRowMatrix M` is strong iff it is anti-Rota-Baxter. -/
theorem isStrongAntiRotaBaxterOp_endOfRowMatrix_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsStrongAntiRotaBaxterOp (endOfRowMatrix M) ↔ IsAntiRotaBaxterOp (endOfRowMatrix M) :=
  isStrongAntiRotaBaxterOp_iff_isAntiRotaBaxterOp_sl2 (endOfRowMatrix M)

/-- The four-family subset `{M₁, M₂, M₅, M₆}` of row matrices `sl2Mat1`, `sl2Mat2`, `sl2Mat5`,
and `sl2Mat6` on `sl (Fin 2) ℂ`. -/
def IsClaimedStrongSl2Mat (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∃ d m : ℂ, M = sl2Mat1 d m) ∨
  (∃ d h : ℂ, h ≠ 0 ∧ M = sl2Mat2 d h) ∨
  (∃ d k m : ℂ, k ≠ 0 ∧ M = sl2Mat5 d k m) ∨
  (∃ b k m : ℂ, b ≠ 0 ∧ k ≠ 0 ∧ M = sl2Mat6 b k m)

/-- Definitional characterization of `IsClaimedStrongSl2Mat`. -/
theorem isClaimedStrongSl2Mat_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsClaimedStrongSl2Mat M ↔
      (∃ d m : ℂ, M = sl2Mat1 d m) ∨
      (∃ d h : ℂ, h ≠ 0 ∧ M = sl2Mat2 d h) ∨
      (∃ d k m : ℂ, k ≠ 0 ∧ M = sl2Mat5 d k m) ∨
      (∃ b k m : ℂ, b ≠ 0 ∧ k ≠ 0 ∧ M = sl2Mat6 b k m) :=
  Iff.rfl

/-- Simplification characterization of `IsClaimedStrongSl2Mat`. -/
@[simp, grind =]
theorem isClaimedStrongSl2Mat_iff {M : Matrix (Fin 3) (Fin 3) ℂ} :
    IsClaimedStrongSl2Mat M ↔
      (∃ d m : ℂ, M = sl2Mat1 d m) ∨
      (∃ d h : ℂ, h ≠ 0 ∧ M = sl2Mat2 d h) ∨
      (∃ d k m : ℂ, k ≠ 0 ∧ M = sl2Mat5 d k m) ∨
      (∃ b k m : ℂ, b ≠ 0 ∧ k ≠ 0 ∧ M = sl2Mat6 b k m) :=
  Iff.rfl

private lemma not_isClaimedStrongSl2Mat_of_entry02_ne_zero {M : Matrix (Fin 3) (Fin 3) ℂ}
    (h02 : M 0 2 ≠ 0) : ¬ IsClaimedStrongSl2Mat M := by
  rintro (⟨d, m, rfl⟩ | ⟨d, h, _, rfl⟩ | ⟨d, k, m, _, rfl⟩ | ⟨b, k, m, _, _, rfl⟩) <;>
    exact h02 (by simp [sl2Mat1, sl2Mat2, sl2Mat5, sl2Mat6])

private lemma not_isClaimedStrongSl2Mat_of_entry00_ne_zero {M : Matrix (Fin 3) (Fin 3) ℂ}
    (h00 : M 0 0 ≠ 0) : ¬ IsClaimedStrongSl2Mat M := by
  rintro (⟨d, m, rfl⟩ | ⟨d, h, _, rfl⟩ | ⟨d, k, m, _, rfl⟩ | ⟨b, k, m, _, _, rfl⟩) <;>
    exact h00 (by simp [sl2Mat1, sl2Mat2, sl2Mat5, sl2Mat6])

/-- Explicit strong anti-Rota-Baxter operators in each of the six families `M₃, M₄, M₇, M₈,
M₉, M₁₀` that lie outside `{M₁, M₂, M₅, M₆}`. -/
theorem sl2_strong_counterexamples :
    (IsStrongAntiRotaBaxterOp (endOfRowMatrix (sl2Mat3 0 1)) ∧
      ¬ IsClaimedStrongSl2Mat (sl2Mat3 0 1)) ∧
    (IsStrongAntiRotaBaxterOp (endOfRowMatrix (sl2Mat4 1 1)) ∧
      ¬ IsClaimedStrongSl2Mat (sl2Mat4 1 1)) ∧
    (IsStrongAntiRotaBaxterOp (endOfRowMatrix (sl2Mat7 1 1 1 0)) ∧
      ¬ IsClaimedStrongSl2Mat (sl2Mat7 1 1 1 0)) ∧
    (IsStrongAntiRotaBaxterOp (endOfRowMatrix (sl2Mat8 1 2)) ∧
      ¬ IsClaimedStrongSl2Mat (sl2Mat8 1 2)) ∧
    (IsStrongAntiRotaBaxterOp (endOfRowMatrix (sl2Mat9 1 0 0 0 0)) ∧
      ¬ IsClaimedStrongSl2Mat (sl2Mat9 1 0 0 0 0)) ∧
    (IsStrongAntiRotaBaxterOp (endOfRowMatrix (sl2Mat10 1 1 0)) ∧
      ¬ IsClaimedStrongSl2Mat (sl2Mat10 1 1 0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact sl2_all_ten_families_strong _ (by right; right; left; exact ⟨0, 1, one_ne_zero, rfl⟩)
  · exact not_isClaimedStrongSl2Mat_of_entry02_ne_zero (by simp [sl2Mat3])
  · exact sl2_all_ten_families_strong _
      (by right; right; right; left; exact ⟨1, 1, one_ne_zero, rfl⟩)
  · rintro (⟨d, m, h⟩ | ⟨d, h', _, h⟩ | ⟨d, k, m, _, h⟩ | ⟨b, k, m, _, hk, h⟩)
    · have := congrArg (fun N ↦ N 0 1) h; simp [sl2Mat4, sl2Mat1] at this
    · have := congrArg (fun N ↦ N 0 1) h; simp [sl2Mat4, sl2Mat2] at this
    · have := congrArg (fun N ↦ N 0 1) h; simp [sl2Mat4, sl2Mat5] at this
    · have := congrArg (fun N ↦ N 2 0) h; simp [sl2Mat4, sl2Mat6] at this; exact hk this.symm
  · exact sl2_all_ten_families_strong _
      (by right; right; right; right; right; right; left; exact ⟨1, 1, 1, 0, one_ne_zero, rfl⟩)
  · exact not_isClaimedStrongSl2Mat_of_entry02_ne_zero (by simp [sl2Mat7])
  · exact sl2_all_ten_families_strong _
      (by right; right; right; right; right; right; right; left
          exact ⟨1, 2, one_ne_zero, two_ne_zero, rfl⟩)
  · exact not_isClaimedStrongSl2Mat_of_entry00_ne_zero (by simp [sl2Mat8])
  · exact sl2_all_ten_families_strong _
      (by right; right; right; right; right; right; right; right; left
          exact ⟨1, 0, 0, 0, 0, one_ne_zero, rfl⟩)
  · exact not_isClaimedStrongSl2Mat_of_entry00_ne_zero (by simp [sl2Mat9])
  · exact sl2_all_ten_families_strong _
      (by right; right; right; right; right; right; right; right; right
          exact ⟨1, 1, 0, one_ne_zero, one_ne_zero, by norm_num, rfl⟩)
  · exact not_isClaimedStrongSl2Mat_of_entry00_ne_zero (by simp [sl2Mat10])

end StrongAntiRB

/-! ### 4. Determinants and invertibility -/

section DeterminantsAndRemark32

/-- Determinant of `sl2Mat1`. -/
theorem sl2Mat1_det (d m : ℂ) : (sl2Mat1 d m).det = 0 := by
  rw [Matrix.det_fin_three]; simp [sl2Mat1]

/-- Determinant of `sl2Mat2`. -/
theorem sl2Mat2_det (d h : ℂ) : (sl2Mat2 d h).det = 0 := by
  rw [Matrix.det_fin_three]; simp [sl2Mat2]

/-- Determinant of `sl2Mat3`. -/
theorem sl2Mat3_det (b c : ℂ) : (sl2Mat3 b c).det = 0 := by
  rw [Matrix.det_fin_three]; simp [sl2Mat3]

/-- Determinant of `sl2Mat4`. -/
theorem sl2Mat4_det (b m : ℂ) : (sl2Mat4 b m).det = 0 := by
  rw [Matrix.det_fin_three]; simp [sl2Mat4]

/-- Determinant of `sl2Mat5`. -/
theorem sl2Mat5_det (d k m : ℂ) : (sl2Mat5 d k m).det = 0 := by
  rw [Matrix.det_fin_three]; simp [sl2Mat5]

/-- Determinant of `sl2Mat6`. -/
theorem sl2Mat6_det (b k m : ℂ) : (sl2Mat6 b k m).det = -(b * k ^ 2) / 2 := by
  rw [Matrix.det_fin_three]
  simp only [sl2Mat6, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Determinant of `sl2Mat7`. -/
theorem sl2Mat7_det (b c d m : ℂ) (hc : c ≠ 0) :
    (sl2Mat7 b c d m).det =
      -(d * (b ^ 3 * d + 8 * c ^ 2 * b * m + 16 * c ^ 4)) / (8 * c ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [sl2Mat7, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  field_simp
  ring

/-- Determinant of `sl2Mat8`. -/
theorem sl2Mat8_det (a l : ℂ) : (sl2Mat8 a l).det = 0 := by
  rw [Matrix.det_fin_three]; simp [sl2Mat8]

/-- Repaired determinant polynomial for family `M₉(g, b, c, d, h)` (`-2 * g * det(M₉)`). -/
def sl2Mat9DetPoly (g b c d h : ℂ) : ℂ :=
  b ^ 2 * d ^ 2 + 4 * c ^ 2 * d * g - 2 * b * d * g ^ 2 + g ^ 4 -
    4 * b * c * d * h - 4 * c * g ^ 2 * h + 4 * b * g * h ^ 2

/-- Defining formula for `sl2Mat9DetPoly`. -/
theorem sl2Mat9DetPoly_def (g b c d h : ℂ) :
    sl2Mat9DetPoly g b c d h =
      b ^ 2 * d ^ 2 + 4 * c ^ 2 * d * g - 2 * b * d * g ^ 2 + g ^ 4 -
        4 * b * c * d * h - 4 * c * g ^ 2 * h + 4 * b * g * h ^ 2 := by
  rw [sl2Mat9DetPoly]

/-- Comparison polynomial with coefficients `8 c² d g - 12 c g² h + 8 b g h²` for family
`M₉(g, b, c, d, h)`. -/
def sl2Mat9PaperPoly (g b c d h : ℂ) : ℂ :=
  b ^ 2 * d ^ 2 + 8 * c ^ 2 * d * g - 2 * b * d * g ^ 2 + g ^ 4 -
    4 * b * c * d * h - 12 * c * g ^ 2 * h + 8 * b * g * h ^ 2

/-- Defining formula for `sl2Mat9PaperPoly`. -/
theorem sl2Mat9PaperPoly_def (g b c d h : ℂ) :
    sl2Mat9PaperPoly g b c d h =
      b ^ 2 * d ^ 2 + 8 * c ^ 2 * d * g - 2 * b * d * g ^ 2 + g ^ 4 -
        4 * b * c * d * h - 12 * c * g ^ 2 * h + 8 * b * g * h ^ 2 := by
  rw [sl2Mat9PaperPoly]

/-- Exact determinant identity for `sl2Mat9`: `-2 * g * det(M₉) = sl2Mat9DetPoly g b c d h`. -/
theorem sl2Mat9_mul_det (g b c d h : ℂ) (hg : g ≠ 0) :
    -2 * g * (sl2Mat9 g b c d h).det = sl2Mat9DetPoly g b c d h := by
  rw [Matrix.det_fin_three]
  simp only [sl2Mat9, sl2Mat9DetPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  field_simp
  ring

/-- Determinant of `sl2Mat9` when `g ≠ 0`. -/
theorem sl2Mat9_det (g b c d h : ℂ) (hg : g ≠ 0) :
    (sl2Mat9 g b c d h).det = -sl2Mat9DetPoly g b c d h / (2 * g) := by
  have hmul := sl2Mat9_mul_det g b c d h hg
  field_simp
  linear_combination -hmul

/-- Determinant of `sl2Mat10`. -/
theorem sl2Mat10_det (a c g : ℂ) (hc : c ≠ 0) (hag : a ≠ -g) :
    (sl2Mat10 a c g).det = 0 := by
  have hag0 : a + g ≠ 0 := fun h0 ↦ hag (eq_neg_of_add_eq_zero_left h0)
  rw [Matrix.det_fin_three]
  simp only [sl2Mat10, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  field_simp
  ring

/-- Characterization of all invertible anti-Rota-Baxter operators on `sl (Fin 2) ℂ` using
the exact `M₉` determinant polynomial `sl2Mat9DetPoly`. -/
theorem sl2_rem3_2_repaired
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    (Function.Bijective R ∧ IsAntiRotaBaxterOp R) ↔
      (∃ b k m : ℂ, b * k ≠ 0 ∧ rowMatrixOfEnd R = sl2Mat6 b k m) ∨
      (∃ b c d m : ℂ, c ≠ 0 ∧
        d * (b ^ 3 * d + 8 * c ^ 2 * b * m + 16 * c ^ 4) ≠ 0 ∧
        rowMatrixOfEnd R = sl2Mat7 b c d m) ∨
      (∃ g b c d h : ℂ, g ≠ 0 ∧ sl2Mat9DetPoly g b c d h ≠ 0 ∧
        rowMatrixOfEnd R = sl2Mat9 g b c d h) := by
  rw [bijective_iff_det_rowMatrixOfEnd_ne_zero, sl2_antiRB_classification]
  constructor
  · rintro ⟨hdet, hlist⟩
    rcases hlist with ⟨d, m, h⟩ | ⟨d, h', _, h⟩ | ⟨b, c, _, h⟩ | ⟨b, m, _, h⟩ |
      ⟨d, k, m, _, h⟩ | ⟨b, k, m, hb, hk, h⟩ | ⟨b, c, d, m, hc, h⟩ |
      ⟨a, l, _, _, h⟩ | ⟨g, b, c, d, h', hg, h⟩ | ⟨a, c, g, hc, _, hag, h⟩
    · exfalso; rw [h, sl2Mat1_det] at hdet; exact hdet rfl
    · exfalso; rw [h, sl2Mat2_det] at hdet; exact hdet rfl
    · exfalso; rw [h, sl2Mat3_det] at hdet; exact hdet rfl
    · exfalso; rw [h, sl2Mat4_det] at hdet; exact hdet rfl
    · exfalso; rw [h, sl2Mat5_det] at hdet; exact hdet rfl
    · left; exact ⟨b, k, m, mul_ne_zero hb hk, h⟩
    · right; left
      refine ⟨b, c, d, m, hc, ?_, h⟩
      rw [h, sl2Mat7_det b c d m hc] at hdet
      intro h0
      apply hdet
      simp [h0]
    · exfalso; rw [h, sl2Mat8_det a l] at hdet; exact hdet rfl
    · right; right
      refine ⟨g, b, c, d, h', hg, ?_, h⟩
      rw [← sl2Mat9_mul_det g b c d h' hg, ← h]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hdet
    · exfalso; rw [h, sl2Mat10_det a c g hc hag] at hdet; exact hdet rfl
  · rintro (⟨b, k, m, hbk, h⟩ | ⟨b, c, d, m, hc, hpoly, h⟩ | ⟨g, b, c, d, h', hg, hpoly, h⟩)
    · have hb : b ≠ 0 := left_ne_zero_of_mul hbk
      have hk : k ≠ 0 := right_ne_zero_of_mul hbk
      refine ⟨?_, ?_⟩
      · rw [h, sl2Mat6_det]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hb (pow_ne_zero 2 hk))) (by norm_num)
      · right; right; right; right; right; left; exact ⟨b, k, m, hb, hk, h⟩
    · refine ⟨?_, ?_⟩
      · rw [h, sl2Mat7_det b c d m hc]
        exact div_ne_zero (neg_ne_zero.mpr hpoly) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))
      · right; right; right; right; right; right; left; exact ⟨b, c, d, m, hc, h⟩
    · refine ⟨?_, ?_⟩
      · rw [h, sl2Mat9_det g b c d h' hg]
        exact div_ne_zero (neg_ne_zero.mpr hpoly) (mul_ne_zero (by norm_num) hg)
      · right; right; right; right; right; right; right; right; left
        exact ⟨g, b, c, d, h', hg, h⟩

/-- Explicit counterexamples showing that `sl2Mat9PaperPoly` gives both a false negative
(at `(g, b, c, d, h) = (1, 0, 1, 0, 1 / 12)`) and a false positive
(at `(1, 0, 1, 0, 1 / 4)`). -/
theorem sl2_rem3_2_counterexamples :
    (sl2Mat9PaperPoly 1 0 1 0 (1 / 12) = 0 ∧
      IsAntiRotaBaxterOp (endOfRowMatrix (sl2Mat9 1 0 1 0 (1 / 12))) ∧
      Function.Bijective (endOfRowMatrix (sl2Mat9 1 0 1 0 (1 / 12)))) ∧
    (sl2Mat9PaperPoly 1 0 1 0 (1 / 4) ≠ 0 ∧
      IsAntiRotaBaxterOp (endOfRowMatrix (sl2Mat9 1 0 1 0 (1 / 4))) ∧
      ¬ Function.Bijective (endOfRowMatrix (sl2Mat9 1 0 1 0 (1 / 4)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [sl2Mat9PaperPoly]
  · rw [isAntiRotaBaxterOp_endOfRowMatrix_iff]
    exact sl2MatrixEquations_of_isInSl2AntiRBList
      (by right; right; right; right; right; right; right; right; left
          exact ⟨1, 0, 1, 0, 1 / 12, one_ne_zero, rfl⟩)
  · rw [bijective_endOfRowMatrix_iff, sl2Mat9_det 1 0 1 0 (1 / 12) one_ne_zero, sl2Mat9DetPoly]
    norm_num
  · simp only [sl2Mat9PaperPoly]; norm_num
  · rw [isAntiRotaBaxterOp_endOfRowMatrix_iff]
    exact sl2MatrixEquations_of_isInSl2AntiRBList
      (by right; right; right; right; right; right; right; right; left
          exact ⟨1, 0, 1, 0, 1 / 4, one_ne_zero, rfl⟩)
  · rw [bijective_endOfRowMatrix_iff, sl2Mat9_det 1 0 1 0 (1 / 4) one_ne_zero, sl2Mat9DetPoly]
    norm_num

end DeterminantsAndRemark32

/-! ### 5. Anti-derivations and their inverses -/

section AntiDerivations

/-- The inverse of any invertible `(-1)`-derivation (anti-derivation) on any Lie algebra over
a commutative ring is an anti-Rota-Baxter operator. -/
theorem isAntiRotaBaxterOp_symm_of_isDeltaDerivation_neg_one
    {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    {φ : L ≃ₗ[F] L} (hφ : IsDeltaDerivation (-1 : F) φ.toLinearMap) :
    IsAntiRotaBaxterOp φ.symm.toLinearMap := by
  rw [isAntiRotaBaxterOp_iff]
  intro x y
  have h := hφ (φ.symm x) (φ.symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, neg_one_smul] at h
  have h' := congrArg φ.symm h
  rw [LinearEquiv.symm_apply_apply, map_neg, add_comm] at h'
  exact h'

/-- Matrix family `A(a₁₁, a₁₂, a₁₃, a₂₁, a₂₃)` of all `(-1)`-derivations (anti-derivations)
on `sl (Fin 2) ℂ`. -/
def sl2AntiDerivMatrix (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![a₁₁, a₁₂, a₁₃], ![a₂₁, a₁₁, a₂₃], ![-2 * a₂₃, -2 * a₁₃, -2 * a₁₁]]

/-- Defining formula for `sl2AntiDerivMatrix`. -/
theorem sl2AntiDerivMatrix_def (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) :
    sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
      Matrix.of ![![a₁₁, a₁₂, a₁₃], ![a₂₁, a₁₁, a₂₃], ![-2 * a₂₃, -2 * a₁₃, -2 * a₁₁]] := by
  rw [sl2AntiDerivMatrix]

private lemma sl2_antiDeriv_basis_pair_iff (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    endOfRowMatrix M ⁅sl2Basis i, sl2Basis j⁆ =
      (-1 : ℂ) • (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
        ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆) ↔
      (sl2Basis.repr
        (endOfRowMatrix M ⁅sl2Basis i, sl2Basis j⁆ +
          (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
            ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆))) 0 = 0 ∧
      (sl2Basis.repr
        (endOfRowMatrix M ⁅sl2Basis i, sl2Basis j⁆ +
          (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
            ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆))) 1 = 0 ∧
      (sl2Basis.repr
        (endOfRowMatrix M ⁅sl2Basis i, sl2Basis j⁆ +
          (⁅endOfRowMatrix M (sl2Basis i), sl2Basis j⁆ +
            ⁅sl2Basis i, endOfRowMatrix M (sl2Basis j)⁆))) 2 = 0 := by
  rw [neg_one_smul, eq_neg_iff_add_eq_zero, sl2_eq_iff_repr]
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]

private lemma isDeltaDerivation_neg_one_endOfRowMatrix_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsDeltaDerivation (-1 : ℂ) (endOfRowMatrix M) ↔
      ∃ a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ, M = sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ := by
  constructor
  · intro hM
    have h01 := (sl2_antiDeriv_basis_pair_iff M 0 1).mp (hM (sl2Basis 0) (sl2Basis 1))
    have h02 := (sl2_antiDeriv_basis_pair_iff M 0 2).mp (hM (sl2Basis 0) (sl2Basis 2))
    have h12 := (sl2_antiDeriv_basis_pair_iff M 1 2).mp (hM (sl2Basis 1) (sl2Basis 2))
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, endOfRowMatrix_repr,
      (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1, (sl2_lie_repr _ _).2.2,
      Basis.repr_self, Finsupp.single_apply, Fin.isValue] at h01 h02 h12
    norm_num at h01 h02 h12
    refine ⟨M 0 0, M 0 1, M 0 2, M 1 0, M 1 2,
      mat3_ext_entries rfl rfl rfl rfl ?_ rfl ?_ ?_ ?_⟩ <;>
      simp only [sl2AntiDerivMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue]
    · linear_combination h01.2.2 - h02.1 / 2
    · linear_combination h01.1
    · linear_combination h01.2.1
    · linear_combination h02.1 / 2
  · rintro ⟨a₁₁, a₁₂, a₁₃, a₂₁, a₂₃, rfl⟩
    have hbasis : ∀ i j : Fin 3,
        endOfRowMatrix (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) ⁅sl2Basis i, sl2Basis j⁆ =
          (-1 : ℂ) •
            (⁅endOfRowMatrix (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) (sl2Basis i),
              sl2Basis j⁆ +
              ⁅sl2Basis i,
                endOfRowMatrix (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) (sl2Basis j)⁆) := by
      intro i j
      rw [sl2_antiDeriv_basis_pair_iff]
      fin_cases i <;> fin_cases j <;>
        simp only [map_add, Finsupp.coe_add, Pi.add_apply,
          (sl2_lie_repr _ _).1, (sl2_lie_repr _ _).2.1, (sl2_lie_repr _ _).2.2,
          endOfRowMatrix_repr, sl2AntiDerivMatrix, Basis.repr_self, Finsupp.single_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
        first | (norm_num; done) | (norm_num; ring)
    have key : ∀ x ∈ Submodule.span ℂ (Set.range sl2Basis),
        ∀ y ∈ Submodule.span ℂ (Set.range sl2Basis),
          endOfRowMatrix (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) ⁅x, y⁆ =
            (-1 : ℂ) •
              (⁅endOfRowMatrix (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) x, y⁆ +
                ⁅x, endOfRowMatrix (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) y⁆) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        intro y hy
        induction hy using Submodule.span_induction with
        | mem v hv => obtain ⟨j, rfl⟩ := hv; exact hbasis i j
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ =>
          simp only [lie_add, map_add, ih₁, ih₂, neg_one_smul]
          abel
        | smul c _ _ ih =>
          simp only [lie_smul, map_smul, ih, smul_add, smul_neg, neg_one_smul]
      | zero => intro y _; simp
      | add _ _ _ _ ih₁ ih₂ =>
        intro y hy
        simp only [add_lie, map_add, ih₁ y hy, ih₂ y hy, neg_one_smul]
        abel
      | smul c _ _ ih =>
        intro y hy
        simp only [smul_lie, map_smul, ih y hy, smul_add, smul_neg, neg_one_smul]
    intro x y
    exact key x (sl2Basis.span_eq ▸ Submodule.mem_top) y (sl2Basis.span_eq ▸ Submodule.mem_top)

/-- Every anti-derivation (`IsDeltaDerivation (-1 : ℂ)`) on `sl (Fin 2) ℂ` has row matrix
`sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃`. -/
theorem isDeltaDerivation_neg_one_iff_matrix
    (R : SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ) :
    IsDeltaDerivation (-1 : ℂ) R ↔
      ∃ a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ,
        rowMatrixOfEnd R = sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ := by
  conv_lhs => rw [← endOfRowMatrix_rowMatrixOfEnd R]
  exact isDeltaDerivation_neg_one_endOfRowMatrix_iff (rowMatrixOfEnd R)

/-- Determinant of `sl2AntiDerivMatrix`. -/
theorem sl2AntiDerivMatrix_det (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) :
    (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det =
      -2 * a₁₁ ^ 3 + 2 * a₁₁ * a₁₂ * a₂₁ - 2 * a₁₃ ^ 2 * a₂₁ +
        4 * a₁₁ * a₁₃ * a₂₃ - 2 * a₁₂ * a₂₃ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [sl2AntiDerivMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Exact adjugate matrix `det(A) * A⁻¹` of `sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃`
(avoiding division by `a'`). -/
def sl2AntiDerivAdjugate (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a' := -2 * (a₁₁ ^ 2 - a₁₃ * a₂₃)
  let b' := 2 * (a₁₁ * a₁₂ - a₁₃ ^ 2)
  let c' := a₁₂ * a₂₃ - a₁₁ * a₁₃
  let d' := 2 * (a₁₁ * a₂₁ - a₂₃ ^ 2)
  let h' := a₁₃ * a₂₁ - a₁₁ * a₂₃
  Matrix.of ![![a', b', c'], ![d', a', h'], ![-2 * h', -2 * c', a₁₁ ^ 2 - a₁₂ * a₂₁]]

/-- Defining formula for `sl2AntiDerivAdjugate`. -/
theorem sl2AntiDerivAdjugate_def (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) :
    sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
      Matrix.of
        ![![-2 * (a₁₁ ^ 2 - a₁₃ * a₂₃), 2 * (a₁₁ * a₁₂ - a₁₃ ^ 2), a₁₂ * a₂₃ - a₁₁ * a₁₃],
          ![2 * (a₁₁ * a₂₁ - a₂₃ ^ 2), -2 * (a₁₁ ^ 2 - a₁₃ * a₂₃), a₁₃ * a₂₁ - a₁₁ * a₂₃],
          ![-2 * (a₁₃ * a₂₁ - a₁₁ * a₂₃), -2 * (a₁₂ * a₂₃ - a₁₁ * a₁₃),
            a₁₁ ^ 2 - a₁₂ * a₂₁]] := by
  rw [sl2AntiDerivAdjugate]

/-- Right adjugate identity for `sl2AntiDerivMatrix`. -/
theorem sl2AntiDerivMatrix_mul_adjugate (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) :
    sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ *
      sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
        (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det • 1 := by
  rw [sl2AntiDerivMatrix_det]
  refine mat3_ext_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, sl2AntiDerivMatrix, sl2AntiDerivAdjugate,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, smul_eq_mul]
     norm_num
     ring)

/-- Left adjugate identity for `sl2AntiDerivMatrix`. -/
theorem adjugate_mul_sl2AntiDerivMatrix (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ) :
    sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ *
      sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
        (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det • 1 := by
  rw [sl2AntiDerivMatrix_det]
  refine mat3_ext_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, sl2AntiDerivMatrix, sl2AntiDerivAdjugate,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, smul_eq_mul]
     norm_num
     ring)

/-- Exact inverse row matrix of any invertible anti-derivation `φ` on `sl (Fin 2) ℂ`. -/
theorem rowMatrixOfEnd_symm_antiDeriv
    (φ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ)
    {a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ}
    (hφ : rowMatrixOfEnd φ.toLinearMap = sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃) :
    (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det ≠ 0 ∧
      rowMatrixOfEnd φ.symm.toLinearMap =
        (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det⁻¹ •
          sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ := by
  have hbij : Function.Bijective φ.toLinearMap := φ.bijective
  have hdet : (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det ≠ 0 := by
    rw [← hφ, ← bijective_iff_det_rowMatrixOfEnd_ne_zero]
    exact hbij
  refine ⟨hdet, ?_⟩
  have hid : φ.symm.toLinearMap.comp φ.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ φ.symm_apply_apply x
  have hmul : rowMatrixOfEnd φ.toLinearMap * rowMatrixOfEnd φ.symm.toLinearMap = 1 := by
    rw [← rowMatrixOfEnd_comp, hid, rowMatrixOfEnd_id]
  let A := sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃
  let B := sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃
  have hBA : B * A = A.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
    adjugate_mul_sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃
  calc
    rowMatrixOfEnd φ.symm.toLinearMap
        = 1 * rowMatrixOfEnd φ.symm.toLinearMap := (Matrix.one_mul _).symm
    _ = A.det⁻¹ • (A.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          rowMatrixOfEnd φ.symm.toLinearMap := by
          rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
    _ = A.det⁻¹ • (B * A) * rowMatrixOfEnd φ.symm.toLinearMap := by rw [← hBA]
    _ = A.det⁻¹ • (B * (rowMatrixOfEnd φ.toLinearMap * rowMatrixOfEnd φ.symm.toLinearMap)) := by
          rw [hφ, Matrix.smul_mul, Matrix.mul_assoc]
    _ = A.det⁻¹ • B := by rw [hmul, Matrix.mul_one]

private lemma sl2Mat9_smul_inv (detA a' b' c' d' h' : ℂ) (hdet : detA ≠ 0) (ha' : a' ≠ 0) :
    detA⁻¹ • sl2Mat9 a' b' c' d' h' =
      sl2Mat9 (detA⁻¹ * a') (detA⁻¹ * b') (detA⁻¹ * c') (detA⁻¹ * d') (detA⁻¹ * h') := by
  refine mat3_ext_entries rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · simp only [sl2Mat9, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, smul_eq_mul]; ring
  · simp only [sl2Mat9, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, smul_eq_mul]; ring
  · change detA⁻¹ * ((b' * d' - a' ^ 2 - 4 * c' * h') / (2 * a')) =
      ((detA⁻¹ * b') * (detA⁻¹ * d') - (detA⁻¹ * a') ^ 2 -
        4 * (detA⁻¹ * c') * (detA⁻¹ * h')) / (2 * (detA⁻¹ * a'))
    have h2a : 2 * a' ≠ 0 := mul_ne_zero (by norm_num) ha'
    have h2da : 2 * (detA⁻¹ * a') ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero hdet) ha')
    field_simp

private lemma sl2AntiDerivAdjugate_eq_sl2Mat9 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ)
    (ha' : -2 * (a₁₁ ^ 2 - a₁₃ * a₂₃) ≠ 0) :
    sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
      sl2Mat9 (-2 * (a₁₁ ^ 2 - a₁₃ * a₂₃)) (2 * (a₁₁ * a₁₂ - a₁₃ ^ 2))
        (a₁₂ * a₂₃ - a₁₁ * a₁₃) (2 * (a₁₁ * a₂₁ - a₂₃ ^ 2))
        (a₁₃ * a₂₁ - a₁₁ * a₂₃) := by
  have hden : 2 * (-2 * (a₁₁ ^ 2 - a₁₃ * a₂₃)) ≠ 0 := mul_ne_zero (by norm_num) ha'
  refine mat3_ext_entries ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [sl2AntiDerivAdjugate_def, sl2Mat9_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  symm
  rw [div_eq_iff hden]
  ring

/-- When `a' = -2 * (a₁₁ ^ 2 - a₁₃ * a₂₃) ≠ 0` and `det(A) ≠ 0`, the inverse matrix agrees
with the `M₉` parameterization `detA⁻¹ • sl2Mat9 a' b' c' d' h'`. -/
theorem sl2AntiDerivInv_eq_sl2Mat9 {a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ : ℂ}
    (hdet : (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det ≠ 0)
    (ha' : -2 * (a₁₁ ^ 2 - a₁₃ * a₂₃) ≠ 0) :
    let detA := (sl2AntiDerivMatrix a₁₁ a₁₂ a₁₃ a₂₁ a₂₃).det
    let a' := -2 * (a₁₁ ^ 2 - a₁₃ * a₂₃)
    let b' := 2 * (a₁₁ * a₁₂ - a₁₃ ^ 2)
    let c' := a₁₂ * a₂₃ - a₁₁ * a₁₃
    let d' := 2 * (a₁₁ * a₂₁ - a₂₃ ^ 2)
    let h' := a₁₃ * a₂₁ - a₁₁ * a₂₃
    detA⁻¹ • sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
      sl2Mat9 (detA⁻¹ * a') (detA⁻¹ * b') (detA⁻¹ * c') (detA⁻¹ * d') (detA⁻¹ * h') ∧
      detA⁻¹ • sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ =
        detA⁻¹ • sl2Mat9 a' b' c' d' h' := by
  intro detA a' b' c' d' h'
  have h1 : sl2AntiDerivAdjugate a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ = sl2Mat9 a' b' c' d' h' :=
    sl2AntiDerivAdjugate_eq_sl2Mat9 a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ ha'
  have hscaled := congrArg (detA⁻¹ • ·) h1
  exact ⟨hscaled.trans (sl2Mat9_smul_inv detA a' b' c' d' h' hdet ha'), hscaled⟩

/-- At `(a₁₁, a₁₂, a₁₃, a₂₁, a₂₃) = (0, 1, 0, 0, 1)`, the anti-derivation `A` is invertible
(`det A = -2 ≠ 0`) with `a' = 0`, and its inverse operator has row matrix `sl2Mat7 0 (-1 / 2) 1 0`
in family `M₇`. -/
theorem sl2_rem3_3_zero_aPrime_witness :
    let A := sl2AntiDerivMatrix 0 1 0 0 1
    A.det = -2 ∧
    (-2 : ℂ) * ((0 : ℂ) ^ 2 - 0 * 1) = 0 ∧
    ∃ φ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ,
      rowMatrixOfEnd φ.toLinearMap = A ∧
      IsDeltaDerivation (-1 : ℂ) φ.toLinearMap ∧
      IsAntiRotaBaxterOp φ.symm.toLinearMap ∧
      rowMatrixOfEnd φ.symm.toLinearMap = sl2Mat7 0 (-1 / 2) 1 0 := by
  intro A
  have hdet : A.det = -2 := by rw [sl2AntiDerivMatrix_det]; norm_num
  have hbij : Function.Bijective (endOfRowMatrix A) := by
    rw [bijective_endOfRowMatrix_iff, hdet]; norm_num
  let φ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ :=
    LinearEquiv.ofBijective (endOfRowMatrix A) hbij
  have hrow : rowMatrixOfEnd φ.toLinearMap = A := by
    change rowMatrixOfEnd (endOfRowMatrix A) = A
    exact rowMatrixOfEnd_endOfRowMatrix A
  have hderiv : IsDeltaDerivation (-1 : ℂ) φ.toLinearMap :=
    (isDeltaDerivation_neg_one_iff_matrix φ.toLinearMap).mpr
      ⟨0, 1, 0, 0, 1, hrow⟩
  have hanti : IsAntiRotaBaxterOp φ.symm.toLinearMap :=
    isAntiRotaBaxterOp_symm_of_isDeltaDerivation_neg_one hderiv
  have hinv := (rowMatrixOfEnd_symm_antiDeriv φ hrow).2
  have hmat7 : rowMatrixOfEnd φ.symm.toLinearMap = sl2Mat7 0 (-1 / 2) 1 0 := by
    rw [hinv, hdet]
    apply mat3_ext_entries <;>
      simp only [sl2AntiDerivAdjugate, sl2Mat7, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue, smul_eq_mul] <;>
      norm_num
  exact ⟨hdet, by norm_num, φ, hrow, hderiv, hanti, hmat7⟩

end AntiDerivations

end Papers.arxiv_2411_14731

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Monoid Examples and Counterexamples for $*$-Regular and DRC-Semigroups

This module develops the semigroup-theoretic and Moore--Penrose calculus of square matrix monoids
`Matrix n n R` over fields and star-ordered fields, together with concrete `2 × 2` and `3 × 3` real
matrix witnesses illustrating the distinctions between regular $*$-semigroups, $*$-regular
semigroups, and general DRC-semigroups.

## Main declarations

- `finTwoMat`, `finThreeMat`: entrywise constructors for `2 × 2` and `3 × 3` matrices
  with `@[simp]` evaluation, multiplication, transpose, and extensional equality APIs.
- `greenR_iff_range_mulVecLin`, `greenL_iff_range_transpose_mulVecLin`,
  `greenJ_iff_rank_eq`, `greenD_iff_rank_eq`, `isRegular_matrix`:
  characterizations of Green's relations $\mathcal{L}$, $\mathcal{R}$, $\mathcal{J}$, $\mathcal{D}$
  and von Neumann regularity on `Matrix n n R` over a field.
- `matD`, `matR`, `projThetaMat`, `projDeltaMat`,
  `greenR_mul_pinv`, `greenL_pinv_mul`, `matE`, `matE1`, `matE2`,
  `matF`, `matF1`, `matF2`: DRC and projection-algebra operators induced by
  the Moore--Penrose pseudoinverse `Matrix.pinv`.
- `exAThree`, `exAPinvThree`, `exA_3x3_pinv`: concrete `3 × 3` Moore--Penrose
  inverse verification.
- `remPqpP`, `remPqpQ`, `projThetaMat_remPqp_ne`, `remAbA`,
  `remAbB`, `remAbP`, `remAbQ`, `remAb_restrict_ne`,
  `remG1A`, `remG1P`, `remG1Q`, `remG1_theta_not_hom`,
  `remG1_G1b_ne`: concrete `2 × 2` real matrix separation witnesses.
- `erratumT`, `erratumP`, `erratumQ`, `erratum_p4_holds`,
  `erratum_p5_holds`, `repairedT`, `repaired_not_p4`,
  `repaired_not_p5`: erratum disproof on the source triple and repaired `3 × 3`
  counterexample to Imaoka's axioms.
- `bpsB`, `bpsP`, `bpsS`, `bpsE`, `bpsE1`,
  `bpsF1`, `bps_ebf_e1_ne`, `bps_ebf_f1_ne`: `3 × 3` real matrix failure of
  linked-pair invariance for $e_1$ and $f_1$.

## Source correspondence

- `DRC.tex`:
  - Subsection `\label{subsect:MnR}`, `\eqref{eq:Green_MnR}`: `greenR_iff_range_mulVecLin`,
    `greenL_iff_range_transpose_mulVecLin`, `greenJ_iff_rank_eq`,
    `greenD_iff_rank_eq`, `isRegular_matrix`.
  - `\eqref{eq:AXA}` and line 2867--2868: `greenR_mul_pinv`, `greenL_pinv_mul`,
    `exAThree`, `exAPinvThree`, `exA_3x3_pinv`, `matD_exA_3x3`,
    `matR_exA_3x3`, `greenR_matD_exA_3x3`, `greenL_matR_exA_3x3`.
  - Remark `\label{rem:pqp}` and line 3131: `remPqpP`, `remPqpQ`,
    `remPqp_p_proj`, `remPqp_q_proj`, `remPqp_mul_eq`,
    `remPqp_mul_not_idem`, `pinv_remPqp_q_mul_p`, `projThetaMat_remPqp_q_p`,
    `projThetaMat_remPqp_ne`.
  - Remark `\label{rem:abpqe}` and line 3162: `remAbA`, `remAbB`, `remAbP`,
    `remAbQ`, `remAb_projections`, `matD_remAb_a`, `matR_remAb_a`,
    `matD_remAb_b`, `matR_remAb_b`, `remAb_p_mul_b`, `remAb_b_mul_q_ne`,
    `remAb_restrict_ne`.
  - Remark `\label{rem:G1}` and `\eqref{eq:G1b}`: `remG1A`, `remG1P`,
    `remG1Q`, `remG1_projections`, `remG1_theta_not_hom`,
    `remG1_eq_G1b_lhs`, `remG1_eq_G1b_rhs`, `remG1_G1b_ne`.
  - Axioms `\label{P4'}`, `\label{P5'}` and lines 3038--3049: `erratumT`,
    `erratumP`, `erratumQ`, `erratum_projections`,
    `erratum_p4_holds`, `erratum_p5_holds`, `repairedT`,
    `repaired_t_proj`, `repaired_not_p4`, `repaired_not_p5`.
  - Equations `\eqref{eq:etc}` and `\eqref{eq:bps}`--`\eqref{eq:e1f1}`: `matE`,
    `matE1`, `matE2`, `matF`, `matF1`, `matF2`, `bpsB`,
    `bpsP`, `bpsS`, `bpsE`, `bpsE1`, `bpsF1`,
    `bps_projections`, `bps_e_eq`, `bps_f_eq`, `bps_ei_fi_eq`,
    `bps_ebf_e2_f2_eq`, `bps_ebf_e1_ne`, `bps_ebf_f1_ne`.

## Formalization Notes

- In `DRC.tex` (lines 3038--3049), the triple of `3 × 3`
  projections `t`, `p`, `q` claimed to violate Imaoka's axioms `(P4')` and `(P5')` actually
  satisfies both laws: all three matrices have rank 2 and satisfy `q θ_p = p`, `p θ_q = q`, and
  `t θ_p = p`, so `t θ_p θ_q θ_p = p = t θ_{q θ_p}` and `t θ_p θ_q θ_p θ_q = q = t θ_p θ_q`.
  Replacing `t` by the rank-1 projection `repairedT = diag(1, 0, 0)` while keeping `p` and `q`
  yields a genuine counterexample in `M_3(ℝ)` violating both `(P4')` (`9/22 ≠ 1/2`) and `(P5')`
  (`15/43 ≠ 1/3`).
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open Matrix

/-! ### Explicit `2 × 2` and `3 × 3` matrix constructors -/

section MatrixConstructors

/-- Explicit constructor for `2 × 2` matrices indexed by `Fin 2`. -/
def finTwoMat {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional unfolding of `finTwoMat`. -/
theorem finTwoMat_def {R : Type*} (a b c d : R) :
    finTwoMat a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := rfl

/-- Evaluation of `finTwoMat` at entry `(0, 0)`. -/
@[simp, grind =] theorem finTwoMat_zero_zero {R : Type*} (a b c d : R) :
    finTwoMat a b c d 0 0 = a := rfl

/-- Evaluation of `finTwoMat` at entry `(0, 1)`. -/
@[simp, grind =] theorem finTwoMat_zero_one {R : Type*} (a b c d : R) :
    finTwoMat a b c d 0 1 = b := rfl

/-- Evaluation of `finTwoMat` at entry `(1, 0)`. -/
@[simp, grind =] theorem finTwoMat_one_zero {R : Type*} (a b c d : R) :
    finTwoMat a b c d 1 0 = c := rfl

/-- Evaluation of `finTwoMat` at entry `(1, 1)`. -/
@[simp, grind =] theorem finTwoMat_one_one {R : Type*} (a b c d : R) :
    finTwoMat a b c d 1 1 = d := rfl

/-- Multiplication formula for `2 × 2` matrices built with `finTwoMat`. -/
@[simp, grind =] theorem finTwoMat_mul {R : Type*} [Semiring R] (a b c d e f g h : R) :
    finTwoMat a b c d * finTwoMat e f g h =
      finTwoMat (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Transpose formula for `2 × 2` matrices built with `finTwoMat`. -/
@[simp, grind =] theorem finTwoMat_transpose {R : Type*} (a b c d : R) :
    (finTwoMat a b c d)ᵀ = finTwoMat a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Expresses the `2 × 2` identity matrix as a `finTwoMat`. -/
theorem finTwoMat_one {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = finTwoMat 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise equality characterization for `finTwoMat`. -/
@[simp, grind =] theorem finTwoMat_eq_iff {R : Type*} {a b c d a' b' c' d' : R} :
    finTwoMat a b c d = finTwoMat a' b' c' d' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Explicit constructor for `3 × 3` matrices indexed by `Fin 3`. -/
def finThreeMat {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Definitional unfolding of `finThreeMat`. -/
theorem finThreeMat_def {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
        | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
        | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 := rfl

/-- Evaluation of `finThreeMat` at entry `(0, 0)`. -/
@[simp, grind =] theorem finThreeMat_zero_zero {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl

/-- Evaluation of `finThreeMat` at entry `(0, 1)`. -/
@[simp, grind =] theorem finThreeMat_zero_one {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl

/-- Evaluation of `finThreeMat` at entry `(0, 2)`. -/
@[simp, grind =] theorem finThreeMat_zero_two {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl

/-- Evaluation of `finThreeMat` at entry `(1, 0)`. -/
@[simp, grind =] theorem finThreeMat_one_zero {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl

/-- Evaluation of `finThreeMat` at entry `(1, 1)`. -/
@[simp, grind =] theorem finThreeMat_one_one {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl

/-- Evaluation of `finThreeMat` at entry `(1, 2)`. -/
@[simp, grind =] theorem finThreeMat_one_two {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl

/-- Evaluation of `finThreeMat` at entry `(2, 0)`. -/
@[simp, grind =] theorem finThreeMat_two_zero {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl

/-- Evaluation of `finThreeMat` at entry `(2, 1)`. -/
@[simp, grind =] theorem finThreeMat_two_one {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl

/-- Evaluation of `finThreeMat` at entry `(2, 2)`. -/
@[simp, grind =] theorem finThreeMat_two_two {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

/-- Multiplication formula for `3 × 3` matrices built with `finThreeMat`. -/
@[simp, grind =] theorem finThreeMat_mul {R : Type*} [Semiring R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 *
        finThreeMat b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      finThreeMat
        (a00 * b00 + a01 * b10 + a02 * b20) (a00 * b01 + a01 * b11 + a02 * b21)
        (a00 * b02 + a01 * b12 + a02 * b22)
        (a10 * b00 + a11 * b10 + a12 * b20) (a10 * b01 + a11 * b11 + a12 * b21)
        (a10 * b02 + a11 * b12 + a12 * b22)
        (a20 * b00 + a21 * b10 + a22 * b20) (a20 * b01 + a21 * b11 + a22 * b21)
        (a20 * b02 + a21 * b12 + a22 * b22) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

/-- Transpose formula for `3 × 3` matrices built with `finThreeMat`. -/
@[simp, grind =] theorem finThreeMat_transpose {R : Type*}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    (finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22)ᵀ =
      finThreeMat a00 a10 a20 a01 a11 a21 a02 a12 a22 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Expresses the `3 × 3` identity matrix as a `finThreeMat`. -/
theorem finThreeMat_one {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 3) (Fin 3) R) = finThreeMat 1 0 0 0 1 0 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise equality characterization for `finThreeMat`. -/
@[simp, grind =] theorem finThreeMat_eq_iff {R : Type*}
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 : R} :
    finThreeMat a00 a01 a02 a10 a11 a12 a20 a21 a22 =
        finThreeMat b00 b01 b02 b10 b11 b12 b20 b21 b22 ↔
      a00 = b00 ∧ a01 = b01 ∧ a02 = b02 ∧
      a10 = b10 ∧ a11 = b11 ∧ a12 = b12 ∧
      a20 = b20 ∧ a21 = b21 ∧ a22 = b22 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 0) 2
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 1) 1
  · exact congrFun (congrFun h 1) 2
  · exact congrFun (congrFun h 2) 0
  · exact congrFun (congrFun h 2) 1
  · exact congrFun (congrFun h 2) 2
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

end MatrixConstructors

/-! ### Green's relations and regularity in matrix monoids -/

section GreenCommSemiring

variable {n R : Type*} [CommSemiring R] [Fintype n]

private lemma greenRLE_iff_exists_mul {a b : Matrix n n R} :
    Semigroup.GreenRLE a b ↔ ∃ u : Matrix n n R, b * u = a := by
  rw [Semigroup.greenRLE_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨u, by rw [← WithOne.coe_mul, hu]⟩⟩
  cases u using WithOne.cases_on with
  | one =>
    have hab : b = a := WithOne.coe_inj.mp ((mul_one (b : WithOne (Matrix n n R))).symm.trans hu)
    classical exact ⟨1, by rw [Matrix.mul_one, hab]⟩
  | coe u =>
    exact ⟨u, WithOne.coe_inj.mp ((WithOne.coe_mul b u).trans hu)⟩

private lemma greenLLE_iff_exists_mul {a b : Matrix n n R} :
    Semigroup.GreenLLE a b ↔ ∃ u : Matrix n n R, u * b = a := by
  rw [Semigroup.greenLLE_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨u, by rw [← WithOne.coe_mul, hu]⟩⟩
  cases u using WithOne.cases_on with
  | one =>
    have hab : b = a := WithOne.coe_inj.mp ((one_mul (b : WithOne (Matrix n n R))).symm.trans hu)
    classical exact ⟨1, by rw [Matrix.one_mul, hab]⟩
  | coe u =>
    exact ⟨u, WithOne.coe_inj.mp ((WithOne.coe_mul u b).trans hu)⟩

/-- Green's right quasi-order on `Matrix n n R` coincides with column-space inclusion. -/
theorem greenRLE_iff_range_le {a b : Matrix n n R} :
    Semigroup.GreenRLE a b ↔ LinearMap.range a.mulVecLin ≤ LinearMap.range b.mulVecLin := by
  rw [greenRLE_iff_exists_mul]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range u.mulVecLin b.mulVecLin
  · exact Matrix.exists_mul_eq_of_range_le fun j ↦ h (Matrix.col_mem_range_mulVecLin a j)

/-- Green's $\mathcal{R}$-relation on `Matrix n n R` coincides with equality of column spaces. -/
theorem greenR_iff_range_mulVecLin {a b : Matrix n n R} :
    Semigroup.GreenR a b ↔ LinearMap.range a.mulVecLin = LinearMap.range b.mulVecLin := by
  rw [Semigroup.greenR_iff, greenRLE_iff_range_le, greenRLE_iff_range_le, le_antisymm_iff]

/-- Green's left quasi-order on `Matrix n n R` reduces to right quasi-order on transposes. -/
theorem greenLLE_iff_greenRLE_transpose {a b : Matrix n n R} :
    Semigroup.GreenLLE a b ↔ Semigroup.GreenRLE aᵀ bᵀ := by
  rw [greenLLE_iff_exists_mul, greenRLE_iff_exists_mul]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨uᵀ, by rw [← Matrix.transpose_mul, hu]⟩,
    fun ⟨u, hu⟩ ↦ ⟨uᵀ, ?_⟩⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hu

/-- Green's $\mathcal{L}$-relation on `Matrix n n R` reduces to $\mathcal{R}$ on transposes. -/
theorem greenL_iff_greenR_transpose {a b : Matrix n n R} :
    Semigroup.GreenL a b ↔ Semigroup.GreenR aᵀ bᵀ := by
  rw [Semigroup.greenL_iff, Semigroup.greenR_iff, greenLLE_iff_greenRLE_transpose,
    greenLLE_iff_greenRLE_transpose]

/-- Green's $\mathcal{L}$-relation on `Matrix n n R` coincides with equality of row spaces,
expressed as column spaces of the transposes. -/
theorem greenL_iff_range_transpose_mulVecLin {a b : Matrix n n R} :
    Semigroup.GreenL a b ↔ LinearMap.range aᵀ.mulVecLin = LinearMap.range bᵀ.mulVecLin :=
  greenL_iff_greenR_transpose.trans greenR_iff_range_mulVecLin

end GreenCommSemiring

section GreenField

variable {n R : Type*} [Field R] [Fintype n]

private lemma greenJLE_iff_exists_mul {a b : Matrix n n R} :
    Semigroup.GreenJLE a b ↔ ∃ u v : Matrix n n R, u * b * v = a := by
  classical
  exact Semigroup.greenJLE_monoid_iff

private lemma rank_right_factor_eq {ι m k : Type*} [Fintype ι] [Fintype k]
    {M : Matrix m k R} {L : Matrix m ι R} {C : Matrix ι k R}
    (hM : M.rank = Fintype.card ι) (h : M = L * C) : C.rank = Fintype.card ι := by
  refine le_antisymm C.rank_le_card_height ?_
  calc Fintype.card ι = M.rank := hM.symm
    _ = (L * C).rank := congrArg Matrix.rank h
    _ ≤ C.rank := Matrix.rank_mul_le_right L C

/-- Green's two-sided quasi-order on `Matrix n n R` over a field coincides with rank comparison. -/
theorem greenJLE_iff_rank_le {a b : Matrix n n R} :
    Semigroup.GreenJLE a b ↔ a.rank ≤ b.rank := by
  rw [greenJLE_iff_exists_mul]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨u, v, rfl⟩
    exact (Matrix.rank_mul_le_left (u * b) v).trans (Matrix.rank_mul_le_right u b)
  · obtain ⟨La, Ra, ha⟩ := a.exists_eq_mul_of_rank_le hle
    obtain ⟨Lb, Rb, hb⟩ := b.exists_eq_mul_fin_rank
    have hcard : b.rank = Fintype.card (Fin b.rank) := (Fintype.card_fin b.rank).symm
    have hLb : Lbᵀ.rank = Fintype.card (Fin b.rank) := by
      rw [Matrix.rank_transpose]
      exact Matrix.rank_left_factor_eq hcard hb
    have hRb : Rb.rank = Fintype.card (Fin b.rank) := rank_right_factor_eq hcard hb
    have hLbTop : LinearMap.range Lbᵀ.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
      exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hLb
    have hRbTop : LinearMap.range Rb.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
      exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hRb
    obtain ⟨U, hU⟩ := Matrix.exists_mul_eq_of_range_le (L := Lbᵀ) (L' := Laᵀ) fun _ ↦
      hLbTop.symm ▸ Submodule.mem_top
    obtain ⟨V, hV⟩ := Matrix.exists_mul_eq_of_range_le (L := Rb) (L' := Ra) fun _ ↦
      hRbTop.symm ▸ Submodule.mem_top
    have hUT : Uᵀ * Lb = La := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose hU
    refine ⟨Uᵀ, V, ?_⟩
    calc Uᵀ * b * V = Uᵀ * (Lb * Rb) * V := by conv_lhs => rw [hb]
      _ = (Uᵀ * Lb) * (Rb * V) := by simp only [Matrix.mul_assoc]
      _ = La * Ra := by rw [hUT, hV]
      _ = a := ha.symm

/-- Green's $\mathcal{J}$-relation on `Matrix n n R` over a field coincides with rank equality. -/
theorem greenJ_iff_rank_eq {a b : Matrix n n R} :
    Semigroup.GreenJ a b ↔ a.rank = b.rank := by
  rw [Semigroup.greenJ_iff, greenJLE_iff_rank_le, greenJLE_iff_rank_le, le_antisymm_iff]

/-- Green's $\mathcal{D}$-relation on `Matrix n n R` over a field coincides with rank equality. -/
theorem greenD_iff_rank_eq {a b : Matrix n n R} :
    Semigroup.GreenD a b ↔ a.rank = b.rank := by
  refine ⟨fun h ↦ greenJ_iff_rank_eq.mp h.greenJ, fun hrank ↦ ?_⟩
  rw [Semigroup.greenD_iff]
  obtain ⟨La, Ra, ha⟩ := a.exists_eq_mul_fin_rank
  obtain ⟨Lb, Rb, hb⟩ := b.exists_eq_mul_fin_rank
  let Ra' : Matrix (Fin b.rank) n R := Ra.reindex (finCongr hrank) (Equiv.refl n)
  let La' : Matrix n (Fin b.rank) R := La.reindex (Equiv.refl n) (finCongr hrank)
  have ha' : a = La' * Ra' := by
    ext i j
    rw [ha, Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (finCongr hrank) _ _ fun k ↦ by
      simp [La', Ra', Matrix.reindex_apply]
  have hcard : b.rank = Fintype.card (Fin b.rank) := (Fintype.card_fin b.rank).symm
  have hcard_a : a.rank = Fintype.card (Fin b.rank) := hrank.trans hcard
  have hLb_rank : Lb.rank = Fintype.card (Fin b.rank) := Matrix.rank_left_factor_eq hcard hb
  have hRa'_rank : Ra'.rank = Fintype.card (Fin b.rank) := rank_right_factor_eq hcard_a ha'
  have hLbT_rank : Lbᵀ.rank = Fintype.card (Fin b.rank) := by
    rwa [Matrix.rank_transpose]
  let c : Matrix n n R := Lb * Ra'
  refine ⟨c, ?_, ?_⟩
  · rw [greenL_iff_range_transpose_mulVecLin]
    have hcT : cᵀ = Ra'ᵀ * Lbᵀ := Matrix.transpose_mul Lb Ra'
    have hLbTTop : LinearMap.range Lbᵀ.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
      exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hLbT_rank
    have hrange_cT : LinearMap.range cᵀ.mulVecLin = LinearMap.range Ra'ᵀ.mulVecLin := by
      rw [hcT, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hLbTTop]
    have haT : aᵀ = Ra'ᵀ * La'ᵀ := by rw [ha', Matrix.transpose_mul]
    have haT_rank : aᵀ.rank = Fintype.card (Fin b.rank) := by
      rw [Matrix.rank_transpose, hrank, Fintype.card_fin]
    exact (Matrix.range_left_factor_eq haT_rank haT).symm.trans hrange_cT.symm
  · rw [greenR_iff_range_mulVecLin]
    have hRa'Top : LinearMap.range Ra'.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
      exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hRa'_rank
    have hrange_c : LinearMap.range c.mulVecLin = LinearMap.range Lb.mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hRa'Top]
    exact hrange_c.trans (Matrix.range_left_factor_eq hcard hb)

/-- Every square matrix over a field is von Neumann regular. -/
theorem isVonNeumannRegularElem_matrix (a : Matrix n n R) : IsVonNeumannRegularElem a := by
  obtain ⟨L, R₀, ha⟩ := a.exists_eq_mul_fin_rank
  have hcard : a.rank = Fintype.card (Fin a.rank) := (Fintype.card_fin a.rank).symm
  have hL : Lᵀ.rank = Fintype.card (Fin a.rank) := by
    rw [Matrix.rank_transpose]
    exact Matrix.rank_left_factor_eq hcard ha
  have hR₀ : R₀.rank = Fintype.card (Fin a.rank) := rank_right_factor_eq hcard ha
  have hLTop : LinearMap.range Lᵀ.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hL
  have hR₀Top : LinearMap.range R₀.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin]
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hR₀
  obtain ⟨U, hU⟩ := Matrix.exists_mul_eq_of_range_le (L := Lᵀ)
    (L' := (1 : Matrix (Fin a.rank) (Fin a.rank) R)) fun _ ↦ hLTop.symm ▸ Submodule.mem_top
  obtain ⟨V, hV⟩ := Matrix.exists_mul_eq_of_range_le (L := R₀)
    (L' := (1 : Matrix (Fin a.rank) (Fin a.rank) R)) fun _ ↦ hR₀Top.symm ▸ Submodule.mem_top
  have hUT : Uᵀ * L = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hU
  refine ⟨V * Uᵀ, ?_⟩
  rw [_root_.isInnerInverse_iff]
  calc a * (V * Uᵀ) * a
      = (L * R₀) * (V * Uᵀ) * (L * R₀) := congrArg (fun x ↦ x * (V * Uᵀ) * x) ha
    _ = L * (R₀ * V) * (Uᵀ * L) * R₀ := by simp only [Matrix.mul_assoc]
    _ = L * R₀ := by rw [hV, hUT, Matrix.mul_one, Matrix.mul_one]
    _ = a := ha.symm

/-- The multiplicative semigroup `Matrix n n R` over any field `R` is regular. -/
theorem isRegular_matrix : Semigroup.IsRegular (Matrix n n R) :=
  fun a ↦ isVonNeumannRegularElem_matrix a

end GreenField

/-! ### Moore--Penrose domain, range, and projection-algebra operators -/

section MoorePenroseOperators

variable {n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]

/-- Domain projection $D(a) = a a^+$ of a square matrix `a` over a star-ordered field. -/
noncomputable def matD (a : Matrix n n R) : Matrix n n R := a * a.pinv

/-- Definitional unfolding of `matD`. -/
theorem matD_def (a : Matrix n n R) : matD a = a * a.pinv := rfl

/-- Range projection $R(a) = a^+ a$ of a square matrix `a` over a star-ordered field. -/
noncomputable def matR (a : Matrix n n R) : Matrix n n R := a.pinv * a

/-- Definitional unfolding of `matR`. -/
theorem matR_def (a : Matrix n n R) : matR a = a.pinv * a := rfl

/-- Projection-algebra operation $q \theta_p = R(q p) = (q p)^+ q p$ on matrices. -/
noncomputable def projThetaMat (q p : Matrix n n R) : Matrix n n R := matR (q * p)

/-- Definitional unfolding of `projThetaMat`. -/
theorem projThetaMat_def (q p : Matrix n n R) : projThetaMat q p = matR (q * p) := rfl

/-- Dual projection-algebra operation $q \delta_p = D(p q) = p q (p q)^+$ on matrices. -/
noncomputable def projDeltaMat (q p : Matrix n n R) : Matrix n n R := matD (p * q)

/-- Definitional unfolding of `projDeltaMat`. -/
theorem projDeltaMat_def (q p : Matrix n n R) : projDeltaMat q p = matD (p * q) := rfl

/-- Right-multiplication identity `matD a * a = a`. -/
@[simp, grind =] theorem matD_mul_self (a : Matrix n n R) : matD a * a = a :=
  Matrix.mul_pinv_mul_self a

/-- Left-multiplication identity `a * matR a = a`. -/
@[simp, grind =] theorem mul_matR_self (a : Matrix n n R) : a * matR a = a := by
  rw [matR_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- Idempotency of `matD a`. -/
@[simp, grind =] theorem matD_idem (a : Matrix n n R) : matD a * matD a = matD a := by
  rw [matD_def, Matrix.mul_assoc, ← Matrix.mul_assoc a.pinv a a.pinv,
    Matrix.pinv_mul_self_mul_pinv]

/-- Idempotency of `matR a`. -/
@[simp, grind =] theorem matR_idem (a : Matrix n n R) : matR a * matR a = matR a := by
  rw [matR_def, Matrix.mul_assoc, ← Matrix.mul_assoc a a.pinv a, Matrix.mul_pinv_mul_self]

/-- `matD a` is Hermitian. -/
@[simp] theorem isHermitian_matD (a : Matrix n n R) : (matD a).IsHermitian :=
  Matrix.isHermitian_mul_pinv a

/-- `matR a` is Hermitian. -/
@[simp] theorem isHermitian_matR (a : Matrix n n R) : (matR a).IsHermitian :=
  Matrix.isHermitian_pinv_mul a

/-- `matD 0 = 0`. -/
@[simp, grind =] theorem matD_zero : matD (0 : Matrix n n R) = 0 := by
  rw [matD_def, Matrix.zero_mul]

/-- `matR 0 = 0`. -/
@[simp, grind =] theorem matR_zero : matR (0 : Matrix n n R) = 0 := by
  rw [matR_def, Matrix.mul_zero]

/-- `matD 1 = 1`. -/
@[simp, grind =] theorem matD_one [DecidableEq n] : matD (1 : Matrix n n R) = 1 := by
  rw [matD_def, Matrix.one_mul, Matrix.pinv_one]

/-- `matR 1 = 1`. -/
@[simp, grind =] theorem matR_one [DecidableEq n] : matR (1 : Matrix n n R) = 1 := by
  rw [matR_def, Matrix.mul_one, Matrix.pinv_one]

/-- `matD` on `aᴴ` equals `matR a`. -/
@[simp, grind =] theorem matD_conjTranspose (a : Matrix n n R) : matD aᴴ = matR a := by
  rw [matD_def, Matrix.pinv_conjTranspose, ← Matrix.conjTranspose_mul,
    (Matrix.isHermitian_pinv_mul a).eq, matR_def]

/-- `matR` on `aᴴ` equals `matD a`. -/
@[simp, grind =] theorem matR_conjTranspose (a : Matrix n n R) : matR aᴴ = matD a := by
  rw [matR_def, Matrix.pinv_conjTranspose, ← Matrix.conjTranspose_mul,
    (Matrix.isHermitian_mul_pinv a).eq, matD_def]

/-- `matD` on `a.pinv` equals `matR a`. -/
@[simp, grind =] theorem matD_pinv (a : Matrix n n R) : matD a.pinv = matR a := by
  rw [matD_def, Matrix.pinv_pinv, matR_def]

/-- `matR` on `a.pinv` equals `matD a`. -/
@[simp, grind =] theorem matR_pinv (a : Matrix n n R) : matR a.pinv = matD a := by
  rw [matR_def, Matrix.pinv_pinv, matD_def]

/-- A Hermitian idempotent matrix is its own Moore--Penrose pseudoinverse. -/
theorem pinv_eq_self_of_isHermitian {p : Matrix n n R} (hp : p * p = p)
    (hpH : p.IsHermitian) : p.pinv = p := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hp, hp]
  · rw [hp, hp]
  · rwa [hp]
  · rwa [hp]

/-- For a Hermitian idempotent matrix `p`, `matD p = p`. -/
theorem matD_eq_self_of_isHermitian {p : Matrix n n R} (hp : p * p = p)
    (hpH : p.IsHermitian) : matD p = p := by
  rw [matD_def, pinv_eq_self_of_isHermitian hp hpH, hp]

/-- For a Hermitian idempotent matrix `p`, `matR p = p`. -/
theorem matR_eq_self_of_isHermitian {p : Matrix n n R} (hp : p * p = p)
    (hpH : p.IsHermitian) : matR p = p := by
  rw [matR_def, pinv_eq_self_of_isHermitian hp hpH, hp]

/-- `matD` is idempotent as a unary operator. -/
@[simp, grind =] theorem matD_matD (a : Matrix n n R) : matD (matD a) = matD a :=
  matD_eq_self_of_isHermitian (matD_idem a) (isHermitian_matD a)

/-- `matR (matD a) = matD a`. -/
@[simp, grind =] theorem matR_matD (a : Matrix n n R) : matR (matD a) = matD a :=
  matR_eq_self_of_isHermitian (matD_idem a) (isHermitian_matD a)

/-- `matD (matR a) = matR a`. -/
@[simp, grind =] theorem matD_matR (a : Matrix n n R) : matD (matR a) = matR a :=
  matD_eq_self_of_isHermitian (matR_idem a) (isHermitian_matR a)

/-- `matR` is idempotent as a unary operator. -/
@[simp, grind =] theorem matR_matR (a : Matrix n n R) : matR (matR a) = matR a :=
  matR_eq_self_of_isHermitian (matR_idem a) (isHermitian_matR a)

/-- Every `projThetaMat q p` is Hermitian. -/
@[simp] theorem isHermitian_projThetaMat (q p : Matrix n n R) : (projThetaMat q p).IsHermitian :=
  isHermitian_matR (q * p)

/-- Every `projDeltaMat q p` is Hermitian. -/
@[simp] theorem isHermitian_projDeltaMat (q p : Matrix n n R) : (projDeltaMat q p).IsHermitian :=
  isHermitian_matD (p * q)

/-- Every `projThetaMat q p` is idempotent. -/
@[simp, grind =] theorem projThetaMat_idem (q p : Matrix n n R) :
    projThetaMat q p * projThetaMat q p = projThetaMat q p :=
  matR_idem (q * p)

/-- Every `projDeltaMat q p` is idempotent. -/
@[simp, grind =] theorem projDeltaMat_idem (q p : Matrix n n R) :
    projDeltaMat q p * projDeltaMat q p = projDeltaMat q p :=
  matD_idem (p * q)

/-- On a Hermitian idempotent matrix `p`, `projThetaMat p p = p`. -/
theorem projThetaMat_self {p : Matrix n n R} (hp : p * p = p) (hpH : p.IsHermitian) :
    projThetaMat p p = p := by
  rw [projThetaMat_def, hp]
  exact matR_eq_self_of_isHermitian hp hpH

/-- On a Hermitian idempotent matrix `p`, `projDeltaMat p p = p`. -/
theorem projDeltaMat_self {p : Matrix n n R} (hp : p * p = p) (hpH : p.IsHermitian) :
    projDeltaMat p p = p := by
  rw [projDeltaMat_def, hp]
  exact matD_eq_self_of_isHermitian hp hpH

/-- For Hermitian matrices `q` and `p`, `projDeltaMat q p` coincides with `projThetaMat q p`. -/
theorem projDeltaMat_eq_projThetaMat {q p : Matrix n n R} (hq : q.IsHermitian)
    (hp : p.IsHermitian) : projDeltaMat q p = projThetaMat q p := by
  rw [projDeltaMat_def, projThetaMat_def, ← matD_conjTranspose, Matrix.conjTranspose_mul, hq.eq,
    hp.eq]

/-- Every matrix `a` over a star-ordered field satisfies $a a^+ \mathrel{\mathcal{R}} a$. -/
theorem greenR_mul_pinv (a : Matrix n n R) : Semigroup.GreenR (a * a.pinv) a :=
  ⟨⟨a.pinv, (WithOne.coe_mul a a.pinv).symm⟩,
    ⟨a, by rw [← WithOne.coe_mul, Matrix.mul_pinv_mul_self]⟩⟩

/-- Every matrix `a` over a star-ordered field satisfies $D(a) \mathrel{\mathcal{R}} a$. -/
theorem greenR_matD (a : Matrix n n R) : Semigroup.GreenR (matD a) a :=
  greenR_mul_pinv a

/-- Every matrix `a` over a star-ordered field satisfies $a^+ a \mathrel{\mathcal{L}} a$. -/
theorem greenL_pinv_mul (a : Matrix n n R) : Semigroup.GreenL (a.pinv * a) a :=
  ⟨⟨a.pinv, (WithOne.coe_mul a.pinv a).symm⟩,
    ⟨a, by rw [← WithOne.coe_mul, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]⟩⟩

/-- Every matrix `a` over a star-ordered field satisfies $R(a) \mathrel{\mathcal{L}} a$. -/
theorem greenL_matR (a : Matrix n n R) : Semigroup.GreenL (matR a) a :=
  greenL_pinv_mul a

/-- Linked-pair projection $e(p, b, s) = s \Delta_b \delta_p$ in `Matrix n n R`. -/
noncomputable def matE (p b s : Matrix n n R) : Matrix n n R :=
  projDeltaMat (matD (b * s)) p

/-- Definitional unfolding of `matE`. -/
theorem matE_def (p b s : Matrix n n R) : matE p b s = projDeltaMat (matD (b * s)) p := rfl

/-- Auxiliary projection $e_1(p, b, s) = s \Delta_b \delta_{p \theta_{D(b)}}$ in `Matrix n n R`. -/
noncomputable def matE1 (p b s : Matrix n n R) : Matrix n n R :=
  projDeltaMat (matD (b * s)) (projThetaMat p (matD b))

/-- Definitional unfolding of `matE1`. -/
theorem matE1_def (p b s : Matrix n n R) :
    matE1 p b s = projDeltaMat (matD (b * s)) (projThetaMat p (matD b)) := rfl

/-- Auxiliary projection $e_2(p, b, s) = p \theta_{s \Delta_b}$ in `Matrix n n R`. -/
noncomputable def matE2 (p b s : Matrix n n R) : Matrix n n R :=
  projThetaMat p (matD (b * s))

/-- Definitional unfolding of `matE2`. -/
theorem matE2_def (p b s : Matrix n n R) : matE2 p b s = projThetaMat p (matD (b * s)) := rfl

/-- Linked-pair projection $f(p, b, s) = p \Theta_b \theta_s$ in `Matrix n n R`. -/
noncomputable def matF (p b s : Matrix n n R) : Matrix n n R :=
  projThetaMat (matR (p * b)) s

/-- Definitional unfolding of `matF`. -/
theorem matF_def (p b s : Matrix n n R) : matF p b s = projThetaMat (matR (p * b)) s := rfl

/-- Auxiliary projection $f_1(p, b, s) = s \delta_{p \Theta_b}$ in `Matrix n n R`. -/
noncomputable def matF1 (p b s : Matrix n n R) : Matrix n n R :=
  projDeltaMat s (matR (p * b))

/-- Definitional unfolding of `matF1`. -/
theorem matF1_def (p b s : Matrix n n R) : matF1 p b s = projDeltaMat s (matR (p * b)) := rfl

/-- Auxiliary projection $f_2(p, b, s) = p \Theta_b \theta_{s \delta_{R(b)}}$ in `Matrix n n R`. -/
noncomputable def matF2 (p b s : Matrix n n R) : Matrix n n R :=
  projThetaMat (matR (p * b)) (projDeltaMat s (matR b))

/-- Definitional unfolding of `matF2`. -/
theorem matF2_def (p b s : Matrix n n R) :
    matF2 p b s = projThetaMat (matR (p * b)) (projDeltaMat s (matR b)) := rfl

end MoorePenroseOperators

/-! ### Shared real Moore--Penrose verification helpers -/

section RealHelpers

private lemma isHermitian_iff_transpose_real {n : Type*} (M : Matrix n n ℝ) :
    M.IsHermitian ↔ Mᵀ = M := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma check_pinv_real {n : Type*} [Fintype n] {A G : Matrix n n ℝ}
    (h1 : A * G * A = A) (h2 : G * A * G = G) (h3 : (A * G)ᵀ = A * G)
    (h4 : (G * A)ᵀ = G * A) : A.pinv = G :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨h1, h2, (isHermitian_iff_transpose_real (A * G)).mpr h3,
      (isHermitian_iff_transpose_real (G * A)).mpr h4⟩

private lemma check_proj_real {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h1 : M * M = M) (h2 : Mᵀ = M) : M * M = M ∧ Mᵀ = M :=
  ⟨h1, h2⟩

private lemma matD_of_pinv {n : Type*} [Fintype n] {A G : Matrix n n ℝ}
    (h : A.pinv = G) : matD A = A * G := by
  rw [matD_def, h]

private lemma matR_of_pinv {n : Type*} [Fintype n] {A G : Matrix n n ℝ}
    (h : A.pinv = G) : matR A = G * A := by
  rw [matR_def, h]

private lemma projThetaMat_of_pinv {n : Type*} [Fintype n] {q p G : Matrix n n ℝ}
    (h : (q * p).pinv = G) : projThetaMat q p = G * (q * p) := by
  rw [projThetaMat_def, matR_def, h]

private lemma projDeltaMat_of_pinv {n : Type*} [Fintype n] {q p G : Matrix n n ℝ}
    (h : (p * q).pinv = G) : projDeltaMat q p = (p * q) * G := by
  rw [projDeltaMat_def, matD_def, h]

end RealHelpers

/-! ### Concrete `3 × 3` Moore--Penrose example -/

section Example3x3

/-- Concrete `3 × 3` real matrix `[[1, 1, 1], [1, 0, 0], [0, 0, 0]]`. -/
def exAThree : Matrix (Fin 3) (Fin 3) ℝ := finThreeMat 1 1 1 1 0 0 0 0 0

/-- Definitional unfolding of `exAThree`. -/
theorem exAThree_def : exAThree = finThreeMat 1 1 1 1 0 0 0 0 0 := rfl

/-- Explicit Moore--Penrose inverse `[[0, 1, 0], [1/2, -1/2, 0], [1/2, -1/2, 0]]` of
`exAThree`. -/
noncomputable def exAPinvThree : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat 0 1 0 (1 / 2) (-1 / 2) 0 (1 / 2) (-1 / 2) 0

/-- Definitional unfolding of `exAPinvThree`. -/
theorem exAPinvThree_def :
    exAPinvThree = finThreeMat 0 1 0 (1 / 2) (-1 / 2) 0 (1 / 2) (-1 / 2) 0 := rfl

/-- The Moore--Penrose pseudoinverse of `exAThree` equals `exAPinvThree`. -/
theorem exA_3x3_pinv : exAThree.pinv = exAPinvThree := by
  rw [exAThree_def, exAPinvThree_def]
  exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num) (by simp; norm_num)

/-- Domain projection `matD exAThree = diag(1, 1, 0)`. -/
theorem matD_exA_3x3 : matD exAThree = finThreeMat 1 0 0 0 1 0 0 0 0 := by
  rw [matD_of_pinv exA_3x3_pinv, exAThree_def, exAPinvThree_def]
  simp; norm_num

/-- Range projection `matR exAThree`. -/
theorem matR_exA_3x3 :
    matR exAThree = finThreeMat 1 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) := by
  rw [matR_of_pinv exA_3x3_pinv, exAThree_def, exAPinvThree_def]
  simp; norm_num

/-- `matD exAThree` is $\mathcal{R}$-related to `exAThree`. -/
theorem greenR_matD_exA_3x3 : Semigroup.GreenR (matD exAThree) exAThree :=
  greenR_matD exAThree

/-- `matR exAThree` is $\mathcal{L}$-related to `exAThree`. -/
theorem greenL_matR_exA_3x3 : Semigroup.GreenL (matR exAThree) exAThree :=
  greenL_matR exAThree

end Example3x3

/-! ### Concrete `2 × 2` real matrix separation witnesses -/

section Witnesses2x2

/-- Projection `[[1/2, 1/2], [1/2, 1/2]]` in $M_2(\mathbb{R})$. -/
noncomputable def remPqpP : Matrix (Fin 2) (Fin 2) ℝ :=
  finTwoMat (1 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- Definitional unfolding of `remPqpP`. -/
theorem remPqpP_def : remPqpP = finTwoMat (1 / 2) (1 / 2) (1 / 2) (1 / 2) := rfl

/-- Projection `[[1, 0], [0, 0]]` in $M_2(\mathbb{R})$. -/
def remPqpQ : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 1 0 0 0

/-- Definitional unfolding of `remPqpQ`. -/
theorem remPqpQ_def : remPqpQ = finTwoMat 1 0 0 0 := rfl

/-- `remPqpP` is a symmetric idempotent matrix. -/
theorem remPqp_p_proj : remPqpP * remPqpP = remPqpP ∧ remPqpPᵀ = remPqpP := by
  rw [remPqpP_def]
  exact check_proj_real (by simp; norm_num) (by simp)

/-- `remPqpQ` is a symmetric idempotent matrix. -/
theorem remPqp_q_proj : remPqpQ * remPqpQ = remPqpQ ∧ remPqpQᵀ = remPqpQ := by
  rw [remPqpQ_def]
  exact check_proj_real (by simp) (by simp)

/-- Explicit matrix product `remPqpP * remPqpQ * remPqpP`. -/
theorem remPqp_mul_eq :
    remPqpP * remPqpQ * remPqpP = finTwoMat (1 / 4) (1 / 4) (1 / 4) (1 / 4) := by
  rw [remPqpP_def, remPqpQ_def]
  simp; norm_num

/-- `remPqpP * remPqpQ * remPqpP` is not idempotent. -/
theorem remPqp_mul_not_idem :
    (remPqpP * remPqpQ * remPqpP) * (remPqpP * remPqpQ * remPqpP) ≠
      remPqpP * remPqpQ * remPqpP := by
  rw [remPqp_mul_eq]
  simp; norm_num

/-- Pseudoinverse `(remPqpQ * remPqpP).pinv = [[1, 0], [1, 0]]`. -/
theorem pinv_remPqp_q_mul_p : (remPqpQ * remPqpP).pinv = finTwoMat 1 0 1 0 := by
  rw [remPqpQ_def, remPqpP_def]
  exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)

/-- Exact evaluation `projThetaMat remPqpQ remPqpP = remPqpP`. -/
theorem projThetaMat_remPqp_q_p : projThetaMat remPqpQ remPqpP = remPqpP := by
  rw [projThetaMat_of_pinv pinv_remPqp_q_mul_p, remPqpQ_def, remPqpP_def]
  simp

/-- In $M_2(\mathbb{R})$, `projThetaMat remPqpQ remPqpP` differs from
`remPqpP * remPqpQ * remPqpP`. -/
theorem projThetaMat_remPqp_ne :
    projThetaMat remPqpQ remPqpP ≠ remPqpP * remPqpQ * remPqpP := by
  rw [projThetaMat_remPqp_q_p, remPqp_mul_eq, remPqpP_def]
  simp

/-- Matrix `[[1, 1], [0, 0]]` in $M_2(\mathbb{R})$. -/
def remAbA : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 1 1 0 0

/-- Definitional unfolding of `remAbA`. -/
theorem remAbA_def : remAbA = finTwoMat 1 1 0 0 := rfl

/-- Matrix `[[1, 1], [0, 1]]` in $M_2(\mathbb{R})$. -/
def remAbB : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 1 1 0 1

/-- Definitional unfolding of `remAbB`. -/
theorem remAbB_def : remAbB = finTwoMat 1 1 0 1 := rfl

/-- Projection `[[1, 0], [0, 0]]` in $M_2(\mathbb{R})$. -/
def remAbP : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 1 0 0 0

/-- Definitional unfolding of `remAbP`. -/
theorem remAbP_def : remAbP = finTwoMat 1 0 0 0 := rfl

/-- Projection `[[1/2, 1/2], [1/2, 1/2]]` in $M_2(\mathbb{R})$. -/
noncomputable def remAbQ : Matrix (Fin 2) (Fin 2) ℝ :=
  finTwoMat (1 / 2) (1 / 2) (1 / 2) (1 / 2)

/-- Definitional unfolding of `remAbQ`. -/
theorem remAbQ_def : remAbQ = finTwoMat (1 / 2) (1 / 2) (1 / 2) (1 / 2) := rfl

/-- `remAbP`, `remAbQ`, and `1` are projections with `remAbP * 1 = remAbP` and
`remAbQ * 1 = remAbQ`. -/
theorem remAb_projections :
    (remAbP * remAbP = remAbP ∧ remAbPᵀ = remAbP) ∧
      (remAbQ * remAbQ = remAbQ ∧ remAbQᵀ = remAbQ) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1) ∧
      remAbP * 1 = remAbP ∧ remAbQ * 1 = remAbQ :=
  ⟨remPqp_q_proj, remPqp_p_proj, ⟨Matrix.mul_one 1, Matrix.transpose_one⟩,
    Matrix.mul_one remAbP, Matrix.mul_one remAbQ⟩

private lemma pinv_remAb_a : remAbA.pinv = finTwoMat (1 / 2) 0 (1 / 2) 0 := by
  rw [remAbA_def]
  exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)

private lemma pinv_remAb_b : remAbB.pinv = finTwoMat 1 (-1) 0 1 := by
  rw [remAbB_def]
  exact check_pinv_real (by simp) (by simp) (by simp) (by simp)

/-- Domain projection `matD remAbA = remAbP`. -/
theorem matD_remAb_a : matD remAbA = remAbP := by
  rw [matD_of_pinv pinv_remAb_a, remAbA_def, remAbP_def]
  simp; norm_num

/-- Range projection `matR remAbA = remAbQ`. -/
theorem matR_remAb_a : matR remAbA = remAbQ := by
  rw [matR_of_pinv pinv_remAb_a, remAbA_def, remAbQ_def]
  simp

/-- Domain projection `matD remAbB = 1`. -/
theorem matD_remAb_b : matD remAbB = 1 := by
  rw [matD_of_pinv pinv_remAb_b, remAbB_def, finTwoMat_one]
  simp

/-- Range projection `matR remAbB = 1`. -/
theorem matR_remAb_b : matR remAbB = 1 := by
  rw [matR_of_pinv pinv_remAb_b, remAbB_def, finTwoMat_one]
  simp

/-- Left restriction `remAbP * remAbB = remAbA`. -/
theorem remAb_p_mul_b : remAbP * remAbB = remAbA := by
  rw [remAbP_def, remAbB_def, remAbA_def]
  simp

/-- Right restriction `remAbB * remAbQ` differs from `remAbA`. -/
theorem remAb_b_mul_q_ne : remAbB * remAbQ ≠ remAbA := by
  rw [remAbB_def, remAbQ_def, remAbA_def]
  simp

/-- Although `remAbQ = matR (remAbP * remAbB)`, left and right restrictions do not coincide:
`remAbP * remAbB ≠ remAbB * remAbQ`. -/
theorem remAb_restrict_ne :
    remAbQ = matR (remAbP * remAbB) ∧ remAbP * remAbB ≠ remAbB * remAbQ := by
  refine ⟨?_, ?_⟩
  · rw [remAb_p_mul_b, matR_remAb_a]
  · rw [remAb_p_mul_b]
    exact remAb_b_mul_q_ne.symm

/-- Matrix `[[1, 1], [0, 1]]` for testing functoriality of $\vartheta_a$ and $\Theta_a$. -/
def remG1A : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 1 1 0 1

/-- Definitional unfolding of `remG1A`. -/
theorem remG1A_def : remG1A = finTwoMat 1 1 0 1 := rfl

/-- Projection `[[1, 0], [0, 0]]` in $M_2(\mathbb{R})$. -/
def remG1P : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 1 0 0 0

/-- Definitional unfolding of `remG1P`. -/
theorem remG1P_def : remG1P = finTwoMat 1 0 0 0 := rfl

/-- Projection `[[0, 0], [0, 1]]` in $M_2(\mathbb{R})$. -/
def remG1Q : Matrix (Fin 2) (Fin 2) ℝ := finTwoMat 0 0 0 1

/-- Definitional unfolding of `remG1Q`. -/
theorem remG1Q_def : remG1Q = finTwoMat 0 0 0 1 := rfl

/-- `remG1P` and `remG1Q` are projections lying below `matD remG1A = 1`. -/
theorem remG1_projections :
    (remG1P * remG1P = remG1P ∧ remG1Pᵀ = remG1P) ∧
      (remG1Q * remG1Q = remG1Q ∧ remG1Qᵀ = remG1Q) ∧
      remG1P * matD remG1A = remG1P ∧ remG1Q * matD remG1A = remG1Q := by
  have hd : matD remG1A = 1 := matD_remAb_b
  refine ⟨remPqp_q_proj, check_proj_real (by rw [remG1Q_def]; simp) (by rw [remG1Q_def]; simp),
    ?_, ?_⟩
  · rw [hd, Matrix.mul_one]
  · rw [hd, Matrix.mul_one]

private lemma matR_remG1_p_mul_a :
    matR (remG1P * remG1A) = finTwoMat (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  have hpa : remG1P * remG1A = remAbA := by
    rw [remG1P_def, remG1A_def, remAbA_def]; simp
  rw [hpa, matR_remAb_a, remAbQ_def]

private lemma matR_remG1_q_mul_a : matR (remG1Q * remG1A) = finTwoMat 0 0 0 1 := by
  have hqa : remG1Q * remG1A = remG1Q := by
    rw [remG1Q_def, remG1A_def]; simp
  rw [hqa]
  exact matR_eq_self_of_isHermitian (by rw [remG1Q_def]; simp)
    ((isHermitian_iff_transpose_real remG1Q).mpr (by rw [remG1Q_def]; simp))

/-- The map $x \mapsto R(x \cdot \mathrm{remG1\_a})$ fails to preserve `projThetaMat` on
`(remG1P, remG1Q)`: the left-hand side is `0`, whereas the right-hand side is
`[[0, 0], [0, 1]]`. -/
theorem remG1_theta_not_hom :
    matR ((projThetaMat remG1P remG1Q) * remG1A) ≠
      projThetaMat (matR (remG1P * remG1A)) (matR (remG1Q * remG1A)) := by
  have hpq : remG1P * remG1Q = 0 := by
    rw [remG1P_def, remG1Q_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hlhs : matR ((projThetaMat remG1P remG1Q) * remG1A) = 0 := by
    rw [projThetaMat_def, hpq, matR_zero, Matrix.zero_mul, matR_zero]
  have hrhs_pinv : (matR (remG1P * remG1A) * matR (remG1Q * remG1A)).pinv =
      finTwoMat 0 0 1 1 := by
    rw [matR_remG1_p_mul_a, matR_remG1_q_mul_a]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  have hrhs : projThetaMat (matR (remG1P * remG1A)) (matR (remG1Q * remG1A)) =
      finTwoMat 0 0 0 1 := by
    rw [projThetaMat_of_pinv hrhs_pinv, matR_remG1_p_mul_a, matR_remG1_q_mul_a]
    simp; norm_num
  rw [hlhs, hrhs]
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp at h11

/-- Evaluation of the left-hand side of the dual `(G1)` identity on
`p = 1`, `t = remG1P`, `a = remG1A`. -/
theorem remG1_eq_G1b_lhs :
    projThetaMat remG1P (matR ((1 : Matrix (Fin 2) (Fin 2) ℝ) * remG1A)) =
      finTwoMat 1 0 0 0 := by
  have hra : matR ((1 : Matrix (Fin 2) (Fin 2) ℝ) * remG1A) = 1 := by
    rw [Matrix.one_mul]
    exact matR_remAb_b
  rw [hra, projThetaMat_def, Matrix.mul_one]
  exact matR_eq_self_of_isHermitian (by rw [remG1P_def]; simp)
    ((isHermitian_iff_transpose_real remG1P).mpr (by rw [remG1P_def]; simp))

/-- Evaluation of the right-hand side of the dual `(G1)` identity on
`p = 1`, `t = remG1P`, `a = remG1A`. -/
theorem remG1_eq_G1b_rhs :
    matR ((projThetaMat (matD (remG1A * remG1P)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) * remG1A) =
      finTwoMat (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  have hap : remG1A * remG1P = remG1P := by
    rw [remG1A_def, remG1P_def]; simp
  have hdap : matD (remG1A * remG1P) = remG1P := by
    rw [hap]
    exact matD_eq_self_of_isHermitian (by rw [remG1P_def]; simp)
      ((isHermitian_iff_transpose_real remG1P).mpr (by rw [remG1P_def]; simp))
  have hth : projThetaMat (matD (remG1A * remG1P)) (1 : Matrix (Fin 2) (Fin 2) ℝ) = remG1P := by
    rw [hdap, projThetaMat_def, Matrix.mul_one]
    exact matR_eq_self_of_isHermitian (by rw [remG1P_def]; simp)
      ((isHermitian_iff_transpose_real remG1P).mpr (by rw [remG1P_def]; simp))
  rw [hth]
  exact matR_remG1_p_mul_a

/-- Failure of the dual `(G1)` identity for `*`-regular semigroups in $M_2(\mathbb{R})$. -/
theorem remG1_G1b_ne :
    projThetaMat remG1P (matR ((1 : Matrix (Fin 2) (Fin 2) ℝ) * remG1A)) ≠
      matR ((projThetaMat (matD (remG1A * remG1P)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        remG1A) := by
  rw [remG1_eq_G1b_lhs, remG1_eq_G1b_rhs]
  simp

end Witnesses2x2

/-! ### `3 × 3` erratum disproof, repaired Imaoka counterexample, and linked-pair failure -/

section Witnesses3x3

/-- First `3 × 3` projection `t` from the source candidate triple for `(P4')` and `(P5')`. -/
noncomputable def erratumT : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 0 0 1

/-- Definitional unfolding of `erratumT`. -/
theorem erratumT_def :
    erratumT = finThreeMat (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 0 0 1 := rfl

/-- Second `3 × 3` projection `p` from the source candidate triple for `(P4')` and `(P5')`. -/
noncomputable def erratumP : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat (1 / 2) 0 (1 / 2) 0 1 0 (1 / 2) 0 (1 / 2)

/-- Definitional unfolding of `erratumP`. -/
theorem erratumP_def :
    erratumP = finThreeMat (1 / 2) 0 (1 / 2) 0 1 0 (1 / 2) 0 (1 / 2) := rfl

/-- Third `3 × 3` projection `q` from the source candidate triple for `(P4')` and `(P5')`. -/
noncomputable def erratumQ : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat 1 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2)

/-- Definitional unfolding of `erratumQ`. -/
theorem erratumQ_def :
    erratumQ = finThreeMat 1 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) := rfl

/-- All three matrices `erratumT`, `erratumP`, `erratumQ` are symmetric idempotents. -/
theorem erratum_projections :
    (erratumT * erratumT = erratumT ∧ erratumTᵀ = erratumT) ∧
      (erratumP * erratumP = erratumP ∧ erratumPᵀ = erratumP) ∧
      (erratumQ * erratumQ = erratumQ ∧ erratumQᵀ = erratumQ) := by
  rw [erratumT_def, erratumP_def, erratumQ_def]
  exact ⟨check_proj_real (by simp; norm_num) (by simp),
    check_proj_real (by simp; norm_num) (by simp),
    check_proj_real (by simp; norm_num) (by simp)⟩

private lemma projThetaMat_erratum_tp : projThetaMat erratumT erratumP = erratumP := by
  have hpinv : (erratumT * erratumP).pinv = finThreeMat 0 0 1 1 1 (-1) 0 0 1 := by
    rw [erratumT_def, erratumP_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, erratumT_def, erratumP_def]
  simp; norm_num

private lemma projThetaMat_erratum_qp : projThetaMat erratumQ erratumP = erratumP := by
  have hpinv : (erratumQ * erratumP).pinv = finThreeMat 1 0 0 (-1) 1 1 1 0 0 := by
    rw [erratumQ_def, erratumP_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, erratumQ_def, erratumP_def]
  simp; norm_num

private lemma projThetaMat_erratum_pq : projThetaMat erratumP erratumQ = erratumQ := by
  have hpinv : (erratumP * erratumQ).pinv = finThreeMat 1 (-1) 1 0 1 0 0 1 0 := by
    rw [erratumP_def, erratumQ_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, erratumP_def, erratumQ_def]
  simp; norm_num

/-- Erratum disproof: the triple `(erratumT, erratumP, erratumQ)` satisfies `(P4')`. -/
theorem erratum_p4_holds :
    projThetaMat (projThetaMat (projThetaMat erratumT erratumP) erratumQ) erratumP =
      projThetaMat erratumT (projThetaMat erratumQ erratumP) := by
  rw [projThetaMat_erratum_tp, projThetaMat_erratum_pq, projThetaMat_erratum_qp,
    projThetaMat_erratum_tp]

/-- Erratum disproof: the triple `(erratumT, erratumP, erratumQ)` satisfies `(P5')`. -/
theorem erratum_p5_holds :
    projThetaMat (projThetaMat (projThetaMat (projThetaMat erratumT erratumP) erratumQ)
        erratumP) erratumQ =
      projThetaMat (projThetaMat erratumT erratumP) erratumQ := by
  rw [projThetaMat_erratum_tp, projThetaMat_erratum_pq, projThetaMat_erratum_qp,
    projThetaMat_erratum_pq]

/-- Rank-1 replacement projection `diag(1, 0, 0)` yielding a genuine `M_3(ℝ)` counterexample to
`(P4')` and `(P5')`. -/
def repairedT : Matrix (Fin 3) (Fin 3) ℝ := finThreeMat 1 0 0 0 0 0 0 0 0

/-- Definitional unfolding of `repairedT`. -/
theorem repairedT_def : repairedT = finThreeMat 1 0 0 0 0 0 0 0 0 := rfl

/-- `repairedT` is a symmetric idempotent matrix. -/
theorem repaired_t_proj : repairedT * repairedT = repairedT ∧ repairedTᵀ = repairedT := by
  rw [repairedT_def]
  exact check_proj_real (by simp) (by simp)

private lemma projThetaMat_repaired_tp :
    projThetaMat repairedT erratumP =
      finThreeMat (1 / 2) 0 (1 / 2) 0 0 0 (1 / 2) 0 (1 / 2) := by
  have hpinv : (repairedT * erratumP).pinv = finThreeMat 1 0 0 0 0 0 1 0 0 := by
    rw [repairedT_def, erratumP_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  rw [projThetaMat_of_pinv hpinv, repairedT_def, erratumP_def]
  simp

private lemma projThetaMat_repaired_tpq :
    projThetaMat (projThetaMat repairedT erratumP) erratumQ =
      finThreeMat (2 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 6) (1 / 6) (1 / 3) (1 / 6) (1 / 6) := by
  have hpinv : ((projThetaMat repairedT erratumP) * erratumQ).pinv =
      finThreeMat (2 / 3) 0 (2 / 3) (1 / 3) 0 (1 / 3) (1 / 3) 0 (1 / 3) := by
    rw [projThetaMat_repaired_tp, erratumQ_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, projThetaMat_repaired_tp, erratumQ_def]
  simp; norm_num

private lemma projThetaMat_repaired_tpqp :
    projThetaMat (projThetaMat (projThetaMat repairedT erratumP) erratumQ) erratumP =
      finThreeMat (9 / 22) (3 / 11) (9 / 22) (3 / 11) (2 / 11) (3 / 11)
        (9 / 22) (3 / 11) (9 / 22) := by
  have hpinv : ((projThetaMat (projThetaMat repairedT erratumP) erratumQ) * erratumP).pinv =
      finThreeMat (6 / 11) (3 / 11) (3 / 11) (4 / 11) (2 / 11) (2 / 11)
        (6 / 11) (3 / 11) (3 / 11) := by
    rw [projThetaMat_repaired_tpq, erratumP_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, projThetaMat_repaired_tpq, erratumP_def]
  simp; norm_num

private lemma projThetaMat_repaired_tpqpq :
    projThetaMat (projThetaMat (projThetaMat (projThetaMat repairedT erratumP) erratumQ)
        erratumP) erratumQ =
      finThreeMat (18 / 43) (15 / 43) (15 / 43) (15 / 43) (25 / 86) (25 / 86)
        (15 / 43) (25 / 86) (25 / 86) := by
  have hpinv : ((projThetaMat (projThetaMat (projThetaMat repairedT erratumP) erratumQ)
        erratumP) * erratumQ).pinv =
      finThreeMat (18 / 43) (12 / 43) (18 / 43) (15 / 43) (10 / 43) (15 / 43)
        (15 / 43) (10 / 43) (15 / 43) := by
    rw [projThetaMat_repaired_tpqp, erratumQ_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, projThetaMat_repaired_tpqp, erratumQ_def]
  simp; norm_num

/-- Repaired counterexample to `(P4')` in $M_3(\mathbb{R})$ using `(repairedT, erratumP,
erratumQ)`. -/
theorem repaired_not_p4 :
    projThetaMat (projThetaMat (projThetaMat repairedT erratumP) erratumQ) erratumP ≠
      projThetaMat repairedT (projThetaMat erratumQ erratumP) := by
  rw [projThetaMat_repaired_tpqp, projThetaMat_erratum_qp, projThetaMat_repaired_tp]
  simp

/-- Repaired counterexample to `(P5')` in $M_3(\mathbb{R})$ using `(repairedT, erratumP,
erratumQ)`. -/
theorem repaired_not_p5 :
    projThetaMat (projThetaMat (projThetaMat (projThetaMat repairedT erratumP) erratumQ)
        erratumP) erratumQ ≠
      projThetaMat (projThetaMat repairedT erratumP) erratumQ := by
  rw [projThetaMat_repaired_tpqpq, projThetaMat_repaired_tpq]
  simp; norm_num

/-- Matrix `b = [[1, 1, 0], [1, 1, 0], [0, 0, 1]]` in $M_3(\mathbb{R})$. -/
def bpsB : Matrix (Fin 3) (Fin 3) ℝ := finThreeMat 1 1 0 1 1 0 0 0 1

/-- Definitional unfolding of `bpsB`. -/
theorem bpsB_def : bpsB = finThreeMat 1 1 0 1 1 0 0 0 1 := rfl

/-- Projection `p = [[1, 0, 0], [0, 1/2, 1/2], [0, 1/2, 1/2]]` in $M_3(\mathbb{R})$. -/
noncomputable def bpsP : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat 1 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2)

/-- Definitional unfolding of `bpsP`. -/
theorem bpsP_def :
    bpsP = finThreeMat 1 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) := rfl

/-- Projection `s = [[0, 0, 0], [0, 0, 0], [0, 0, 1]]` in $M_3(\mathbb{R})$. -/
def bpsS : Matrix (Fin 3) (Fin 3) ℝ := finThreeMat 0 0 0 0 0 0 0 0 1

/-- Definitional unfolding of `bpsS`. -/
theorem bpsS_def : bpsS = finThreeMat 0 0 0 0 0 0 0 0 1 := rfl

/-- Explicit `3 × 3` projection `e(p, b, s) = [[0, 0, 0], [0, 1/2, 1/2], [0, 1/2, 1/2]]`. -/
noncomputable def bpsE : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat 0 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2)

/-- Definitional unfolding of `bpsE`. -/
theorem bpsE_def : bpsE = finThreeMat 0 0 0 0 (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) := rfl

/-- Explicit `3 × 3` projection `e_1(e, b, f)`. -/
noncomputable def bpsE1 : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat (1 / 6) (1 / 6) (1 / 3) (1 / 6) (1 / 6) (1 / 3) (1 / 3) (1 / 3) (2 / 3)

/-- Definitional unfolding of `bpsE1`. -/
theorem bpsE1_def :
    bpsE1 =
      finThreeMat (1 / 6) (1 / 6) (1 / 3) (1 / 6) (1 / 6) (1 / 3) (1 / 3) (1 / 3) (2 / 3) := rfl

/-- Explicit `3 × 3` projection `f_1(e, b, f)`. -/
noncomputable def bpsF1 : Matrix (Fin 3) (Fin 3) ℝ :=
  finThreeMat (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3)

/-- Definitional unfolding of `bpsF1`. -/
theorem bpsF1_def :
    bpsF1 =
      finThreeMat (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) := rfl

/-- `bpsP` and `bpsS` are symmetric idempotent projections. -/
theorem bps_projections :
    (bpsP * bpsP = bpsP ∧ bpsPᵀ = bpsP) ∧
      (bpsS * bpsS = bpsS ∧ bpsSᵀ = bpsS) :=
  ⟨erratum_projections.2.2, check_proj_real (by rw [bpsS_def]; simp) (by rw [bpsS_def]; simp)⟩

private lemma pinv_bps_b : bpsB.pinv = finThreeMat (1 / 4) (1 / 4) 0 (1 / 4) (1 / 4) 0 0 0 1 := by
  rw [bpsB_def]
  exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)

private lemma matD_bps_b :
    matD bpsB = finThreeMat (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 0 0 1 := by
  rw [matD_of_pinv pinv_bps_b, bpsB_def]
  simp; norm_num

private lemma matR_bps_b :
    matR bpsB = finThreeMat (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 0 0 1 := by
  rw [matR_of_pinv pinv_bps_b, bpsB_def]
  simp; norm_num

private lemma matD_bps_bs : matD (bpsB * bpsS) = bpsS := by
  have hbs : bpsB * bpsS = bpsS := by rw [bpsB_def, bpsS_def]; simp
  rw [hbs]
  exact matD_eq_self_of_isHermitian bps_projections.2.1
    ((isHermitian_iff_transpose_real bpsS).mpr bps_projections.2.2)

private lemma matR_bps_pb :
    matR (bpsP * bpsB) = finThreeMat (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 0 0 1 := by
  have hpinv : (bpsP * bpsB).pinv = finThreeMat (1 / 2) 0 0 (1 / 2) 0 0 (-1) 1 1 := by
    rw [bpsP_def, bpsB_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [matR_of_pinv hpinv, bpsP_def, bpsB_def]
  simp; norm_num

private lemma projThetaMat_bps_p_qb :
    projThetaMat bpsP (matD bpsB) =
      finThreeMat (1 / 2) (1 / 2) 0 (1 / 2) (1 / 2) 0 0 0 1 := by
  have hpinv : (bpsP * matD bpsB).pinv = finThreeMat 1 0 0 1 0 0 (-1) 1 1 := by
    rw [bpsP_def, matD_bps_b]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, bpsP_def, matD_bps_b]
  simp; norm_num

private lemma projDeltaMat_bps_s_rb : projDeltaMat bpsS (matR bpsB) = bpsS := by
  have hrbs : matR bpsB * bpsS = bpsS := by rw [matR_bps_b, bpsS_def]; simp
  rw [projDeltaMat_def, hrbs]
  exact matD_eq_self_of_isHermitian bps_projections.2.1
    ((isHermitian_iff_transpose_real bpsS).mpr bps_projections.2.2)

/-- Computation of `matE bpsP bpsB bpsS = bpsE`. -/
theorem bps_e_eq : matE bpsP bpsB bpsS = bpsE := by
  have hpinv : (bpsP * matD (bpsB * bpsS)).pinv = finThreeMat 0 0 0 0 0 0 0 1 1 := by
    rw [matD_bps_bs, bpsP_def, bpsS_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  rw [matE_def, projDeltaMat_of_pinv hpinv, matD_bps_bs, bpsP_def, bpsS_def, bpsE_def]
  simp

/-- Computation of `matF bpsP bpsB bpsS = bpsS`. -/
theorem bps_f_eq : matF bpsP bpsB bpsS = bpsS := by
  have hmul : matR (bpsP * bpsB) * bpsS = bpsS := by
    rw [matR_bps_pb, bpsS_def]; simp
  rw [matF_def, projThetaMat_def, hmul]
  exact matR_eq_self_of_isHermitian bps_projections.2.1
    ((isHermitian_iff_transpose_real bpsS).mpr bps_projections.2.2)

/-- All four auxiliary projections `matE1`, `matE2`, `matF1`, `matF2` at `(bpsP, bpsB, bpsS)`
equal `bpsS`. -/
theorem bps_ei_fi_eq :
    matE1 bpsP bpsB bpsS = bpsS ∧ matE2 bpsP bpsB bpsS = bpsS ∧
      matF1 bpsP bpsB bpsS = bpsS ∧ matF2 bpsP bpsB bpsS = bpsS := by
  have hmul_e1 : projThetaMat bpsP (matD bpsB) * matD (bpsB * bpsS) = bpsS := by
    rw [projThetaMat_bps_p_qb, matD_bps_bs, bpsS_def]; simp
  have hpinv_e2 : (bpsP * matD (bpsB * bpsS)).pinv = finThreeMat 0 0 0 0 0 0 0 1 1 := by
    rw [matD_bps_bs, bpsP_def, bpsS_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  have hmul_f1 : matR (bpsP * bpsB) * bpsS = bpsS := by
    rw [matR_bps_pb, bpsS_def]; simp
  have he1 : matE1 bpsP bpsB bpsS = bpsS := by
    rw [matE1_def, projDeltaMat_def, hmul_e1]
    exact matD_eq_self_of_isHermitian bps_projections.2.1
      ((isHermitian_iff_transpose_real bpsS).mpr bps_projections.2.2)
  have he2 : matE2 bpsP bpsB bpsS = bpsS := by
    rw [matE2_def, projThetaMat_of_pinv hpinv_e2, matD_bps_bs, bpsP_def, bpsS_def]
    simp; norm_num
  have hf1 : matF1 bpsP bpsB bpsS = bpsS := by
    rw [matF1_def, projDeltaMat_def, hmul_f1]
    exact matD_eq_self_of_isHermitian bps_projections.2.1
      ((isHermitian_iff_transpose_real bpsS).mpr bps_projections.2.2)
  have hf2 : matF2 bpsP bpsB bpsS = bpsS := by
    rw [matF2_def, projDeltaMat_bps_s_rb, projThetaMat_def, hmul_f1]
    exact matR_eq_self_of_isHermitian bps_projections.2.1
      ((isHermitian_iff_transpose_real bpsS).mpr bps_projections.2.2)
  exact ⟨he1, he2, hf1, hf2⟩

private lemma matR_bps_eb :
    matR (bpsE * bpsB) =
      finThreeMat (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) (1 / 3) := by
  have hpinv : (bpsE * bpsB).pinv =
      finThreeMat 0 (1 / 3) (1 / 3) 0 (1 / 3) (1 / 3) 0 (1 / 3) (1 / 3) := by
    rw [bpsE_def, bpsB_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  rw [matR_of_pinv hpinv, bpsE_def, bpsB_def]
  simp; norm_num

private lemma projThetaMat_bps_e_qb : projThetaMat bpsE (matD bpsB) = bpsE1 := by
  have hpinv : (bpsE * matD bpsB).pinv =
      finThreeMat 0 (1 / 3) (1 / 3) 0 (1 / 3) (1 / 3) 0 (2 / 3) (2 / 3) := by
    rw [bpsE_def, matD_bps_b]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp) (by simp; norm_num)
  rw [projThetaMat_of_pinv hpinv, bpsE_def, matD_bps_b, bpsE1_def]
  simp; norm_num

/-- Invariance of `matE2` and `matF2` on the linked pair `(e, f)` associated to
`(bpsP, bpsB, bpsS)`. -/
theorem bps_ebf_e2_f2_eq :
    matE2 bpsE bpsB (matF bpsP bpsB bpsS) = matE2 bpsP bpsB bpsS ∧
      matF2 bpsE bpsB (matF bpsP bpsB bpsS) = matF2 bpsP bpsB bpsS := by
  rw [bps_f_eq, bps_ei_fi_eq.2.1, bps_ei_fi_eq.2.2.2]
  have hpinv_e2 : (bpsE * matD (bpsB * bpsS)).pinv = finThreeMat 0 0 0 0 0 0 0 1 1 := by
    rw [matD_bps_bs, bpsE_def, bpsS_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  have hpinv_f2 : (matR (bpsE * bpsB) * projDeltaMat bpsS (matR bpsB)).pinv =
      finThreeMat 0 0 0 0 0 0 1 1 1 := by
    rw [matR_bps_eb, projDeltaMat_bps_s_rb, bpsS_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  refine ⟨?_, ?_⟩
  · rw [matE2_def, projThetaMat_of_pinv hpinv_e2, matD_bps_bs, bpsE_def, bpsS_def]
    simp; norm_num
  · rw [matF2_def, projThetaMat_of_pinv hpinv_f2, matR_bps_eb, projDeltaMat_bps_s_rb, bpsS_def]
    simp; norm_num

/-- Exact evaluation and failure of linked-pair invariance for `matE1` at `(bpsP, bpsB, bpsS)`.
-/
theorem bps_ebf_e1_ne :
    matE1 bpsE bpsB (matF bpsP bpsB bpsS) = bpsE1 ∧
      matE1 bpsE bpsB (matF bpsP bpsB bpsS) ≠ matE1 bpsP bpsB bpsS := by
  rw [bps_f_eq]
  have hpinv : (projThetaMat bpsE (matD bpsB) * matD (bpsB * bpsS)).pinv =
      finThreeMat 0 0 0 0 0 0 (1 / 2) (1 / 2) 1 := by
    rw [projThetaMat_bps_e_qb, matD_bps_bs, bpsE1_def, bpsS_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp)
  have he1 : matE1 bpsE bpsB bpsS = bpsE1 := by
    rw [matE1_def, projDeltaMat_of_pinv hpinv, projThetaMat_bps_e_qb, matD_bps_bs, bpsE1_def,
      bpsS_def]
    simp; norm_num
  refine ⟨he1, ?_⟩
  rw [he1, bps_ei_fi_eq.1, bpsE1_def, bpsS_def]
  simp

/-- Exact evaluation and failure of linked-pair invariance for `matF1` at `(bpsP, bpsB, bpsS)`.
-/
theorem bps_ebf_f1_ne :
    matF1 bpsE bpsB (matF bpsP bpsB bpsS) = bpsF1 ∧
      matF1 bpsE bpsB (matF bpsP bpsB bpsS) ≠ matF1 bpsP bpsB bpsS := by
  rw [bps_f_eq]
  have hpinv : (matR (bpsE * bpsB) * bpsS).pinv = finThreeMat 0 0 0 0 0 0 1 1 1 := by
    rw [matR_bps_eb, bpsS_def]
    exact check_pinv_real (by simp; norm_num) (by simp; norm_num) (by simp) (by simp)
  have hf1 : matF1 bpsE bpsB bpsS = bpsF1 := by
    rw [matF1_def, projDeltaMat_of_pinv hpinv, matR_bps_eb, bpsS_def, bpsF1_def]
    simp
  refine ⟨hf1, ?_⟩
  rw [hf1, bps_ei_fi_eq.2.2.1, bpsF1_def, bpsS_def]
  simp

end Witnesses3x3

end Papers.arxiv_2411_06633
